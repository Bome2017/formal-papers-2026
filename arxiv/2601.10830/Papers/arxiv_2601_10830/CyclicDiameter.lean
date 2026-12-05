module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayman Badawi, "On the $m$-graph of a finite
   Abelian Group", arXiv:2601.10830, https://arxiv.org/abs/2601.10830. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10830.OrbitDiameter

/-!
# Cyclic $m$-Graphs: Exact Diameter Classification and Realization

Formalization of Theorems `\label{DIM0}`,
Example `\label{E4}`, the $n = 72$ diameter computations, and Theorem `\label{T4}` of
Ayman Badawi, *On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`).

## Main declarations

* `ZMod.diam_mGraph_eq_one_of_eq_two`, `ZMod.diam_mGraph_eq_two_of_two_lt_eq`,
  `ZMod.diam_mGraph_of_gcd_eq_two`, `ZMod.diam_mGraph_of_eq_gcd_pow`,
  `ZMod.diam_mGraph_of_exactPrimePowDvd`, `ZMod.diam_mGraph_of_odd`,
  `ZMod.diam_mGraph_of_even_two_mul_ne_zero`, `ZMod.diam_mGraph_of_even_two_mul_eq_zero`,
  `ZMod.diam_mGraph_of_even_two_mul_eq_prev`,
  `ZMod.dim0_7b_counterexample_zmod_24`: complete diameter classification for cyclic $m$-graphs
  and counterexample at $(n, k) = (24, 6)$.
* `ZMod.diam_mGraph_mem_triple`, `ZMod.diam_mGraph_eq_two_mul_iff`,
  `ZMod.diam_mGraph_eq_two_mul_sub_one_iff`, `ZMod.diam_mGraph_eq_two_mul_sub_two_iff`:
  trichotomy characterizations for $k \ne n$.
* `ZMod.powNilIndex_of_greatest_pow_dvd`, `ZMod.diam_mGraph_of_greatest_pow_dvd`,
  `ZMod.cdim_counterexample_zmod_16`, `ZMod.cdim_counterexample_zmod_48`,
  `ZMod.cdim_counterexample_zmod_24`, `ZMod.cdim_counterexample_zmod_96`: repaired greatest-exponent
  diameter theorem and counterexamples to the unguarded statement.
* `ZMod.diam_mGraph_eq_two_iff`, `AddGroup.diam_mGraph_eq_two_iff_of_isAddCyclic`: exact
  characterization of diameter `2`.
* `ZMod.diam_mGraph_zmod_20_10`, `ZMod.diam_mGraph_zmod_72_values`: concrete diameters for
  $n = 20$ and $n = 72$.
* `AddGroup.exists_connected_isAddCyclic_mGraph_diam_eq`: realization of every diameter $d \ge 1$
  by a connected cyclic $m$-graph.

## Source correspondence

* `Badawi_m_graph_finite_abelian_group.tex`:
  * `\label{DIM0}`: `ZMod.diam_mGraph_eq_one_of_eq_two`, `ZMod.diam_mGraph_eq_two_of_two_lt_eq`,
    `ZMod.diam_mGraph_of_gcd_eq_two`, `ZMod.diam_mGraph_of_eq_gcd_pow`,
    `ZMod.diam_mGraph_of_exactPrimePowDvd`, `ZMod.diam_mGraph_of_odd`,
    `ZMod.diam_mGraph_of_even_two_mul_ne_zero`, `ZMod.diam_mGraph_of_even_two_mul_eq_zero`,
    `ZMod.diam_mGraph_of_even_two_mul_eq_prev`.
  * `\label{C3}`: `ZMod.diam_mGraph_mem_triple`, `ZMod.diam_mGraph_eq_two_mul_iff`,
    `ZMod.diam_mGraph_eq_two_mul_sub_one_iff`, `ZMod.diam_mGraph_eq_two_mul_sub_two_iff`.
  * `\label{CDIM}`: `ZMod.powNilIndex_of_greatest_pow_dvd`,
    `ZMod.diam_mGraph_of_greatest_pow_dvd`.
  * `\label{DIM2}`: `ZMod.diam_mGraph_eq_two_iff`,
    `AddGroup.diam_mGraph_eq_two_iff_of_isAddCyclic`.
  * `\label{E4}`, $n = 72$ diameters, and `\label{T4}`: `ZMod.diam_mGraph_zmod_20_10`,
    `ZMod.diam_mGraph_zmod_72_values`, `AddGroup.exists_connected_isAddCyclic_mGraph_diam_eq`.

## Formalization notes

* Theorem `\label{DIM0}`(7)(b) and Corollary `\label{C3}`(3)–(4) omit the condition
  `2 * k ^ (w - 2) ≠ k ^ (w - 1)` in $\mathbb{Z}/n\mathbb{Z}$ (refuted at $n = 24, k = 6$,
  where $w = 3$, $2 \cdot 6^2 = 0$, $k \ne 2$, yet $\mathrm{diam} = 4 = 2(w - 1)$;
  `ZMod.dim0_7b_counterexample_zmod_24`).
* Theorem `\label{CDIM}` states $i$ as the "least" (intended: greatest) positive integer with
  $k^i \mid n$ and assumes $n = q k^i$ with $1 \le q < k$; even with greatest $i$, $q$ need not
  be $< k$ ($n = 48, k = 6$), and even when $1 \le q < k$, both $w = i + 1$ and $\mathrm{diam} = 2w$
  can fail when $q \nmid k$ ($n = 24, k = 6$ and $n = 96, k = 12$;
  `ZMod.cdim_counterexample_zmod_16`, `ZMod.cdim_counterexample_zmod_48`,
  `ZMod.cdim_counterexample_zmod_24`, `ZMod.cdim_counterexample_zmod_96`). Assuming greatest $i$
  and $q \mid k$ repairs all five parts (`ZMod.powNilIndex_of_greatest_pow_dvd`,
  `ZMod.diam_mGraph_of_greatest_pow_dvd`).
* The proof of `\label{DIM0}`(6) assumes $n$ has a prime factor with multiplicity $a \ge 2$, which
  fails for squarefree odd $n$ (e.g. $n = 3$); `ZMod.diam_mGraph_of_odd` holds unconditionally for
  all odd $n \ge 2$. In the $n = 72$ example, $\mathrm{diam}(18\text{-}G(\mathbb{Z}/72\mathbb{Z}))$
  equals $4$ despite $w = 3 \ne i + 1$ (`ZMod.diam_mGraph_zmod_72_values`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10830

namespace ZMod

open _root_.ZMod

/-! ### Complete diameter classification -/

/-- If `1 < n`, `n = q * Nat.gcd m n`, `q = 1`, and `n = 2`, then `m-G(ZMod n) ≃g K_{1,1}` and
both `m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)` have diameter `1`. -/
theorem diam_mGraph_eq_one_of_eq_two {m n q : ℕ} [NeZero n] (hn : 1 < n)
    (hn_eq : n = q * Nat.gcd m n) (hq : q = 1) (hn2 : n = 2) :
    Nonempty (AddGroup.mGraph (ZMod n) m ≃g completeBipartiteGraph (Fin 1) (Fin 1)) ∧
      (AddGroup.mGraph (ZMod n) m).diam = 1 ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 1 := by
  subst hq hn2
  have hk2 : Nat.gcd m 2 = 2 := by linarith
  have h2dvd : 2 ∣ m := Nat.gcd_eq_right_iff_dvd.mp hk2
  obtain ⟨e⟩ := mGraph_iso_completeBipartite_of_dvd (m := m) (n := 2) hn h2dvd
  have hdiam_m : (AddGroup.mGraph (ZMod 2) m).diam = 1 := by
    rw [SimpleGraph.Iso.diam_eq e.symm, SimpleGraph.diam_completeBipartiteGraph_fin_one le_rfl]
    simp
  have hk_dvd : 2 ∣ Nat.gcd m 2 := by rw [hk2]
  obtain ⟨ek⟩ := mGraph_iso_completeBipartite_of_dvd (m := Nat.gcd m 2) (n := 2) hn hk_dvd
  have hdiam_k : (AddGroup.mGraph (ZMod 2) (Nat.gcd m 2)).diam = 1 := by
    rw [SimpleGraph.Iso.diam_eq ek.symm, SimpleGraph.diam_completeBipartiteGraph_fin_one le_rfl]
    simp
  exact ⟨⟨e⟩, hdiam_m, hdiam_k⟩

/-- If `2 < n`, `n = q * Nat.gcd m n`, and `q = 1`, then `m-G(ZMod n) ≃g K_{1, n-1}` and both
`m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)` have diameter `2`. -/
theorem diam_mGraph_eq_two_of_two_lt_eq {m n q : ℕ} [NeZero n] (hn2 : 2 < n)
    (hn_eq : n = q * Nat.gcd m n) (hq : q = 1) :
    Nonempty (AddGroup.mGraph (ZMod n) m ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) ∧
      (AddGroup.mGraph (ZMod n) m).diam = 2 ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 := by
  subst hq
  rw [one_mul] at hn_eq
  have hdvd : n ∣ m := Nat.gcd_eq_right_iff_dvd.mp hn_eq.symm
  obtain ⟨e⟩ := mGraph_iso_completeBipartite_of_dvd (m := m) (n := n) (by omega) hdvd
  have h1 : 1 ≤ n - 1 := by omega
  have hne1 : n - 1 ≠ 1 := by omega
  have hdiam_m : (AddGroup.mGraph (ZMod n) m).diam = 2 := by
    rw [SimpleGraph.Iso.diam_eq e.symm, SimpleGraph.diam_completeBipartiteGraph_fin_one h1]
    simp [hne1]
  have hk_dvd : n ∣ Nat.gcd m n := hn_eq.dvd
  obtain ⟨ek⟩ := mGraph_iso_completeBipartite_of_dvd (m := Nat.gcd m n) (n := n) (by omega) hk_dvd
  have hdiam_k : (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 := by
    rw [SimpleGraph.Iso.diam_eq ek.symm, SimpleGraph.diam_completeBipartiteGraph_fin_one h1]
    simp [hne1]
  exact ⟨⟨e⟩, hdiam_m, hdiam_k⟩

private lemma gcd_pow_sub_one_setup {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    let k := Nat.gcd m n
    let w := powNilIndex n k
    (2 ≤ w) ∧
      (∃ t ≥ 1, n ∣ k ^ t) ∧
      ((k : ZMod n) ^ (w - 1) ≠ 0) ∧
      (∀ x : ZMod n, ∃ t : ℕ, ((k • ·)^[t]) x = 0) ∧
      (AddGroup.mGraph (ZMod n) k).Connected := by
  set k := Nat.gcd m n
  set w := powNilIndex n k
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hex_k := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hk_prime
  have hw_ge2 : 2 ≤ w := powNilIndex_ge_two_of_gcd_ne hn hprime hne
  have hndvd_w1 : ¬ n ∣ k ^ (w - 1) := not_dvd_pow_sub_one_powNilIndex hn hex_k
  have hkw1_ne : (k : ZMod n) ^ (w - 1) ≠ 0 := fun h0 ↦
    hndvd_w1 (by rwa [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at h0)
  exact ⟨hw_ge2, hex_k, hkw1_ne,
    AddGroup.exists_iterate_nsmul_eq_zero_of_forall_prime_dvd (ZMod n) k
      (fun p hp hpn ↦ hk_prime p hp (Nat.card_zmod n ▸ hpn)),
    connected_mGraph_of_forall_prime_dvd hk_prime⟩

private lemma diam_gcd_le_two_mul_sub_one_of_eq_prev {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n)
    (h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0)
    (h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
      (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)) :
    (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam ≤ 2 * (powNilIndex n (Nat.gcd m n) - 1) := by
  obtain ⟨hw_ge2, hex_k, hkw1_ne, hreach_k, hconn_k⟩ := gcd_pow_sub_one_setup hn hprime hne
  set k := Nat.gcd m n
  set w := powNilIndex n k
  let z' : ZMod n := (k : ZMod n) ^ (w - 1)
  have hstep_pass : ∀ x : ZMod n,
      w - 1 ≤ SimpleGraph.orbitHit (k • ·) 0 hreach_k x →
      ((k • ·)^[w - 1]) x = z' ∨
        SimpleGraph.orbitHit (k • ·) 0 hreach_k x = w - 1 ∧ ((k • ·)^[w - 2]) x = z' := by
    intro x hx
    have hhit_le : SimpleGraph.orbitHit (k • ·) 0 hreach_k x ≤ w := by
      refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
      rw [nsmul_iterate_eq_pow_mul,
        (ZMod.natCast_eq_zero_iff (k ^ w) n).mpr (dvd_pow_powNilIndex hex_k), zero_mul]
    rcases eq_or_lt_of_le hhit_le with hxw | hxw
    · left
      rw [nsmul_iterate_eq_pow_mul]
      have hodd : Odd x.val := by
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        obtain ⟨c, hc⟩ := hev
        have hx0 : ((k ^ (w - 1) : ℕ) : ZMod n) * x = 0 := by
          have hx_cast : x = (2 : ZMod n) * (c : ZMod n) := by
            rw [← natCast_zmod_val x, hc, ← two_mul, Nat.cast_mul, Nat.cast_two]
          rw [hx_cast, ← mul_assoc, mul_comm ((k ^ (w - 1) : ℕ) : ZMod n) (2 : ZMod n),
            Nat.cast_pow, h1, zero_mul]
        have hle := SimpleGraph.orbitHit_min _ 0 hreach_k (by
          rw [nsmul_iterate_eq_pow_mul]; exact hx0)
        omega
      obtain ⟨c, hc⟩ := hodd
      have hx_cast : x = (2 : ZMod n) * (c : ZMod n) + 1 := by
        rw [← natCast_zmod_val x, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
      rw [hx_cast, mul_add, mul_one, ← mul_assoc, mul_comm ((k ^ (w - 1) : ℕ) : ZMod n),
        Nat.cast_pow, h1, zero_mul, zero_add]
    · right
      have hxw1 : SimpleGraph.orbitHit (k • ·) 0 hreach_k x = w - 1 := by omega
      refine ⟨hxw1, ?_⟩
      rw [nsmul_iterate_eq_pow_mul]
      have hx_div2 : Even x.val := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨c, hc⟩ := hodd
        have hx_cast : x = (2 : ZMod n) * (c : ZMod n) + 1 := by
          rw [← natCast_zmod_val x, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
        have hnz : ((k • ·)^[w - 1]) x ≠ 0 := by
          rw [nsmul_iterate_eq_pow_mul, hx_cast, mul_add, mul_one, ← mul_assoc,
            mul_comm ((k ^ (w - 1) : ℕ) : ZMod n), Nat.cast_pow, h1, zero_mul, zero_add]
          exact hkw1_ne
        have hz := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach_k x
        rw [hxw1] at hz
        exact hnz hz
      obtain ⟨c, hc⟩ := hx_div2
      have hx_cast : x = (2 : ZMod n) * (c : ZMod n) := by
        rw [← natCast_zmod_val x, hc, ← two_mul, Nat.cast_mul, Nat.cast_two]
      rw [hx_cast, ← mul_assoc, mul_comm ((k ^ (w - 2) : ℕ) : ZMod n), Nat.cast_pow, h2]
      by_cases hc_odd : Odd c
      · obtain ⟨d, hd⟩ := hc_odd
        have hc_cast : (c : ZMod n) = (2 : ZMod n) * (d : ZMod n) + 1 := by
          rw [hd, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
        rw [hc_cast, mul_add, mul_one, ← mul_assoc, mul_comm z', h1, zero_mul, zero_add]
      · exfalso
        rw [Nat.not_odd_iff_even] at hc_odd
        obtain ⟨d, hd⟩ := hc_odd
        have h0 : ((k • ·)^[w - 2]) x = 0 := by
          rw [nsmul_iterate_eq_pow_mul, hx_cast, ← mul_assoc,
            mul_comm ((k ^ (w - 2) : ℕ) : ZMod n), Nat.cast_pow, h2, hd, ← two_mul, Nat.cast_mul,
            Nat.cast_two, ← mul_assoc, mul_comm z', h1, zero_mul]
        have hle := SimpleGraph.orbitHit_min _ 0 hreach_k h0
        omega
  obtain ⟨u, v, huv⟩ := (AddGroup.mGraph (ZMod n) k).exists_dist_eq_diam
  rw [← huv]
  have hhit_le : ∀ x : ZMod n, SimpleGraph.orbitHit (k • ·) 0 hreach_k x ≤ w := fun x ↦ by
    refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
    rw [nsmul_iterate_eq_pow_mul,
      (ZMod.natCast_eq_zero_iff (k ^ w) n).mpr (dvd_pow_powNilIndex hex_k), zero_mul]
  have hdist0 : ∀ x : ZMod n, (AddGroup.mGraph (ZMod n) k).dist x 0 =
      SimpleGraph.orbitHit (k • ·) 0 hreach_k x := fun x ↦ by
    rw [AddGroup.mGraph_def]
    exact SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _) x
  by_cases hu : SimpleGraph.orbitHit (k • ·) 0 hreach_k u ≤ w - 2
  · have htri := hconn_k.dist_triangle (u := u) (v := 0) (w := v)
    have hv := hhit_le v
    rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
    omega
  · by_cases hv : SimpleGraph.orbitHit (k • ·) 0 hreach_k v ≤ w - 2
    · have htri := hconn_k.dist_triangle (u := u) (v := 0) (w := v)
      have hu' := hhit_le u
      rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
      omega
    · push Not at hu hv
      have hstep_dist : ∀ x : ZMod n, w - 1 ≤ SimpleGraph.orbitHit (k • ·) 0 hreach_k x →
          (AddGroup.mGraph (ZMod n) k).dist x z' ≤ w - 1 := fun x hx ↦ by
        rw [AddGroup.mGraph_def]
        rcases hstep_pass x hx with hx1 | ⟨_, hx2⟩
        · exact SimpleGraph.orbitGraph_dist_le_of_iterate (k • ·) hx1
        · exact (SimpleGraph.orbitGraph_dist_le_of_iterate (k • ·) hx2).trans (by omega)
      have htri := hconn_k.dist_triangle (u := u) (v := z') (w := v)
      have hdu := hstep_dist u (by omega)
      have hdv := hstep_dist v (by omega)
      rw [_root_.SimpleGraph.dist_comm] at hdv
      omega

private lemma two_mul_sub_one_le_diam_gcd_of_eq_prev {m n : ℕ} [NeZero n] (hn : 1 < n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n)
    (h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0)
    (h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
      (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)) :
    2 * (powNilIndex n (Nat.gcd m n) - 1) ≤ (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam := by
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  obtain ⟨hw_ge2, _, hkw1_ne, hreach_k, hconn_k⟩ := gcd_pow_sub_one_setup hn hprime hne
  set k := Nat.gcd m n
  set w := powNilIndex n k
  let z' : ZMod n := (k : ZMod n) ^ (w - 1)
  have h1_hit : SimpleGraph.orbitHit (k • ·) 0 hreach_k 1 = w := by
    have hd := (dist_mGraph_one_and_neg_one_zero hn hconn).2.2.1
    rw [AddGroup.mGraph_def] at hd
    rwa [SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _)] at hd
  have hneg1_hit : SimpleGraph.orbitHit (k • ·) 0 hreach_k (-1) = w := by
    have hneg1_eq : ((n - 1 : ℕ) : ZMod n) = (-1 : ZMod n) := by
      have : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
        rw [Nat.cast_sub (zero_lt_one.trans hn), Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left this
    have hd := (dist_mGraph_one_and_neg_one_zero hn hconn).2.2.2
    rw [AddGroup.mGraph_def] at hd
    rwa [hneg1_eq, SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _)] at hd
  obtain ⟨px, hpx_path, hpx_len, hpx_get⟩ :=
    SimpleGraph.orbitGraph_exists_path_of_orbitHit (k • ·) 0 hreach_k (1 : ZMod n)
  obtain ⟨py, hpy_path, hpy_len, hpy_get⟩ :=
    SimpleGraph.orbitGraph_exists_path_of_orbitHit (k • ·) 0 hreach_k (-1 : ZMod n)
  have h1_z : ((k • ·)^[w - 1]) (1 : ZMod n) = z' := by
    rw [nsmul_iterate_eq_pow_mul, mul_one, Nat.cast_pow]
  have hneg1_z : ((k • ·)^[w - 1]) (-1 : ZMod n) = z' := by
    rw [nsmul_iterate_eq_pow_mul, mul_neg_one, Nat.cast_pow]
    have hadd : (k : ZMod n) ^ (w - 1) + (k : ZMod n) ^ (w - 1) = 0 := by rwa [← two_mul]
    exact neg_eq_of_add_eq_zero_left hadd
  have hz_x : z' ∈ px.support := by
    rw [← h1_z, ← hpx_get (w - 1) (by omega)]
    exact _root_.SimpleGraph.Walk.getVert_mem_support _ _
  have hz_y : z' ∈ py.support := by
    rw [← hneg1_z, ← hpy_get (w - 1) (by omega)]
    exact _root_.SimpleGraph.Walk.getVert_mem_support _ _
  let qx := px.takeUntil z' hz_x
  let qy := py.takeUntil z' hz_y
  have hqx_len : qx.length = w - 1 := by
    have hlen_le : qx.length ≤ px.length :=
      _root_.SimpleGraph.Walk.length_takeUntil_le_length _ hz_x
    have hget := px.getVert_length_takeUntil hz_x
    have hget' : px.getVert qx.length = px.getVert (w - 1) :=
      hget.trans ((hpx_get (w - 1) (by omega)).trans h1_z).symm
    exact hpx_path.getVert_injOn hlen_le (by omega : w - 1 ≤ px.length) hget'
  have hqy_len : qy.length = w - 1 := by
    have hlen_le : qy.length ≤ py.length :=
      _root_.SimpleGraph.Walk.length_takeUntil_le_length _ hz_y
    have hget := py.getVert_length_takeUntil hz_y
    have hget' : py.getVert qy.length = py.getVert (w - 1) :=
      hget.trans ((hpy_get (w - 1) (by omega)).trans hneg1_z).symm
    exact hpy_path.getVert_injOn hlen_le (by omega : w - 1 ≤ py.length) hget'
  have hneg1_ne_z : (-1 : ZMod n) ≠ z' := fun heq ↦ by
    have h1' := congrArg (SimpleGraph.orbitHit (k • ·) 0 hreach_k) heq
    have hz_hit : SimpleGraph.orbitHit (k • ·) 0 hreach_k z' = 1 := by
      rw [← h1_z, SimpleGraph.orbitHit_iterate_sub_eq (k • ·) 0 hreach_k 1 (by omega), h1_hit]
      omega
    omega
  have hpath : (qx.append qy.reverse).IsPath := SimpleGraph.isPath_append_reverse_of_disjoint
    (hpx_path.takeUntil hz_x) (hpy_path.takeUntil hz_y) hneg1_ne_z fun v hvx hvy ↦ by
      obtain ⟨a, rfl, ha_le⟩ := _root_.SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvx
      obtain ⟨b, hvb, hb_le⟩ := _root_.SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvy
      have ha_le' : a ≤ w - 1 := ha_le.trans hqx_len.le
      have hb_le' : b ≤ w - 1 := hb_le.trans hqy_len.le
      have ha_px : a ≤ px.length :=
        ha_le.trans (_root_.SimpleGraph.Walk.length_takeUntil_le_length _ hz_x)
      have hb_py : b ≤ py.length :=
        hb_le.trans (_root_.SimpleGraph.Walk.length_takeUntil_le_length _ hz_y)
      have hpx_w : px.length = w := hpx_len.trans h1_hit
      rw [px.getVert_takeUntil hz_x ha_le, hpx_get a ha_px] at hvb ⊢
      rw [py.getVert_takeUntil hz_y hb_le, hpy_get b hb_py] at hvb
      by_cases ha_eq : a = w - 1
      · subst ha_eq; exact h1_z
      · have ha_lt : a < w - 1 := by omega
        have hb_lt : b < w - 1 := by
          by_contra hb_ge
          have hb_eq : b = w - 1 := by omega
          subst hb_eq
          rw [hneg1_z] at hvb
          have ha_get : px.getVert a = px.getVert (w - 1) := by
            rw [hpx_get a ha_px, hpx_get (w - 1) (hpx_w ▸ Nat.sub_le w 1), h1_z, ← hvb]
          exact ha_eq (hpx_path.getVert_injOn ha_px (hpx_w ▸ Nat.sub_le w 1) ha_get)
        have hhit_x := SimpleGraph.orbitHit_iterate_sub_eq (k • ·) 0 hreach_k 1
          (by omega : a ≤ SimpleGraph.orbitHit (k • ·) 0 hreach_k 1)
        have hhit_y := SimpleGraph.orbitHit_iterate_sub_eq (k • ·) 0 hreach_k (-1)
          (by omega : b ≤ SimpleGraph.orbitHit (k • ·) 0 hreach_k (-1))
        have hab : a = b := by
          rw [← hvb, hhit_y, h1_hit, hneg1_hit] at hhit_x
          omega
        subst hab
        exfalso
        rw [nsmul_iterate_eq_pow_mul, nsmul_iterate_eq_pow_mul, mul_neg_one, mul_one] at hvb
        have h2a : (2 : ZMod n) * (k : ZMod n) ^ a = 0 := by
          have hadd : ((k ^ a : ℕ) : ZMod n) + ((k ^ a : ℕ) : ZMod n) = 0 := by
            conv_rhs => rw [← add_neg_cancel ((k ^ a : ℕ) : ZMod n)]
            rw [hvb]
          rwa [← two_mul, Nat.cast_pow] at hadd
        have h2w2 : (2 : ZMod n) * (k : ZMod n) ^ (w - 2) = 0 := by
          have hpow : (k : ZMod n) ^ (w - 2) =
              (k : ZMod n) ^ a * (k : ZMod n) ^ (w - 2 - a) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow, ← mul_assoc, h2a, zero_mul]
        rw [h2] at h2w2
        exact hkw1_ne h2w2
  have htree_k' : (SimpleGraph.orbitGraph (fun x : ZMod n ↦ k • x)).IsTree := by
    rw [← AddGroup.mGraph_def]
    exact AddGroup.isTree_mGraph_of_connected hconn_k
  have hdist_1_neg1 := SimpleGraph.IsTree.isPath_length_eq_dist htree_k' hpath
  rw [_root_.SimpleGraph.Walk.length_append, _root_.SimpleGraph.Walk.length_reverse,
    hqx_len, hqy_len] at hdist_1_neg1
  have hed_ne := (AddGroup.mGraph (ZMod n) k).connected_iff_ediam_ne_top.mp hconn_k
  have hdiam_ge := (AddGroup.mGraph (ZMod n) k).dist_le_diam hed_ne (u := 1) (v := -1)
  rw [AddGroup.mGraph_def] at hdiam_ge ⊢
  omega

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, `Nat.gcd m n ≠ n`,
`2 * k ^ (w - 1) = 0`, and `2 * k ^ (w - 2) = k ^ (w - 1)` in `ZMod n` (with `k = Nat.gcd m n`
and `w = powNilIndex n k`), both `m-G(ZMod n)` and `k-G(ZMod n)` have diameter `2 * (w - 1)`. -/
theorem diam_mGraph_of_even_two_mul_eq_prev {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n)
    (h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0)
    (h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
      (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * (powNilIndex n (Nat.gcd m n) - 1) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * (powNilIndex n (Nat.gcd m n) - 1) := by
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  have hdiam_k : (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam =
      2 * (powNilIndex n (Nat.gcd m n) - 1) :=
    le_antisymm (diam_gcd_le_two_mul_sub_one_of_eq_prev hn hprime hne h1 h2)
      (two_mul_sub_one_le_diam_gcd_of_eq_prev hn hprime hne h1 h2)
  exact ⟨(diam_mGraph_le_two_mul_powNilIndex hn hm hconn).1.trans hdiam_k, hdiam_k⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Nat.gcd m n = 2 ≠ n`, we
have `2 ≤ powNilIndex n 2`, `n = 2 ^ powNilIndex n 2`, and diameter
`2 * (powNilIndex n 2 - 1)` for both `m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)`. -/
theorem diam_mGraph_of_gcd_eq_two {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hk : Nat.gcd m n = 2) (hne : Nat.gcd m n ≠ n) :
    (2 ≤ powNilIndex n (Nat.gcd m n) ∧ n = 2 ^ powNilIndex n (Nat.gcd m n)) ∧
      (AddGroup.mGraph (ZMod n) m).diam = 2 * (powNilIndex n (Nat.gcd m n) - 1) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * (powNilIndex n (Nat.gcd m n) - 1) := by
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hex := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hk_prime
  set w := powNilIndex n (Nat.gcd m n)
  have hw_ge2 : 2 ≤ w := powNilIndex_ge_two_of_gcd_ne hn hprime hne
  have hdvd_pow : n ∣ 2 ^ w := by
    have hd := dvd_pow_powNilIndex hex
    change n ∣ (Nat.gcd m n) ^ w at hd
    rwa [hk] at hd
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  have hj_eq_w : j = w := by
    by_contra hj_ne
    have hj_lt : j ≤ w - 1 := by
      have : j ≤ w := by
        rw [← Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2), ← hj_eq]
        exact hdvd_pow
      omega
    have hnd : ¬ n ∣ (Nat.gcd m n) ^ (w - 1) := not_dvd_pow_sub_one_powNilIndex hn hex
    rw [hk] at hnd
    exact hnd (hj_eq ▸ pow_dvd_pow 2 hj_lt)
  rw [hj_eq_w] at hj_eq
  have hk_cast : (Nat.gcd m n : ZMod n) = (2 : ZMod n) := by rw [hk]; simp
  have h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (w - 1) = 0 := by
    rw [hk_cast, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega), ← hj_eq]
  have h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (w - 2) =
      (Nat.gcd m n : ZMod n) ^ (w - 1) := by
    rw [hk_cast, ← pow_succ', show w - 2 + 1 = w - 1 by omega]
  exact ⟨⟨hw_ge2, hj_eq⟩, diam_mGraph_of_even_two_mul_eq_prev hn hm hprime hne h1 h2⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, `2 < Nat.gcd m n`, `1 ≤ w`, and
`n = (Nat.gcd m n) ^ w`, both `m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)` have diameter `2 * w`. -/
theorem diam_mGraph_of_eq_gcd_pow {m n w : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hk2 : 2 < Nat.gcd m n) (hw : 1 ≤ w)
    (hn_eq : n = (Nat.gcd m n) ^ w) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * w ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * w := by
  set k := Nat.gcd m n
  have hw_eq : powNilIndex n k = w := by
    rw [powNilIndex_eq_iff hn hw]
    refine ⟨hn_eq.dvd, fun hd ↦ ?_⟩
    have hlt : k ^ (w - 1) < k ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 0 < k ^ (w - 1) := Nat.pow_pos (by omega)
    exact Nat.not_dvd_of_pos_of_lt hpos (hn_eq ▸ hlt) hd
  have hne0 : (2 : ZMod n) * (k : ZMod n) ^ (powNilIndex n k - 1) ≠ 0 := by
    intro h0
    rw [hw_eq, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    have hpos : 0 < 2 * k ^ (w - 1) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have hlt : 2 * k ^ (w - 1) < n := by
      rw [hn_eq, show w = (w - 1) + 1 by omega, pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hk2 (Nat.pow_pos (by omega))
    exact Nat.not_dvd_of_pos_of_lt hpos hlt h0
  have hd := diam_mGraph_of_two_mul_pow_ne_zero hn hm hprime hne0
  have heq := (diam_mGraph_le_two_mul_powNilIndex hn hm
    (connected_mGraph_of_forall_prime_dvd hprime)).1
  change (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n k at hd
  rw [hw_eq] at hd
  exact ⟨hd, heq.symm.trans hd⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, an odd prime `p ≠ 2` satisfies
`ExactPrimePowDvd p a n`, and `¬ p ^ a ∣ (Nat.gcd m n) ^ (powNilIndex n (Nat.gcd m n) - 1)`,
both `m-G(ZMod n)` and `gcd(m, n)-G(ZMod n)` have diameter `2 * powNilIndex n (Nat.gcd m n)`. -/
theorem diam_mGraph_of_exactPrimePowDvd {m n p a : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ m) (hp_odd : p ≠ 2)
    (hepp : ExactPrimePowDvd p a n)
    (hndvd : ¬ p ^ a ∣ (Nat.gcd m n) ^ (powNilIndex n (Nat.gcd m n) - 1)) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * powNilIndex n (Nat.gcd m n) := by
  have hne0 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0 := by
    intro h0
    rw [← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    have hpa : p ^ a ∣ 2 * (Nat.gcd m n) ^ (powNilIndex n (Nat.gcd m n) - 1) :=
      hepp.2.2.1.trans h0
    have hcop : Nat.Coprime (p ^ a) 2 := by
      refine Nat.Coprime.pow_left a ((hepp.1.coprime_iff_not_dvd).mpr fun hdvd ↦ ?_)
      have hle := Nat.le_of_dvd (by decide) hdvd
      have h2le := hepp.1.two_le
      exact hp_odd (by omega)
    exact hndvd (hcop.dvd_of_dvd_mul_left hpa)
  have hd := diam_mGraph_of_two_mul_pow_ne_zero hn hm hprime hne0
  have heq := (diam_mGraph_le_two_mul_powNilIndex hn hm
    (connected_mGraph_of_forall_prime_dvd hprime)).1
  exact ⟨hd, heq.symm.trans hd⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Odd n`, both `m-G(ZMod n)`
and `gcd(m, n)-G(ZMod n)` have diameter `2 * powNilIndex n (Nat.gcd m n)`. -/
theorem diam_mGraph_of_odd {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hodd : Odd n) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * powNilIndex n (Nat.gcd m n) := by
  have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
    fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
  have hex := exists_pow_dvd_of_forall_prime_dvd (zero_lt_one.trans hn) hk_prime
  have hnd := not_dvd_pow_sub_one_powNilIndex hn hex
  have hne0 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0 := by
    intro h0
    rw [← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
    have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
    exact hnd (hcop.dvd_of_dvd_mul_left h0)
  have hd := diam_mGraph_of_two_mul_pow_ne_zero hn hm hprime hne0
  have heq := (diam_mGraph_le_two_mul_powNilIndex hn hm
    (connected_mGraph_of_forall_prime_dvd hprime)).1
  exact ⟨hd, heq.symm.trans hd⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and
`2 * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0`, both `m-G(ZMod n)` and
`gcd(m, n)-G(ZMod n)` have diameter `2 * powNilIndex n (Nat.gcd m n)`. -/
theorem diam_mGraph_of_even_two_mul_ne_zero {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m)
    (hne0 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * powNilIndex n (Nat.gcd m n) := by
  have hd := diam_mGraph_of_two_mul_pow_ne_zero hn hm hprime hne0
  have heq := (diam_mGraph_le_two_mul_powNilIndex hn hm
    (connected_mGraph_of_forall_prime_dvd hprime)).1
  exact ⟨hd, heq.symm.trans hd⟩

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, `Even n`, `Nat.gcd m n ≠ n`,
`2 * k ^ (w - 1) = 0`, and `2 * k ^ (w - 2) ≠ k ^ (w - 1)` in `ZMod n` (with `k = Nat.gcd m n`
and `w = powNilIndex n k`), both `m-G(ZMod n)` and `k-G(ZMod n)` have diameter `2 * w - 1`. -/
theorem diam_mGraph_of_even_two_mul_eq_zero {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (heven : Even n) (hne : Nat.gcd m n ≠ n)
    (h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0)
    (h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) ≠
      (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) - 1 ∧
      (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam = 2 * powNilIndex n (Nat.gcd m n) - 1 := by
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  obtain ⟨hw_ge2, hex_k, hkw1_ne, hreach_k, hconn_k⟩ := gcd_pow_sub_one_setup hn hprime hne
  set k := Nat.gcd m n
  set w := powNilIndex n k
  have h2dvd_k : 2 ∣ k :=
    Nat.dvd_gcd (hprime 2 Nat.prime_two (even_iff_two_dvd.mp heven)) (even_iff_two_dvd.mp heven)
  have h2w2_ne : (2 : ZMod n) * (k : ZMod n) ^ (w - 2) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := h2dvd_k
    have hpow : (k : ZMod n) ^ (w - 1) =
        (t : ZMod n) * ((2 : ZMod n) * (k : ZMod n) ^ (w - 2)) := by
      have : w - 1 = (w - 2) + 1 := by omega
      rw [this, pow_succ, ht, Nat.cast_mul, Nat.cast_two]
      ring
    rw [h0, mul_zero] at hpow
    exact hkw1_ne hpow
  have hle_diam : (AddGroup.mGraph (ZMod n) k).diam ≤ 2 * w - 1 := by
    obtain ⟨u, v, huv⟩ := (AddGroup.mGraph (ZMod n) k).exists_dist_eq_diam
    rw [← huv]
    have hhit_le : ∀ x : ZMod n, SimpleGraph.orbitHit (k • ·) 0 hreach_k x ≤ w := fun x ↦ by
      refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
      rw [nsmul_iterate_eq_pow_mul,
        (ZMod.natCast_eq_zero_iff (k ^ w) n).mpr (dvd_pow_powNilIndex hex_k), zero_mul]
    have hdist0 : ∀ x : ZMod n, (AddGroup.mGraph (ZMod n) k).dist x 0 =
        SimpleGraph.orbitHit (k • ·) 0 hreach_k x := fun x ↦ by
      rw [AddGroup.mGraph_def]
      exact SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _) x
    by_cases hu : SimpleGraph.orbitHit (k • ·) 0 hreach_k u ≤ w - 1
    · have htri := hconn_k.dist_triangle (u := u) (v := 0) (w := v)
      have hv := hhit_le v
      rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
      omega
    · by_cases hv : SimpleGraph.orbitHit (k • ·) 0 hreach_k v ≤ w - 1
      · have htri := hconn_k.dist_triangle (u := u) (v := 0) (w := v)
        have hu' := hhit_le u
        rw [hdist0 u, _root_.SimpleGraph.dist_comm (u := 0) (v := v), hdist0 v] at htri
        omega
      · push Not at hu hv
        let z' : ZMod n := (k : ZMod n) ^ (w - 1)
        have hpass : ∀ x : ZMod n, SimpleGraph.orbitHit (k • ·) 0 hreach_k x = w →
            ((k • ·)^[w - 1]) x = z' := by
          intro x hxw
          rw [nsmul_iterate_eq_pow_mul]
          have hodd : Odd x.val := by
            by_contra hev
            rw [Nat.not_odd_iff_even] at hev
            obtain ⟨c, hc⟩ := hev
            have hx0 : ((k ^ (w - 1) : ℕ) : ZMod n) * x = 0 := by
              have hx_cast : x = (2 : ZMod n) * (c : ZMod n) := by
                rw [← natCast_zmod_val x, hc, ← two_mul, Nat.cast_mul, Nat.cast_two]
              rw [hx_cast, ← mul_assoc, mul_comm ((k ^ (w - 1) : ℕ) : ZMod n), Nat.cast_pow, h1,
                zero_mul]
            have hle := SimpleGraph.orbitHit_min _ 0 hreach_k (by
              rw [nsmul_iterate_eq_pow_mul]; exact hx0)
            omega
          obtain ⟨c, hc⟩ := hodd
          have hx_cast : x = (2 : ZMod n) * (c : ZMod n) + 1 := by
            rw [← natCast_zmod_val x, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
          rw [hx_cast, mul_add, mul_one, ← mul_assoc, mul_comm ((k ^ (w - 1) : ℕ) : ZMod n),
            Nat.cast_pow, h1, zero_mul, zero_add]
        have huw : SimpleGraph.orbitHit (k • ·) 0 hreach_k u = w :=
          le_antisymm (hhit_le u) (by omega)
        have hvw : SimpleGraph.orbitHit (k • ·) 0 hreach_k v = w :=
          le_antisymm (hhit_le v) (by omega)
        have hdu := SimpleGraph.orbitGraph_dist_le_of_iterate (k • ·) (hpass u huw)
        have hdv := SimpleGraph.orbitGraph_dist_le_of_iterate (k • ·) (hpass v hvw)
        have htri := hconn_k.dist_triangle (u := u) (v := z') (w := v)
        rw [AddGroup.mGraph_def] at htri ⊢
        rw [_root_.SimpleGraph.dist_comm (u := z') (v := v)] at htri
        omega
  have hge_diam : 2 * w - 1 ≤ (AddGroup.mGraph (ZMod n) k).diam := by
    have h1_hit : SimpleGraph.orbitHit (k • ·) 0 hreach_k 1 = w := by
      have hd := (dist_mGraph_one_and_neg_one_zero hn hconn).2.2.1
      rw [AddGroup.mGraph_def] at hd
      rwa [SimpleGraph.orbitGraph_dist_eq_orbitHit (k • ·) 0 hreach_k (smul_zero _)] at hd
    have h2_hit : SimpleGraph.orbitHit (k • ·) 0 hreach_k 2 = w - 1 := by
      apply le_antisymm
      · refine SimpleGraph.orbitHit_min _ 0 hreach_k ?_
        rw [nsmul_iterate_eq_pow_mul, Nat.cast_pow, mul_comm, h1]
      · by_contra hlt
        push Not at hlt
        set r := SimpleGraph.orbitHit (k • ·) 0 hreach_k (2 : ZMod n)
        have hr_le : r ≤ w - 2 := by omega
        have hspec := SimpleGraph.orbitHit_iterate_eq (k • ·) 0 hreach_k (2 : ZMod n)
        rw [nsmul_iterate_eq_pow_mul, Nat.cast_pow] at hspec
        have hmul : (2 : ZMod n) * (k : ZMod n) ^ (w - 2) = 0 := by
          have hpow : (k : ZMod n) ^ (w - 2) =
              (k : ZMod n) ^ (w - 2 - r) * (k : ZMod n) ^ r := by
            rw [← pow_add, Nat.sub_add_cancel hr_le]
          rw [hpow, mul_left_comm (2 : ZMod n), mul_comm (2 : ZMod n), hspec, mul_zero]
        exact h2w2_ne hmul
    have h2ne0 : (2 : ZMod n) ≠ 0 := fun h0 ↦ h2w2_ne (by rw [h0, zero_mul])
    have hpen : ((k • ·)^[SimpleGraph.orbitHit (k • ·) 0 hreach_k 1 - 1]) (1 : ZMod n) ≠
        ((k • ·)^[SimpleGraph.orbitHit (k • ·) 0 hreach_k 2 - 1]) (2 : ZMod n) := by
      rw [h1_hit, h2_hit, show w - 1 - 1 = w - 2 by omega, nsmul_iterate_eq_pow_mul, mul_one,
        nsmul_iterate_eq_pow_mul, Nat.cast_pow, Nat.cast_pow, mul_comm]
      exact h2.symm
    have hdist12 := SimpleGraph.orbitGraph_dist_eq_add_of_penultimate_ne (k • ·) 0 hreach_k
      (smul_zero k) h2ne0 hpen
    rw [h1_hit, h2_hit] at hdist12
    have hed_ne := (AddGroup.mGraph (ZMod n) k).connected_iff_ediam_ne_top.mp hconn_k
    have hdiam_ge := (AddGroup.mGraph (ZMod n) k).dist_le_diam hed_ne (u := 1) (v := 2)
    rw [AddGroup.mGraph_def] at hdiam_ge ⊢
    omega
  have hdiam_k : (AddGroup.mGraph (ZMod n) k).diam = 2 * w - 1 :=
    le_antisymm hle_diam hge_diam
  exact ⟨(diam_mGraph_le_two_mul_powNilIndex hn hm hconn).1.trans hdiam_k, hdiam_k⟩

/-- On `ZMod 24` with `m = k = 6`, all standing hypotheses (`1 < 24`, `1 < 6`, prime divisibility,
connectedness) hold along with `Even 24`, `k ≠ 24`, `k ≠ 2`, `powNilIndex 24 6 = 3`,
`(2 : ZMod 24) * 6 ^ 2 = 0`, and `(2 : ZMod 24) * 6 ^ 1 = 6 ^ 2`, giving
`diam(6-G(ZMod 24)) = 4 = 2 * (powNilIndex 24 6 - 1) ≠ 2 * powNilIndex 24 6 - 1`. -/
theorem dim0_7b_counterexample_zmod_24 :
    Even 24 ∧ Nat.gcd 6 24 ≠ 24 ∧ Nat.gcd 6 24 ≠ 2 ∧
      powNilIndex 24 6 = 3 ∧
      (2 : ZMod 24) * (6 : ZMod 24) ^ (3 - 1) = 0 ∧
      (2 : ZMod 24) * (6 : ZMod 24) ^ (3 - 2) = (6 : ZMod 24) ^ (3 - 1) ∧
      (AddGroup.mGraph (ZMod 24) 6).diam = 4 ∧
      (AddGroup.mGraph (ZMod 24) 6).diam ≠ 2 * powNilIndex 24 6 - 1 ∧
      1 < 24 ∧ 1 < 6 ∧ (∀ p : ℕ, p.Prime → p ∣ 24 → p ∣ 6) ∧
      (AddGroup.mGraph (ZMod 24) 6).Connected ∧
      (AddGroup.mGraph (ZMod 24) 6).diam = 2 * (powNilIndex 24 6 - 1) := by
  have hw : powNilIndex 24 6 = 3 := by
    rw [powNilIndex_eq_iff (by decide) (by decide)]
    decide
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 24 → p ∣ 6 := by
    intro p hp hp24
    have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hp24
    interval_cases p <;> first | (exfalso; revert hp hp24; decide) | decide
  have hgcd : Nat.gcd 6 24 = 6 := by decide
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  have hdiam := (diam_mGraph_of_even_two_mul_eq_prev (m := 6) (n := 24) (by decide) (by decide)
    hprime (by decide) (by rw [hgcd, hw]; decide) (by rw [hgcd, hw]; decide)).1
  rw [hgcd, hw] at hdiam
  refine ⟨⟨12, rfl⟩, by decide, by decide, hw, by decide, by decide, hdiam, ?_,
    by decide, by decide, hprime, hconn, ?_⟩
  · omega
  · omega

/-! ### Diameter trichotomy for `k ≠ n` -/

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Nat.gcd m n ≠ n`,
`diam(m-G(ZMod n)) = diam(gcd(m, n)-G(ZMod n))` belongs to `{2w, 2w - 1, 2(w - 1)}` for
`w = powNilIndex n (Nat.gcd m n)`. -/
theorem diam_mGraph_mem_triple {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    (AddGroup.mGraph (ZMod n) m).diam = (AddGroup.mGraph (ZMod n) (Nat.gcd m n)).diam ∧
      (AddGroup.mGraph (ZMod n) m).diam ∈
        ({2 * powNilIndex n (Nat.gcd m n), 2 * powNilIndex n (Nat.gcd m n) - 1,
          2 * (powNilIndex n (Nat.gcd m n) - 1)} : Set ℕ) := by
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  have heq := (diam_mGraph_le_two_mul_powNilIndex hn hm hconn).1
  refine ⟨heq, ?_⟩
  rcases Nat.even_or_odd n with hev | hodd
  · by_cases h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0
    · by_cases h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
          (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)
      · rw [(diam_mGraph_of_even_two_mul_eq_prev hn hm hprime hne h1 h2).1]
        simp
      · rw [(diam_mGraph_of_even_two_mul_eq_zero hn hm hprime hev hne h1 h2).1]
        simp
    · rw [(diam_mGraph_of_even_two_mul_ne_zero hn hm hprime h1).1]
      simp
  · rw [(diam_mGraph_of_odd hn hm hprime hodd).1]
    simp

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Nat.gcd m n ≠ n`,
`diam(m-G(ZMod n)) = 2 * powNilIndex n (Nat.gcd m n)` if and only if `n` is odd or `n` is even
with `2 * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0`. -/
theorem diam_mGraph_eq_two_mul_iff {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) ↔
      Odd n ∨ (Even n ∧
        (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) ≠ 0) := by
  have hw2 := powNilIndex_ge_two_of_gcd_ne hn hprime hne
  constructor
  · intro hdiam
    rcases Nat.even_or_odd n with hev | hodd
    · right
      refine ⟨hev, fun h1 ↦ ?_⟩
      by_cases h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
          (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)
      · rw [(diam_mGraph_of_even_two_mul_eq_prev hn hm hprime hne h1 h2).1] at hdiam
        omega
      · rw [(diam_mGraph_of_even_two_mul_eq_zero hn hm hprime hev hne h1 h2).1] at hdiam
        omega
    · exact Or.inl hodd
  · rintro (hodd | ⟨_, hne0⟩)
    · exact (diam_mGraph_of_odd hn hm hprime hodd).1
    · exact (diam_mGraph_of_even_two_mul_ne_zero hn hm hprime hne0).1

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Nat.gcd m n ≠ n`,
`diam(m-G(ZMod n)) = 2 * w - 1` (for `k = Nat.gcd m n` and `w = powNilIndex n k`) if and only if
`n` is even, `2 * k ^ (w - 1) = 0`, and `2 * k ^ (w - 2) ≠ k ^ (w - 1)` in `ZMod n`. -/
theorem diam_mGraph_eq_two_mul_sub_one_iff {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * powNilIndex n (Nat.gcd m n) - 1 ↔
      Even n ∧
        (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0 ∧
        (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) ≠
          (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) := by
  have hw2 := powNilIndex_ge_two_of_gcd_ne hn hprime hne
  constructor
  · intro hdiam
    rcases Nat.even_or_odd n with hev | hodd
    · by_cases h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0
      · by_cases h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
            (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)
        · rw [(diam_mGraph_of_even_two_mul_eq_prev hn hm hprime hne h1 h2).1] at hdiam
          omega
        · exact ⟨hev, h1, h2⟩
      · rw [(diam_mGraph_of_even_two_mul_ne_zero hn hm hprime h1).1] at hdiam
        omega
    · rw [(diam_mGraph_of_odd hn hm hprime hodd).1] at hdiam
      omega
  · rintro ⟨hev, h1, h2⟩
    exact (diam_mGraph_of_even_two_mul_eq_zero hn hm hprime hev hne h1 h2).1

/-- When `1 < n`, `1 < m`, every prime dividing `n` divides `m`, and `Nat.gcd m n ≠ n`,
`diam(m-G(ZMod n)) = 2 * (w - 1)` (for `k = Nat.gcd m n` and `w = powNilIndex n k`) if and only
if `n` is even, `2 * k ^ (w - 1) = 0`, and `2 * k ^ (w - 2) = k ^ (w - 1)` in `ZMod n`. -/
theorem diam_mGraph_eq_two_mul_sub_two_iff {m n : ℕ} [NeZero n] (hn : 1 < n) (hm : 1 < m)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) (hne : Nat.gcd m n ≠ n) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 * (powNilIndex n (Nat.gcd m n) - 1) ↔
      Even n ∧
        (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0 ∧
        (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
          (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) := by
  have hw2 := powNilIndex_ge_two_of_gcd_ne hn hprime hne
  constructor
  · intro hdiam
    rcases Nat.even_or_odd n with hev | hodd
    · by_cases h1 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1) = 0
      · by_cases h2 : (2 : ZMod n) * (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 2) =
            (Nat.gcd m n : ZMod n) ^ (powNilIndex n (Nat.gcd m n) - 1)
        · exact ⟨hev, h1, h2⟩
        · rw [(diam_mGraph_of_even_two_mul_eq_zero hn hm hprime hev hne h1 h2).1] at hdiam
          omega
      · rw [(diam_mGraph_of_even_two_mul_ne_zero hn hm hprime h1).1] at hdiam
        omega
    · rw [(diam_mGraph_of_odd hn hm hprime hodd).1] at hdiam
      omega
  · rintro ⟨_, h1, h2⟩
    exact (diam_mGraph_of_even_two_mul_eq_prev hn hm hprime hne h1 h2).1

/-! ### Repaired greatest-exponent formulas and counterexamples -/

/-- When `2 < n`, `1 ≤ i`, `n = q * k ^ i`, `q < k`, and `q ∣ k`, we have `powNilIndex n k = i`
for `q = 1` and `powNilIndex n k = i + 1` for `q ≠ 1`. -/
theorem powNilIndex_of_greatest_pow_dvd {n k i q : ℕ} (hn2 : 2 < n)
    (hi_pos : 1 ≤ i) (hn_eq : n = q * k ^ i) (hq_lt : q < k)
    (hq_dvd : q ∣ k) :
    (q = 1 → powNilIndex n k = i) ∧ (q ≠ 1 → powNilIndex n k = i + 1) := by
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := by omega
    rw [hq_eq, zero_mul] at hn_eq
    omega
  have hk_pos : 0 < k := by omega
  have h1 : 1 < n := by omega
  constructor
  · intro hq1
    subst hq1
    rw [one_mul] at hn_eq
    rw [powNilIndex_eq_iff h1 hi_pos]
    refine ⟨hn_eq.dvd, fun hdvd ↦ ?_⟩
    have hlt : k ^ (i - 1) < k ^ i := Nat.pow_lt_pow_right (by omega) (by omega)
    exact Nat.not_dvd_of_pos_of_lt (Nat.pow_pos hk_pos) (hn_eq ▸ hlt) hdvd
  · intro hqne
    rw [powNilIndex_eq_iff h1 (by omega : 1 ≤ i + 1)]
    refine ⟨?_, ?_⟩
    · rw [hn_eq, pow_succ']
      exact Nat.mul_dvd_mul_right hq_dvd (k ^ i)
    · rw [Nat.add_sub_cancel, hn_eq]
      intro hdvd
      have hdvd1 : q ∣ 1 := (Nat.mul_dvd_mul_iff_right (Nat.pow_pos hk_pos)).mp
        (by simpa only [one_mul] using hdvd)
      exact hqne (Nat.dvd_one.mp hdvd1)

/-- When `2 < n`, `k ∣ n`, every prime dividing `n` divides `k`, `1 ≤ i`, `n = q * k ^ i`,
`q < k`, and `q ∣ k`, the diameter of `k-G(ZMod n)` (with `w = powNilIndex n k`) satisfies:
- `q = 1 ∧ 2 < k → diam = 2 * i = 2 * w`;
- `q = 1 ∧ k = 2 → diam = 2 * (i - 1) = 2 * (w - 1)`;
- `q = 2 → diam = 2 * w - 1 = 2 * i + 1`;
- `2 < q → diam = 2 * w = 2 * (i + 1)`. -/
theorem diam_mGraph_of_greatest_pow_dvd {n k i q : ℕ} [NeZero n] (hn2 : 2 < n) (hk_dvd : k ∣ n)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k) (hi_pos : 1 ≤ i) (hn_eq : n = q * k ^ i)
    (hq_lt : q < k) (hq_dvd : q ∣ k) :
    let w := powNilIndex n k
    let diam := (AddGroup.mGraph (ZMod n) k).diam
    (q = 1 → 2 < k → diam = 2 * i ∧ diam = 2 * w) ∧
      (q = 1 → k = 2 → diam = 2 * (i - 1) ∧ diam = 2 * (w - 1)) ∧
      (q = 2 → diam = 2 * w - 1 ∧ diam = 2 * i + 1) ∧
      (2 < q → diam = 2 * w ∧ diam = 2 * (i + 1)) := by
  have hk2 : 2 ≤ k := by
    by_contra hk_lt
    have hk_le1 : k ≤ 1 := by omega
    have hq0 : q = 0 := by omega
    rw [hq0, zero_mul] at hn_eq
    omega
  have h1 : 1 < n := by omega
  have hgcd : Nat.gcd k n = k := Nat.gcd_eq_left hk_dvd
  have hprime_gcd : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ k := hprime
  have hw_cases := powNilIndex_of_greatest_pow_dvd hn2 hi_pos hn_eq hq_lt hq_dvd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq1 hk_gt
    have hw : powNilIndex n k = i := hw_cases.1 hq1
    have hn_pow : n = (Nat.gcd k n) ^ i := by rw [hgcd, hn_eq, hq1, one_mul]
    have hk_gt' : 2 < Nat.gcd k n := by rwa [hgcd]
    have hd := (diam_mGraph_of_eq_gcd_pow h1 hk2 hprime_gcd hk_gt' hi_pos hn_pow).2
    rw [hgcd] at hd
    exact ⟨hd, by rw [hw, hd]⟩
  · intro hq1 hk_eq
    have hw : powNilIndex n k = i := hw_cases.1 hq1
    have hne : Nat.gcd k n ≠ n := by rw [hgcd]; omega
    have hk_eq' : Nat.gcd k n = 2 := by rwa [hgcd]
    have hd := (diam_mGraph_of_gcd_eq_two h1 hk2 hprime_gcd hk_eq' hne).2.2
    rw [hgcd] at hd
    exact ⟨by rw [← hw, hd], hd⟩
  · intro hq2
    have hw : powNilIndex n k = i + 1 := hw_cases.2 (by omega)
    have hne : Nat.gcd k n ≠ n := by
      rw [hgcd, hn_eq, hq2]
      have hle : k ≤ k ^ i := le_self_pow₀ (by omega) (by omega)
      omega
    have heven : Even n := by
      rw [hn_eq, hq2]
      exact ⟨k ^ i, by ring⟩
    have hmul1 : (2 : ZMod n) * (Nat.gcd k n : ZMod n) ^ (powNilIndex n (Nat.gcd k n) - 1) = 0 := by
      rw [hgcd, hw, Nat.add_sub_cancel, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff, hn_eq, hq2]
    have hmul2 : (2 : ZMod n) * (Nat.gcd k n : ZMod n) ^ (powNilIndex n (Nat.gcd k n) - 2) ≠
        (Nat.gcd k n : ZMod n) ^ (powNilIndex n (Nat.gcd k n) - 1) := by
      rw [hgcd, hw, show i + 1 - 2 = i - 1 by omega, Nat.add_sub_cancel, ← Nat.cast_two,
        ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul]
      intro heq
      have hsub : ((k ^ i - 2 * k ^ (i - 1) : ℕ) : ZMod n) = 0 := by
        have hle : 2 * k ^ (i - 1) ≤ k ^ i := by
          calc
            2 * k ^ (i - 1) ≤ k * k ^ (i - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = k ^ i := by rw [← pow_succ', Nat.sub_add_cancel hi_pos]
        push_cast at heq
        rw [Nat.cast_sub hle]
        push_cast
        rw [heq, sub_self]
      rw [ZMod.natCast_eq_zero_iff, hn_eq, hq2] at hsub
      have hpos : 0 < k ^ i - 2 * k ^ (i - 1) := by
        have hlt : 2 * k ^ (i - 1) < k ^ i := by
          calc
            2 * k ^ (i - 1) < k * k ^ (i - 1) := Nat.mul_lt_mul_of_pos_right (by omega)
              (Nat.pow_pos (by omega))
            _ = k ^ i := by rw [← pow_succ', Nat.sub_add_cancel hi_pos]
        omega
      have hlt2 : k ^ i - 2 * k ^ (i - 1) < 2 * k ^ i := by omega
      exact Nat.not_dvd_of_pos_of_lt hpos hlt2 hsub
    have hd := (diam_mGraph_of_even_two_mul_eq_zero h1 hk2 hprime heven hne hmul1 hmul2).2
    rw [hgcd] at hd
    exact ⟨hd, by rw [hd, hw]; omega⟩
  · intro hq_gt
    have hw : powNilIndex n k = i + 1 := hw_cases.2 (by omega)
    have hne0 : (2 : ZMod n) * (Nat.gcd k n : ZMod n) ^ (powNilIndex n (Nat.gcd k n) - 1) ≠ 0 := by
      intro hdvd
      rw [hgcd, hw, Nat.add_sub_cancel, ← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff, hn_eq] at hdvd
      have hq2 : q ∣ 2 := (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by omega))).mp hdvd
      have := Nat.le_of_dvd (by decide) hq2
      omega
    have hd := diam_mGraph_of_two_mul_pow_ne_zero h1 hk2 hprime hne0
    have heq := (diam_mGraph_le_two_mul_powNilIndex h1 hk2
      (connected_mGraph_of_forall_prime_dvd hprime)).1
    rw [hgcd] at hd heq
    have hdk := heq.symm.trans hd
    exact ⟨hdk, by rw [hdk, hw]⟩

/-- For `n = 16` and `k = 2`, all standing hypotheses (`2 < 16`, `2 ∣ 16`, prime divisibility)
hold, and the least positive exponent `i = 1` with `2 ^ i ∣ 16` satisfies `16 = 8 * 2 ^ 1` with
`¬ (8 < 2)`. -/
theorem cdim_counterexample_zmod_16 :
    2 < 16 ∧ 2 ∣ 16 ∧ (∀ p : ℕ, p.Prime → p ∣ 16 → p ∣ 2) ∧
      2 ^ 1 ∣ 16 ∧ 16 = 8 * 2 ^ 1 ∧ ¬ (8 < 2) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro p hp hp16
  exact hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from hp16)

/-- For `n = 48` and `k = 6`, all standing hypotheses (`2 < 48`, `6 ∣ 48`, prime divisibility)
hold, and `i = 1` is the greatest exponent with `6 ^ i ∣ 48`, yet `48 = 8 * 6 ^ 1` with
`¬ (8 < 6)`. -/
theorem cdim_counterexample_zmod_48 :
    2 < 48 ∧ 6 ∣ 48 ∧ (∀ p : ℕ, p.Prime → p ∣ 48 → p ∣ 6) ∧
      6 ^ 1 ∣ 48 ∧ ¬ 6 ^ 2 ∣ 48 ∧ 48 = 8 * 6 ^ 1 ∧ ¬ (8 < 6) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  intro p hp hp48
  exact hp.dvd_of_dvd_pow (hp48.trans (by decide : 48 ∣ 6 ^ 4))

/-- For `n = 24` and `k = 6`, all standing hypotheses (`2 < 24`, `6 ∣ 24`, prime divisibility)
hold, `i = 1` is the greatest exponent with `6 ^ i ∣ 24`, and `24 = 4 * 6 ^ 1` (`4 < 6`), yet
`powNilIndex 24 6 = 3 ≠ 1 + 1` and `diam(6-G(ZMod 24)) = 4 ≠ 2 * powNilIndex 24 6` because
`4 ∤ 6`. -/
theorem cdim_counterexample_zmod_24 :
    2 < 24 ∧ 6 ∣ 24 ∧ (∀ p : ℕ, p.Prime → p ∣ 24 → p ∣ 6) ∧
      6 ^ 1 ∣ 24 ∧ ¬ 6 ^ 2 ∣ 24 ∧ 24 = 4 * 6 ^ 1 ∧ 4 < 6 ∧
      powNilIndex 24 6 = 3 ∧ powNilIndex 24 6 ≠ 1 + 1 ∧
      (AddGroup.mGraph (ZMod 24) 6).diam = 4 ∧
      (AddGroup.mGraph (ZMod 24) 6).diam ≠ 2 * powNilIndex 24 6 := by
  have h24 := dim0_7b_counterexample_zmod_24
  refine ⟨by decide, by decide, h24.2.2.2.2.2.2.2.2.2.2.1,
    by decide, by decide, by decide, by decide,
    h24.2.2.2.1, ?_, h24.2.2.2.2.2.2.1, ?_⟩
  · rw [h24.2.2.2.1]; decide
  · rw [h24.2.2.2.1, h24.2.2.2.2.2.2.1]
    decide

/-- For `n = 96` and `k = 12`, all standing hypotheses (`2 < 96`, `12 ∣ 96`, prime divisibility)
hold, `i = 1` is the greatest exponent (`12 ∣ 96`, `¬ 12 ^ 2 ∣ 96`), and `96 = 8 * 12 ^ 1`
(`8 < 12`), yet `powNilIndex 96 12 = 3` and `diam(12-G(ZMod 96)) = 5` differs from both
`2 * powNilIndex 96 12 = 6` and `2 * (1 + 1) = 4` because `8 ∤ 12`. -/
theorem cdim_counterexample_zmod_96 :
    2 < 96 ∧ 12 ∣ 96 ∧ (∀ p : ℕ, p.Prime → p ∣ 96 → p ∣ 12) ∧
      12 ^ 1 ∣ 96 ∧ ¬ 12 ^ 2 ∣ 96 ∧ 96 = 8 * 12 ^ 1 ∧ 8 < 12 ∧
      powNilIndex 96 12 = 3 ∧
      (AddGroup.mGraph (ZMod 96) 12).diam = 5 ∧
      (AddGroup.mGraph (ZMod 96) 12).diam ≠ 2 * powNilIndex 96 12 ∧
      (AddGroup.mGraph (ZMod 96) 12).diam ≠ 2 * (1 + 1) := by
  have hw : powNilIndex 96 12 = 3 := by
    rw [powNilIndex_eq_iff (by decide) (by decide)]
    decide
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 96 → p ∣ 12 := by
    intro p hp hp96
    have hle : p ≤ 96 := Nat.le_of_dvd (by decide) hp96
    interval_cases p <;> first | (exfalso; revert hp hp96; decide) | decide
  have hgcd : Nat.gcd 12 96 = 12 := by decide
  have hdiam := (diam_mGraph_of_even_two_mul_eq_zero (m := 12) (n := 96) (by decide) (by decide)
    hprime ⟨48, by decide⟩ (by decide) (by rw [hgcd, hw]; decide) (by rw [hgcd, hw]; decide)).1
  rw [hgcd, hw] at hdiam
  refine ⟨by decide, by decide, hprime, by decide, by decide, by decide, by decide, hw, hdiam,
    ?_, ?_⟩
  · rw [hw, hdiam]; decide
  · rw [hdiam]; decide

/-! ### Characterization of diameter `2` -/

/-- When `2 < n`, `1 < m`, and `m-G(ZMod n)` is connected, `diam(m-G(ZMod n)) = 2` if and only if
`(Nat.gcd m n = 2 ∧ n = 4)` or `(Nat.gcd m n = n ∧ 3 ≤ n)`. -/
theorem diam_mGraph_eq_two_iff {m n : ℕ} [NeZero n] (hn2 : 2 < n) (hm : 1 < m)
    (hconn : (AddGroup.mGraph (ZMod n) m).Connected) :
    (AddGroup.mGraph (ZMod n) m).diam = 2 ↔
      (Nat.gcd m n = 2 ∧ n = 4) ∨ (Nat.gcd m n = n ∧ 3 ≤ n) := by
  have hprime := (AddGroup.connected_mGraph_iff_forall_prime_dvd (ZMod n) m).mp hconn
  rw [Nat.card_zmod] at hprime
  have hn1 : 1 < n := by omega
  constructor
  · intro hdiam
    by_cases hkn : Nat.gcd m n = n
    · exact Or.inr ⟨hkn, hn2⟩
    · left
      have hw2 := powNilIndex_ge_two_of_gcd_ne hn1 hprime hkn
      have htri := (diam_mGraph_mem_triple hn1 hm hprime hkn).2
      rw [hdiam] at htri
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htri
      have hw_eq2 : powNilIndex n (Nat.gcd m n) = 2 := by
        rcases htri with h | h | h <;> omega
      have hc4 := (diam_mGraph_eq_two_mul_sub_two_iff hn1 hm hprime hkn).mp
        (by rw [hdiam, hw_eq2])
      have h2eq : (2 : ZMod n) = (Nat.gcd m n : ZMod n) := by
        have h := hc4.2.2
        rw [hw_eq2] at h
        simpa using h
      have hk_le : Nat.gcd m n < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega)
        (Nat.gcd_dvd_right m n)) hkn
      have hk_eq2 : Nat.gcd m n = 2 := by
        have hv := congrArg ZMod.val h2eq
        rw [← Nat.cast_two, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt hk_le] at hv
        exact hv.symm
      have hndvd : n ∣ 4 := by
        have hk_prime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ Nat.gcd m n :=
          fun p hp hpn ↦ Nat.dvd_gcd (hprime p hp hpn) hpn
        have hd := dvd_pow_powNilIndex (exists_pow_dvd_of_forall_prime_dvd (by omega) hk_prime)
        rw [hw_eq2, hk_eq2] at hd
        exact hd
      have hn4 : n = 4 := by
        have hle := Nat.le_of_dvd (by decide) hndvd
        have : n = 3 ∨ n = 4 := by omega
        rcases this with rfl | rfl
        · exact absurd hndvd (by decide)
        · rfl
      exact ⟨hk_eq2, hn4⟩
  · rintro (⟨hk2, hn4⟩ | ⟨hkn, _⟩)
    · subst hn4
      have hne : Nat.gcd m 4 ≠ 4 := by omega
      have h := (diam_mGraph_of_gcd_eq_two (m := m) (n := 4) hn1 hm hprime hk2 hne).2.1
      have hw4 : powNilIndex 4 (Nat.gcd m 4) = 2 := by
        rw [hk2, powNilIndex_eq_iff (by decide) (by decide)]
        decide
      rw [h, hw4]
    · exact (diam_mGraph_eq_two_of_two_lt_eq hn2
        (by rw [one_mul, hkn] : n = 1 * Nat.gcd m n) rfl).2.1

end ZMod

namespace AddGroup

open _root_.AddGroup

/-- For a cyclic additive group `H` with `2 < Nat.card H`, `1 < m`, and connected `m-G(H)`,
`diam(m-G(H)) = 2` if and only if `(Nat.gcd m (Nat.card H) = 2 ∧ Nat.card H = 4)` or
`(Nat.gcd m (Nat.card H) = Nat.card H ∧ 3 ≤ Nat.card H)`. -/
theorem diam_mGraph_eq_two_iff_of_isAddCyclic {H : Type*} [AddCommGroup H] [IsAddCyclic H]
    {m : ℕ} (hcard : 2 < Nat.card H) (hm : 1 < m) (hconn : (mGraph H m).Connected) :
    (mGraph H m).diam = 2 ↔
      (Nat.gcd m (Nat.card H) = 2 ∧ Nat.card H = 4) ∨
        (Nat.gcd m (Nat.card H) = Nat.card H ∧ 3 ≤ Nat.card H) := by
  let n := Nat.card H
  have : NeZero n := ⟨(by omega : 0 < n).ne'⟩
  let e : ZMod n ≃+ H := zmodAddCyclicAddEquiv inferInstance
  let ge := AddEquiv.mGraphIso e m
  have hconn' : (mGraph (ZMod n) m).Connected := ge.connected_iff.mpr hconn
  rw [SimpleGraph.Iso.diam_eq ge]
  exact ZMod.diam_mGraph_eq_two_iff hcard hm hconn'

end AddGroup

/-! ### Concrete cyclic diameters (`\label{E4}`, $n = 72$) and realization -/

namespace ZMod

open _root_.ZMod

private lemma prime_dvd_72_two_or_three {p : ℕ} (hp : p.Prime) (hp72 : p ∣ 72) :
    p = 2 ∨ p = 3 := by
  have hle : p ≤ 72 := Nat.le_of_dvd (by decide) hp72
  interval_cases p <;> first | (exfalso; revert hp hp72; decide) | simp

/-- `10-G(ZMod 20)` is connected with `powNilIndex 20 10 = 2` and diameter `3`, witnessed by
the path `1 - 10 - 0 - 2`. -/
theorem diam_mGraph_zmod_20_10 :
    (AddGroup.mGraph (ZMod 20) 10).Connected ∧
      powNilIndex 20 10 = 2 ∧
      (AddGroup.mGraph (ZMod 20) 10).diam = 3 ∧
      (AddGroup.mGraph (ZMod 20) 10).Adj 1 10 ∧
      (AddGroup.mGraph (ZMod 20) 10).Adj 10 0 ∧
      (AddGroup.mGraph (ZMod 20) 10).Adj 0 2 := by
  have hprime : ∀ p : ℕ, p.Prime → p ∣ 20 → p ∣ 10 := by
    intro p hp hp20
    have hle : p ≤ 20 := Nat.le_of_dvd (by decide) hp20
    interval_cases p <;> first | (exfalso; revert hp hp20; decide) | decide
  have hconn := connected_mGraph_of_forall_prime_dvd hprime
  have hw : powNilIndex 20 10 = 2 := by
    rw [powNilIndex_eq_iff (by decide) (by decide)]
    decide
  have hdiam := (diam_mGraph_of_greatest_pow_dvd (n := 20) (k := 10) (i := 1) (q := 2)
    (by decide) (by decide) hprime (by decide) (by decide) (by decide)
    (by decide)).2.2.1 rfl
  refine ⟨hconn, hw, hdiam.2, ?_, ?_, ?_⟩ <;> rw [AddGroup.mGraph_adj, nsmul_eq_mul] <;> decide

/-- The diameters of `k-G(ZMod 72)` for `k ∈ {72, 36, 24, 18, 12, 6}` are `2, 3, 4, 4, 4, 5`. -/
theorem diam_mGraph_zmod_72_values :
    (AddGroup.mGraph (ZMod 72) 72).diam = 2 ∧
      (AddGroup.mGraph (ZMod 72) 36).diam = 3 ∧
      (AddGroup.mGraph (ZMod 72) 24).diam = 4 ∧
      (AddGroup.mGraph (ZMod 72) 18).diam = 4 ∧
      (AddGroup.mGraph (ZMod 72) 12).diam = 4 ∧
      (AddGroup.mGraph (ZMod 72) 6).diam = 5 := by
  have h72 : (AddGroup.mGraph (ZMod 72) 72).diam = 2 :=
    (diam_mGraph_eq_two_of_two_lt_eq (m := 72) (n := 72) (q := 1) (by decide)
      (by decide) rfl).2.1
  have h36 : (AddGroup.mGraph (ZMod 72) 36).diam = 3 := by
    have hp : ∀ p : ℕ, p.Prime → p ∣ 72 → p ∣ 36 := fun p hpr h ↦ by
      rcases prime_dvd_72_two_or_three hpr h with rfl | rfl <;> decide
    exact ((diam_mGraph_of_greatest_pow_dvd (n := 72) (k := 36) (i := 1) (q := 2)
      (by decide) (by decide) hp (by decide) (by decide) (by decide)
      (by decide)).2.2.1 rfl).2
  have h24 : (AddGroup.mGraph (ZMod 72) 24).diam = 4 := by
    have hp : ∀ p : ℕ, p.Prime → p ∣ 72 → p ∣ 24 := fun p hpr h ↦ by
      rcases prime_dvd_72_two_or_three hpr h with rfl | rfl <;> decide
    exact ((diam_mGraph_of_greatest_pow_dvd (n := 72) (k := 24) (i := 1) (q := 3)
      (by decide) (by decide) hp (by decide) (by decide) (by decide)
      (by decide)).2.2.2 (by decide)).2
  have h18 : (AddGroup.mGraph (ZMod 72) 18).diam = 4 := by
    have hp : ∀ p : ℕ, p.Prime → p ∣ 72 → p ∣ 18 := fun p hpr h ↦ by
      rcases prime_dvd_72_two_or_three hpr h with rfl | rfl <;> decide
    have hw : powNilIndex 72 18 = 3 := by
      rw [powNilIndex_eq_iff (by decide) (by decide)]; decide
    have hgcd : Nat.gcd 18 72 = 18 := by decide
    have hd := (diam_mGraph_of_even_two_mul_eq_prev (m := 18) (n := 72) (by decide) (by decide)
      hp (by decide) (by rw [hgcd, hw]; decide) (by rw [hgcd, hw]; decide)).1
    rwa [hgcd, hw] at hd
  have h12 : (AddGroup.mGraph (ZMod 72) 12).diam = 4 := by
    have hp : ∀ p : ℕ, p.Prime → p ∣ 72 → p ∣ 12 := fun p hpr h ↦ by
      rcases prime_dvd_72_two_or_three hpr h with rfl | rfl <;> decide
    exact ((diam_mGraph_of_greatest_pow_dvd (n := 72) (k := 12) (i := 1) (q := 6)
      (by decide) (by decide) hp (by decide) (by decide) (by decide)
      (by decide)).2.2.2 (by decide)).2
  have h6 : (AddGroup.mGraph (ZMod 72) 6).diam = 5 := by
    have hp : ∀ p : ℕ, p.Prime → p ∣ 72 → p ∣ 6 := fun p hpr h ↦ by
      rcases prime_dvd_72_two_or_three hpr h with rfl | rfl <;> decide
    exact ((diam_mGraph_of_greatest_pow_dvd (n := 72) (k := 6) (i := 2) (q := 2)
      (by decide) (by decide) hp (by decide) (by decide) (by decide)
      (by decide)).2.2.1 rfl).2
  exact ⟨h72, h36, h24, h18, h12, h6⟩

end ZMod

namespace AddGroup

open _root_.AddGroup

private lemma prime_dvd_two_mul_six_pow {p i : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 * 6 ^ i) :
    p ∣ 6 := by
  rcases hp.dvd_mul.mp hdvd with hp2 | hp6
  · exact hp2.trans (by decide)
  · exact hp.dvd_of_dvd_pow hp6

private lemma prime_dvd_six_pow {p i : ℕ} (hp : p.Prime) (hdvd : p ∣ 6 ^ i) : p ∣ 6 :=
  hp.dvd_of_dvd_pow hdvd

/-- For every integer `d ≥ 1`, there exist `n > 1` and `m > 1` such that the cyclic $m$-graph
`m-G(ZMod n)` is connected and has diameter `d`. -/
theorem exists_connected_isAddCyclic_mGraph_diam_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ (n m : ℕ), 1 < n ∧ 1 < m ∧
      (mGraph (ZMod n) m).Connected ∧ (mGraph (ZMod n) m).diam = d := by
  rcases Nat.even_or_odd d with ⟨i, hi_eq⟩ | ⟨i, hi_eq⟩
  · have hi_pos : 1 ≤ i := by omega
    have hi_ne : i ≠ 0 := by omega
    let n := 6 ^ i
    have hn_pos : 0 < n := Nat.pow_pos (by decide)
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hn1 : 1 < n := Nat.one_lt_pow hi_ne (by decide)
    have hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 6 := fun _ hp h ↦ prime_dvd_six_pow hp h
    have hconn := ZMod.connected_mGraph_of_forall_prime_dvd hprime
    have hdvd : 6 ∣ n := dvd_pow_self 6 hi_ne
    have hgcd : Nat.gcd 6 n = 6 := Nat.gcd_eq_left hdvd
    have hdiam := (ZMod.diam_mGraph_of_eq_gcd_pow (m := 6) (n := n) (w := i) hn1 (by decide)
      hprime (by rw [hgcd]; decide) hi_pos (by rw [hgcd])).1
    exact ⟨n, 6, hn1, by decide, hconn, by rw [hdiam, hi_eq]; omega⟩
  · rcases eq_or_ne i 0 with rfl | hi0
    · refine ⟨2, 2, by decide, by decide,
        ZMod.connected_mGraph_of_forall_prime_dvd (fun _ _ h ↦ h), ?_⟩
      have h1 := (ZMod.diam_mGraph_eq_one_of_eq_two (m := 2) (n := 2) (q := 1)
        (by decide) (by decide) rfl rfl).2.1
      rw [h1]
      omega
    · have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
      let n := 2 * 6 ^ i
      have hn_pos : 0 < n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have : NeZero n := ⟨hn_pos.ne'⟩
      have h6_ge : 6 ≤ 6 ^ i := le_self_pow₀ (by decide) hi0
      have hn2 : 2 < n := by dsimp [n]; omega
      have hprime : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ 6 :=
        fun _ hp h ↦ prime_dvd_two_mul_six_pow hp h
      have hconn := ZMod.connected_mGraph_of_forall_prime_dvd hprime
      have hdvd : 6 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self 6 hi0) 2
      have hgcd : Nat.gcd 6 n = 6 := Nat.gcd_eq_left hdvd
      have hdiam := (ZMod.diam_mGraph_of_greatest_pow_dvd (n := n) (k := 6) (i := i) (q := 2)
        hn2 hdvd hprime hi_pos rfl (by decide) (by decide)).2.2.1 rfl
      have hgcd_m := (ZMod.diam_mGraph_le_two_mul_powNilIndex (m := 6) (n := n) (by omega)
        (by decide) hconn).1
      rw [hgcd] at hgcd_m
      exact ⟨n, 6, by omega, by decide, hconn, by rw [hgcd_m, hdiam.2, hi_eq]⟩

end AddGroup

end Papers.arxiv_2601_10830
