module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07272.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Foundations for Deterministic Cyclic Decomposition of Finite Abelian Groups

This module proves the elementary finite-abelian-group algebra underlying our deterministic
`O(n log² n)` cyclic-decomposition algorithm for Lemma 3.4 (`lem:abelian-decomposition`,
`main.tex:351-370`) of Youlong Ding, *"Linear-Time Verification of Rings and Fields"*
(`arXiv:2608.07272`), strictly under standard Lean axioms.

## Main results

* `Papers.arxiv_2608_07272.log_add_one_sq_le`,
  `Papers.arxiv_2608_07272.log_add_one_cube_le`,
  `Papers.arxiv_2608_07272.sum_le_prod_of_two_le`: elementary logarithmic and prime-power sum
  bounds.
* `Papers.arxiv_2608_07272.card_nsmul_eq_zero`, `Papers.arxiv_2608_07272.cauchy_abelian`:
  exponent bound and Cauchy's theorem for finite abelian groups.
* `Papers.arxiv_2608_07272.mem_torsionSubgroup_iff_exists_nsmul`,
  `Papers.arxiv_2608_07272.card_torsionSubgroup_eq_prime_pow`,
  `Papers.arxiv_2608_07272.primary_directSum_bijective`: Sylow / primary decomposition of finite
  abelian groups via `x ↦ (n / q) • x`.
* `Papers.arxiv_2608_07272.pgroup_lift_divisible`,
  `Papers.arxiv_2608_07272.pgroup_lift_extends`: maximal-order quotient-and-lift direct-summand
  step in a finite abelian `p`-group.
-/

public section

namespace Papers.arxiv_2608_07272

/-! ### Elementary logarithmic and arithmetic bounds -/

/-- `(k + 1) ^ 2 ≤ 4 * 2 ^ k` for all `k : ℕ`. -/
theorem sq_succ_le_four_mul_two_pow (k : ℕ) : (k + 1) ^ 2 ≤ 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have hstep : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have h : 2 * (k + 3) ^ 2 = (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) := by ring
        omega
      have hih : (k + 3) ^ 2 ≤ 4 * 2 ^ (k + 2) := ih
      calc (k + 2 + 1 + 1) ^ 2 = (k + 4) ^ 2 := by ring
        _ ≤ 2 * (k + 3) ^ 2 := hstep
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 hih
        _ = 4 * 2 ^ (k + 2 + 1) := by rw [pow_succ]; ring

/-- `(k + 1) ^ 3 ≤ 9 * 2 ^ k` for all `k : ℕ`. -/
theorem cube_succ_le_nine_mul_two_pow (k : ℕ) : (k + 1) ^ 3 ≤ 9 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _ | _ | _ | _ | k
    · decide
    · decide
    · decide
    · decide
    · have hstep : (k + 6) ^ 3 ≤ 2 * (k + 5) ^ 3 := by
        have h : 2 * (k + 5) ^ 3 = (k + 6) ^ 3 + (k ^ 3 + 12 * k ^ 2 + 42 * k + 34) := by ring
        omega
      have hih : (k + 5) ^ 3 ≤ 9 * 2 ^ (k + 4) := ih
      calc (k + 4 + 1 + 1) ^ 3 = (k + 6) ^ 3 := by ring
        _ ≤ 2 * (k + 5) ^ 3 := hstep
        _ ≤ 2 * (9 * 2 ^ (k + 4)) := Nat.mul_le_mul_left 2 hih
        _ = 9 * 2 ^ (k + 4 + 1) := by rw [pow_succ]; ring

/-- `(Nat.log 2 n + 1) ^ 2 ≤ 4 * n` for every `n ≥ 1`. -/
theorem log_add_one_sq_le {n : ℕ} (hn : 1 ≤ n) : (Nat.log 2 n + 1) ^ 2 ≤ 4 * n := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc (Nat.log 2 n + 1) ^ 2 ≤ 4 * 2 ^ Nat.log 2 n := sq_succ_le_four_mul_two_pow _
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 hpow

/-- `(Nat.log 2 n + 1) ^ 3 ≤ 9 * n` for every `n ≥ 1`. -/
theorem log_add_one_cube_le {n : ℕ} (hn : 1 ≤ n) : (Nat.log 2 n + 1) ^ 3 ≤ 9 * n := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc (Nat.log 2 n + 1) ^ 3 ≤ 9 * 2 ^ Nat.log 2 n := cube_succ_le_nine_mul_two_pow _
    _ ≤ 9 * n := Nat.mul_le_mul_left 9 hpow

/-- For integers `q_i ≥ 2`, `∑ i, q_i ≤ ∏ i, q_i`. -/
theorem sum_le_prod_of_two_le {k : ℕ} {q : Fin k → ℕ} (hq : ∀ i, 2 ≤ q i) :
    ∑ i : Fin k, q i ≤ ∏ i : Fin k, q i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have h1 := ih (fun i => hq i.castSucc)
    have h2 : 2 ≤ q (Fin.last k) := hq (Fin.last k)
    rcases k with _ | k
    · simp
    · have hprod_ge : 2 ≤ ∏ i : Fin (k + 1), q i.castSucc := by
        have h0 : 2 ≤ q (Fin.castSucc (0 : Fin (k + 1))) := hq _
        have hpos : 1 ≤ ∏ i ∈ Finset.univ.erase (0 : Fin (k + 1)), q i.castSucc :=
          Finset.one_le_prod fun i _ => by have := hq i.castSucc; omega
        rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (k + 1) => q i.castSucc)
          (Finset.mem_univ 0)]
        nlinarith
      nlinarith

/-- For `p ≥ 2`, `e * (Nat.log 2 p + 1) ≤ 2 * Nat.log 2 (p ^ e)`. -/
theorem mul_log_add_one_le_two_mul_log_pow {p e : ℕ} (hp : 2 ≤ p) :
    e * (Nat.log 2 p + 1) ≤ 2 * Nat.log 2 (p ^ e) := by
  have hlogp : 1 ≤ Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hp)
  have h1 : Nat.log 2 p + 1 ≤ 2 * Nat.log 2 p := by omega
  have hpow : 2 ^ (e * Nat.log 2 p) ≤ p ^ e := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) e
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e (by omega)
  have hlog_ge : e * Nat.log 2 p ≤ Nat.log 2 (p ^ e) :=
    (Nat.le_log_iff_pow_le (by decide) hpe_ne).mpr hpow
  nlinarith

private theorem nsmul_sum {G ι : Type*} [AddCommGroup G] (s : Finset ι) (f : ι → G) (m : ℕ) :
    m • ∑ i ∈ s, f i = ∑ i ∈ s, m • f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, smul_add, ih]

private theorem coprime_prod_right {ι : Type*} (s : Finset ι) (a : ℕ) (f : ι → ℕ)
    (h : ∀ i ∈ s, Nat.Coprime a (f i)) : Nat.Coprime a (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self _ _)).mul_right
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Exponent bound and Cauchy's theorem for finite abelian groups -/

/-- In any finite abelian group `G`, `(Fintype.card G) • x = 0` for all `x : G`. -/
theorem card_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] (x : G) :
    Fintype.card G • x = 0 := by
  have hshift : ∑ y : G, (x + y) = ∑ y : G, y :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at hshift
  have h0 : Fintype.card G • x + ∑ y : G, y = 0 + ∑ y : G, y := by
    rw [zero_add]; exact hshift
  exact add_right_cancel h0

/-- Minimal positive order of a nonzero element in a finite abelian group. -/
private theorem exists_min_pos_order {G : Type*} [AddCommGroup G] [Finite G]
    (a : G) (ha : a ≠ 0) :
    ∃ d : ℕ, 2 ≤ d ∧ d • a = 0 ∧ ∀ k : ℕ, 0 < k → k < d → k • a ≠ 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hex : ∃ k : ℕ, 0 < k ∧ k • a = 0 :=
    ⟨Fintype.card G, Fintype.card_pos_iff.mpr ⟨a⟩, card_nsmul_eq_zero a⟩
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ d • a = 0 := Nat.find_spec hex
  have hd_ne1 : d ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hd_spec
    exact ha hd_spec.2
  refine ⟨d, by omega, hd_spec.2, fun k hk hkd => ?_⟩
  intro hka
  exact Nat.find_min hex hkd ⟨hk, hka⟩

/-- Cyclic subgroup generated by `a : G` when `d • a = 0` has cardinality `d`. -/
private theorem card_zmultiples_eq {G : Type*} [AddCommGroup G]
    {a : G} {d : ℕ} (hd : 0 < d) (hda : d • a = 0)
    (hmin : ∀ k : ℕ, 0 < k → k < d → k • a ≠ 0) :
    Nat.card (AddSubgroup.zmultiples a) = d := by
  have hmem : ∀ y : AddSubgroup.zmultiples a, ∃ r : Fin d, r.1 • a = y.1 := by
    intro ⟨y, hy⟩
    obtain ⟨k, hk⟩ := hy
    let r : ℕ := Int.toNat (k % (d : ℤ))
    have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
    have hmod_nn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k hd_pos.ne'
    have hmod_lt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k hd_pos
    have hr_lt : r < d := by
      have : (r : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hmod_nn
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + (r : ℤ) := by
      have h1 := Int.mul_ediv_add_emod k (d : ℤ)
      have h2 : (r : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hmod_nn
      omega
    have h1 : k • a = ((d : ℤ) * (k / (d : ℤ))) • a + (r : ℤ) • a := by
      rw [← add_zsmul, ← hdiv]
    have h2 : ((d : ℤ) * (k / (d : ℤ))) • a = 0 := by
      rw [mul_comm, mul_zsmul, natCast_zsmul, hda, smul_zero]
    have hka : k • a = y := hk
    change r • a = y
    rw [← hka, h1, h2, zero_add, natCast_zsmul]
  let f : Fin d → AddSubgroup.zmultiples a :=
    fun r => ⟨r.1 • a, (r.1 : ℤ), by simp⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro r₁ r₂ heq
      have hval : r₁.1 • a = r₂.1 • a := congrArg Subtype.val heq
      by_contra hne
      have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · have hsub : (r₂.1 - r₁.1) • a = 0 := by
          have : r₁.1 • a + (r₂.1 - r₁.1) • a = r₁.1 • a + 0 := by
            rw [← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt hlt), hval, add_zero]
          exact add_left_cancel this
        exact hmin (r₂.1 - r₁.1) (by omega) (by omega) hsub
      · have hsub : (r₁.1 - r₂.1) • a = 0 := by
          have : r₂.1 • a + (r₁.1 - r₂.1) • a = r₂.1 • a + 0 := by
            rw [← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt hgt), ← hval, add_zero]
          exact add_left_cancel this
        exact hmin (r₁.1 - r₂.1) (by omega) (by omega) hsub
    · intro y
      obtain ⟨r, hr⟩ := hmem y
      exact ⟨r, Subtype.ext hr⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Bézout cancellation in an `AddCommGroup`: if `Nat.Coprime a b`, `a • x = 0`, and `b • x = 0`,
then `x = 0`. -/
theorem eq_zero_of_coprime_nsmul {G : Type*} [AddCommGroup G] {a b : ℕ} (hcop : Nat.Coprime a b)
    {x : G} (ha : a • x = 0) (hb : b • x = 0) : x = 0 := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have := Nat.gcd_eq_gcd_ab a b
    rw [hcop.gcd_eq_one] at this
    simpa using this
  have h1 : ((a : ℤ) * Nat.gcdA a b) • x = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, ha, smul_zero]
  have h2 : ((b : ℤ) * Nat.gcdB a b) • x = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hb, smul_zero]
  have h3 : (1 : ℤ) • x = 0 := by
    rw [hbez, add_zsmul, h1, h2, add_zero]
  simpa using h3

/-- **Cauchy's theorem for finite abelian groups**: if a prime `p` divides `|G|`, then `G` contains
a nonzero element `x` with `p • x = 0`. -/
theorem cauchy_abelian.{u} {G : Type u} [AddCommGroup G] [Fintype G] {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ Fintype.card G) :
    ∃ x : G, x ≠ 0 ∧ p • x = 0 := by
  classical
  suffices h : ∀ n : ℕ, ∀ (H : Type u) [AddCommGroup H] [Fintype H],
      Fintype.card H = n → p ∣ n → ∃ x : H, x ≠ 0 ∧ p • x = 0 from
    h (Fintype.card G) G rfl hdvd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hpn
    have hn_ge : 2 ≤ n := by
      have hpos : 0 < n := by
        rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨0⟩
      exact le_trans hp.two_le (Nat.le_of_dvd hpos hpn)
    have hex_ne : ∃ a : H, a ≠ 0 := by
      have : 1 < Fintype.card H := by omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp this
      by_cases ha : a = 0
      · exact ⟨b, by rw [← ha]; exact hab.symm⟩
      · exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hex_ne
    obtain ⟨d, hd2, hda, hmin⟩ := exists_min_pos_order a ha
    by_cases hpd : p ∣ d
    · refine ⟨(d / p) • a, ?_, ?_⟩
      · have hpos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hlt : d / p < d := Nat.div_lt_self (by omega) hp.one_lt
        exact hmin (d / p) hpos hlt
      · rw [← mul_nsmul', Nat.mul_div_cancel' hpd, hda]
    · let K : AddSubgroup H := AddSubgroup.zmultiples a
      have hcardK : Nat.card K = d := card_zmultiples_eq (by omega) hda hmin
      have hlag : Nat.card H = Nat.card (H ⧸ K) * Nat.card K :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
      rw [Nat.card_eq_fintype_card, hcard, hcardK] at hlag
      let _ : Fintype (H ⧸ K) := Fintype.ofFinite (H ⧸ K)
      rw [Nat.card_eq_fintype_card] at hlag
      have hq_lt : Fintype.card (H ⧸ K) < n := by
        have hq_pos : 0 < Fintype.card (H ⧸ K) := Fintype.card_pos_iff.mpr ⟨0⟩
        nlinarith
      have hqp : p ∣ Fintype.card (H ⧸ K) := by
        have : p ∣ Fintype.card (H ⧸ K) * d := hlag ▸ hpn
        exact (hp.dvd_mul.mp this).resolve_right hpd
      obtain ⟨q, hq_ne, hpq⟩ := ih (Fintype.card (H ⧸ K)) hq_lt (H ⧸ K) rfl hqp
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hpb_mem : p • b ∈ K := by
        have hmk : (QuotientAddGroup.mk (p • b) : H ⧸ K) = 0 := by
          simpa using hpq
        exact (QuotientAddGroup.eq_zero_iff (p • b)).mp hmk
      have hpb_ord : d • (p • b) = 0 := by
        obtain ⟨k, hk⟩ := hpb_mem
        rw [← hk, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hda, smul_zero]
      refine ⟨d • b, ?_, ?_⟩
      · intro hdb
        have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
        have hdb_q : d • (QuotientAddGroup.mk b : H ⧸ K) = 0 := by
          have : (QuotientAddGroup.mk (d • b) : H ⧸ K) = 0 := by rw [hdb]; rfl
          simpa using this
        exact hq_ne (eq_zero_of_coprime_nsmul hcop hpq hdb_q)
      · rw [smul_comm, hpb_ord]

/-! ### Primary (Sylow) decomposition of finite abelian groups -/

/-- The `q`-torsion subgroup `G[q] = {y : G | q • y = 0}` of an abelian group `G`. -/
def torsionSubgroup (G : Type*) [AddCommGroup G] (q : ℕ) : AddSubgroup G where
  carrier := {y : G | q • y = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, smul_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, smul_neg] at hx ⊢
    rw [hx, neg_zero]

/-- Membership characterization for `torsionSubgroup`. -/
theorem mem_torsionSubgroup_iff {G : Type*} [AddCommGroup G] {q : ℕ} {y : G} :
    y ∈ torsionSubgroup G q ↔ q • y = 0 := Iff.rfl

/-- When `n = Fintype.card G = q * m` with `Nat.Coprime q m`, the image of `x ↦ m • x` equals
`torsionSubgroup G q`. -/
theorem mem_torsionSubgroup_iff_exists_nsmul {G : Type*} [AddCommGroup G] [Fintype G]
    {q m : ℕ} (hqm : q * m = Fintype.card G) (hcop : Nat.Coprime q m) (y : G) :
    y ∈ torsionSubgroup G q ↔ ∃ x : G, m • x = y := by
  constructor
  · intro hy
    have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m := by
      have := Nat.gcd_eq_gcd_ab q m
      rw [hcop.gcd_eq_one] at this
      simpa using this
    refine ⟨Nat.gcdB q m • y, ?_⟩
    rw [← natCast_zsmul, ← mul_zsmul]
    have h1 : (1 : ℤ) • y = ((q : ℤ) * Nat.gcdA q m) • y + ((m : ℤ) * Nat.gcdB q m) • y := by
      rw [hbez, add_zsmul]
    have hqy : ((q : ℤ) * Nat.gcdA q m) • y = 0 := by
      rw [mul_comm, mul_zsmul, natCast_zsmul, mem_torsionSubgroup_iff.mp hy, smul_zero]
    rw [hqy, zero_add, one_zsmul] at h1
    exact h1.symm
  · rintro ⟨x, rfl⟩
    rw [mem_torsionSubgroup_iff, ← mul_nsmul', hqm]
    exact card_nsmul_eq_zero x

/-- Direct-product cardinality identity `|G[q]| * |G[m]| = q * m` when `q * m = |G|` and
`Nat.Coprime q m`. -/
theorem card_mul_torsionSubgroup_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {q m : ℕ} (hqm : q * m = Fintype.card G) (hcop : Nat.Coprime q m) :
    Nat.card (torsionSubgroup G q) * Nat.card (torsionSubgroup G m) = q * m := by
  let φ : torsionSubgroup G q × torsionSubgroup G m → G := fun p => p.1.1 + p.2.1
  have hbij : Function.Bijective φ := by
    constructor
    · intro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
      have heq' : x₁ + y₁ = y₂ + x₂ := by
        change x₁ + y₁ = x₂ + y₂ at heq
        rw [add_comm y₂ x₂]; exact heq
      have hdiff : x₁ - x₂ = y₂ - y₁ := sub_eq_sub_iff_add_eq_add.mpr heq'
      have hq0 : q • (x₁ - x₂) = 0 := by
        rw [smul_sub, mem_torsionSubgroup_iff.mp hx₁, mem_torsionSubgroup_iff.mp hx₂, sub_self]
      have hm0 : m • (x₁ - x₂) = 0 := by
        rw [hdiff, smul_sub, mem_torsionSubgroup_iff.mp hy₂, mem_torsionSubgroup_iff.mp hy₁,
          sub_self]
      have hx : x₁ = x₂ := sub_eq_zero.mp (eq_zero_of_coprime_nsmul hcop hq0 hm0)
      have hy : y₁ = y₂ := (sub_eq_zero.mp (by rw [← hdiff, hx, sub_self])).symm
      exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
    · intro x
      have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m := by
        have := Nat.gcd_eq_gcd_ab q m
        rw [hcop.gcd_eq_one] at this
        simpa using this
      let xq : G := ((m : ℤ) * Nat.gcdB q m) • x
      let xm : G := ((q : ℤ) * Nat.gcdA q m) • x
      have hxq : xq ∈ torsionSubgroup G q := by
        rw [mem_torsionSubgroup_iff, ← natCast_zsmul, ← mul_zsmul]
        have : (q : ℤ) * ((m : ℤ) * Nat.gcdB q m) = Nat.gcdB q m * (Fintype.card G : ℤ) := by
          rw [← hqm, Nat.cast_mul]; ring
        rw [this, mul_zsmul, natCast_zsmul, card_nsmul_eq_zero, smul_zero]
      have hxm : xm ∈ torsionSubgroup G m := by
        rw [mem_torsionSubgroup_iff, ← natCast_zsmul, ← mul_zsmul]
        have : (m : ℤ) * ((q : ℤ) * Nat.gcdA q m) = Nat.gcdA q m * (Fintype.card G : ℤ) := by
          rw [← hqm, Nat.cast_mul]; ring
        rw [this, mul_zsmul, natCast_zsmul, card_nsmul_eq_zero, smul_zero]
      refine ⟨(⟨xq, hxq⟩, ⟨xm, hxm⟩), ?_⟩
      change xq + xm = x
      rw [← add_zsmul, add_comm, ← hbez, one_zsmul]
  rw [← Nat.card_prod, Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card, ← hqm]

/-- If `q = p ^ e` is a prime power with `q * m = |G|` and `¬(p ∣ m)`, then
`Nat.card (torsionSubgroup G q) = q`. -/
theorem card_torsionSubgroup_eq_prime_pow {G : Type*} [AddCommGroup G] [Fintype G]
    {p e m : ℕ} (hp : Nat.Prime p) (hpm : ¬(p ∣ m))
    (hqm : p ^ e * m = Fintype.card G) :
    Nat.card (torsionSubgroup G (p ^ e)) = p ^ e := by
  let _ : Fintype (torsionSubgroup G (p ^ e)) := Fintype.ofFinite _
  let _ : Fintype (torsionSubgroup G m) := Fintype.ofFinite _
  have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
  have hprod := card_mul_torsionSubgroup_eq hqm hcop
  have hcard_q_pow : ∀ r : ℕ, Nat.Prime r → r ∣ Nat.card (torsionSubgroup G (p ^ e)) →
      r = p := by
    intro r hr hrdvd
    rw [Nat.card_eq_fintype_card] at hrdvd
    obtain ⟨⟨y, hy⟩, hy_ne, hry⟩ := cauchy_abelian hr hrdvd
    have hy0 : y ≠ 0 := fun h => hy_ne (Subtype.ext h)
    have hry' : r • y = 0 := congrArg Subtype.val hry
    have hqy' : p ^ e • y = 0 := mem_torsionSubgroup_iff.mp hy
    by_contra hrp
    have hrcop : Nat.Coprime r (p ^ e) :=
      ((Nat.coprime_primes hr hp).mpr hrp).pow_right e
    exact hy0 (eq_zero_of_coprime_nsmul hrcop hry' hqy')
  have hcard_m_ndvd : ¬(p ∣ Nat.card (torsionSubgroup G m)) := by
    intro hpdvd
    rw [Nat.card_eq_fintype_card] at hpdvd
    obtain ⟨⟨y, hy⟩, hy_ne, hpy⟩ := cauchy_abelian hp hpdvd
    have hy0 : y ≠ 0 := fun h => hy_ne (Subtype.ext h)
    have hpy' : p • y = 0 := congrArg Subtype.val hpy
    have hmy' : m • y = 0 := mem_torsionSubgroup_iff.mp hy
    exact hy0 (eq_zero_of_coprime_nsmul (hp.coprime_iff_not_dvd.mpr hpm) hpy' hmy')
  have hcop_q_m : Nat.Coprime (Nat.card (torsionSubgroup G (p ^ e))) m := by
    refine Nat.coprime_of_dvd fun r hr hr1 hr2 => ?_
    have hrp := hcard_q_pow r hr hr1
    subst hrp
    exact hpm hr2
  have hcop_pe_cm : Nat.Coprime (p ^ e) (Nat.card (torsionSubgroup G m)) :=
    (hp.coprime_iff_not_dvd.mpr hcard_m_ndvd).pow_left e
  have hdvd1 : Nat.card (torsionSubgroup G (p ^ e)) ∣ p ^ e :=
    hcop_q_m.dvd_of_dvd_mul_right ⟨Nat.card (torsionSubgroup G m), hprod.symm⟩
  have hdvd2 : p ^ e ∣ Nat.card (torsionSubgroup G (p ^ e)) :=
    hcop_pe_cm.dvd_of_dvd_mul_right ⟨m, hprod⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- Primary direct-sum bijection: if `q_0, …, q_{r-1}` are pairwise coprime with
`∏ i, q_i = Fintype.card G` and `Nat.card (torsionSubgroup G (q i)) = q i`, then the sum map
`((i : Fin r) → torsionSubgroup G (q i)) → G` is bijective. -/
theorem primary_directSum_bijective {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} {q : Fin r → ℕ}
    (hcop : ∀ i j : Fin r, i ≠ j → Nat.Coprime (q i) (q j))
    (hprod : ∏ i : Fin r, q i = Fintype.card G)
    (hcard : ∀ i : Fin r, Nat.card (torsionSubgroup G (q i)) = q i) :
    Function.Bijective (fun f : (i : Fin r) → torsionSubgroup G (q i) => ∑ i : Fin r, (f i).1) := by
  let _ : ∀ i : Fin r, Fintype (torsionSubgroup G (q i)) := fun _ => Fintype.ofFinite _
  have hinj : Function.Injective
      (fun f : (i : Fin r) → torsionSubgroup G (q i) => ∑ i : Fin r, (f i).1) := by
    intro f₁ f₂ heq
    dsimp only at heq
    funext i
    have hsum0 : ∑ j : Fin r, ((f₁ j).1 - (f₂ j).1) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    let M : ℕ := ∏ j ∈ Finset.univ.erase i, q j
    have hcop_iM : Nat.Coprime (q i) M :=
      coprime_prod_right _ (q i) q fun j hj => hcop i j (Finset.ne_of_mem_erase hj).symm
    have hqi : q i • ((f₁ i).1 - (f₂ i).1) = 0 := by
      rw [smul_sub, mem_torsionSubgroup_iff.mp (f₁ i).2, mem_torsionSubgroup_iff.mp (f₂ i).2,
        sub_self]
    have hM_rest : M • ∑ j ∈ Finset.univ.erase i, ((f₁ j).1 - (f₂ j).1) = 0 := by
      rw [nsmul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hqj_dvd : q j ∣ M := Finset.dvd_prod_of_mem q hj
      obtain ⟨t, ht⟩ := hqj_dvd
      rw [ht, mul_nsmul, smul_sub, mem_torsionSubgroup_iff.mp (f₁ j).2,
        mem_torsionSubgroup_iff.mp (f₂ j).2, sub_self, smul_zero]
    have hM_all : M • ((f₁ i).1 - (f₂ i).1) = 0 := by
      have hsplit : ∑ j : Fin r, ((f₁ j).1 - (f₂ j).1) =
          ((f₁ i).1 - (f₂ i).1) + ∑ j ∈ Finset.univ.erase i, ((f₁ j).1 - (f₂ j).1) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
      have := congrArg (M • ·) hsum0
      rw [hsplit, smul_add, hM_rest, add_zero, smul_zero] at this
      exact this
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_coprime_nsmul hcop_iM hqi hM_all))
  have hcards : Fintype.card ((i : Fin r) → torsionSubgroup G (q i)) = Fintype.card G := by
    rw [Fintype.card_pi]
    have hcard' : ∀ i : Fin r, Fintype.card (torsionSubgroup G (q i)) = q i := fun i => by
      rw [← Nat.card_eq_fintype_card]; exact hcard i
    simp_rw [hcard']
    exact hprod
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩

/-! ### Maximal-order quotient-and-lift step in a finite abelian `p`-group -/

/-- Evaluation of a linear combination of `t` generators `g : Fin t → P` on `TupleGroup d`. -/
def evalSpan {P : Type*} [AddCommGroup P] {t : ℕ} {d : Fin t → ℕ} (g : Fin t → P)
    (c : TupleGroup d) : P :=
  ∑ j : Fin t, (c j).val • g j

/-- When `d j • g j = 0`, `evalSpan g` is an `AddMonoidHom`. -/
def evalSpanHom {P : Type*} [AddCommGroup P] {t : ℕ} {d : Fin t → ℕ} [∀ j, NeZero (d j)]
    (g : Fin t → P) (hord : ∀ j, d j • g j = 0) : TupleGroup d →+ P where
  toFun := evalSpan g
  map_zero' := by simp [evalSpan]
  map_add' c₁ c₂ := by
    unfold evalSpan
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, ZMod.val_add]
    have hdiv : ((c₁ j).val + (c₂ j).val) =
        d j * (((c₁ j).val + (c₂ j).val) / d j) + ((c₁ j).val + (c₂ j).val) % d j :=
      (Nat.div_add_mod _ _).symm
    have hkill : (d j * (((c₁ j).val + (c₂ j).val) / d j)) • g j = 0 := by
      rw [mul_nsmul, hord j, smul_zero]
    have hmod : (((c₁ j).val + (c₂ j).val) % d j) • g j =
        ((c₁ j).val + (c₂ j).val) • g j := by
      conv_rhs => rw [hdiv, add_nsmul, hkill, zero_add]
    rw [hmod, add_nsmul]

/-- `evalSpanHom` agrees pointwise with `evalSpan`. -/
theorem evalSpanHom_apply {P : Type*} [AddCommGroup P] {t : ℕ} {d : Fin t → ℕ}
    [∀ j, NeZero (d j)] (g : Fin t → P) (hord : ∀ j, d j • g j = 0) (c : TupleGroup d) :
    evalSpanHom g hord c = evalSpan g c := by
  rfl

/-- On zero generators, `evalSpan` vanishes identically. -/
theorem evalSpan_zero_len {P : Type*} [AddCommGroup P] {d : Fin 0 → ℕ} (g : Fin 0 → P)
    (c : TupleGroup d) : evalSpan g c = 0 := by
  simp [evalSpan]

/-- `evalSpan` splits cleanly over `Fin.snoc`. -/
theorem evalSpan_snoc {P : Type*} [AddCommGroup P] {t : ℕ} {d : Fin t → ℕ} {dLast : ℕ}
    (hd : ∀ i, 0 < d i) (g : Fin t → P) (gLast : P)
    (c : TupleGroup (Fin.snoc (α := fun _ => ℕ) d dLast)) :
    evalSpan (d := Fin.snoc (α := fun _ => ℕ) d dLast) (Fin.snoc g gLast) c =
      evalSpan (d := d) g (fun i => ((c i.castSucc).val : ZMod (d i))) +
      (c (Fin.last t)).val • gLast := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  unfold evalSpan
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hne : NeZero (Fin.snoc (α := fun _ => ℕ) d dLast i.castSucc) := by
      rw [Fin.snoc_castSucc]; exact this i
    have hlt : (c i.castSucc).val < d i := by
      have h := ZMod.val_lt (c i.castSucc)
      simpa only [Fin.snoc_castSucc] using h
    simp only [Fin.snoc_castSucc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · simp only [Fin.snoc_last]

/-- Evaluating `evalSpan g` at the `i`-th unit vector yields `g i` when `2 ≤ d i`. -/
theorem evalSpan_unitVec {P : Type*} [AddCommGroup P] {t : ℕ} {d : Fin t → ℕ}
    (hd2 : ∀ j, 2 ≤ d j) (g : Fin t → P) (i : Fin t) :
    evalSpan g (unitVec d i) = g i := by
  unfold evalSpan
  rw [Finset.sum_eq_single i]
  · rw [unitVec_apply, ite_eq_left rfl]
    let _ : Fact (1 < d i) := ⟨by have := hd2 i; omega⟩
    rw [ZMod.val_one, one_smul]
  · intro j _ hji
    rw [unitVec_apply, ite_eq_right hji, ZMod.val_zero, zero_smul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Inductive invariant for a partial cyclic direct-sum decomposition of a finite abelian `p`-group
`P` of cardinality `p ^ e`. -/
structure PGroupPartialDecomp {P : Type*} [AddCommGroup P] (p e t : ℕ) where
  /-- Exponents `a_0 ≥ a_1 ≥ … ≥ a_{t-1} ≥ 1`. -/
  exp : Fin t → ℕ
  /-- Generators `g_0, …, g_{t-1} ∈ P`. -/
  gen : Fin t → P
  /-- Every exponent is at least `1`. -/
  exp_pos : ∀ j, 1 ≤ exp j
  /-- Exponents are non-increasing. -/
  exp_antitone : ∀ i j : Fin t, i ≤ j → exp j ≤ exp i
  /-- Each generator satisfies `p ^ (exp j) • gen j = 0`. -/
  gen_order : ∀ j, p ^ exp j • gen j = 0
  /-- `evalSpan` on `TupleGroup (fun j => p ^ exp j)` is injective. -/
  eval_injective : Function.Injective (evalSpan (d := fun j => p ^ exp j) gen)
  /-- Exponent property at each prefix: for every `j`, `p ^ (exp j) • y` lies in the span of the
  preceding generators `g_0, …, g_{j-1}` for all `y : P`. -/
  prefix_exponent : ∀ (j : Fin t) (y : P),
    ∃ c : TupleGroup (fun i : Fin t => p ^ exp i),
      (∀ i : Fin t, j ≤ i → c i = 0) ∧ p ^ exp j • y = evalSpan gen c

/-- The subgroup `H_t = range (evalSpan gen)` spanned by a partial decomposition. -/
def PGroupPartialDecomp.subgroup {P : Type*} [AddCommGroup P] {p e t : ℕ}
    (hp : 0 < p) (D : PGroupPartialDecomp (P := P) p e t) : AddSubgroup P :=
  have : ∀ j : Fin t, NeZero (p ^ D.exp j) := fun _ => ⟨(pow_pos hp _).ne'⟩
  (evalSpanHom D.gen D.gen_order).range

/-- Membership in `D.subgroup` equals being in the range of `evalSpan`. -/
theorem PGroupPartialDecomp.mem_subgroup_iff {P : Type*} [AddCommGroup P] {p e t : ℕ}
    (hp : 0 < p) (D : PGroupPartialDecomp (P := P) p e t) (y : P) :
    y ∈ D.subgroup hp ↔ ∃ c : TupleGroup (fun j => p ^ D.exp j), evalSpan D.gen c = y :=
  Iff.rfl

/-- Cardinality of `D.subgroup` equals `∏ j, p ^ (D.exp j)`. -/
theorem PGroupPartialDecomp.card_subgroup {P : Type*} [AddCommGroup P] {p e t : ℕ}
    (hp : 0 < p) (D : PGroupPartialDecomp (P := P) p e t) :
    Nat.card (D.subgroup hp) = ∏ j : Fin t, p ^ D.exp j := by
  have : ∀ j : Fin t, NeZero (p ^ D.exp j) := fun _ => ⟨(pow_pos hp _).ne'⟩
  let f : TupleGroup (fun j => p ^ D.exp j) → D.subgroup hp :=
    fun c => ⟨evalSpan D.gen c, ⟨c, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro c₁ c₂ heq
      exact D.eval_injective (congrArg Subtype.val heq)
    · rintro ⟨y, ⟨c, rfl⟩⟩
      exact ⟨c, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun j _ => ZMod.card (p ^ D.exp j)

/-- Minimal `p`-power exponent `a ≤ e` sending `y : P` into `H : AddSubgroup P` (well-defined when
`p ^ e • y = 0`). -/
theorem exists_min_quot_exp {P : Type*} [AddCommGroup P] {p e : ℕ} (H : AddSubgroup P)
    (y : P) (hye : p ^ e • y = 0) :
    ∃ a : ℕ, a ≤ e ∧ p ^ a • y ∈ H ∧ ∀ b : ℕ, b < a → p ^ b • y ∉ H := by
  classical
  have hex : ∃ a : ℕ, p ^ a • y ∈ H := ⟨e, by rw [hye]; exact H.zero_mem⟩
  refine ⟨Nat.find hex, Nat.find_le (by rw [hye]; exact H.zero_mem), Nat.find_spec hex,
    fun b hb => Nat.find_min hex hb⟩

/-- **Maximal-order divisibility lemma (`AbelianMath`)**:
If `D` is a partial decomposition of a `p`-group `P` (prime `p`), `x : P` has minimal quotient
exponent `a_t` modulo `H_t`, `a_t ≤ D.exp j` for all `j`, and `p ^ a_t • x = evalSpan D.gen c`,
then `p ^ a_t ∣ (c j).val` for EVERY `j : Fin t`. -/
theorem pgroup_lift_divisible {P : Type*} [AddCommGroup P] {p e t : ℕ}
    (hp : Nat.Prime p) (D : PGroupPartialDecomp (P := P) p e t)
    {at_exp : ℕ} (hle : ∀ j : Fin t, at_exp ≤ D.exp j)
    {x : P} {c : TupleGroup (fun j => p ^ D.exp j)}
    (hx : p ^ at_exp • x = evalSpan D.gen c) :
    ∀ j : Fin t, p ^ at_exp ∣ (c j).val := by
  have : ∀ j : Fin t, NeZero (p ^ D.exp j) := fun _ => ⟨(pow_pos hp.pos _).ne'⟩
  suffices hrev : ∀ r : ℕ, ∀ j : Fin t, t - j.1 ≤ r → p ^ at_exp ∣ (c j).val by
    intro j; exact hrev (t - j.1) j le_rfl
  intro r
  induction r with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    have hgt : ∀ l : Fin t, j < l → p ^ at_exp ∣ (c l).val := fun l hjl =>
      ih l (by have := l.isLt; omega)
    let y : P := x - ∑ l ∈ Finset.univ.filter (j < ·), ((c l).val / p ^ at_exp) • D.gen l
    have hpart : (Finset.univ : Finset (Fin t)) =
        Finset.univ.filter (· ≤ j) ∪ Finset.univ.filter (j < ·) := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact le_or_gt l j
    have hdisj : Disjoint (Finset.univ.filter (· ≤ j)) (Finset.univ.filter (j < ·)) :=
      Finset.disjoint_filter.mpr fun l _ h1 h2 => not_lt_of_ge h1 h2
    have hpy : p ^ at_exp • y =
        ∑ l ∈ Finset.univ.filter (· ≤ j), (c l).val • D.gen l := by
      have hsub : p ^ at_exp • y =
          p ^ at_exp • x - ∑ l ∈ Finset.univ.filter (j < ·), (c l).val • D.gen l := by
        simp only [y, smul_sub, nsmul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [← mul_nsmul', Nat.mul_div_cancel' (hgt l (Finset.mem_filter.mp hl).2)]
      have hsplit_c : evalSpan D.gen c =
          ∑ l ∈ Finset.univ.filter (· ≤ j), (c l).val • D.gen l +
          ∑ l ∈ Finset.univ.filter (j < ·), (c l).val • D.gen l := by
        unfold evalSpan
        rw [← Finset.sum_union hdisj, ← hpart]
      rw [hsub, hx, hsplit_c, add_sub_cancel_right]
    obtain ⟨c', hc'_zero, hcy⟩ := D.prefix_exponent j y
    have hj_le : at_exp ≤ D.exp j := hle j
    have hpow_split : p ^ D.exp j = p ^ (D.exp j - at_exp) * p ^ at_exp := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    have hlhs : p ^ D.exp j • y =
        ∑ l ∈ Finset.univ.filter (· ≤ j), (p ^ (D.exp j - at_exp) * (c l).val) • D.gen l := by
      rw [hpow_split, mul_nsmul', hpy, nsmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_nsmul']
    let d1 : TupleGroup (fun i => p ^ D.exp i) := fun i =>
      if i ≤ j then ((p ^ (D.exp j - at_exp) * (c i).val : ℕ) : ZMod (p ^ D.exp i)) else 0
    have hd1_eval : evalSpan D.gen d1 = p ^ D.exp j • y := by
      rw [hlhs]
      unfold evalSpan
      rw [show (∑ l : Fin t, (d1 l).val • D.gen l) =
          ∑ l ∈ Finset.univ.filter (· ≤ j), (d1 l).val • D.gen l +
          ∑ l ∈ Finset.univ.filter (j < ·), (d1 l).val • D.gen l by
        rw [← Finset.sum_union hdisj, ← hpart]]
      have hzero_tail : ∑ l ∈ Finset.univ.filter (j < ·), (d1 l).val • D.gen l = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hnot : ¬(l ≤ j) := not_le_of_gt (Finset.mem_filter.mp hl).2
        simp [d1, hnot]
      rw [hzero_tail, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlj : l ≤ j := (Finset.mem_filter.mp hl).2
      simp only [d1, hlj, ↓reduceIte, ZMod.val_natCast]
      have hdiv := (Nat.div_add_mod (p ^ (D.exp j - at_exp) * (c l).val) (p ^ D.exp l)).symm
      have hkill : (p ^ D.exp l * (p ^ (D.exp j - at_exp) * (c l).val / p ^ D.exp l)) •
          D.gen l = 0 := by
        rw [mul_nsmul, D.gen_order l, smul_zero]
      conv_rhs => rw [hdiv, add_nsmul, hkill, zero_add]
    have hceq : d1 = c' := D.eval_injective (hd1_eval.trans hcy)
    have hcj_zero : d1 j = 0 := by rw [hceq]; exact hc'_zero j le_rfl
    have hmod0 : ((p ^ (D.exp j - at_exp) * (c j).val : ℕ) : ZMod (p ^ D.exp j)) = 0 := by
      simpa [d1] using hcj_zero
    have hdvd_mul : p ^ D.exp j ∣ p ^ (D.exp j - at_exp) * (c j).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp hmod0
    rw [hpow_split] at hdvd_mul
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hdvd_mul

/-- **Maximal-order extension lemma (`AbelianMath`)**:
Given a partial decomposition `D` of a `p`-group `P` (with prime `p`), let `a_t ≥ 1` satisfy
`∀ y : P, p ^ a_t • y ∈ H_t`, and let `x : P` satisfy `∀ b < a_t, p ^ b • x ∉ H_t`. Writing
`p ^ a_t • x = evalSpan D.gen c`, the lifted generator
`g_new = x + ∑ j, ((p ^ (D.exp j) - (c j).val / p ^ a_t) % p ^ (D.exp j)) • D.gen j`
has order `p ^ a_t` and extends `D` to a valid `PGroupPartialDecomp p e (t + 1)`. -/
theorem pgroup_lift_extends {P : Type*} [AddCommGroup P] {p e t : ℕ}
    (hp : Nat.Prime p) (D : PGroupPartialDecomp (P := P) p e t)
    {at_exp : ℕ} (hat_pos : 1 ≤ at_exp)
    (hat_max : ∀ y : P, p ^ at_exp • y ∈ D.subgroup hp.pos)
    {x : P} (hx_min : ∀ b < at_exp, p ^ b • x ∉ D.subgroup hp.pos)
    {c : TupleGroup (fun j => p ^ D.exp j)}
    (hx_eq : p ^ at_exp • x = evalSpan D.gen c) :
    let g_new : P :=
      x + ∑ j : Fin t, ((p ^ D.exp j - (c j).val / p ^ at_exp) % p ^ D.exp j) • D.gen j
    let exp' : Fin (t + 1) → ℕ := Fin.snoc D.exp at_exp
    let gen' : Fin (t + 1) → P := Fin.snoc D.gen g_new
    p ^ at_exp • g_new = 0 ∧
    (∀ b < at_exp, p ^ b • g_new ∉ D.subgroup hp.pos) ∧
    (∃ D' : PGroupPartialDecomp (P := P) p e (t + 1),
      D'.exp = exp' ∧ D'.gen = gen') := by
  intro g_new exp' gen'
  have : ∀ j : Fin t, NeZero (p ^ D.exp j) := fun _ => ⟨(pow_pos hp.pos _).ne'⟩
  have : NeZero (p ^ at_exp) := ⟨(pow_pos hp.pos _).ne'⟩
  have : ∀ j : Fin (t + 1), NeZero (p ^ exp' j) := fun _ => ⟨(pow_pos hp.pos _).ne'⟩
  have hat_le : ∀ j : Fin t, at_exp ≤ D.exp j := by
    intro j
    by_contra hlt
    have hgt : D.exp j < at_exp := by omega
    obtain ⟨c', _, hc'⟩ := D.prefix_exponent j x
    exact hx_min (D.exp j) hgt ⟨c', hc'.symm⟩
  have hdiv : ∀ j : Fin t, p ^ at_exp ∣ (c j).val :=
    pgroup_lift_divisible hp D hat_le hx_eq
  -- Step 1: `p ^ at_exp • g_new = 0`.
  have hg_ord : p ^ at_exp • g_new = 0 := by
    simp only [g_new, smul_add, hx_eq, evalSpan, nsmul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mul_nsmul', ← add_nsmul]
    have hsj_le : (c j).val / p ^ at_exp < p ^ D.exp j := by
      have hcj : (c j).val < p ^ D.exp j := ZMod.val_lt _
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hcj
    by_cases h0 : (c j).val / p ^ at_exp = 0
    · have hcj0 : (c j).val = 0 := by
        have := Nat.mul_div_cancel' (hdiv j)
        rw [h0, mul_zero] at this; exact this.symm
      simp [hcj0]
    · have hq_pos : 0 < (c j).val / p ^ at_exp := Nat.pos_of_ne_zero h0
      have hmod : (p ^ D.exp j - (c j).val / p ^ at_exp) % p ^ D.exp j =
          p ^ D.exp j - (c j).val / p ^ at_exp :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hsum : (c j).val + p ^ at_exp * (p ^ D.exp j - (c j).val / p ^ at_exp) =
          p ^ at_exp * p ^ D.exp j := by
        have h1 := Nat.mul_div_cancel' (hdiv j)
        rw [Nat.mul_sub_left_distrib, h1]
        have hle_prod : (c j).val ≤ p ^ at_exp * p ^ D.exp j := by
          have hcj : (c j).val < p ^ D.exp j := ZMod.val_lt (c j)
          exact le_trans (Nat.le_of_lt hcj) (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _))
        omega
      rw [hsum, mul_nsmul', D.gen_order j, smul_zero]
  -- Step 2: `g_new - x ∈ D.subgroup`, hence `p ^ b • g_new ∉ D.subgroup` for `b < at_exp`.
  have hgx_mem : g_new - x ∈ D.subgroup hp.pos := by
    have hsub : g_new - x =
        ∑ j : Fin t, ((p ^ D.exp j - (c j).val / p ^ at_exp) % p ^ D.exp j) • D.gen j :=
      add_sub_cancel_left x _
    rw [PGroupPartialDecomp.mem_subgroup_iff, hsub]
    refine ⟨fun j => (((p ^ D.exp j - (c j).val / p ^ at_exp) % p ^ D.exp j : ℕ) :
      ZMod (p ^ D.exp j)), ?_⟩
    unfold evalSpan
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ZMod.val_natCast, Nat.mod_mod]
  have hg_min : ∀ b < at_exp, p ^ b • g_new ∉ D.subgroup hp.pos := by
    intro b hb hmem
    have hsub_mem : p ^ b • (g_new - x) ∈ D.subgroup hp.pos :=
      (D.subgroup hp.pos).nsmul_mem hgx_mem (p ^ b)
    have hx_mem : p ^ b • x ∈ D.subgroup hp.pos := by
      have : p ^ b • x = p ^ b • g_new - p ^ b • (g_new - x) := by
        rw [smul_sub, sub_sub_cancel]
      rw [this]
      exact (D.subgroup hp.pos).sub_mem hmem hsub_mem
    exact hx_min b hb hx_mem
  -- Step 3: Build `D' : PGroupPartialDecomp p e (t + 1)`.
  have hexp'_pos : ∀ j : Fin (t + 1), 1 ≤ exp' j := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [exp'] using hat_pos
    · simpa [exp'] using D.exp_pos i
  have hexp'_anti : ∀ i j : Fin (t + 1), i ≤ j → exp' j ≤ exp' i := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro hij
      have hj : j = Fin.last t := le_antisymm (Fin.le_last j) hij
      subst hj; exact le_rfl
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa [exp'] using hat_le i'
      · intro hij
        simpa [exp'] using D.exp_antitone i' j' (Fin.castSucc_le_castSucc_iff.mp hij)
  have hgen'_ord : ∀ j : Fin (t + 1), p ^ exp' j • gen' j = 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [exp', gen'] using hg_ord
    · simpa [exp', gen'] using D.gen_order i
  -- Prove injectivity of `evalSpan gen'`.
  have heval'_inj : Function.Injective (evalSpan (d := fun j => p ^ exp' j) gen') := by
    intro u₁ u₂ heq
    have hsplit : ∀ u : TupleGroup (fun j => p ^ exp' j),
        evalSpan gen' u =
          evalSpan D.gen (fun i : Fin t =>
            ((u i.castSucc).val : ZMod (p ^ D.exp i))) +
          (u (Fin.last t)).val • g_new := by
      intro u
      unfold evalSpan
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hlt : (u i.castSucc).val < p ^ D.exp i := by
          have : (u i.castSucc).val < p ^ exp' i.castSucc := ZMod.val_lt _
          simpa [exp'] using this
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        simp [gen']
      · simp [gen']
    have hlast_eq : u₁ (Fin.last t) = u₂ (Fin.last t) := by
      by_contra hne
      have hne_val : (u₁ (Fin.last t)).val ≠ (u₂ (Fin.last t)).val :=
        fun h => hne (ZMod.val_injective _ h)
      have hlt1 : (u₁ (Fin.last t)).val < p ^ at_exp := by
        simpa [exp'] using ZMod.val_lt (u₁ (Fin.last t))
      have hlt2 : (u₂ (Fin.last t)).val < p ^ at_exp := by
        simpa [exp'] using ZMod.val_lt (u₂ (Fin.last t))
      have hex_k : ∃ k : ℕ, 0 < k ∧ k < p ^ at_exp ∧ k • g_new ∈ D.subgroup hp.pos := by
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · refine ⟨(u₂ (Fin.last t)).val - (u₁ (Fin.last t)).val, by omega, by omega, ?_⟩
          have h1 := hsplit u₁
          have h2 := hsplit u₂
          have hmem : (u₂ (Fin.last t)).val • g_new - (u₁ (Fin.last t)).val • g_new ∈
              D.subgroup hp.pos := by
            have heq' : (u₂ (Fin.last t)).val • g_new - (u₁ (Fin.last t)).val • g_new =
                evalSpan D.gen (fun i => ((u₁ i.castSucc).val : ZMod (p ^ D.exp i))) -
                evalSpan D.gen (fun i => ((u₂ i.castSucc).val : ZMod (p ^ D.exp i))) := by
              rw [h1, h2] at heq
              exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, heq, add_comm])
            rw [heq']
            exact (D.subgroup hp.pos).sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩
          have hsub_nsmul : ((u₂ (Fin.last t)).val - (u₁ (Fin.last t)).val) • g_new =
              (u₂ (Fin.last t)).val • g_new - (u₁ (Fin.last t)).val • g_new := by
            have : (u₁ (Fin.last t)).val • g_new +
                ((u₂ (Fin.last t)).val - (u₁ (Fin.last t)).val) • g_new =
                (u₂ (Fin.last t)).val • g_new := by
              rw [← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
            exact eq_sub_of_add_eq' this
          rwa [hsub_nsmul]
        · refine ⟨(u₁ (Fin.last t)).val - (u₂ (Fin.last t)).val, by omega, by omega, ?_⟩
          have h1 := hsplit u₁
          have h2 := hsplit u₂
          have hmem : (u₁ (Fin.last t)).val • g_new - (u₂ (Fin.last t)).val • g_new ∈
              D.subgroup hp.pos := by
            have heq' : (u₁ (Fin.last t)).val • g_new - (u₂ (Fin.last t)).val • g_new =
                evalSpan D.gen (fun i => ((u₂ i.castSucc).val : ZMod (p ^ D.exp i))) -
                evalSpan D.gen (fun i => ((u₁ i.castSucc).val : ZMod (p ^ D.exp i))) := by
              rw [h1, h2] at heq
              exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, ← heq, add_comm])
            rw [heq']
            exact (D.subgroup hp.pos).sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩
          have hsub_nsmul : ((u₁ (Fin.last t)).val - (u₂ (Fin.last t)).val) • g_new =
              (u₁ (Fin.last t)).val • g_new - (u₂ (Fin.last t)).val • g_new := by
            have : (u₂ (Fin.last t)).val • g_new +
                ((u₁ (Fin.last t)).val - (u₂ (Fin.last t)).val) • g_new =
                (u₁ (Fin.last t)).val • g_new := by
              rw [← add_nsmul, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
            exact eq_sub_of_add_eq' this
          rwa [hsub_nsmul]
      obtain ⟨k, hk_pos, hk_lt, hk_mem⟩ := hex_k
      let g_gcd := Nat.gcd k (p ^ at_exp)
      have hgcd_dvd : g_gcd ∣ p ^ at_exp := Nat.gcd_dvd_right k (p ^ at_exp)
      obtain ⟨b, hb_le, hb_eq⟩ := (Nat.dvd_prime_pow hp).mp hgcd_dvd
      have hb_lt : b < at_exp := by
        by_contra hge
        have hbeq : b = at_exp := by omega
        rw [hbeq] at hb_eq
        have hdvd_k : p ^ at_exp ∣ k := hb_eq ▸ Nat.gcd_dvd_left k (p ^ at_exp)
        have := Nat.le_of_dvd hk_pos hdvd_k
        omega
      have hpb_mem : p ^ b • g_new ∈ D.subgroup hp.pos := by
        have hbez : ((p ^ b : ℕ) : ℤ) = (k : ℤ) * Nat.gcdA k (p ^ at_exp) +
            ((p ^ at_exp : ℕ) : ℤ) * Nat.gcdB k (p ^ at_exp) := by
          have := Nat.gcd_eq_gcd_ab k (p ^ at_exp)
          change (g_gcd : ℤ) = _ at this
          rwa [hb_eq] at this
        have h1 : p ^ b • g_new =
            (Nat.gcdA k (p ^ at_exp)) • (k • g_new) +
            (Nat.gcdB k (p ^ at_exp)) • (p ^ at_exp • g_new) := by
          rw [← natCast_zsmul, hbez, add_zsmul, mul_comm (k : ℤ), mul_zsmul,
            mul_comm ((p ^ at_exp : ℕ) : ℤ), mul_zsmul, natCast_zsmul, natCast_zsmul]
        rw [h1, hg_ord, smul_zero, add_zero]
        exact (D.subgroup hp.pos).zsmul_mem hk_mem _
      exact hg_min b hb_lt hpb_mem
    have heval_eq :
        evalSpan D.gen (fun i : Fin t => ((u₁ i.castSucc).val : ZMod (p ^ D.exp i))) =
        evalSpan D.gen (fun i : Fin t => ((u₂ i.castSucc).val : ZMod (p ^ D.exp i))) := by
      rw [hsplit u₁, hsplit u₂, hlast_eq] at heq
      exact add_right_cancel heq
    have hcast_eq := D.eval_injective heval_eq
    funext j
    refine Fin.lastCases hlast_eq (fun i => ?_) j
    have hi := congrFun hcast_eq i
    have hlt1 : (u₁ i.castSucc).val < p ^ D.exp i := by
      simpa [exp'] using ZMod.val_lt (u₁ i.castSucc)
    have hlt2 : (u₂ i.castSucc).val < p ^ D.exp i := by
      simpa [exp'] using ZMod.val_lt (u₂ i.castSucc)
    have hval_eq : (u₁ i.castSucc).val = (u₂ i.castSucc).val := by
      have h := congrArg ZMod.val hi
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
      exact h
    exact ZMod.val_injective _ hval_eq
  -- Step 4: Prefix exponent property for `D'`.
  have hprefix' : ∀ (j : Fin (t + 1)) (y : P),
      ∃ u : TupleGroup (fun i : Fin (t + 1) => p ^ exp' i),
        (∀ i : Fin (t + 1), j ≤ i → u i = 0) ∧ p ^ exp' j • y = evalSpan gen' u := by
    intro j y
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · obtain ⟨c', hc'⟩ := (PGroupPartialDecomp.mem_subgroup_iff hp.pos D _).mp (hat_max y)
      let u : TupleGroup (fun i : Fin (t + 1) => p ^ exp' i) := fun i =>
        Fin.lastCases (0 : ZMod (p ^ exp' (Fin.last t)))
          (fun i' => ((c' i').val : ZMod (p ^ exp' i'.castSucc))) i
      refine ⟨u, ?_, ?_⟩
      · intro i hi
        have hi_eq : i = Fin.last t := le_antisymm (Fin.le_last i) hi
        subst hi_eq; simp [u]
      · simp only [exp', Fin.snoc_last, ← hc']
        unfold evalSpan
        rw [Fin.sum_univ_castSucc]
        simp only [u, Fin.lastCases_last, ZMod.val_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i' _ => ?_
        simp only [Fin.lastCases_castSucc, gen', Fin.snoc_castSucc]
        have hlt : (c' i').val < p ^ exp' i'.castSucc := by
          simpa [exp'] using ZMod.val_lt (c' i')
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    · obtain ⟨c', hc'z, hc'⟩ := D.prefix_exponent j' y
      let u : TupleGroup (fun i : Fin (t + 1) => p ^ exp' i) := fun i =>
        Fin.lastCases (0 : ZMod (p ^ exp' (Fin.last t)))
          (fun i' => ((c' i').val : ZMod (p ^ exp' i'.castSucc))) i
      refine ⟨u, ?_, ?_⟩
      · intro i hi
        refine Fin.lastCases (by simp [u]) (fun i' hi' => ?_) i hi
        simp only [u, Fin.lastCases_castSucc]
        have hle' : j' ≤ i' := Fin.castSucc_le_castSucc_iff.mp hi'
        rw [hc'z i' hle', ZMod.val_zero, Nat.cast_zero]
      · simp only [exp', Fin.snoc_castSucc, hc']
        unfold evalSpan
        rw [Fin.sum_univ_castSucc]
        simp only [u, Fin.lastCases_last, ZMod.val_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun i' _ => ?_
        simp only [Fin.lastCases_castSucc, gen', Fin.snoc_castSucc]
        have hlt : (c' i').val < p ^ exp' i'.castSucc := by
          simpa [exp'] using ZMod.val_lt (c' i')
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact ⟨hg_ord, hg_min, ⟨⟨exp', gen', hexp'_pos, hexp'_anti, hgen'_ord, heval'_inj, hprefix'⟩,
    rfl, rfl⟩⟩

/-- Empty partial decomposition (`t = 0`) of any abelian `p`-group `P`. -/
def emptyPGroupPartialDecomp {P : Type*} [AddCommGroup P] (p e : ℕ) :
    PGroupPartialDecomp (P := P) p e 0 where
  exp := Fin.elim0
  gen := Fin.elim0
  exp_pos j := Fin.elim0 j
  exp_antitone i := Fin.elim0 i
  gen_order j := Fin.elim0 j
  eval_injective _ _ _ := funext fun j => Fin.elim0 j
  prefix_exponent j := Fin.elim0 j

/-- Appending a coprime-order injective `evalSpan` block preserves injectivity of `evalSpan`
(used inductively across distinct prime-power Sylow components). -/
theorem evalSpan_append_injective {G : Type*} [AddCommGroup G]
    {k₁ k₂ M₁ M₂ : ℕ} {d₁ : Fin k₁ → ℕ} {d₂ : Fin k₂ → ℕ}
    {g₁ : Fin k₁ → G} {g₂ : Fin k₂ → G}
    [∀ j, NeZero (d₁ j)] [∀ j, NeZero (d₂ j)]
    (hcop : Nat.Coprime M₁ M₂)
    (hM₁ : ∀ j, M₁ • g₁ j = 0) (hM₂ : ∀ j, M₂ • g₂ j = 0)
    (hinj₁ : Function.Injective (evalSpan (d := d₁) g₁))
    (hinj₂ : Function.Injective (evalSpan (d := d₂) g₂)) :
    Function.Injective (evalSpan (d := Fin.append d₁ d₂) (Fin.append g₁ g₂)) := by
  have : ∀ j : Fin (k₁ + k₂), NeZero (Fin.append d₁ d₂ j) := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [Fin.append_left] using ‹∀ j, NeZero (d₁ j)› i
    · simpa [Fin.append_right] using ‹∀ j, NeZero (d₂ j)› i
  let splitL (u : TupleGroup (Fin.append d₁ d₂)) : TupleGroup d₁ :=
    fun i => ((u (Fin.castAdd k₂ i)).val : ZMod (d₁ i))
  let splitR (u : TupleGroup (Fin.append d₁ d₂)) : TupleGroup d₂ :=
    fun i => ((u (Fin.natAdd k₁ i)).val : ZMod (d₂ i))
  have hsplit : ∀ u : TupleGroup (Fin.append d₁ d₂),
      evalSpan (Fin.append g₁ g₂) u = evalSpan g₁ (splitL u) + evalSpan g₂ (splitR u) := by
    intro u
    unfold evalSpan
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (u (Fin.castAdd k₂ i)).val < d₁ i := by
        simpa [Fin.append_left] using ZMod.val_lt (u (Fin.castAdd k₂ i))
      simp only [splitL, Fin.append_left]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (u (Fin.natAdd k₁ i)).val < d₂ i := by
        simpa [Fin.append_right] using ZMod.val_lt (u (Fin.natAdd k₁ i))
      simp only [splitR, Fin.append_right]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  intro u v heq
  rw [hsplit u, hsplit v] at heq
  have hdiff : evalSpan g₁ (splitL u) - evalSpan g₁ (splitL v) =
      evalSpan g₂ (splitR v) - evalSpan g₂ (splitR u) :=
    sub_eq_sub_iff_add_eq_add.mpr (by rw [heq, add_comm])
  have hkill₁ : M₁ • (evalSpan g₁ (splitL u) - evalSpan g₁ (splitL v)) = 0 := by
    rw [smul_sub]
    have hkill : ∀ c : TupleGroup d₁, M₁ • evalSpan g₁ c = 0 := fun c => by
      unfold evalSpan; rw [nsmul_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← mul_nsmul', mul_comm, mul_nsmul', hM₁ j, smul_zero]
    rw [hkill, hkill, sub_self]
  have hkill₂ : M₂ • (evalSpan g₁ (splitL u) - evalSpan g₁ (splitL v)) = 0 := by
    rw [hdiff, smul_sub]
    have hkill : ∀ c : TupleGroup d₂, M₂ • evalSpan g₂ c = 0 := fun c => by
      unfold evalSpan; rw [nsmul_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← mul_nsmul', mul_comm, mul_nsmul', hM₂ j, smul_zero]
    rw [hkill, hkill, sub_self]
  have h0 := eq_zero_of_coprime_nsmul hcop hkill₁ hkill₂
  have hL : splitL u = splitL v := hinj₁ (sub_eq_zero.mp h0)
  have hR : splitR u = splitR v := hinj₂ (sub_eq_zero.mp (hdiff.symm.trans h0)).symm
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hi := congrArg ZMod.val (congrFun hL i)
    have hlt1 : (u (Fin.castAdd k₂ i)).val < d₁ i := by
      simpa [Fin.append_left] using ZMod.val_lt (u (Fin.castAdd k₂ i))
    have hlt2 : (v (Fin.castAdd k₂ i)).val < d₁ i := by
      simpa [Fin.append_left] using ZMod.val_lt (v (Fin.castAdd k₂ i))
    simp only [splitL] at hi
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hi
    exact ZMod.val_injective _ hi
  · have hi := congrArg ZMod.val (congrFun hR i)
    have hlt1 : (u (Fin.natAdd k₁ i)).val < d₂ i := by
      simpa [Fin.append_right] using ZMod.val_lt (u (Fin.natAdd k₁ i))
    have hlt2 : (v (Fin.natAdd k₁ i)).val < d₂ i := by
      simpa [Fin.append_right] using ZMod.val_lt (v (Fin.natAdd k₁ i))
    simp only [splitR] at hi
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hi
    exact ZMod.val_injective _ hi

/-- When `evalSpan` is injective on `TupleGroup d` and `∏ j, d j = Fintype.card G`,
`evalSpanHom` is a group isomorphism `TupleGroup d ≃+ G`. -/
noncomputable def evalSpanEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} {d : Fin k → ℕ} [∀ j, NeZero (d j)] {g : Fin k → G}
    (hord : ∀ j, d j • g j = 0)
    (hinj : Function.Injective (evalSpan (d := d) g))
    (hprod : ∏ j : Fin k, d j = Fintype.card G) :
    TupleGroup d ≃+ G :=
  AddEquiv.ofBijective (evalSpanHom g hord) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    change Fintype.card (∀ j : Fin k, ZMod (d j)) = Fintype.card G
    rw [Fintype.card_pi]
    simp_rw [ZMod.card]
    exact hprod

end Papers.arxiv_2608_07272
