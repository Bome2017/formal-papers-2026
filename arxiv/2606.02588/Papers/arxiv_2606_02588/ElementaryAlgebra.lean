module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, Byung-Hak Hwang, Hyojae Lim,
   Jihoon Hyun, Ilkyoo Choi, Yeachan Park, Jineon Baek, Hyukpyo Hong, Keewoo Lee, Jaeseong Heo,
   Hyungryul Baik, Chul-hee Lee, Kyu-Hwan Lee, "Lean-GAP: A Dataset of Formalized Graduate
   Algebra Problems", arXiv:2606.02588, https://arxiv.org/abs/2606.02588. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2606_02588.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary Group Theory and Arithmetic Exercises in Lean-GAP

Formal proofs of the elementary group-theory and number-theory exercises, together with formal
verifications of the two misformalization counterexample claims in §5.2 of Lee et al.,
*"Lean-GAP: A Dataset of Formalized Graduate Algebra Problems"* (`arXiv:2606.02588`).

## Main results

- `gl2_zmod2_not_commutative`: `GL₂(𝔽₂)` is non-abelian (§3.3, `main.tex:478-479`).
- `df_1_1_11`: Additive orders of all elements of `ℤ / 12ℤ` (§5.1.2, `main.tex:741-757`).
- `df_1_1_15_buggy_rhs_eq_prod`, `df_1_1_15_buggy_counterexample`, `df_1_1_15`: Disproof of the
  initial `foldr` formalization and proof of the corrected list-inversion formula (§5.2,
  `main.tex:789-799`).
- `df_2_3_21_buggy_counterexample`, `df_2_3_21_1`, `df_2_3_21_order`: Counterexample at
  `(p, n) = (3, 1)` to the `0 < n` formalization, corrected binomial congruences for `2 ≤ n`, and
  exact multiplicative order `p ^ (n - 1)` of `1 + p` in `(ℤ / p^n ℤ)ˣ` (§5.2, `main.tex:801-813`).
- `lagrange_theorem`, `df_3_2_16_of_lagrange`, `df_3_2_16`: Lagrange's theorem and Fermat's little
  theorem both via Lagrange's theorem and unconditionally (Appendix A.4, `main.tex:1072-1086`).
- `df_4_4_5`: `Aut(D₄) ≃* D₄`, proved via conjugation of `D₄ ◁ D₈` (Appendix A.4,
  `main.tex:1088-1095`).
-/

namespace Papers.arxiv_2606_02588

public section

/-! ### §3.3: Non-commutativity of `GL₂(𝔽₂)` -/

/-- `GL₂(𝔽₂)` is non-abelian (§3.3, `main.tex:478-479`). -/
theorem gl2_zmod2_not_commutative :
    ¬ ∀ a b : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2), a * b = b * a := by
  intro hcomm
  let matA : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => 0 | 1, 1 => 1
  let matB : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => 1
      | 1, 0 => 1 | 1, 1 => 0
  have hAA : matA * matA = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hBB : matB * matB = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let a : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨matA, matA, hAA, hAA⟩
  let b : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨matB, matB, hBB, hBB⟩
  have h := congr_arg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦
      (g.val : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0)
    (hcomm a b)
  change (matA * matB) 0 0 = (matB * matA) 0 0 at h
  have hne : (matA * matB) 0 0 ≠ (matB * matA) 0 0 := by decide
  exact hne h

/-! ### §5.1.2: Dummit–Foote Exercise 1.1.11 -/

private lemma addOrderOf_zmod12_eq (i : ZMod 12) :
    addOrderOf i = df1111Ans i := by
  have hformula : addOrderOf i = 12 / Nat.gcd 12 i.val := by
    have h := ZMod.addOrderOf_coe (n := 12) i.val (by decide)
    rwa [ZMod.natCast_zmod_val] at h
  rw [hformula]
  fin_cases i <;> decide

/-- Dummit–Foote Exercise 1.1.11 (`DF_1_1_11`, §5.1.2, `main.tex:757`): the additive order of every
element `i ∈ ℤ / 12ℤ` equals `df1111Ans i`. -/
theorem df_1_1_11 : ∀ i : ZMod 12, addOrderOf i = df1111Ans i :=
  addOrderOf_zmod12_eq

/-- Expanded explicit orders for the first three elements of `ℤ / 12ℤ` shown in §5.1.2
(`main.tex:741-745`). -/
theorem df_1_1_11_explicit :
    addOrderOf (0 : ZMod 12) = 1 ∧
    addOrderOf (1 : ZMod 12) = 12 ∧
    addOrderOf (2 : ZMod 12) = 6 :=
  ⟨df_1_1_11 0, df_1_1_11 1, df_1_1_11 2⟩

/-! ### §5.2: Dummit–Foote Exercise 1.1.15 (buggy vs. corrected formalization) -/

private lemma foldl_mul_eq_mul_prod {G : Type*} [Monoid G] (a : G) (l : List G) :
    l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.prod_cons, ih, mul_assoc]

private lemma foldr_mul_eq_prod {G : Type*} [Monoid G] (l : List G) :
    l.foldr (· * ·) 1 = l.prod := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.prod_cons, ih]

/-- Verification of the §5.2 observation (`main.tex:795`) that the right-hand side of the initial
formalization of Exercise 1.1.15 evaluates to `a₁⁻¹ * a₂⁻¹ * ⋯ * aₙ⁻¹`. -/
theorem df_1_1_15_buggy_rhs_eq_prod {G : Type*} [Group G] (l : List G) :
    (l.map (·⁻¹)).foldr (· * ·) 1 = (l.map (·⁻¹)).prod :=
  foldr_mul_eq_prod (l.map (·⁻¹))

/-- Disproof of the initial `foldr` formalization of Dummit–Foote Exercise 1.1.15
(§5.2, `main.tex:792-795`), witnessed by two non-commuting transpositions in `S₃`. -/
theorem df_1_1_15_buggy_counterexample :
    ¬ ∀ (G : Type) [Group G] (l : List G),
      (l.foldl (· * ·) 1)⁻¹ = (l.map (·⁻¹)).foldr (· * ·) 1 := by
  intro hall
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h := hall (Equiv.Perm (Fin 3)) [a, b]
  have hval := congr_arg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
  have hne : (([a, b].foldl (· * ·) 1)⁻¹ : Equiv.Perm (Fin 3)) 0 ≠
      (([a, b].map (·⁻¹)).foldr (· * ·) 1 : Equiv.Perm (Fin 3)) 0 := by
    decide
  exact hne hval

/-- Dummit–Foote Exercise 1.1.15 (`DF_1_1_15`, §5.2, `main.tex:797-799`): the corrected
list-inversion identity `(a₁ a₂ ⋯ aₙ)⁻¹ = aₙ⁻¹ ⋯ a₂⁻¹ a₁⁻¹` in any group `G`. -/
theorem df_1_1_15 {G : Type*} [Group G] (l : List G) :
    (l.foldl (· * ·) 1)⁻¹ = (l.reverse.map (·⁻¹)).foldl (· * ·) 1 := by
  rw [foldl_mul_eq_mul_prod, one_mul, foldl_mul_eq_mul_prod, one_mul]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, mul_inv_rev, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]

/-! ### §5.2: Dummit–Foote Exercise 2.3.21 (counterexample, repair, and exact order) -/

/-- Disproof of the initial `0 < n` formalization of Dummit–Foote Exercise 2.3.21
(§5.2, `main.tex:809-813`) via the paper's exact counterexample `(p, n) = (3, 1)`. -/
theorem df_2_3_21_buggy_counterexample :
    ¬ ∀ {p n : ℕ}, p.Prime → Odd p → 0 < n →
      ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 1)) ≡ 1 [ZMOD (p ^ n : ℕ)] ∧
      ¬ ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 2)) ≡ 1 [ZMOD (p ^ n : ℕ)] := by
  intro hall
  have h := hall (p := 3) (n := 1) (by decide) ⟨1, by decide⟩ (by decide)
  apply h.2
  decide

private lemma prime_dvd_choose_two_of_odd {p : ℕ} (hodd : Odd p) :
    p ∣ p.choose 2 := by
  rcases hodd with ⟨m, rfl⟩
  have hchoose : (2 * m + 1).choose 2 = (2 * m + 1) * m := by
    rw [Nat.choose_two_right]
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  exact ⟨m, hchoose⟩

private lemma one_add_prime_pow_prime_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ k : ℕ, ∃ c : ℕ, ¬ p ∣ c ∧ (1 + p) ^ (p ^ k) = 1 + c * p ^ (k + 1)
  | 0 => ⟨1, by simpa using hp.not_dvd_one, by simp⟩
  | k + 1 => by
    rcases one_add_prime_pow_prime_pow hp hodd k with ⟨c, hndvd, hk⟩
    have hpow : (1 + p) ^ (p ^ (k + 1)) = (1 + c * p ^ (k + 1)) ^ p := by
      conv_lhs => rw [pow_succ, pow_mul, hk]
    rw [hpow, add_comm 1 (c * p ^ (k + 1)), add_pow]
    simp only [Nat.cast_id]
    have h2le : 2 ≤ p := hp.two_le
    have hsum_split :
        ∑ m ∈ Finset.range (p + 1), (c * p ^ (k + 1)) ^ m * 1 ^ (p - m) * p.choose m =
          1 + c * p ^ (k + 2) +
            ∑ m ∈ Finset.Ico 2 (p + 1), (c * p ^ (k + 1)) ^ m * p.choose m := by
      have hrange : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Ico 2 (p + 1))) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one,
        Nat.choose_one_right]
      have h1 : c * p ^ (k + 1) * p = c * p ^ (k + 2) := by
        rw [pow_succ]; ring
      rw [h1, add_assoc]
    rw [hsum_split]
    have hdvd_tail : p ^ (k + 3) ∣
        ∑ m ∈ Finset.Ico 2 (p + 1), (c * p ^ (k + 1)) ^ m * p.choose m := by
      refine Finset.dvd_sum fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      rw [mul_pow, ← pow_mul]
      by_cases hm2 : m = 2
      · subst hm2
        rcases prime_dvd_choose_two_of_odd hodd with ⟨q, hq⟩
        rw [hq]
        have hexp : k + 3 ≤ (k + 1) * 2 + 1 := by omega
        have hd : p ^ (k + 3) ∣ p ^ ((k + 1) * 2 + 1) := Nat.pow_dvd_pow p hexp
        refine dvd_trans hd ?_
        refine ⟨c ^ 2 * q, ?_⟩
        rw [pow_succ]; ring
      · have hm3 : 3 ≤ m := by omega
        have hexp : k + 3 ≤ (k + 1) * m := by nlinarith
        have hd : p ^ (k + 3) ∣ p ^ ((k + 1) * m) := Nat.pow_dvd_pow p hexp
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    rcases hdvd_tail with ⟨d, hd⟩
    refine ⟨c + d * p, ?_, ?_⟩
    · intro hdvd
      have hdvd_dp : p ∣ d * p := dvd_mul_left p d
      exact hndvd ((Nat.dvd_add_left hdvd_dp).mp hdvd)
    · rw [hd]
      have hpk3 : p ^ (k + 3) = p * p ^ (k + 2) := by rw [pow_succ]; ring
      rw [hpk3]
      ring

/-- Dummit–Foote Exercise 2.3.21 (`DF_2_3_21_1`, §5.2, `main.tex:803-813`), corrected with the
necessary hypothesis `2 ≤ n`: for any odd prime `p` and `n ≥ 2`,
`(1 + p) ^ (p ^ (n - 1)) ≡ 1 [ZMOD p ^ n]` and `(1 + p) ^ (p ^ (n - 2)) ≢ 1 [ZMOD p ^ n]`. -/
theorem df_2_3_21_1 {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 2 ≤ n) :
    ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 1)) ≡ 1 [ZMOD (p ^ n : ℕ)] ∧
    ¬ ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 2)) ≡ 1 [ZMOD (p ^ n : ℕ)] := by
  constructor
  · rcases one_add_prime_pow_prime_pow hp hodd (n - 1) with ⟨c, _, hc⟩
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at hc
    rw [Int.modEq_iff_dvd]
    refine ⟨-(c : ℤ), ?_⟩
    have hcz : ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 1)) = 1 + (c : ℤ) * ((p ^ n : ℕ) : ℤ) := by
      exact_mod_cast hc
    linarith
  · rcases one_add_prime_pow_prime_pow hp hodd (n - 2) with ⟨c, hndvd, hc⟩
    have hn2 : n - 2 + 1 = n - 1 := by omega
    rw [hn2] at hc
    intro hmod
    rw [Int.modEq_iff_dvd] at hmod
    have hcz : ((1 + p : ℕ) : ℤ) ^ (p ^ (n - 2)) = 1 + (c : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast hc
    rw [hcz] at hmod
    have hdvd_z : ((p ^ n : ℕ) : ℤ) ∣ (c : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by
      have hneg : ((p ^ n : ℕ) : ℤ) ∣ -(1 - (1 + (c : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ))) :=
        dvd_neg.mpr hmod
      simpa using hneg
    have hdvd_n : p ^ n ∣ c * p ^ (n - 1) := by exact_mod_cast hdvd_z
    have hpn : p ^ n = p * p ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hpn] at hdvd_n
    have hpos : 0 < p ^ (n - 1) := pow_pos hp.pos _
    have hpc : p ∣ c := (Nat.mul_dvd_mul_iff_right hpos).mp hdvd_n
    exact hndvd hpc

/-- Full conclusion of Dummit–Foote Exercise 2.3.21 (§5.2, `main.tex:803`): for any odd prime `p`
and `n ≥ 1`, `1 + p` is a unit of `(ℤ / p^n ℤ)ˣ` of exact multiplicative order `p ^ (n - 1)`. -/
theorem df_2_3_21_order {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hn : 1 ≤ n) :
    ∃ u : (ZMod (p ^ n))ˣ, (u : ZMod (p ^ n)) = 1 + (p : ZMod (p ^ n)) ∧
      orderOf u = p ^ (n - 1) := by
  have hcop : Nat.Coprime (1 + p) (p ^ n) := by
    refine Nat.Coprime.pow_right n ?_
    simp [add_comm]
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let u : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime (1 + p) hcop
  have hu_val : (u : ZMod (p ^ n)) = 1 + (p : ZMod (p ^ n)) := by
    simp [u, ZMod.coe_unitOfCoprime]
  refine ⟨u, hu_val, ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have hu1 : u = 1 := by
      apply Units.ext
      rw [hu_val, Units.val_one]
      have hp0 : (p : ZMod (p ^ 1)) = 0 := by
        rw [pow_one]
        exact ZMod.natCast_self p
      rw [hp0, add_zero]
    simp [hu1]
  · have hn2 : 2 ≤ n := by omega
    have hcong := df_2_3_21_1 hp hodd hn2
    have hcast_eq (k : ℕ) :
        ((u ^ k : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = ((1 + p : ℕ) : ZMod (p ^ n)) ^ k := by
      rw [Units.val_pow_eq_pow_val, hu_val]
      push_cast
      rfl
    have hpow1 : u ^ (p ^ (n - 1)) = 1 := by
      apply Units.ext
      rw [hcast_eq, Units.val_one]
      have hzm : ((((1 + p : ℕ) : ℤ) ^ (p ^ (n - 1)) : ℤ) : ZMod (p ^ n)) =
          ((1 : ℤ) : ZMod (p ^ n)) :=
        (ZMod.intCast_eq_intCast_iff _ 1 (p ^ n)).mpr hcong.1
      simpa using hzm
    have hpow0 : u ^ (p ^ (n - 2)) ≠ 1 := by
      intro hEq
      have hval := congr_arg Units.val hEq
      rw [hcast_eq, Units.val_one] at hval
      have hzm : ((((1 + p : ℕ) : ℤ) ^ (p ^ (n - 2)) : ℤ) : ZMod (p ^ n)) =
          ((1 : ℤ) : ZMod (p ^ n)) := by
        push_cast
        simpa using hval
      exact hcong.2 ((ZMod.intCast_eq_intCast_iff _ 1 (p ^ n)).mp hzm)
    have hsucc : n - 2 + 1 = n - 1 := by omega
    have : Fact p.Prime := ⟨hp⟩
    rw [← hsucc] at hpow1 ⊢
    exact orderOf_eq_prime_pow hpow0 hpow1

/-! ### Appendix A.4: Dummit–Foote Exercise 3.2.16 (Lagrange and Fermat's Little Theorem) -/

/-- Universe-polymorphic proof of Lagrange's theorem `df3216Lagrange`
(Appendix A.4, `main.tex:1079-1080`). -/
theorem lagrange_theorem.{u} : df3216Lagrange.{u} :=
  fun _ _ _ H ↦ Subgroup.card_subgroup_dvd_card H

/-- Dummit–Foote Exercise 3.2.16 (`DF_3_2_16'`, Appendix A.4, `main.tex:1082-1086`): Fermat's
little theorem proved from Lagrange's theorem applied to `(ℤ / pℤ)ˣ`. -/
theorem df_3_2_16_of_lagrange.{u} (h : df3216Lagrange.{u}) {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ^ p ≡ a [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, zero_pow hp.ne_zero]
  · have hunit : IsUnit (a : ZMod p) := Ne.isUnit ha
    let u : (ZMod p)ˣ := hunit.unit
    let g : ULift.{u} (ZMod p)ˣ := ULift.up u
    have hdvd : Nat.card (Subgroup.zpowers g) ∣ Nat.card (ULift.{u} (ZMod p)ˣ) :=
      h (ULift.{u} (ZMod p)ˣ) (Subgroup.zpowers g)
    have hcard_zpow : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
    have hcard_ulift : Nat.card (ULift.{u} (ZMod p)ˣ) = p - 1 := by
      rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, ZMod.card_units]
    rw [hcard_zpow, hcard_ulift] at hdvd
    have hg_pow : g ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have hu_pow : u ^ (p - 1) = 1 := congr_arg ULift.down hg_pow
    have hval : (a : ZMod p) ^ (p - 1) = 1 := by
      have := congr_arg Units.val hu_pow
      simpa [u, hunit.unit_spec] using this
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    calc
      (a : ZMod p) ^ p = (a : ZMod p) ^ (p - 1 + 1) := by rw [hp1]
      _ = (a : ZMod p) ^ (p - 1) * (a : ZMod p) := pow_succ _ _
      _ = (a : ZMod p) := by rw [hval, one_mul]

/-- Dummit–Foote Exercise 3.2.16 (`DF_3_2_16`, Appendix A.4, `main.tex:1074-1075`): Fermat's little
theorem `a ^ p ≡ a [ZMOD p]`. -/
theorem df_3_2_16 {p : ℕ} (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] :=
  df_3_2_16_of_lagrange.{0} lagrange_theorem.{0} hp a

/-! ### Appendix A.4: Dummit–Foote Exercise 4.4.5 (`Aut(D₄) ≃* D₄`) -/

/-- Embedding `D₄ ↪ D₈` realizing `D₄` as a normal subgroup of index 2 in `D₈`
(Appendix A.4, `main.tex:1089`). -/
private def d4ToD8 : DihedralGroup 4 →* DihedralGroup 8 where
  toFun
    | .r i => .r (2 * (i.val : ZMod 8))
    | .sr i => .sr (2 * (i.val : ZMod 8))
  map_one' := by decide
  map_mul' := by
    intro x y
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

/-- Left inverse / retraction from the even subgroup of `D₈` back to `D₄`. -/
private def d8ToD4Even : DihedralGroup 8 → DihedralGroup 4
  | .r i => .r ((i.val / 2 : ℕ) : ZMod 4)
  | .sr i => .sr ((i.val / 2 : ℕ) : ZMod 4)

private lemma d8ToD4Even_d4ToD8 (x : DihedralGroup 4) : d8ToD4Even (d4ToD8 x) = x := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma d4ToD8_conj_closed (g : DihedralGroup 8) (x : DihedralGroup 4) :
    d4ToD8 (d8ToD4Even (g * d4ToD8 x * g⁻¹)) = g * d4ToD8 x * g⁻¹ := by
  rcases g with a | a <;> rcases x with b | b <;> fin_cases a <;> fin_cases b <;> decide

private lemma d4ToD8_injective : Function.Injective d4ToD8 :=
  Function.LeftInverse.injective d8ToD4Even_d4ToD8

/-- Conjugation homomorphism `D₈ →* Aut(D₄)` induced by `D₄ ◁ D₈` (`main.tex:1089`). -/
private def conjD8ToAutD4 : DihedralGroup 8 →* MulAut (DihedralGroup 4) where
  toFun g :=
    { toFun := fun x ↦ d8ToD4Even (g * d4ToD8 x * g⁻¹)
      invFun := fun x ↦ d8ToD4Even (g⁻¹ * d4ToD8 x * g)
      left_inv := fun x ↦ by
        dsimp only
        rw [d4ToD8_conj_closed]
        have h : g⁻¹ * (g * d4ToD8 x * g⁻¹) * g = d4ToD8 x := by
          simp [mul_assoc]
        rw [h, d8ToD4Even_d4ToD8]
      right_inv := fun x ↦ by
        dsimp only
        have h' : d4ToD8 (d8ToD4Even (g⁻¹ * d4ToD8 x * g)) = g⁻¹ * d4ToD8 x * g := by
          simpa using d4ToD8_conj_closed g⁻¹ x
        rw [h']
        have h : g * (g⁻¹ * d4ToD8 x * g) * g⁻¹ = d4ToD8 x := by
          simp [mul_assoc]
        rw [h, d8ToD4Even_d4ToD8]
      map_mul' := fun x y ↦ by
        apply d4ToD8_injective
        rw [d4ToD8_conj_closed, map_mul, map_mul, d4ToD8_conj_closed, d4ToD8_conj_closed]
        simp [mul_assoc] }
  map_one' := by
    ext x
    simp [d8ToD4Even_d4ToD8]
  map_mul' g h := by
    ext x
    apply d4ToD8_injective
    change d4ToD8 (d8ToD4Even ((g * h) * d4ToD8 x * (g * h)⁻¹)) =
      d4ToD8 (d8ToD4Even (g * d4ToD8 (d8ToD4Even (h * d4ToD8 x * h⁻¹)) * g⁻¹))
    rw [d4ToD8_conj_closed, d4ToD8_conj_closed, d4ToD8_conj_closed]
    simp [mul_assoc]

/-- Homomorphism `D₄ →* Aut(D₄)` obtained by descending `conjD8ToAutD4` modulo `Z(D₈) = ⟨r⁴⟩`. -/
private def d4ToAutD4 : DihedralGroup 4 →* MulAut (DihedralGroup 4) where
  toFun
    | .r i => conjD8ToAutD4 (.r (i.val : ZMod 8))
    | .sr i => conjD8ToAutD4 (.sr (i.val : ZMod 8))
  map_one' := by
    ext x
    rcases x with i | i <;> fin_cases i <;> decide
  map_mul' a b := by
    ext x
    rcases a with i | i <;> rcases b with j | j <;> rcases x with k | k <;>
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma d4ToAutD4_injective : Function.Injective d4ToAutD4 := by
  intro a b hab
  have h1 : d4ToAutD4 a (.r 1) = d4ToAutD4 b (.r 1) := congr_arg (fun f ↦ f (.r 1)) hab
  have h2 : d4ToAutD4 a (.sr 0) = d4ToAutD4 b (.sr 0) := congr_arg (fun f ↦ f (.sr 0)) hab
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; revert h1 h2; decide)

private lemma mulAut_d4_eq_of_generators (f g : MulAut (DihedralGroup 4))
    (hr : f (.r 1) = g (.r 1)) (hsr : f (.sr 0) = g (.sr 0)) : f = g := by
  ext x
  have hrk (k : ℕ) : f (.r (k : ZMod 4)) = g (.r (k : ZMod 4)) := by
    induction k with
    | zero =>
      change f 1 = g 1
      simp
    | succ k ih =>
      have hmul : DihedralGroup.r ((k + 1 : ℕ) : ZMod 4) =
          DihedralGroup.r (k : ZMod 4) * DihedralGroup.r 1 := by
        simp [DihedralGroup.r_mul_r]
      rw [hmul, map_mul, map_mul, ih, hr]
  rcases x with i | i
  · have hi : (i.val : ZMod 4) = i := ZMod.natCast_zmod_val i
    rw [← hi]
    exact hrk i.val
  · have hmul : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by
      simp [DihedralGroup.sr_mul_r]
    rw [hmul, map_mul, map_mul, hsr]
    have hi : (i.val : ZMod 4) = i := ZMod.natCast_zmod_val i
    rw [← hi, hrk i.val]

private lemma d4_sq_ne_one_imp (y : DihedralGroup 4) (hy : y ^ 2 ≠ 1) :
    y = .r 1 ∨ y = .r 3 := by
  rcases y with i | i <;> fin_cases i <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd (by decide) hy

private lemma d4ToAutD4_surjective : Function.Surjective d4ToAutD4 := by
  intro f
  have hsq_ne : (f (.r 1)) ^ 2 ≠ 1 := by
    intro hsq
    rw [← map_pow] at hsq
    have h1 : (DihedralGroup.r (1 : ZMod 4)) ^ 2 = 1 :=
      f.injective (by simpa using hsq)
    exact absurd h1 (by decide)
  have hr_cases : f (.r 1) = .r 1 ∨ f (.r 1) = .r 3 := d4_sq_ne_one_imp _ hsq_ne
  have hsr_not_r : ∀ j : ZMod 4, f (.sr 0) ≠ .r j := by
    intro j hj
    have hcomm : f (.r 1) * f (.sr 0) = f (.sr 0) * f (.r 1) := by
      rcases hr_cases with hr1 | hr3
      · rw [hr1, hj, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
      · rw [hr3, hj, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
    rw [← map_mul, ← map_mul] at hcomm
    have hne : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * DihedralGroup.r 1 := by decide
    exact hne (f.injective hcomm)
  have hsr_cases : ∃ j : ZMod 4, f (.sr 0) = .sr j := by
    rcases h : f (.sr 0) with j | j
    · exact absurd h (hsr_not_r j)
    · exact ⟨j, rfl⟩
  rcases hsr_cases with ⟨j, hj⟩
  rcases hr_cases with hr1 | hr3
  · refine ⟨.r (-j), mulAut_d4_eq_of_generators _ _ ?_ ?_⟩
    · rw [hr1]; fin_cases j <;> decide
    · rw [hj]; fin_cases j <;> decide
  · refine ⟨.sr j, mulAut_d4_eq_of_generators _ _ ?_ ?_⟩
    · rw [hr3]; fin_cases j <;> decide
    · rw [hj]; fin_cases j <;> decide

/-- Dummit–Foote Exercise 4.4.5 (`DF_4_4_5`, Appendix A.4, `main.tex:1093-1094`): the automorphism
group of the dihedral group `D₄` of order 8 is isomorphic to `D₄`. -/
theorem df_4_4_5 : Nonempty (MulAut (DihedralGroup 4) ≃* DihedralGroup 4) :=
  ⟨(MulEquiv.ofBijective d4ToAutD4 ⟨d4ToAutD4_injective, d4ToAutD4_surjective⟩).symm⟩

end

end Papers.arxiv_2606_02588
