module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_08799.Congruences

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-Power Base Partitions for Conjugate `(m, q)`-ary Partitions

This file formalizes Theorem 6.1 of Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`), establishing exact partition counts
(`2`, `1`, or `0`) for `ConjAryPartition (w ^ a) (w ^ b)` when `n ≡ -1 [ZMOD w]`.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.two_le_pow_of_pos`: positivity bound `2 ≤ w ^ a`
  for `2 ≤ w` and `1 ≤ a`.
- `Papers.arxiv_2609_08799.ConjAryPartition.commonPower_count_two`,
  `Papers.arxiv_2609_08799.ConjAryPartition.commonPower_count_one`,
  `Papers.arxiv_2609_08799.ConjAryPartition.commonPower_count_zero`,
  `Papers.arxiv_2609_08799.ConjAryPartition.commonPower_card`: exact partition counts (`2`, `1`,
  or `0`) for `ConjAryPartition (w ^ a) (w ^ b)` when `n ≡ -1 [ZMOD w]` (Theorem 6.1).

## Source correspondence

- Theorem 6.1 (`\label{commonpowerthm}`, lines 1004–1023): `commonPower_count_two`,
  `commonPower_count_one`, `commonPower_count_zero`, `commonPower_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section CommonPower

/-- If `2 ≤ w` and `1 ≤ a`, then `2 ≤ w ^ a`. -/
theorem two_le_pow_of_pos {w a : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) : 2 ≤ w ^ a :=
  le_trans hw (Nat.le_self_pow (by omega) w)

private lemma pow_add_pow_eq_of_le {w A₁ B₁ A₂ B₂ : ℕ} (hw : 2 ≤ w)
    (h1 : A₁ ≤ B₁) (h2 : A₂ ≤ B₂) (h : w ^ A₁ + w ^ B₁ = w ^ A₂ + w ^ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  have hnotlt : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ ≤ b₁ → a₂ ≤ b₂ →
      w ^ a₁ + w ^ b₁ = w ^ a₂ + w ^ b₂ → ¬ (a₁ < a₂) := by
    intro a₁ b₁ a₂ b₂ hab₁ hab₂ heq hlt
    rcases eq_or_lt_of_le hab₁ with rfl | hlt1
    · have hwa1 : 1 ≤ w ^ a₁ := Nat.one_le_pow _ _ (by omega)
      have hla : w ^ (a₁ + 1) ≤ w ^ a₂ := Nat.pow_le_pow_right (by omega) hlt
      have hlb : w ^ (a₁ + 1) ≤ w ^ b₂ := Nat.pow_le_pow_right (by omega) (lt_of_lt_of_le hlt hab₂)
      have h2le : 2 * w ^ (a₁ + 1) ≤ 2 * w ^ a₁ := by omega
      rw [pow_succ'] at h2le
      nlinarith
    · have hd1 : w ^ (a₁ + 1) ∣ w ^ b₁ := Nat.pow_dvd_pow w hlt1
      have hd2 : w ^ (a₁ + 1) ∣ w ^ a₂ := Nat.pow_dvd_pow w hlt
      have hd3 : w ^ (a₁ + 1) ∣ w ^ b₂ := Nat.pow_dvd_pow w (lt_of_lt_of_le hlt hab₂)
      have hda : w ^ (a₁ + 1) ∣ w ^ a₁ := by
        have hsum : w ^ (a₁ + 1) ∣ w ^ a₁ + w ^ b₁ := heq ▸ dvd_add hd2 hd3
        exact (Nat.dvd_add_left hd1).mp hsum
      have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) hda
      have hltp : w ^ a₁ < w ^ (a₁ + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega
  have hA : A₁ = A₂ := by
    rcases lt_trichotomy A₁ A₂ with hlt | heq | hgt
    · exact False.elim (hnotlt h1 h2 h hlt)
    · exact heq
    · exact False.elim (hnotlt h2 h1 h.symm hgt)
  subst hA
  have hB : w ^ B₁ = w ^ B₂ := by omega
  exact ⟨rfl, Nat.pow_right_injective (by omega : 1 < w) hB⟩

private lemma pow_add_pow_eq_iff_pair {w A₁ B₁ A₂ B₂ : ℕ} (hw : 2 ≤ w) :
    w ^ A₁ + w ^ B₁ = w ^ A₂ + w ^ B₂ ↔
      (A₁ = A₂ ∧ B₁ = B₂) ∨ (A₁ = B₂ ∧ B₁ = A₂) := by
  constructor
  · intro h
    rcases le_total A₁ B₁ with h1 | h1 <;> rcases le_total A₂ B₂ with h2 | h2
    · exact Or.inl (pow_add_pow_eq_of_le hw h1 h2 h)
    · rw [add_comm (w ^ A₂)] at h
      have p := pow_add_pow_eq_of_le hw h1 h2 h
      exact Or.inr ⟨p.1, p.2⟩
    · rw [add_comm (w ^ A₁)] at h
      have p := pow_add_pow_eq_of_le hw h1 h2 h
      exact Or.inr ⟨p.2, p.1⟩
    · rw [add_comm (w ^ A₁), add_comm (w ^ A₂)] at h
      have p := pow_add_pow_eq_of_le hw h1 h2 h
      exact Or.inl ⟨p.2, p.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma not_dvd_of_modEq_neg_one {w n : ℕ} (hw : 2 ≤ w)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) : ¬ (w ∣ n) := by
  intro hdvd
  rw [Int.modEq_iff_dvd] at hn
  have hwn : (w : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have hw1 : (w : ℤ) ∣ 1 := by
    have : (-1 - (n : ℤ)) + (n : ℤ) = -1 := by ring
    exact dvd_neg.mp (this ▸ dvd_add hn hwn)
  have hle : (w : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hw1
  omega

private lemma commonPower_partition_form {w a b n : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) {μ : ConjAryPartition (w ^ a) (w ^ b)}
    (hsz : μ.size = n) :
    ∃ s t : ℕ,
      μ = applyRM (two_le_pow_of_pos hw ha) (two_le_pow_of_pos hw hb)
        (List.replicate s .M ++ List.replicate t .R) (trivial (w ^ a) (w ^ b)) ∧
      n = w ^ (a * s) + w ^ (b * t) - 1 := by
  have hm := two_le_pow_of_pos hw ha
  have hq := two_le_pow_of_pos hw hb
  have hndvd := not_dvd_of_modEq_neg_one hw hn
  rcases size_modEq_mul_or_genSeq_replicate hm hq μ with hmod | ⟨s, t, hseq, hst⟩
  · exfalso
    have hwa : w ∣ w ^ a := dvd_pow_self w (by omega)
    have hwb : w ∣ w ^ b := dvd_pow_self w (by omega)
    have hwd : w ∣ Nat.gcd (w ^ a * (w ^ a - 1)) (w ^ b * (w ^ b - 1)) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_left hwa _) (dvd_mul_of_dvd_left hwb _)
    have hmod_w : μ.size ≡ 0 [MOD w] :=
      (hmod.of_dvd hwd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hwa _))
    exact hndvd (hsz ▸ Nat.modEq_zero_iff_dvd.mp hmod_w)
  · have hμ : μ = applyRM hm hq (List.replicate s .M ++ List.replicate t .R)
        (trivial (w ^ a) (w ^ b)) := by
      rw [← applyRM_genSeq hm hq μ, hseq]
    rw [hsz, ← pow_mul, ← pow_mul] at hst
    rcases s with _ | s
    · rcases t with _ | t
      · exact ⟨0, 0, hμ, hst⟩
      · exfalso
        have h1 : 1 ≤ w ^ (b * (t + 1)) := Nat.one_le_pow _ _ (by omega)
        have hn_eq : n = w ^ (b * (t + 1)) := by rw [hst, mul_zero, pow_zero]; omega
        exact hndvd (hn_eq ▸ dvd_pow_self w (by positivity))
    · rcases t with _ | t
      · exfalso
        have h1 : 1 ≤ w ^ (a * (s + 1)) := Nat.one_le_pow _ _ (by omega)
        have hn_eq : n = w ^ (a * (s + 1)) := by rw [hst, mul_zero, pow_zero]; omega
        exact hndvd (hn_eq ▸ dvd_pow_self w (by positivity))
      · exact ⟨s + 1, t + 1, hμ, hst⟩

private lemma commonPower_eq_iff {w a b s₁ t₁ s₂ t₂ : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    w ^ (a * s₁) + w ^ (b * t₁) - 1 = w ^ (a * s₂) + w ^ (b * t₂) - 1 ↔
      (s₁ = s₂ ∧ t₁ = t₂) ∨ (a * s₂ = b * t₁ ∧ b * t₂ = a * s₁) := by
  have h1 : 1 ≤ w ^ (a * s₁) + w ^ (b * t₁) :=
    le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
  have h2 : 1 ≤ w ^ (a * s₂) + w ^ (b * t₂) :=
    le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
  have hsub : w ^ (a * s₁) + w ^ (b * t₁) - 1 = w ^ (a * s₂) + w ^ (b * t₂) - 1 ↔
      w ^ (a * s₁) + w ^ (b * t₁) = w ^ (a * s₂) + w ^ (b * t₂) := by omega
  rw [hsub, pow_add_pow_eq_iff_pair hw]
  constructor
  · rintro (⟨hA, hB⟩ | ⟨hA, hB⟩)
    · exact Or.inl ⟨Nat.eq_of_mul_eq_mul_left (by omega) hA,
        Nat.eq_of_mul_eq_mul_left (by omega) hB⟩
    · exact Or.inr ⟨hB.symm, hA.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

/-- Theorem 6.1 (Case 1): when `n ≡ -1 [ZMOD w]` and `n = w ^ (a * s) + w ^ (b * t) - 1` with
`b ∣ a * s`, `a ∣ b * t`, and `a * s ≠ b * t`, there are exactly `2` conjugate `(w^a, w^b)`-ary
partitions of `n`, generated by `M^s R^t` and `M^(b * t / a) R^(a * s / b)`. -/
theorem commonPower_count_two {w a b n s t : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) (hform : n = w ^ (a * s) + w ^ (b * t) - 1)
    (hdvd1 : b ∣ a * s) (hdvd2 : a ∣ b * t) (hne : a * s ≠ b * t) :
    let hm := two_le_pow_of_pos hw ha
    let hq := two_le_pow_of_pos hw hb
    let μ₁ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial (w ^ a) (w ^ b))
    let μ₂ := applyRM hm hq (List.replicate (b * t / a) .M ++ List.replicate (a * s / b) .R)
      (trivial (w ^ a) (w ^ b))
    μ₁ ≠ μ₂ ∧ μ₁.size = n ∧ μ₂.size = n ∧
      (∀ ν : ConjAryPartition (w ^ a) (w ^ b), ν.size = n → ν = μ₁ ∨ ν = μ₂) ∧
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 2 := by
  dsimp only
  set hm := two_le_pow_of_pos hw ha
  set hq := two_le_pow_of_pos hw hb
  set μ₁ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial (w ^ a) (w ^ b))
  set μ₂ := applyRM hm hq (List.replicate (b * t / a) .M ++ List.replicate (a * s / b) .R)
    (trivial (w ^ a) (w ^ b))
  have has : a * (b * t / a) = b * t := Nat.mul_div_cancel' hdvd2
  have hbt : b * (a * s / b) = a * s := Nat.mul_div_cancel' hdvd1
  have hdiff : μ₁ ≠ μ₂ := by
    intro heq
    have hseq := applyRM_trivial_inj hm hq heq
    have hcnt := congrArg (List.count RMOp.M) hseq
    rw [List.count_append, List.count_append,
      show (List.replicate s RMOp.M).count .M = s by rw [List.count_replicate]; rfl,
      show (List.replicate t RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl,
      show (List.replicate (b * t / a) RMOp.M).count .M = b * t / a by
        rw [List.count_replicate]; rfl,
      show (List.replicate (a * s / b) RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl,
      add_zero, add_zero] at hcnt
    exact hne (by rw [← has, ← hcnt])
  have hsz1 : μ₁.size = n := by
    rw [hform, applyRM_M_pow_R_pow_size hm hq, ← pow_mul, ← pow_mul]
  have hsz2 : μ₂.size = n := by
    rw [hform, applyRM_M_pow_R_pow_size hm hq, ← pow_mul, ← pow_mul, has, hbt, add_comm]
  have hall : ∀ ν : ConjAryPartition (w ^ a) (w ^ b), ν.size = n → ν = μ₁ ∨ ν = μ₂ := by
    intro ν hν
    obtain ⟨s', t', hν_eq, hform'⟩ := commonPower_partition_form hw ha hb hn hν
    have heq_pow : w ^ (a * s) + w ^ (b * t) - 1 = w ^ (a * s') + w ^ (b * t') - 1 :=
      hform.symm.trans hform'
    rw [commonPower_eq_iff hw ha hb] at heq_pow
    rcases heq_pow with ⟨rfl, rfl⟩ | ⟨hA, hB⟩
    · exact Or.inl hν_eq
    · have hs' : s' = b * t / a := by
        calc
          s' = a * s' / a := (Nat.mul_div_cancel_left s' (by omega)).symm
          _ = b * t / a := by rw [hA]
      have ht' : t' = a * s / b := by
        calc
          t' = b * t' / b := (Nat.mul_div_cancel_left t' (by omega)).symm
          _ = a * s / b := by rw [hB]
      exact Or.inr (by rw [hν_eq, hs', ht'])
  refine ⟨hdiff, hsz1, hsz2, hall, ?_⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨⟨μ₁, hsz1⟩, ⟨μ₂, hsz2⟩, fun heq ↦ hdiff (congrArg Subtype.val heq), ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact (hall x.1 x.2).imp Subtype.ext Subtype.ext

/-- Theorem 6.1 (Case 2): when `n ≡ -1 [ZMOD w]` and `n = w ^ (a * s) + w ^ (b * t) - 1` where
at least one of `b ∣ a * s`, `a ∣ b * t`, or `a * s ≠ b * t` fails, there is a unique conjugate
`(w^a, w^b)`-ary partition of `n`, generated by `M^s R^t`. -/
theorem commonPower_count_one {w a b n s t : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) (hform : n = w ^ (a * s) + w ^ (b * t) - 1)
    (hfail : ¬ (b ∣ a * s ∧ a ∣ b * t ∧ a * s ≠ b * t)) :
    let hm := two_le_pow_of_pos hw ha
    let hq := two_le_pow_of_pos hw hb
    let μ₀ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial (w ^ a) (w ^ b))
    (∃! μ : ConjAryPartition (w ^ a) (w ^ b), μ.size = n) ∧
      (∀ μ : ConjAryPartition (w ^ a) (w ^ b), μ.size = n → μ = μ₀) ∧
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 1 := by
  dsimp only
  set hm := two_le_pow_of_pos hw ha
  set hq := two_le_pow_of_pos hw hb
  set μ₀ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial (w ^ a) (w ^ b))
  have hsz0 : μ₀.size = n := by
    rw [hform, applyRM_M_pow_R_pow_size hm hq, ← pow_mul, ← pow_mul]
  have huniq : ∀ μ : ConjAryPartition (w ^ a) (w ^ b), μ.size = n → μ = μ₀ := by
    intro μ hμ
    obtain ⟨s', t', hμ_eq, hform'⟩ := commonPower_partition_form hw ha hb hn hμ
    have heq_pow : w ^ (a * s) + w ^ (b * t) - 1 = w ^ (a * s') + w ^ (b * t') - 1 :=
      hform.symm.trans hform'
    rw [commonPower_eq_iff hw ha hb] at heq_pow
    rcases heq_pow with ⟨rfl, rfl⟩ | ⟨hA, hB⟩
    · exact hμ_eq
    · by_cases heq_st : a * s = b * t
      · have hs' : s' = s := Nat.eq_of_mul_eq_mul_left (by omega) (hA.trans heq_st.symm)
        have ht' : t' = t := Nat.eq_of_mul_eq_mul_left (by omega) (hB.trans heq_st)
        rw [hμ_eq, hs', ht']
      · exact False.elim (hfail ⟨⟨t', hB.symm⟩, ⟨s', hA.symm⟩, heq_st⟩)
  refine ⟨⟨μ₀, hsz0, huniq⟩, huniq, ?_⟩
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨μ₀, hsz0⟩, fun y ↦ Subtype.ext (huniq y.1 y.2)⟩

/-- Theorem 6.1 (Case 3): when `n ≡ -1 [ZMOD w]` and `n` cannot be written as
`w ^ (a * s) + w ^ (b * t) - 1`, `n` has no conjugate `(w^a, w^b)`-ary partition. -/
theorem commonPower_count_zero {w a b n : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) (hnone : ¬ ∃ s t : ℕ, n = w ^ (a * s) + w ^ (b * t) - 1) :
    (¬ ∃ μ : ConjAryPartition (w ^ a) (w ^ b), μ.size = n) ∧
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 0 := by
  have hno : ¬ ∃ μ : ConjAryPartition (w ^ a) (w ^ b), μ.size = n := by
    rintro ⟨μ, hμ⟩
    obtain ⟨s, t, _, hform⟩ := commonPower_partition_form hw ha hb hn hμ
    exact hnone ⟨s, t, hform⟩
  exact ⟨hno, @Nat.card_of_isEmpty _ ⟨fun x ↦ hno ⟨x.1, x.2⟩⟩⟩

/-- Theorem 6.1 (`\label{commonpowerthm}`, combined trichotomy): partition count classification
for `ConjAryPartition (w ^ a) (w ^ b)` when `n ≡ -1 [ZMOD w]`. -/
theorem commonPower_card {w a b n : ℕ} (hw : 2 ≤ w) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : (n : ℤ) ≡ -1 [ZMOD (w : ℤ)]) :
    ((∃ s t : ℕ, n = w ^ (a * s) + w ^ (b * t) - 1 ∧
        b ∣ a * s ∧ a ∣ b * t ∧ a * s ≠ b * t) →
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 2) ∧
    ((∃ s t : ℕ, n = w ^ (a * s) + w ^ (b * t) - 1 ∧
        ¬ (b ∣ a * s ∧ a ∣ b * t ∧ a * s ≠ b * t)) →
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 1) ∧
    ((¬ ∃ s t : ℕ, n = w ^ (a * s) + w ^ (b * t) - 1) →
      Nat.card { μ : ConjAryPartition (w ^ a) (w ^ b) // μ.size = n } = 0) :=
  ⟨fun ⟨_, _, hf, hd1, hd2, hne⟩ ↦ (commonPower_count_two hw ha hb hn hf hd1 hd2 hne).2.2.2.2,
    fun ⟨_, _, hf, hfail⟩ ↦ (commonPower_count_one hw ha hb hn hf hfail).2.2,
    fun hnone ↦ (commonPower_count_zero hw ha hb hn hnone).2⟩

end CommonPower

end Papers.arxiv_2609_08799.ConjAryPartition
