module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štefan Gyürki, "An infinite family of
   intransitive directed strongly regular graphs with rank 6 Weisfeiler--Leman closure",
   arXiv:2609.25282, https://arxiv.org/abs/2609.25282v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Papers.arxiv_2609_25282.DoublyRegular

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Szekeres Tournaments

Formalizes Section 3.4 (fourth-power cosets, translations, and Szekeres's doubly regular
tournament theorem) of Štefan Gyürki, *"An infinite family of intransitive directed strongly
regular graphs with rank 6 Weisfeiler--Leman closure"* (`arXiv:2609.25282`, `MScript35.tex` lines
501--524; shared definitions in `Defs.lean`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25282.not_isFourthPower_four`, `two_pow_sub_one_div_two`,
  `card_filter_szekeresCoset`, `existsUnique_szekeresCoset_of_ne_zero`, `szekeresTranslation`,
  `szekeresTranslation_apply_inl`, `szekeresTranslation_apply_infty`,
  `isDoublyRegularTournament_szekeresTournament`, `card_szekeresVertex`

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2609_25282
open Digraph Finset Function

/-! ### 1. Fourth-Power Cosets in `ZMod p` -/
private lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma two_ne_zero_of_mod_eight (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (2 : ZMod p) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
private lemma not_isSquare_two (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ¬ IsSquare (2 : ZMod p) := by rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
/-- For prime `p` with `p % 8 = 5`, `4` is not a fourth power in `ZMod p`. -/
theorem not_isFourthPower_four (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    ¬ IsFourthPower p 4 := fun ⟨_, x, hx⟩ ↦ by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [← pow_mul, hx]; norm_num : (x ^ 2) ^ 2 = (2 : ZMod p) ^ 2) with h1 | h2
  · exact not_isSquare_two p hp8 ⟨x, by rw [← h1, sq]⟩
  · rcases ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3) with ⟨i, hi⟩
    exact not_isSquare_two p hp8
      ⟨i * x, by rw [show (2 : ZMod p) = -1 * -2 by norm_num, hi, ← h2]; ring⟩
/-- For prime `p` with `p % 8 = 5`, `(2 : ZMod p) ^ ((p - 1) / 2) = -1`. -/
theorem two_pow_sub_one_div_two (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hchi : ZMod.χ₈ p = -1 := by rw [ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> omega
  simpa [show p / 2 = (p - 1) / 2 by omega, legendreSym.at_two (by omega : p ≠ 2), hchi] using
    (legendreSym.eq_pow p 2).symm
private abbrev szekeresZeta (p : ℕ) : ZMod p := (2 : ZMod p) ^ ((p - 1) / 4)
private lemma zeta_sq_eq_neg_one (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (szekeresZeta p) ^ 2 = -1 := by
  rw [szekeresZeta, ← pow_mul, mul_comm, show 2 * ((p - 1) / 4) = (p - 1) / 2 by omega]
  exact two_pow_sub_one_div_two p hp8
private lemma zeta_ne_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) : szekeresZeta p ≠ 0 :=
  fun h ↦ by have h2 := zeta_sq_eq_neg_one p hp8; simp [h] at h2
private lemma pow_zeta_inj (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    Injective (fun r : ZMod 4 ↦ (szekeresZeta p) ^ r.val) := by
  intro r s hrs; dsimp only at hrs; have hζ2 := zeta_sq_eq_neg_one p hp8
  have h1ne : (1 : ZMod p) ≠ -1 := fun h ↦
    two_ne_zero_of_mod_eight p hp8 (by linear_combination h)
  wlog hab : r.val ≤ s.val generalizing r s
  · exact (this hrs.symm (le_of_not_ge hab)).symm
  have hz : (szekeresZeta p) ^ (s.val - r.val) = 1 :=
    mul_left_cancel₀ (pow_ne_zero r.val (zeta_ne_zero p hp8))
      (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hrs])
  rcases (by have _ := ZMod.val_lt s; omega : s.val - r.val = 0 ∨ s.val - r.val = 2 ∨
      s.val - r.val = 1 ∨ s.val - r.val = 3) with h | h | h | h
  · exact ZMod.val_injective 4 (by omega)
  · rw [h, hζ2] at hz; exact (h1ne hz.symm).elim
  all_goals
    have hsq := congrArg (· ^ 2) hz; rw [← pow_mul, mul_comm, pow_mul, hζ2, h] at hsq
    simp [pow_succ] at hsq; exact (h1ne hsq.symm).elim
/-- Every element of `szekeresCoset p k` is nonzero when `p` is prime with `p % 8 = 5`. -/
theorem szekeresCoset.ne_zero {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {k : ZMod 4}
    {a : ZMod p} (ha : szekeresCoset p k a) : a ≠ 0 := by
  rcases ha with ⟨x, rfl⟩
  exact mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_mod_eight p hp8)) (pow_ne_zero _ x.ne_zero)
@[simp] theorem not_szekeresCoset_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (k : ZMod 4) :
    ¬ szekeresCoset p k 0 := fun h ↦ h.ne_zero hp8 rfl
/-- `szekeresCoset p 0` coincides with `IsFourthPower p` for prime `p` with `p % 8 = 5`. -/
@[simp] theorem szekeresCoset_zero_iff (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (a : ZMod p) :
    szekeresCoset p 0 a ↔ IsFourthPower p a :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨szekeresCoset.ne_zero hp8 ⟨x, hx⟩, x, by simpa using hx.symm⟩, fun ⟨ha, x, hx⟩ ↦
    ⟨Units.mk0 x fun h0 ↦ ha (by rw [← hx, h0, zero_pow (by decide)]), by simp [hx]⟩⟩
/-- Addition of coset indices under multiplication in `ZMod p`. -/
theorem szekeresCoset.mul {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {i j : ZMod 4}
    {a b : ZMod p} (ha : szekeresCoset p i a) (hb : szekeresCoset p j b) :
    szekeresCoset p (i + j) (a * b) := by
  rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
  have _ := ZMod.val_lt i; have _ := ZMod.val_lt j
  rcases lt_or_ge (i.val + j.val) 4 with hlt | hge
  · exact ⟨x * y, by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt, pow_add]; simp [mul_pow]; ring⟩
  · refine ⟨Units.mk0 2 (two_ne_zero_of_mod_eight p hp8) * x * y, ?_⟩
    have hsub : (i + j).val + 4 = i.val + j.val := by rw [ZMod.val_add]; omega
    simp only [Units.val_mul, Units.val_mk0, mul_pow]
    rw [show (2 : ZMod p) ^ i.val * ↑x ^ 4 * ((2 : ZMod p) ^ j.val * ↑y ^ 4) =
      (2 : ZMod p) ^ ((i + j).val + 4) * ↑x ^ 4 * ↑y ^ 4 by rw [hsub, pow_add]; ring,
      pow_add]; ring
/-- Multiplying by `2` shifts `szekeresCoset p k` to `szekeresCoset p (k + 1)`. -/
@[simp] theorem szekeresCoset_add_one_mul_two (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (k : ZMod 4) (a : ZMod p) : szekeresCoset p (k + 1) (2 * a) ↔ szekeresCoset p k a := by
  have h2ne := two_ne_zero_of_mod_eight p hp8
  have h2 : szekeresCoset p 1 (2 : ZMod p) := ⟨1, by simp [show (1 : ZMod 4).val = 1 from rfl]⟩
  have h2inv : szekeresCoset p 3 (2⁻¹ : ZMod p) :=
    ⟨(Units.mk0 2 h2ne)⁻¹, by simp [show (3 : ZMod 4).val = 3 from rfl]; field_simp⟩
  exact ⟨fun ha ↦ by simpa [inv_mul_cancel_left₀ h2ne, add_left_comm,
    show (3 : ZMod 4) + 1 = 0 from rfl] using h2inv.mul hp8 ha,
    fun ha ↦ by simpa [add_comm 1 k] using h2.mul hp8 ha⟩
/-- `-1` belongs to `szekeresCoset p 2` (`4H₄`) for prime `p` with `p % 8 = 5`. -/
theorem neg_one_mem_szekeresCoset_two (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    szekeresCoset p 2 (-1) := by
  have hζ2 := zeta_sq_eq_neg_one p hp8; have h2ne := two_ne_zero_of_mod_eight p hp8
  have h4ne : (4 : ZMod p) ≠ 0 := (show (2 : ZMod p) * 2 = 4 by norm_num) ▸ mul_ne_zero h2ne h2ne
  have hpow4 : (1 + szekeresZeta p) ^ 4 = -4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      show (1 + szekeresZeta p) ^ 2 = 2 * szekeresZeta p by linear_combination hζ2,
      mul_pow, hζ2]; ring
  have hne : 1 + szekeresZeta p ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hpow4; exact neg_ne_zero.mpr h4ne hpow4.symm
  refine ⟨(Units.mk0 (1 + szekeresZeta p) hne)⁻¹, ?_⟩
  simp only [show (2 : ZMod 4).val = 2 from rfl, Units.val_inv_eq_inv_val, Units.val_mk0,
    inv_pow, hpow4]; field_simp; ring
/-- Negation shifts `szekeresCoset p k` to `szekeresCoset p (k + 2)` (`-C_k = C_{k+2}`). -/
@[simp] theorem szekeresCoset_add_two_neg (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (k : ZMod 4) (a : ZMod p) : szekeresCoset p (k + 2) (-a) ↔ szekeresCoset p k a := by
  have hneg : ∀ (m : ZMod 4) (b : ZMod p), szekeresCoset p m b → szekeresCoset p (m + 2) (-b) :=
    fun m b hb ↦ by simpa [mul_neg] using hb.mul hp8 (neg_one_mem_szekeresCoset_two p hp8)
  exact ⟨fun ha ↦ by
    simpa [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl] using hneg (k + 2) (-a) ha, hneg k a⟩
/-- Distinct cosets `szekeresCoset p k` and `szekeresCoset p m` are disjoint. -/
theorem szekeresCoset.eq_of_mem {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {k m : ZMod 4}
    {a : ZMod p} (hk : szekeresCoset p k a) (hm : szekeresCoset p m a) : k = m := by
  have hpow : ∀ (r : ZMod 4), szekeresCoset p r a →
      a ^ ((p - 1) / 4) = (szekeresZeta p) ^ r.val := fun r ⟨x, hx⟩ ↦ by
    rw [hx, mul_pow, show ((x : ZMod p) ^ 4) ^ ((p - 1) / 4) = 1 by
        rw [← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one x.ne_zero, mul_one, ← pow_mul, mul_comm r.val, pow_mul]
  exact pow_zeta_inj p hp8 ((hpow k hk).symm.trans (hpow m hm))
/-- `2 ^ n` lies in `szekeresCoset p (n : ZMod 4)`. -/
theorem two_pow_mem_szekeresCoset (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (n : ℕ) :
    szekeresCoset p (n : ZMod 4) ((2 : ZMod p) ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih => rw [Nat.cast_succ, pow_succ', szekeresCoset_add_one_mul_two p hp8]; exact ih
/-- `2` has multiplicative order `4` modulo `H₄` when `p` is prime with `p % 8 = 5`. -/
theorem szekeresCoset_zero_two_pow_iff (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (n : ℕ) :
    szekeresCoset p 0 ((2 : ZMod p) ^ n) ↔ 4 ∣ n := ⟨fun h ↦ (ZMod.natCast_eq_zero_iff n 4).mp
      (szekeresCoset.eq_of_mem hp8 (two_pow_mem_szekeresCoset p hp8 n) h),
    fun h ↦ (ZMod.natCast_eq_zero_iff n 4).mpr h ▸ two_pow_mem_szekeresCoset p hp8 n⟩
/-- Cardinality of each coset `szekeresCoset p k` in `ZMod p` is `(p - 1) / 4`. -/
theorem card_filter_szekeresCoset (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (k : ZMod 4) :
    #{a : ZMod p | szekeresCoset p k a} = (p - 1) / 4 := by
  have hζ2 := zeta_sq_eq_neg_one p hp8
  let uζ : (ZMod p)ˣ := Units.mk0 (szekeresZeta p) (zeta_ne_zero p hp8)
  have huζ4 : (uζ : ZMod p) ^ 4 = 1 := by
    rw [Units.val_mk0, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hζ2, neg_one_sq]
  have hroot : ∀ y : (ZMod p)ˣ, y ^ 4 = 1 → ∃ r : ZMod 4, y = uζ ^ r.val := fun y hy ↦ by
    have hy4 : (y : ZMod p) ^ 4 = 1 := by rw [← Units.val_pow_eq_pow_val, hy, Units.val_one]
    have hfac : ((y : ZMod p) - 1) * ((y : ZMod p) + 1) * ((y : ZMod p) - szekeresZeta p) *
        ((y : ZMod p) + szekeresZeta p) = 0 := by
      linear_combination (hy4.trans (one_pow 1).symm) - ((y : ZMod p) ^ 2 - 1) * hζ2
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
    rcases hfac with ((h | h) | h) | h
    · exact ⟨0, Units.ext (by simp [h])⟩
    · exact ⟨2, Units.ext (by simp [show (2 : ZMod 4).val = 2 from rfl, uζ, hζ2, h])⟩
    · exact ⟨1, Units.ext (by simp [show (1 : ZMod 4).val = 1 from rfl, uζ, h])⟩
    · exact ⟨3, Units.ext (by rw [Units.val_pow_eq_pow_val, show (3 : ZMod 4).val = 3 from rfl,
        show (3 : ℕ) = 2 + 1 from rfl, pow_add, Units.val_mk0, hζ2, h]; ring)⟩
  let g : (ZMod p)ˣ → ZMod p := fun x ↦ (2 ^ k.val : ZMod p) * (x : ZMod p) ^ 4
  have hfib : ∀ a ∈ univ.filter (szekeresCoset p k),
      #((univ : Finset (ZMod p)ˣ).filter fun x ↦ g x = a) = 4 := fun a ha ↦ by
    obtain ⟨x₀, rfl⟩ := (mem_filter.mp ha).2
    conv_rhs => rw [← show #(univ : Finset (ZMod 4)) = 4 by simp [ZMod.card]]
    refine (card_bij (fun r _ ↦ x₀ * uζ ^ r.val) (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, by
        dsimp only [g]; rw [Units.val_mul, mul_pow, Units.val_pow_eq_pow_val, ← pow_mul,
          mul_comm r.val 4, pow_mul, huζ4, one_pow, mul_one]⟩)
      (fun r _ s _ hrs ↦ pow_zeta_inj p hp8
        (by simpa [uζ] using congrArg Units.val (mul_left_cancel hrs))) (fun x hx ↦ ?_)).symm
    obtain ⟨r, hr⟩ := hroot (x * x₀⁻¹) (Units.ext (by simp [mul_pow, inv_pow,
      mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero_of_mod_eight p hp8)) (mem_filter.mp hx).2]))
    exact ⟨r, mem_univ r, (mul_comm _ _).trans (eq_mul_inv_iff_mul_eq.mp hr.symm)⟩
  have htot := card_eq_sum_card_fiberwise (f := g) (s := univ)
    (t := univ.filter (szekeresCoset p k)) fun x _ ↦ mem_filter.mpr ⟨mem_univ _, ⟨x, rfl⟩⟩
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_univ, ZMod.card_units] at htot
  exact (Nat.mul_div_cancel _ (by decide)).symm.trans (congrArg (· / 4) htot.symm)
/-- Every nonzero element of `ZMod p` lies in a unique coset `szekeresCoset p k`. -/
theorem existsUnique_szekeresCoset_of_ne_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {a : ZMod p} (ha : a ≠ 0) : ∃! k : ZMod 4, szekeresCoset p k a := by
  suffices h : ∃ k : ZMod 4, szekeresCoset p k a from
    let ⟨k, hk⟩ := h; ⟨k, hk, fun m hm ↦ (szekeresCoset.eq_of_mem hp8 hk hm).symm⟩
  let S : ZMod 4 → Finset (ZMod p) := fun k ↦ univ.filter (szekeresCoset p k)
  have hsub : (univ : Finset (ZMod 4)).biUnion S ⊆ (univ : Finset (ZMod p)).erase 0 :=
    biUnion_subset.mpr fun _ _ x hx ↦
      mem_erase.mpr ⟨szekeresCoset.ne_zero hp8 (mem_filter.mp hx).2, mem_univ x⟩
  have hcard : #((univ : Finset (ZMod 4)).biUnion S) = #((univ : Finset (ZMod p)).erase 0) := by
    rw [card_biUnion (t := S) fun k _ m _ hkm ↦ disjoint_left.mpr fun x hxk hxm ↦
          hkm (szekeresCoset.eq_of_mem hp8 (mem_filter.mp hxk).2 (mem_filter.mp hxm).2),
      sum_congr rfl fun k _ ↦ card_filter_szekeresCoset p hp8 k, sum_const, card_univ, ZMod.card,
      smul_eq_mul, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]; omega
  obtain ⟨k, _, hak⟩ :=
    mem_biUnion.mp ((eq_of_subset_of_card_le hsub hcard.ge) ▸ mem_erase.mpr ⟨ha, mem_univ a⟩)
  exact ⟨k, (mem_filter.mp hak).2⟩
/-- Coset index of a quotient `a * b⁻¹` in `ZMod p`. -/
theorem szekeresCoset.div {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) {i j : ZMod 4}
    {a b : ZMod p} (ha : szekeresCoset p i a) (hb : szekeresCoset p j b) :
    szekeresCoset p (i - j) (a * b⁻¹) := by
  have hbne : b ≠ 0 := hb.ne_zero hp8
  obtain ⟨r, hr, _⟩ :=
    existsUnique_szekeresCoset_of_ne_zero p hp8 (mul_ne_zero (ha.ne_zero hp8) (inv_ne_zero hbne))
  have hmul : szekeresCoset p (r + j) (a * b⁻¹ * b) := hr.mul hp8 hb
  rw [mul_assoc, inv_mul_cancel₀ hbne, mul_one] at hmul
  rwa [eq_sub_of_add_eq (szekeresCoset.eq_of_mem hp8 hmul ha)] at hr
private lemma szekeresCoset_iff_eq (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {k : ZMod 4} {x : ZMod p} (hk : szekeresCoset p k x) (m : ZMod 4) :
    szekeresCoset p m x ↔ m = k := ⟨fun hm ↦ szekeresCoset.eq_of_mem hp8 hm hk, fun hm ↦ hm ▸ hk⟩

/-! ### 2. Translation Automorphisms of `S_p` -/
/-- Translation `(a, i) ↦ (a + c, i)`, `∞ ↦ ∞` is an automorphism of `szekeresTournament p`. -/
@[expose] def szekeresTranslation (p : ℕ) (c : ZMod p) :
    (szekeresTournament p).Iso (szekeresTournament p) where
  toFun | Sum.inl (a, i) => Sum.inl (a + c, i) | Sum.inr () => Sum.inr ()
  invFun | Sum.inl (a, i) => Sum.inl (a - c, i) | Sum.inr () => Sum.inr ()
  left_inv v := by rcases v with ⟨a, i⟩ | ⟨⟩ <;> simp
  right_inv v := by rcases v with ⟨a, i⟩ | ⟨⟩ <;> simp
  map_rel_iff' {u v} := by
    rcases u with ⟨a, i⟩ | ⟨⟩ <;> rcases v with ⟨b, j⟩ | ⟨⟩ <;>
      first | rfl | (rcases fin2_cases i with rfl | rfl <;> first | rfl |
        (rcases fin2_cases j with rfl | rfl <;> simp)) |
        (rcases fin2_cases j with rfl | rfl <;> rfl)
@[simp] theorem szekeresTranslation_apply_inl (p : ℕ) (c a : ZMod p) (i : Fin 2) :
    szekeresTranslation p c (Sum.inl (a, i)) = Sum.inl (a + c, i) := rfl
@[simp] theorem szekeresTranslation_apply_infty (p : ℕ) (c : ZMod p) :
    szekeresTranslation p c (szekeresInfty p) = szekeresInfty p := rfl

/-! ### 3. Szekeres's Theorem -/
private lemma isTournament_szekeresTournament (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (szekeresTournament p).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]; refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
  · rcases v with ⟨a, i⟩ | u
    · rcases fin2_cases i with rfl | rfl <;> simp [hp8] at hv
    · cases u; exact hv
  · have hpair : ∀ (i₁ j₁ i₂ j₂ : ZMod 4),
        (∀ k, (i₁ = k ∨ j₁ = k) ↔ ¬ (i₂ + 2 = k ∨ j₂ + 2 = k)) → ∀ {x : ZMod p}, x ≠ 0 →
          ((szekeresCoset p i₁ x ∨ szekeresCoset p j₁ x) ↔
            ¬ (szekeresCoset p i₂ (-x) ∨ szekeresCoset p j₂ (-x))) := fun i₁ j₁ i₂ j₂ hc x hx ↦ by
      obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
      simp only [fun r : ZMod 4 ↦ show szekeresCoset p r (-x) ↔ szekeresCoset p (r + 2) x by
        simpa [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl] using
          szekeresCoset_add_two_neg p hp8 (r + 2) x, szekeresCoset_iff_eq p hp8 hk]
      exact hc k
    have h01 : ∀ x y : ZMod p, (szekeresTournament p).Adj (Sum.inl (x, 0)) (Sum.inl (y, 1)) ↔
        ¬ (szekeresTournament p).Adj (Sum.inl (y, 1)) (Sum.inl (x, 0)) := fun x y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp [hp8]
      · simp only [szekeresTournament_adj_zero_one, szekeresTournament_adj_one_zero, hyx,
          false_or, show x - y = -(y - x) from (neg_sub y x).symm]
        exact hpair 0 3 0 3 (by decide) (sub_ne_zero.mpr hyx)
    rcases u with ⟨a, i⟩ | u <;> rcases v with ⟨b, j⟩ | w
    · have hd : ∀ (h : i = j), b - a ≠ 0 := fun hij h ↦ huv (by rw [sub_eq_zero.mp h, hij])
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · rw [szekeresTournament_adj_zero_zero, szekeresTournament_adj_zero_zero,
          show a - b = -(b - a) from (neg_sub b a).symm]; exact hpair 0 1 0 1 (by decide) (hd rfl)
      · exact h01 a b
      · rw [h01 b a, not_not]
      · rw [szekeresTournament_adj_one_one, szekeresTournament_adj_one_one,
          show a - b = -(b - a) from (neg_sub b a).symm]; exact hpair 2 3 2 3 (by decide) (hd rfl)
    · cases w; rcases fin2_cases i with rfl | rfl <;> simp [← szekeresInfty_def]
    · cases u; rcases fin2_cases j with rfl | rfl <;> simp [← szekeresInfty_def]
    · cases u; cases w; exact (huv rfl).elim
private lemma sum_szekeresVertex {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (f : SzekeresVertex p → M) : ∑ w : SzekeresVertex p, f w =
      (∑ x : ZMod p, f (Sum.inl (x, 0))) + (∑ x : ZMod p, f (Sum.inl (x, 1))) +
        f (szekeresInfty p) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Finset.sum_add_distrib, szekeresInfty_def]
private lemma card_filter_sub_coset_pair (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    (a : ZMod p) {i j : ZMod 4} (hij : i ≠ j) :
    #{x : ZMod p | szekeresCoset p i (x - a) ∨ szekeresCoset p j (x - a)} = (p - 1) / 2 := by
  rw [show #{x : ZMod p | szekeresCoset p i (x - a) ∨ szekeresCoset p j (x - a)} =
      #{y : ZMod p | szekeresCoset p i y ∨ szekeresCoset p j y} from
    card_bij (fun x _ ↦ x - a) (fun _ hx ↦ by simpa using hx)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun y hy ↦ ⟨y + a, by simpa using hy, by ring⟩),
    show univ.filter (fun y : ZMod p ↦ szekeresCoset p i y ∨ szekeresCoset p j y) =
      univ.filter (szekeresCoset p i) ∪ univ.filter (szekeresCoset p j) by ext y; simp,
    card_union_of_disjoint (disjoint_left.mpr fun _ hxi hxj ↦
      hij (szekeresCoset.eq_of_mem hp8 (mem_filter.mp hxi).2 (mem_filter.mp hxj).2)),
    card_filter_szekeresCoset p hp8 i, card_filter_szekeresCoset p hp8 j]; omega
private lemma isRegularOfDegree_szekeresTournament (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    (szekeresTournament p).IsRegularOfDegree (2 * ((p - 1) / 2) + 1) := by
  have htourn := isTournament_szekeresTournament p hp8; rw [show 2 * ((p - 1) / 2) + 1 = p by omega]
  have hout : ∀ v : SzekeresVertex p, (szekeresTournament p).outDegree v = p := by
    classical
    intro v
    rw [Digraph.outDegree_eq_card_filter, card_filter, sum_szekeresVertex]
    rcases v with ⟨a, i⟩ | u
    · rcases fin2_cases i with rfl | rfl
      · simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_zero_one,
          szekeresTournament_adj_zero_infty, ite_false, ← card_filter]
        rw [show univ.filter (fun x : ZMod p ↦ x = a ∨ szekeresCoset p 0 (x - a) ∨
              szekeresCoset p 3 (x - a)) = insert a (univ.filter fun x : ZMod p ↦
                szekeresCoset p 0 (x - a) ∨ szekeresCoset p 3 (x - a)) by ext x; simp,
          card_insert_of_notMem (by simp [hp8]),
          card_filter_sub_coset_pair p hp8 a (by decide : (0 : ZMod 4) ≠ 1),
          card_filter_sub_coset_pair p hp8 a (by decide : (0 : ZMod 4) ≠ 3)]; omega
      · simp [card_filter_sub_coset_pair p hp8 a (by decide : (0 : ZMod 4) ≠ 3),
          card_filter_sub_coset_pair p hp8 a (by decide : (2 : ZMod 4) ≠ 3)]; omega
    · cases u; simp [← szekeresInfty_def]
  refine fun v ↦ ⟨hout v, ?_⟩; have hsum := htourn.outDegree_add_inDegree v
  simp only [hout v, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unique, ZMod.card] at hsum; omega
private def cosetVal (p : ℕ) [NeZero p] (w : ZMod 4 → ℤ) (x : ZMod p) : ℤ :=
  ∑ k : ZMod 4, if szekeresCoset p k x then w k else 0
private def wAlpha : ZMod 4 → ℤ := fun k ↦ if k = 0 ∨ k = 1 then 1 else -1
private def wBeta : ZMod 4 → ℤ := fun k ↦ if k = 0 ∨ k = 3 then 1 else -1
private def wGamma : ZMod 4 → ℤ := fun k ↦ if k = 0 then 2 else if k = 2 then -2 else 0
private def wDelta : ZMod 4 → ℤ := fun k ↦ if k = 1 then 2 else if k = 3 then -2 else 0
private lemma cosetVal_of_mem (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (w : ZMod 4 → ℤ)
    {k : ZMod 4} {x : ZMod p} (hk : szekeresCoset p k x) : cosetVal p w x = w k :=
  (sum_eq_single k (fun _ _ hmk ↦ ite_eq_right_iff.mpr fun hm ↦
    False.elim (hmk (szekeresCoset.eq_of_mem hp8 hm hk)))
    (fun hk' ↦ False.elim (hk' (mem_univ k)))).trans (ite_eq_left_iff.mpr fun h ↦ (h hk).elim)
private lemma cosetVal_neg (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) (w : ZMod 4 → ℤ)
    (hw : ∀ k : ZMod 4, w (k + 2) = -w k) (x : ZMod p) : cosetVal p w (-x) = -cosetVal p w x := by
  by_cases hx : x = 0
  · subst hx; simp [cosetVal, hp8]
  · obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
    rw [cosetVal_of_mem p hp8 w ((szekeresCoset_add_two_neg p hp8 k x).mpr hk),
      cosetVal_of_mem p hp8 w hk, hw k]
private lemma two_mul_inds (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) {x : ZMod p} (hx : x ≠ 0) :
    (2 : ℤ) * (if szekeresCoset p 0 x ∨ szekeresCoset p 1 x then 1 else 0) =
      1 + cosetVal p wAlpha x ∧
    (2 : ℤ) * (if szekeresCoset p 0 x ∨ szekeresCoset p 3 x then 1 else 0) =
      1 + cosetVal p wBeta x ∧
    (2 : ℤ) * (if szekeresCoset p 2 x ∨ szekeresCoset p 3 x then 1 else 0) =
      1 - cosetVal p wAlpha x := by
  obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
  rw [cosetVal_of_mem p hp8 wAlpha hk, cosetVal_of_mem p hp8 wBeta hk]
  simp only [szekeresCoset_iff_eq p hp8 hk]
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> decide
private lemma alpha_beta_quot (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {x y : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) :
    cosetVal p wAlpha x * cosetVal p wAlpha y + cosetVal p wBeta x * cosetVal p wBeta y =
      cosetVal p wGamma (x * y⁻¹) ∧
    cosetVal p wAlpha x * cosetVal p wBeta y - cosetVal p wBeta x * cosetVal p wAlpha y =
      cosetVal p wDelta (x * y⁻¹) := by
  obtain ⟨i, hi, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
  obtain ⟨j, hj, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hy
  simp only [cosetVal_of_mem p hp8 _ hi, cosetVal_of_mem p hp8 _ hj,
    cosetVal_of_mem p hp8 _ (szekeresCoset.div hp8 hi hj)]
  rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases j with rfl | rfl | rfl | rfl <;> decide
private lemma sum_zmod_eq_split (p : ℕ) [Fact p.Prime] (d : ZMod p) (hd : d ≠ 0)
    (f : ZMod p → ℤ) : ∑ x : ZMod p, f x =
      f 0 + f d + ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d), f x := by
  rw [show univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d) =
    ((univ : Finset (ZMod p)).erase 0).erase d by ext x; simp [and_comm],
    ← add_sum_erase (univ : Finset (ZMod p)) f (mem_univ 0),
    ← add_sum_erase ((univ : Finset (ZMod p)).erase 0) f (mem_erase.mpr ⟨hd, mem_univ d⟩),
    ← add_assoc]
private lemma sum_eq_half_of_eval (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {d : ZMod p} (hd : d ≠ 0) (f : ZMod p → ℤ) (a₁ a₂ cγ cδ extra : ℤ)
    (hf : ∀ x : ZMod p, x ≠ 0 → x ≠ d →
      (4 : ℤ) * f x = 2 + a₁ * cosetVal p wAlpha x + a₂ * cosetVal p wAlpha (x - d) +
        cosetVal p wBeta x + cosetVal p wBeta (x - d) +
        cγ * cosetVal p wGamma (x * (x - d)⁻¹) + cδ * cosetVal p wDelta (x * (x - d)⁻¹))
    (hbnd : (4 : ℤ) * (f 0 + f d + extra) + (a₂ - a₁) * cosetVal p wAlpha d - 2 * cγ = 2) :
    ∑ x : ZMod p, f x + extra = (((p - 1) / 2 : ℕ) : ℤ) := by
  have hcard : (#(univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d)) : ℤ) = (p : ℤ) - 2 := by
    have hs := sum_zmod_eq_split p d hd (fun _ ↦ (1 : ℤ))
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hs; linarith
  have hflt : ∀ {c : ZMod p} (hc : c ≠ 0) (w : ZMod 4 → ℤ), ∑ k, w k = 0 →
      ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ c), cosetVal p w x =
        -cosetVal p w c := fun {c} hc w hw ↦ by
    have hsum : ∑ x : ZMod p, cosetVal p w x = 0 := by
      simp only [cosetVal]; rw [sum_comm]
      simp_rw [fun k : ZMod 4 ↦ show (∑ x : ZMod p, if szekeresCoset p k x then w k else 0) =
          w k * (((p - 1) / 4 : ℕ) : ℤ) by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, card_filter_szekeresCoset p hp8 k],
        ← sum_mul, hw, zero_mul]
    have hs := sum_zmod_eq_split p c hc (cosetVal p w)
    rw [hsum, show cosetVal p w 0 = 0 by simp [cosetVal, hp8], zero_add] at hs; linarith
  have hsub : ∀ (w : ZMod 4 → ℤ), ∑ k, w k = 0 → (∀ k, w (k + 2) = -w k) →
      ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d), cosetVal p w (x - d) =
        cosetVal p w d := fun w hw hw2 ↦ by
    rw [show ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d), cosetVal p w (x - d) =
        ∑ y ∈ univ.filter (fun y : ZMod p ↦ y ≠ 0 ∧ y ≠ -d), cosetVal p w y by
      refine sum_nbij' (· - d) (· + d) ?_ ?_ (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
        (fun _ _ ↦ rfl) <;> simp only [mem_filter, mem_univ, true_and] <;> intro z hz
      all_goals constructor <;> intro h <;>
        first | exact hz.1 (by linear_combination h) | exact hz.2 (by linear_combination h),
      hflt (neg_ne_zero.mpr hd) w hw, cosetVal_neg p hp8 w hw2 d, neg_neg]
  have hmob : ∀ (w : ZMod 4 → ℤ), ∑ k, w k = 0 →
      ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d),
        cosetVal p w (x * (x - d)⁻¹) = -w 0 := fun w hw ↦ by
    rw [show ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d), cosetVal p w (x * (x - d)⁻¹) =
        ∑ u ∈ univ.filter (fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ 1), cosetVal p w u by
      refine sum_nbij' (fun x ↦ x * (x - d)⁻¹) (fun u ↦ u * d * (u - 1)⁻¹) ?_ ?_ ?_ ?_
        (fun _ _ ↦ rfl) <;> simp only [mem_filter, mem_univ, true_and] <;> intro z hz
      · exact ⟨mul_ne_zero hz.1 (inv_ne_zero (sub_ne_zero.mpr hz.2)), fun h ↦ hd (by
          have h1 := (mul_inv_eq_one₀ (sub_ne_zero.mpr hz.2)).mp h; linear_combination h1)⟩
      · exact ⟨mul_ne_zero (mul_ne_zero hz.1 hd) (inv_ne_zero (sub_ne_zero.mpr hz.2)),
        fun h ↦ hd (by linear_combination (mul_inv_eq_iff_eq_mul₀ (sub_ne_zero.mpr hz.2)).mp h)⟩
      · have hzd : z - d ≠ 0 := sub_ne_zero.mpr hz.2
        rw [show z * (z - d)⁻¹ - 1 = d * (z - d)⁻¹ by field_simp; ring]; field_simp
      · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
        rw [show z * d * (z - 1)⁻¹ - d = d * (z - 1)⁻¹ by field_simp; ring]; field_simp,
      hflt one_ne_zero w hw, cosetVal_of_mem p hp8 w (k := 0) ⟨1, by simp⟩]
  have hev : (4 : ℤ) * ∑ x ∈ univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ x ≠ d), f x =
      2 * ((p : ℤ) - 2) + (a₂ - a₁) * cosetVal p wAlpha d - 2 * cγ := by
    rw [mul_sum, sum_congr rfl fun x hx ↦ let ⟨hx0, hxd⟩ := (mem_filter.mp hx).2; hf x hx0 hxd]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum,
      hflt hd wAlpha (by decide), hsub wAlpha (by decide) (by decide),
      hflt hd wBeta (by decide), hsub wBeta (by decide) (by decide), hmob wGamma (by decide),
      hmob wDelta (by decide), (by decide : wGamma 0 = 2), (by decide : wDelta 0 = 0)]; ring
  have hp4 : (4 : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) = 2 * ((p : ℤ) - 1) := by omega
  linarith [sum_zmod_eq_split p d hd f]
private lemma four_mul_ite_and {P₁ Q₁ P₂ Q₂ : Prop} [Decidable P₁] [Decidable Q₁]
    [Decidable P₂] [Decidable Q₂] {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : (2 : ℤ) * (if P₁ then 1 else 0) = a₁)
    (hb₁ : (2 : ℤ) * (if Q₁ then 1 else 0) = b₁) (ha₂ : (2 : ℤ) * (if P₂ then 1 else 0) = a₂)
    (hb₂ : (2 : ℤ) * (if Q₂ then 1 else 0) = b₂) :
    (4 : ℤ) * ((if P₁ ∧ Q₁ then 1 else 0) + (if P₂ ∧ Q₂ then 1 else 0)) = a₁ * b₁ + a₂ * b₂ := by
  subst ha₁ hb₁ ha₂ hb₂; by_cases P₁ <;> by_cases Q₁ <;> by_cases P₂ <;> by_cases Q₂ <;> simp_all
private noncomputable abbrev commonOutCard (p : ℕ) (u v : SzekeresVertex p) : ℕ :=
  ((szekeresTournament p).outNeighborSet u ∩ (szekeresTournament p).outNeighborSet v).ncard
private lemma commonOutCard_eq_sum (p : ℕ) [Fact p.Prime] (u v : SzekeresVertex p) :
    commonOutCard p u v =
      (∑ x : ZMod p, by classical exact if (szekeresTournament p).Adj u (Sum.inl (x, 0)) ∧
        (szekeresTournament p).Adj v (Sum.inl (x, 0)) then 1 else 0) +
      (∑ x : ZMod p, by classical exact if (szekeresTournament p).Adj u (Sum.inl (x, 1)) ∧
        (szekeresTournament p).Adj v (Sum.inl (x, 1)) then 1 else 0) +
      (by classical exact if (szekeresTournament p).Adj u (szekeresInfty p) ∧
        (szekeresTournament p).Adj v (szekeresInfty p) then 1 else 0) := by
  classical
  rw [show commonOutCard p u v = #{w : SzekeresVertex p |
        (szekeresTournament p).Adj u w ∧ (szekeresTournament p).Adj v w} by
    rw [commonOutCard, ← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext w; simp),
    card_filter, sum_szekeresVertex]
private lemma commonOut_zero_one_zero (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    commonOutCard p (Sum.inl (0, 0)) (Sum.inl (0, 1)) = (p - 1) / 2 := by
  classical
  have hcos : ∀ (P : ZMod p → Prop) [DecidablePred P] (i : ZMod 4),
      (∀ (k : ZMod 4) (x : ZMod p), szekeresCoset p k x → (P x ↔ k = i)) → ¬ P 0 →
      #{x : ZMod p | P x} = (p - 1) / 4 := fun P _ i hi h0 ↦
    (congrArg Finset.card (ext fun x ↦ by
      simp only [mem_filter, mem_univ, true_and]; by_cases hx : x = 0
      · subst hx; exact iff_of_false h0 (not_szekeresCoset_zero p hp8 i)
      · obtain ⟨k, hk, _⟩ := existsUnique_szekeresCoset_of_ne_zero p hp8 hx
        exact (hi k x hk).trans (eq_comm.trans (szekeresCoset_iff_eq p hp8 hk i).symm))).trans
      (card_filter_szekeresCoset p hp8 i)
  rw [commonOutCard_eq_sum]
  simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_one_zero,
    szekeresTournament_adj_zero_one, szekeresTournament_adj_one_one,
    szekeresTournament_adj_zero_infty, szekeresTournament_adj_one_infty, sub_zero, sum_boole,
    Nat.cast_id, and_true, ↓reduceIte, add_zero]
  rw [hcos _ 0 (fun k _ hk ↦ by
    simp only [szekeresCoset_iff_eq p hp8 hk]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> decide) (by simp [hp8]),
    hcos _ 3 (fun k _ hk ↦ by
    simp only [hk.ne_zero hp8, false_or, szekeresCoset_iff_eq p hp8 hk]
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;> decide) (by simp [hp8])]; omega
private lemma commonOut_inl_inl_of_ne (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5)
    {d : ZMod p} (hd : d ≠ 0) (i j : Fin 2) (hij : ¬ (i = 1 ∧ j = 0)) :
    commonOutCard p (Sum.inl (0, i)) (Sum.inl (d, j)) = (p - 1) / 2 := by
  classical
  have h2 := @two_mul_inds p _ hp8
  rw [commonOutCard_eq_sum]; zify
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
  · simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_zero_one,
      szekeresTournament_adj_zero_infty, and_self, ite_false, add_zero, sub_zero, ← sum_add_distrib]
    simpa using sum_eq_half_of_eval p hp8 hd _ 1 1 1 0 0 (fun x hx0 hxd ↦ by
      have hxd0 := sub_ne_zero.mpr hxd; simp only [hx0, hxd, false_or]
      exact (four_mul_ite_and (h2 hx0).1 (h2 hxd0).1 (h2 hx0).2.1 (h2 hxd0).2.1).trans
        (by linear_combination (alpha_beta_quot p hp8 hx0 hxd0).1)) (by
      simp only [sub_self, zero_sub, hp8, not_szekeresCoset_zero, false_or, or_false, and_false,
        false_and, ite_false, zero_add, true_and, and_true, hd, Ne.symm hd, add_zero]
      linear_combination 2 * (h2 (neg_ne_zero.mpr hd)).2.1 + 2 * (h2 hd).2.1 +
        2 * cosetVal_neg p hp8 wBeta (by decide) d)
  · simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_one_zero,
      szekeresTournament_adj_zero_one, szekeresTournament_adj_one_one, false_and, ite_false,
      szekeresTournament_adj_zero_infty, add_zero, sub_zero, ← sum_add_distrib]
    simpa using sum_eq_half_of_eval p hp8 hd _ 1 (-1) 0 1 0 (fun x hx0 hxd ↦ by
      have hxd0 := sub_ne_zero.mpr hxd; simp only [hx0, false_or]
      exact (four_mul_ite_and (h2 hx0).1 (h2 hxd0).2.1 (h2 hx0).2.1 (h2 hxd0).2.2).trans
        (by linear_combination (alpha_beta_quot p hp8 hx0 hxd0).2)) (by
      simp only [sub_self, zero_sub, hp8, not_szekeresCoset_zero, or_false, and_false,
        false_and, ite_false, zero_add, add_zero, true_and]
      linear_combination 2 * (h2 (neg_ne_zero.mpr hd)).2.2 -
        2 * cosetVal_neg p hp8 wAlpha (by decide) d)
  · exact False.elim (hij ⟨rfl, rfl⟩)
  · simp only [szekeresTournament_adj_one_zero, szekeresTournament_adj_one_one,
      szekeresTournament_adj_one_infty, and_self, ite_true, sub_zero, ← sum_add_distrib]
    exact sum_eq_half_of_eval p hp8 hd _ (-1) (-1) 1 0 1 (fun x hx0 hxd ↦ by
      have hxd0 := sub_ne_zero.mpr hxd
      exact (four_mul_ite_and (h2 hx0).2.1 (h2 hxd0).2.1 (h2 hx0).2.2 (h2 hxd0).2.2).trans
        (by linear_combination (alpha_beta_quot p hp8 hx0 hxd0).1)) (by simp [hp8])
private lemma commonOut_translate (p : ℕ) (c : ZMod p) (u v : SzekeresVertex p) :
    commonOutCard p (szekeresTranslation p c u) (szekeresTranslation p c v) =
      commonOutCard p u v := by
  let φ := szekeresTranslation p c; dsimp only [commonOutCard]
  conv_rhs => rw [← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext w; obtain ⟨y, rfl⟩ := φ.surjective w
  simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, φ.injective.mem_set_image]
  exact and_congr φ.map_rel_iff φ.map_rel_iff
/-- **Szekeres's theorem**: for every prime `p` with `p % 8 = 5`, `szekeresTournament p` is a
doubly regular tournament with parameter `(p - 1) / 2` (order `2 * p + 1` and out-degree `p`). -/
theorem isDoublyRegularTournament_szekeresTournament (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 5) :
    Digraph.IsDoublyRegularTournament (szekeresTournament p) ((p - 1) / 2) := by
  refine ⟨⟨szekeresInfty p⟩, isTournament_szekeresTournament p hp8,
    isRegularOfDegree_szekeresTournament p hp8, fun u v huv ↦ ?_⟩
  have htr : ∀ (a b : ZMod p) (i j : Fin 2), commonOutCard p (Sum.inl (a, i)) (Sum.inl (b, j)) =
      commonOutCard p (Sum.inl (0, i)) (Sum.inl (b - a, j)) := fun a b i j ↦ by
    rw [← commonOut_translate p (-a), szekeresTranslation_apply_inl,
      szekeresTranslation_apply_inl, add_neg_cancel, ← sub_eq_add_neg]
  have h01 : ∀ d : ZMod p, commonOutCard p (Sum.inl (0, 0)) (Sum.inl (d, 1)) = (p - 1) / 2 :=
    fun d ↦ if hd : d = 0 then hd ▸ commonOut_zero_one_zero p hp8
      else commonOut_inl_inl_of_ne p hp8 hd 0 1 (by decide)
  have hinf : ∀ (a : ZMod p) (i : Fin 2),
      commonOutCard p (Sum.inl (a, i)) (szekeresInfty p) = (p - 1) / 2 := fun a i ↦ by
    rw [commonOutCard_eq_sum]; rcases fin2_cases i with rfl | rfl <;>
      simp only [szekeresTournament_adj_zero_zero, szekeresTournament_adj_one_zero,
        szekeresTournament_adj_zero_one, szekeresTournament_adj_one_one, sum_const_zero,
        szekeresTournament_adj_infty_zero, szekeresTournament_adj_infty_one, add_zero,
        szekeresTournament_adj_infty_infty, and_true, and_false, ite_false, ← card_filter]
    · exact card_filter_sub_coset_pair p hp8 a (by decide : (0 : ZMod 4) ≠ 1)
    · exact card_filter_sub_coset_pair p hp8 a (by decide : (0 : ZMod 4) ≠ 3)
  rcases u with ⟨a, i⟩ | u <;> rcases v with ⟨b, j⟩ | w
  · have hd : ∀ (h : i = j), b - a ≠ 0 := fun hij h ↦ huv (by rw [sub_eq_zero.mp h, hij])
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact (htr a b 0 0).trans (commonOut_inl_inl_of_ne p hp8 (hd rfl) 0 0 (by decide))
    · exact (htr a b 0 1).trans (h01 (b - a))
    · rw [Set.inter_comm]; exact (htr b a 0 1).trans (h01 (a - b))
    · exact (htr a b 1 1).trans (commonOut_inl_inl_of_ne p hp8 (hd rfl) 1 1 (by decide))
  · cases w; exact hinf a i
  · cases u; rw [Set.inter_comm]; exact hinf b j
  · cases u; cases w; exact (huv rfl).elim
/-- The vertex type `SzekeresVertex p` has cardinality `2 * p + 1`. -/
theorem card_szekeresVertex (p : ℕ) [NeZero p] : Fintype.card (SzekeresVertex p) = 2 * p + 1 := by
  change Fintype.card ((ZMod p × Fin 2) ⊕ Unit) = 2 * p + 1
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin,
    Fintype.card_unique]; ring

end Papers.arxiv_2609_25282
