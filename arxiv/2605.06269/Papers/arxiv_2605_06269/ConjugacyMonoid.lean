module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Mathew, Saina Sunny, "Edit Distance
   of Finite-Valued Transducers", arXiv:2605.06269, https://arxiv.org/abs/2605.06269. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06269.WordsConjugacy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Roots and the Conjugacy Monoid Theorem

This module proves the uniqueness of primitive roots and the Conjugacy Monoid Theorem: any
submonoid `M ⊆ B^* × B^*` consisting exclusively of conjugate word pairs admits a single common
left- or right-conjugator `s` of explicit bounded length. This algebraic characterization underpins
Proposition `prop:levboundconj` (`main.tex:296-298`) and the polynomial-time decidability of
bounded edit distance between functional transducers.

## Main definitions

* `Papers.arxiv_2605_06269.IsPrimitive`: primitive words (nonempty words that are not proper
  powers of any shorter word).

## Main results

* `Papers.arxiv_2605_06269.exists_primitive_root`,
  `Papers.arxiv_2605_06269.primitive_root_unique`: existence and uniqueness of primitive roots.
* `Papers.arxiv_2605_06269.conjugacy_monoid_two_roots`: bounded common conjugator when a
  conjugacy submonoid contains two distinct primitive roots.
* `Papers.arxiv_2605_06269.conjugacy_monoid_single_root`: bounded common conjugator when all
  nonempty elements of a conjugacy submonoid share a single primitive root.
-/

public section

namespace Papers.arxiv_2605_06269

/-! ### Primitive roots and the Conjugacy Monoid Theorem -/

section ConjugacyMonoid

variable {B : Type*}

private theorem drop_append_of_ge {α : Type*} {l₁ l₂ : List α} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).drop i = l₂.drop (i - l₁.length) := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

private theorem eq_append_drop_of_take_eq {α : Type*} {l x : List α} (h : l.take x.length = x) :
    l = x ++ l.drop x.length := by
  have := (List.take_append_drop x.length l).symm
  rwa [h] at this

/-- A nonempty word `r` is primitive if it is not a proper power of any shorter word. -/
def IsPrimitive (r : List B) : Prop :=
  r ≠ [] ∧ ∀ w k, r = wordPow w k → k = 1

/-- Every nonempty word is a positive power of some primitive word. -/
theorem exists_primitive_root {u : List B} (hu : u ≠ []) :
    ∃ r : List B, IsPrimitive r ∧ ∃ a ≥ 1, u = wordPow r a := by
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hp : IsPrimitive u
    · exact ⟨u, hp, 1, le_rfl, (wordPow_one u).symm⟩
    · unfold IsPrimitive at hp
      push Not at hp
      obtain ⟨w, k, huk, hk1⟩ := hp hu
      have hkne0 : k ≠ 0 := by
        intro h0; subst h0; simp only [wordPow_zero] at huk; exact hu huk
      have hk2 : 2 ≤ k := by omega
      have hwne : w ≠ [] := by
        intro h0; subst h0; simp only [wordPow_nil] at huk; exact hu huk
      have hwlt : w.length < n := by
        have hlen_eq := congrArg List.length huk
        rw [length_wordPow] at hlen_eq
        have hwpos : 0 < w.length := List.length_pos_of_ne_nil hwne
        have : 2 * w.length ≤ k * w.length := Nat.mul_le_mul_right w.length hk2
        omega
      obtain ⟨r, hrp, a, ha, hwr⟩ := ih w.length hwlt hwne rfl
      refine ⟨r, hrp, a * k, by nlinarith, ?_⟩
      rw [huk, hwr, ← wordPow_mul]

/-- A word `w` of length `p * a` with period `p` equals `wordPow (w.take p) a`. -/
theorem eq_wordPow_take_of_hasPeriod {w : List B} {p a : ℕ} (hp : 0 < p)
    (hper : HasPeriod p w) (hlen : w.length = a * p) :
    w = wordPow (w.take p) a := by
  cases a with
  | zero =>
    rw [Nat.zero_mul] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  | succ a' =>
    have hp_le : p ≤ w.length := by rw [hlen, Nat.succ_mul]; omega
    have htake_len : (w.take p).length = p := by rw [List.length_take]; omega
    have htake_ne : w.take p ≠ [] := by
      intro h0
      have := congrArg List.length h0
      rw [htake_len] at this
      simp at this
      omega
    apply List.ext_getElem
    · rw [length_wordPow, htake_len, hlen]
    · intro i hi1 hi2
      rw [wordPow_getElem htake_ne (a' + 1) i hi2, List.getElem_take]
      have hmod : i % p = (i % (w.take p).length) % p := by
        rw [htake_len, Nat.mod_mod]
      have hlt : i % (w.take p).length < w.length := by
        rw [htake_len]; have := Nat.mod_lt i hp; omega
      exact hasPeriod_mod_eq hp hper hi1 hlt hmod

/-- If `IsPrimitive r`, then `r` has no period `p` with `0 < p < r.length` dividing `r.length`. -/
theorem IsPrimitive.not_hasPeriod_of_dvd {r : List B} (hr : IsPrimitive r) {p : ℕ}
    (hp0 : 0 < p) (hplt : p < r.length) (hdvd : p ∣ r.length) : ¬ HasPeriod p r := by
  intro hper
  obtain ⟨a, ha⟩ := hdvd
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl
    · rw [Nat.mul_zero] at ha; omega
    · rw [Nat.mul_one] at ha; omega
  have heq := eq_wordPow_take_of_hasPeriod hp0 hper (by rw [ha, Nat.mul_comm])
  have h1 := hr.2 (r.take p) a heq
  omega

/-- Uniqueness of primitive roots: if `r₁^a = r₂^b` with `r₁, r₂` primitive and `a, b ≥ 1`,
then `r₁ = r₂`. -/
theorem primitive_root_unique {r₁ r₂ : List B} (h1 : IsPrimitive r₁) (h2 : IsPrimitive r₂)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (heq : wordPow r₁ a = wordPow r₂ b) :
    r₁ = r₂ := by
  have hpos1 : 0 < r₁.length := List.length_pos_of_ne_nil h1.1
  have hpos2 : 0 < r₂.length := List.length_pos_of_ne_nil h2.1
  let W := wordPow r₁ (a * (r₁.length + r₂.length))
  have hW_eq : W = wordPow r₂ (b * (r₁.length + r₂.length)) := by
    simp only [W, wordPow_mul, heq]
  have hp1 : HasPeriod r₁.length W := hasPeriod_wordPow r₁ _
  have hp2 : HasPeriod r₂.length W := by rw [hW_eq]; exact hasPeriod_wordPow r₂ _
  have hWlen : r₁.length + r₂.length - Nat.gcd r₁.length r₂.length ≤ W.length := by
    simp only [W, length_wordPow]
    have h1a : r₁.length + r₂.length ≤ a * (r₁.length + r₂.length) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have : a * (r₁.length + r₂.length) ≤ a * (r₁.length + r₂.length) * r₁.length :=
      Nat.le_mul_of_pos_right _ hpos1
    omega
  have hpg : HasPeriod (Nat.gcd r₁.length r₂.length) W := fine_wilf hpos1 hpos2 hp1 hp2 hWlen
  have hr1_pre : W.take r₁.length = r₁ := by
    have : ∃ m, a * (r₁.length + r₂.length) = m + 1 :=
      ⟨a * (r₁.length + r₂.length) - 1, by
        have := Nat.le_mul_of_pos_left (r₁.length + r₂.length) (by omega : 0 < a); omega⟩
    obtain ⟨m, hm⟩ := this
    simp only [W, hm, wordPow_succ, List.take_left]
  have hr2_pre : W.take r₂.length = r₂ := by
    rw [hW_eq]
    have : ∃ m, b * (r₁.length + r₂.length) = m + 1 :=
      ⟨b * (r₁.length + r₂.length) - 1, by
        have := Nat.le_mul_of_pos_left (r₁.length + r₂.length) (by omega : 0 < b); omega⟩
    obtain ⟨m, hm⟩ := this
    simp only [hm, wordPow_succ, List.take_left]
  have hg1 : Nat.gcd r₁.length r₂.length = r₁.length := by
    by_contra hne
    have hlt : Nat.gcd r₁.length r₂.length < r₁.length :=
      lt_of_le_of_ne (Nat.gcd_le_left _ hpos1) hne
    have hper1 : HasPeriod (Nat.gcd r₁.length r₂.length) r₁ := by
      have h := hasPeriod_take hpg r₁.length
      rwa [hr1_pre] at h
    exact h1.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hpos1) hlt (Nat.gcd_dvd_left _ _) hper1
  have hg2 : Nat.gcd r₁.length r₂.length = r₂.length := by
    by_contra hne
    have hlt : Nat.gcd r₁.length r₂.length < r₂.length :=
      lt_of_le_of_ne (Nat.gcd_le_right _ hpos2) hne
    have hper2 : HasPeriod (Nat.gcd r₁.length r₂.length) r₂ := by
      have h := hasPeriod_take hpg r₂.length
      rwa [hr2_pre] at h
    exact h2.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hpos1) hlt
      (Nat.gcd_dvd_right _ _) hper2
  have hlenEq : r₁.length = r₂.length := hg1.symm.trans hg2
  rw [← hr1_pre, hlenEq, hr2_pre]

/-- Rotation preserves primitivity. -/
theorem IsPrimitive.rotate {r : List B} (hr : IsPrimitive r) (k : ℕ) :
    IsPrimitive (r.rotate k) := by
  constructor
  · intro h
    apply hr.1
    have := congrArg List.length h
    simp only [List.length_rotate, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this
  · intro w m hm
    have hlen : r.length = m * w.length := by
      have := congrArg List.length hm
      simp only [List.length_rotate, length_wordPow] at this
      exact this
    by_cases hm0 : m = 0
    · subst hm0; rw [Nat.zero_mul] at hlen; exact absurd (List.eq_nil_of_length_eq_zero hlen) hr.1
    · have hm1 : 1 ≤ m := by omega
      have hwne : w ≠ [] := by
        intro hw; subst hw; simp only [List.length_nil, Nat.mul_zero] at hlen
        exact hr.1 (List.eq_nil_of_length_eq_zero hlen)
      have hrot_back : (r.rotate k).rotate (r.length - k % r.length) = r := by
        rw [List.rotate_rotate]
        have hpos : 0 < r.length := List.length_pos_of_ne_nil hr.1
        have hlt : k % r.length < r.length := Nat.mod_lt k hpos
        have hmod0 : (k + (r.length - k % r.length)) % r.length = 0 := by
          have h1 : (k + (r.length - k % r.length)) % r.length =
              (k % r.length + (r.length - k % r.length)) % r.length := by
            rw [Nat.add_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
          rw [h1, Nat.add_sub_cancel' (Nat.le_of_lt hlt), Nat.mod_self]
        rw [← List.rotate_mod, hmod0, List.rotate_zero]
      have hpow_rot : ∀ j, (wordPow w m).rotate j = wordPow (w.rotate (j % w.length)) m := by
        intro j
        have hwpos : 0 < w.length := List.length_pos_of_ne_nil hwne
        apply List.ext_getElem
        · simp [length_wordPow]
        · intro i hi1 hi2
          rw [List.length_rotate, length_wordPow] at hi1
          have hrot_ne : w.rotate (j % w.length) ≠ [] := by
            intro h; apply hwne
            have := congrArg List.length h
            simp only [List.length_rotate, List.length_nil] at this
            exact List.eq_nil_of_length_eq_zero this
          rw [List.getElem_rotate, wordPow_getElem hwne m _ (by
              rw [length_wordPow]; exact Nat.mod_lt _ (Nat.mul_pos (by omega) hwpos)),
            wordPow_getElem hrot_ne m i hi2, List.getElem_rotate]
          simp only [List.length_rotate, length_wordPow]
          congr 1
          have hdvd : w.length ∣ m * w.length := dvd_mul_left _ _
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
      have hreq : r = wordPow (w.rotate ((r.length - k % r.length) % w.length)) m :=
        hrot_back.symm.trans (by rw [hm, hpow_rot])
      exact hr.2 _ m hreq

/-- If `u = wordPow r a` (`a ≥ 1`, `IsPrimitive r`) and `u ~r v`, then `v = wordPow r' a` for a
primitive rotation `r'` of `r`. -/
theorem wordConjugate_wordPow_primitive {r v : List B} (hr : IsPrimitive r) {a : ℕ} (ha : 1 ≤ a)
    (hconj : WordConjugate (wordPow r a) v) :
    ∃ r' : List B, IsPrimitive r' ∧ WordConjugate r r' ∧ v = wordPow r' a := by
  obtain ⟨k, rfl⟩ := hconj
  have hrpos : 0 < r.length := List.length_pos_of_ne_nil hr.1
  let r' := r.rotate (k % r.length)
  refine ⟨r', hr.rotate _, ⟨k % r.length, rfl⟩, ?_⟩
  apply List.ext_getElem
  · simp [r', length_wordPow]
  · intro i hi1 hi2
    rw [List.length_rotate, length_wordPow] at hi1
    have hr'ne : r' ≠ [] := (hr.rotate _).1
    rw [List.getElem_rotate, wordPow_getElem hr.1 a _ (by
        rw [length_wordPow]; exact Nat.mod_lt _ (Nat.mul_pos (by omega) hrpos)),
      wordPow_getElem hr'ne a i hi2, List.getElem_rotate]
    simp only [r', List.length_rotate, length_wordPow]
    congr 1
    have hdvd : r.length ∣ a * r.length := dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

/-- Fine–Wilf consequence for primitive roots: if `wordPow r₁ n` and `wordPow r₂ m` share a factor
of length `≥ |r₁| + |r₂|` with `r₁, r₂` primitive, then `|r₁| = |r₂|`. -/
theorem length_eq_of_common_factor_primitive {r₁ r₂ z : List B}
    (h1 : IsPrimitive r₁) (h2 : IsPrimitive r₂) {n m : ℕ}
    (hz1 : z <:+: wordPow r₁ n) (hz2 : z <:+: wordPow r₂ m)
    (hlen : r₁.length + r₂.length ≤ z.length) :
    r₁.length = r₂.length := by
  have hp1 : 0 < r₁.length := List.length_pos_of_ne_nil h1.1
  have hp2 : 0 < r₂.length := List.length_pos_of_ne_nil h2.1
  have hper_of_infix : ∀ (r : List B) (k : ℕ), z <:+: wordPow r k → HasPeriod r.length z := by
    intro r k ⟨pre, suf, heq⟩
    have hdrop := hasPeriod_drop (hasPeriod_wordPow r k) pre.length
    have htake := hasPeriod_take hdrop z.length
    have hzeq : ((wordPow r k).drop pre.length).take z.length = z := by
      rw [← heq, List.append_assoc, List.drop_left, List.take_left]
    rwa [hzeq] at htake
  have hper1 := hper_of_infix r₁ n hz1
  have hper2 := hper_of_infix r₂ m hz2
  have hperg : HasPeriod (Nat.gcd r₁.length r₂.length) z :=
    fine_wilf hp1 hp2 hper1 hper2 (by omega)
  have hz1' : z.take r₁.length <:+: wordPow r₁ n := (List.take_prefix _ _).isInfix.trans hz1
  have hz1_len : (z.take r₁.length).length = r₁.length := by rw [List.length_take]; omega
  obtain ⟨k₁, hk₁⟩ := (factor_wordPow_isRotated hz1' hz1_len).symm
  have hprim1' : IsPrimitive (z.take r₁.length) := hk₁ ▸ h1.rotate k₁
  have hgcd1 : Nat.gcd r₁.length r₂.length = r₁.length := by
    by_contra hne
    have hlt : Nat.gcd r₁.length r₂.length < (z.take r₁.length).length := by
      rw [hz1_len]; exact lt_of_le_of_ne (Nat.gcd_le_left _ hp1) hne
    have hdvd1 : Nat.gcd r₁.length r₂.length ∣ (z.take r₁.length).length := by
      rw [hz1_len]; exact Nat.gcd_dvd_left _ _
    exact hprim1'.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hp1) hlt hdvd1
      (hasPeriod_take hperg r₁.length)
  have hz2' : z.take r₂.length <:+: wordPow r₂ m := (List.take_prefix _ _).isInfix.trans hz2
  have hz2_len : (z.take r₂.length).length = r₂.length := by rw [List.length_take]; omega
  obtain ⟨k₂, hk₂⟩ := (factor_wordPow_isRotated hz2' hz2_len).symm
  have hprim2' : IsPrimitive (z.take r₂.length) := hk₂ ▸ h2.rotate k₂
  have hgcd2 : Nat.gcd r₁.length r₂.length = r₂.length := by
    by_contra hne
    have hlt : Nat.gcd r₁.length r₂.length < (z.take r₂.length).length := by
      rw [hz2_len]; exact lt_of_le_of_ne (Nat.gcd_le_right _ hp2) hne
    have hdvd2 : Nat.gcd r₁.length r₂.length ∣ (z.take r₂.length).length := by
      rw [hz2_len]; exact Nat.gcd_dvd_right _ _
    exact hprim2'.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hp1) hlt hdvd2
      (hasPeriod_take hperg r₂.length)
  exact hgcd1.symm.trans hgcd2

/-- If a word `W` of period `p` contains `r₁ ++ r₂` as a contiguous factor where `|r₁| = |r₂| = p`,
then `r₁ = r₂`. -/
private theorem eq_of_append_infix_hasPeriod {W r₁ r₂ : List B} {p : ℕ}
    (hper : HasPeriod p W) (h1 : r₁.length = p) (h2 : r₂.length = p)
    (hsub : r₁ ++ r₂ <:+: W) : r₁ = r₂ := by
  obtain ⟨pre, suf, heq⟩ := hsub
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi1 hi2
  have hW := hper (pre.length + i) (by
    rw [← heq, List.length_append, List.length_append, List.length_append]; omega)
  have hL : W[pre.length + i]'(by
      rw [← heq, List.length_append, List.length_append, List.length_append]; omega) =
      r₁[i]'hi1 := by
    rw [List.getElem_of_eq heq.symm,
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega),
      List.getElem_append_left (by omega)]
    congr 1; omega
  have hR : W[pre.length + i + p]'(by
      rw [← heq, List.length_append, List.length_append, List.length_append]; omega) =
      r₂[i]'hi2 := by
    rw [List.getElem_of_eq heq.symm,
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  rw [← hL, ← hR]
  exact hW

/-- The 6-line common conjugator extraction: if `u₁^n ++ u₂^m = x ++ y`, `v₁^n ++ v₂^m = y ++ x`,
`|u₁| = |v₁|`, `|u₂| = |v₂|`, `|x| ≤ (n - 1) * |u₁|`, and `|x| ≤ (m - 1) * |u₂|` (with `n, m ≥ 1`),
then `u₁ ++ x = x ++ v₁` and `u₂ ++ x = x ++ v₂`. -/
private theorem comm_of_short_split {u₁ v₁ u₂ v₂ x y : List B} {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl1 : u₁.length = v₁.length) (hl2 : u₂.length = v₂.length)
    (hxy : wordPow u₁ n ++ wordPow u₂ m = x ++ y)
    (hyx : wordPow v₁ n ++ wordPow v₂ m = y ++ x)
    (hx1 : x.length ≤ (n - 1) * u₁.length) (hx2 : x.length ≤ (m - 1) * u₂.length) :
    u₁ ++ x = x ++ v₁ ∧ u₂ ++ x = x ++ v₂ := by
  have hleU1 : x.length ≤ (wordPow u₁ n).length := by
    rw [length_wordPow]; have := Nat.mul_le_mul_right u₁.length (Nat.sub_le n 1); omega
  have hleU2 : x.length ≤ (wordPow u₂ m).length := by
    rw [length_wordPow]; have := Nat.mul_le_mul_right u₂.length (Nat.sub_le m 1); omega
  set w₁ := (wordPow u₁ n).drop x.length
  have hU1 : wordPow u₁ n = x ++ w₁ := by
    have hpre : (wordPow u₁ n).take x.length = x := by
      have := congrArg (List.take x.length) hxy
      rw [List.take_append_of_le_length hleU1, List.take_left] at this
      exact this
    exact eq_append_drop_of_take_eq hpre
  have hy_eq : y = w₁ ++ wordPow u₂ m := by
    rw [hU1, List.append_assoc] at hxy
    exact (List.append_cancel_left hxy).symm
  set x' := (wordPow u₂ m).take x.length
  set w₂ := (wordPow u₂ m).drop x.length
  have hU2 : wordPow u₂ m = x' ++ w₂ := (List.take_append_drop _ _).symm
  have hx'len : x'.length = x.length := by rw [List.length_take]; omega
  have hVsplit : wordPow v₁ n ++ wordPow v₂ m = (w₁ ++ x') ++ (w₂ ++ x) := by
    rw [hyx, hy_eq, hU2]; simp [List.append_assoc]
  have hw1x'_len : (w₁ ++ x').length = (wordPow v₁ n).length := by
    have := congrArg List.length hU1
    simp only [List.length_append, length_wordPow, hx'len, hl1] at this ⊢
    omega
  obtain ⟨hV1, hV2⟩ := List.append_inj hVsplit hw1x'_len.symm
  constructor
  · have hkey : wordPow u₁ n ++ x' = x ++ wordPow v₁ n := by
      rw [hU1, hV1, List.append_assoc]
    have hUn : wordPow u₁ n = u₁ ++ wordPow u₁ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ]
    have hVn : wordPow v₁ n = v₁ ++ wordPow v₁ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ]
    have hx_pre_prev : (wordPow u₁ (n - 1)).take x.length = x := by
      have hU1_right : wordPow u₁ n = wordPow u₁ (n - 1) ++ u₁ := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, wordPow_succ_right]
      have h1 := congrArg (List.take x.length) (hU1_right.symm.trans hU1)
      rw [List.take_append_of_le_length (by rw [length_wordPow]; exact hx1),
        List.take_left] at h1
      exact h1
    have hpre_L : (wordPow u₁ n ++ x').take (u₁.length + x.length) = u₁ ++ x := by
      rw [hUn, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left,
        List.take_append_of_le_length (by rw [length_wordPow]; exact hx1), hx_pre_prev]
    have hpre_R : (x ++ wordPow v₁ n).take (u₁.length + x.length) = x ++ v₁ := by
      rw [hVn, ← List.append_assoc, hl1, Nat.add_comm, List.take_left' (by simp)]
    rw [← hpre_L, hkey, hpre_R]
  · have hkey : wordPow u₂ m ++ x = x' ++ wordPow v₂ m := by
      rw [hU2, hV2, List.append_assoc]
    have hUm : wordPow u₂ m = wordPow u₂ (m - 1) ++ u₂ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ_right]
    have hVm : wordPow v₂ m = wordPow v₂ (m - 1) ++ v₂ := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ_right]
    have hV2_left : wordPow v₂ m = v₂ ++ wordPow v₂ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, wordPow_succ]
    have hx_suf_prev : (wordPow v₂ (m - 1)).drop ((m - 1) * u₂.length - x.length) = x := by
      have hlenV2 : (wordPow v₂ m).length = w₂.length + x.length := by
        rw [hV2, List.length_append]
      have hdrop := congrArg (List.drop w₂.length) (hV2_left.symm.trans hV2)
      rw [List.drop_left] at hdrop
      have hlenVm : (wordPow v₂ m).length = m * u₂.length := by rw [length_wordPow, hl2]
      have hmul_eq : m * u₂.length = (m - 1) * u₂.length + u₂.length := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.succ_mul]
      have hle_v2 : v₂.length ≤ w₂.length := by omega
      rw [drop_append_of_ge hle_v2] at hdrop
      have hidx : w₂.length - v₂.length = (m - 1) * u₂.length - x.length := by omega
      rw [← hidx]
      exact hdrop
    have hsuf_L : (wordPow u₂ m ++ x).drop ((m - 1) * u₂.length) = u₂ ++ x := by
      rw [hUm, List.append_assoc, List.drop_left' (by rw [length_wordPow])]
    have hsuf_R : (x' ++ wordPow v₂ m).drop ((m - 1) * u₂.length) = x ++ v₂ := by
      rw [hVm]
      have hlen_pre : (x' ++ wordPow v₂ (m - 1)).length = x.length + (m - 1) * u₂.length := by
        rw [List.length_append, hx'len, length_wordPow, hl2]
      have hle_drop : (m - 1) * u₂.length ≤ (x' ++ wordPow v₂ (m - 1)).length := by omega
      rw [← List.append_assoc, List.drop_append_of_le_length hle_drop]
      congr 1
      rw [drop_append_of_ge (by omega), hx'len]
      exact hx_suf_prev
    rw [← hsuf_L, hkey, hsuf_R]

/-- **Two-element bounded common conjugator lemma**: if `(u₁, v₁)` and `(u₂, v₂)` are conjugate
pairs with distinct primitive roots `r₁ ≠ r₂` and `u₁^n ++ u₂^m ~r v₁^n ++ v₂^m` for all `n, m`,
then there is a common left- or right-conjugator `s` of length at most `2 * (|r₁| + |r₂|)`. -/
theorem exists_common_conjugator_two {u₁ v₁ u₂ v₂ r₁ r₂ : List B} {a₁ a₂ : ℕ}
    (hr₁ : IsPrimitive r₁) (hr₂ : IsPrimitive r₂) (hne : r₁ ≠ r₂)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hu₁ : u₁ = wordPow r₁ a₁) (hu₂ : u₂ = wordPow r₂ a₂)
    (hconj1 : WordConjugate u₁ v₁) (hconj2 : WordConjugate u₂ v₂)
    (hmix : ∀ n m : ℕ, WordConjugate (wordPow u₁ n ++ wordPow u₂ m)
      (wordPow v₁ n ++ wordPow v₂ m)) :
    ∃ s : List B, s.length ≤ 2 * (r₁.length + r₂.length) ∧
      ((u₁ ++ s = s ++ v₁ ∧ u₂ ++ s = s ++ v₂) ∨
       (s ++ u₁ = v₁ ++ s ∧ s ++ u₂ = v₂ ++ s)) := by
  obtain ⟨r₁', hr₁', _, hv₁⟩ := wordConjugate_wordPow_primitive hr₁ ha₁ (hu₁ ▸ hconj1)
  obtain ⟨r₂', hr₂', _, hv₂⟩ := wordConjugate_wordPow_primitive hr₂ ha₂ (hu₂ ▸ hconj2)
  have hl1 : u₁.length = v₁.length := wordConjugate_length_eq hconj1
  have hl2 : u₂.length = v₂.length := wordConjugate_length_eq hconj2
  have hpr1 : 0 < r₁.length := List.length_pos_of_ne_nil hr₁.1
  have hpr2 : 0 < r₂.length := List.length_pos_of_ne_nil hr₂.1
  have hu1pos : 0 < u₁.length := by rw [hu₁, length_wordPow]; exact Nat.mul_pos (by omega) hpr1
  have hu2pos : 0 < u₂.length := by rw [hu₂, length_wordPow]; exact Nat.mul_pos (by omega) hpr2
  set P := r₁.length + r₂.length
  set m := 6 * P + 1
  set n := m * u₂.length + 6 * P + 1
  set U₁ := wordPow u₁ n
  set U₂ := wordPow u₂ m
  set V₁ := wordPow v₁ n
  set V₂ := wordPow v₂ m
  have ha1n_pos : 1 ≤ a₁ * n := Nat.mul_pos (by omega) (by omega)
  have ha2m_pos : 1 ≤ a₂ * m := Nat.mul_pos (by omega) (by omega)
  have hU1_pow : U₁ = wordPow r₁ (a₁ * n) := by simp only [U₁, hu₁, ← wordPow_mul]
  have hU2_pow : U₂ = wordPow r₂ (a₂ * m) := by simp only [U₂, hu₂, ← wordPow_mul]
  have hV1_pow : V₁ = wordPow r₁' (a₁ * n) := by simp only [V₁, hv₁, ← wordPow_mul]
  have hV2_pow : V₂ = wordPow r₂' (a₂ * m) := by simp only [V₂, hv₂, ← wordPow_mul]
  have hU1_len : U₁.length = n * u₁.length := length_wordPow u₁ n
  have hU2_len : U₂.length = m * u₂.length := length_wordPow u₂ m
  have hV1_len : V₁.length = U₁.length := by rw [length_wordPow, hU1_len, hl1]
  have hV2_len : V₂.length = U₂.length := by rw [length_wordPow, hU2_len, hl2]
  have hU2_ge : 6 * P ≤ U₂.length := by
    rw [hU2_len]; have := Nat.le_mul_of_pos_right m hu2pos; omega
  have hU1_ge : U₂.length + 6 * P ≤ U₁.length := by
    rw [hU1_len, hU2_len]; have := Nat.le_mul_of_pos_right n hu1pos; omega
  have hr1r1'_len : r₁'.length = r₁.length := by
    have h1 := congrArg List.length hv₁; rw [length_wordPow] at h1
    have h2 := congrArg List.length hu₁; rw [length_wordPow] at h2
    exact ((Nat.mul_right_inj (by omega)).mp (by omega : a₁ * r₁.length = a₁ * r₁'.length)).symm
  have hr2r2'_len : r₂'.length = r₂.length := by
    have h1 := congrArg List.length hv₂; rw [length_wordPow] at h1
    have h2 := congrArg List.length hu₂; rw [length_wordPow] at h2
    exact ((Nat.mul_right_inj (by omega)).mp (by omega : a₂ * r₂.length = a₂ * r₂'.length)).symm
  obtain ⟨x, y, hxy, hyx⟩ := wordConjugate_iff_exists_append.mp (hmix n m)
  change U₁ ++ U₂ = x ++ y at hxy
  change V₁ ++ V₂ = y ++ x at hyx
  have hP_def : P = r₁.length + r₂.length := rfl
  have hm_def : m = 6 * P + 1 := rfl
  have hn_def : n = m * u₂.length + 6 * P + 1 := rfl
  have hxy_len : x.length + y.length = U₁.length + U₂.length := by
    have := congrArg List.length hxy
    simp only [List.length_append] at this
    omega
  have hseam : ∀ (k : ℕ), k + r₁.length ≤ U₁.length →
      r₁ ++ r₂ <:+: U₁.drop k ++ U₂ := fun k hk ↦ by
    have hU1_end : ∃ pre1, U₁.drop k = pre1 ++ r₁ := by
      have hU1' : U₁ = wordPow r₁ (a₁ * n - 1) ++ r₁ := by
        rw [hU1_pow]; conv_lhs => rw [show a₁ * n = (a₁ * n - 1) + 1 by omega, wordPow_succ_right]
      refine ⟨(wordPow r₁ (a₁ * n - 1)).drop k, ?_⟩
      rw [hU1', List.drop_append_of_le_length]
      have := congrArg List.length hU1'; simp only [List.length_append] at this; omega
    have hU2_beg : ∃ suf2, U₂ = r₂ ++ suf2 := by
      refine ⟨wordPow r₂ (a₂ * m - 1), ?_⟩
      rw [hU2_pow]; conv_lhs => rw [show a₂ * m = (a₂ * m - 1) + 1 by omega, wordPow_succ]
    obtain ⟨pre1, hpre1⟩ := hU1_end
    obtain ⟨suf2, hsuf2⟩ := hU2_beg
    exact ⟨pre1, suf2, by rw [hpre1, hsuf2]; simp [List.append_assoc]⟩
  have hshort : x.length ≤ 2 * P ∨ y.length ≤ 2 * P := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hx_gt, hy_gt⟩
    by_cases hA : x.length ≤ U₁.length - 2 * P
    · let dlen := min x.length V₂.length
      have hdlen_ge : 2 * P ≤ dlen := le_min (by omega) (by omega)
      have hx_pre_U1 : x <:+: U₁ := by
        have hpre : U₁.take x.length = x := by
          have := congrArg (List.take x.length) hxy
          rw [List.take_append_of_le_length (by omega), List.take_left] at this
          exact this
        exact ⟨[], U₁.drop x.length,
          by rw [List.nil_append]; exact (eq_append_drop_of_take_eq hpre).symm⟩
      let z := x.drop (x.length - dlen)
      have hz_len : z.length = dlen := by simp only [z, List.length_drop]; omega
      have hz_U1 : z <:+: wordPow r₁ (a₁ * n) := by
        rw [← hU1_pow]; exact (List.drop_suffix _ _).isInfix.trans hx_pre_U1
      have hz_V2 : z <:+: wordPow r₂' (a₂ * m) := by
        rw [← hV2_pow]
        have hx_suf : (V₁ ++ V₂).drop y.length = x := by
          have := congrArg (List.drop y.length) hyx; rw [List.drop_left] at this; exact this
        have hz_eq : V₂.drop (V₂.length - dlen) = z := by
          have := congrArg (List.drop (x.length - dlen)) hx_suf
          rw [List.drop_drop, drop_append_of_ge (by omega)] at this
          have hidx : y.length + (x.length - dlen) - V₁.length = V₂.length - dlen := by omega
          rw [hidx] at this
          exact this
        rw [← hz_eq]
        exact (List.drop_suffix _ _).isInfix
      have hr1r2'_len : r₁.length = r₂'.length :=
        length_eq_of_common_factor_primitive hr₁ hr₂' hz_U1 hz_V2 (by rw [hz_len]; omega)
      have hr1r2_len : r₁.length = r₂.length := hr1r2'_len.trans hr2r2'_len
      have hy_eq : y = U₁.drop x.length ++ U₂ := by
        have := congrArg (List.drop x.length) hxy
        rw [List.drop_append_of_le_length (by omega), List.drop_left] at this
        exact this.symm
      have htake_y : y.take (U₁.length - x.length + r₂.length) <:+: V₁ := by
        have hpre : (V₁ ++ V₂).take (U₁.length - x.length + r₂.length) =
            y.take (U₁.length - x.length + r₂.length) := by
          rw [hyx, List.take_append_of_le_length (by omega)]
        rw [List.take_append_of_le_length (by omega)] at hpre
        rw [← hpre]
        exact (List.take_prefix _ _).isInfix
      have hseam_in : r₁ ++ r₂ <:+: y.take (U₁.length - x.length + r₂.length) := by
        have hdrop_eq : y.take (U₁.length - x.length + r₂.length) =
            U₁.drop x.length ++ U₂.take r₂.length := by
          rw [hy_eq, List.take_append, List.length_drop, List.take_of_length_le (by
            rw [List.length_drop]; omega), Nat.add_sub_cancel_left]
        rw [hdrop_eq]
        have hU2_take : U₂.take r₂.length = r₂ := by
          rw [hU2_pow]
          have : ∃ c, a₂ * m = c + 1 := ⟨a₂ * m - 1, by omega⟩
          obtain ⟨c, hc⟩ := this
          rw [hc, wordPow_succ, List.take_left]
        rw [hU2_take]
        have hU1_end : ∃ pre1, U₁.drop x.length = pre1 ++ r₁ := by
          have hU1' : U₁ = wordPow r₁ (a₁ * n - 1) ++ r₁ := by
            rw [hU1_pow]
            conv_lhs => rw [show a₁ * n = (a₁ * n - 1) + 1 by omega, wordPow_succ_right]
          refine ⟨(wordPow r₁ (a₁ * n - 1)).drop x.length, ?_⟩
          rw [hU1', List.drop_append_of_le_length]
          have := congrArg List.length hU1'; simp only [List.length_append] at this; omega
        obtain ⟨pre1, hpre1⟩ := hU1_end
        exact ⟨pre1, [], by rw [hpre1]; simp [List.append_assoc]⟩
      have hV1_per : HasPeriod r₁.length V₁ := by
        rw [← hr1r1'_len, hV1_pow]; exact hasPeriod_wordPow r₁' _
      exact hne (eq_of_append_infix_hasPeriod hV1_per rfl hr1r2_len.symm (hseam_in.trans htake_y))
    · by_cases hB : x.length < U₁.length + 2 * P
      · have hy_lt : y.length < V₁.length := by omega
        have hy_pre_V1 : y <:+: V₁ := by
          have hpre : V₁.take y.length = y := by
            have := congrArg (List.take y.length) hyx
            rw [List.take_append_of_le_length (by omega), List.take_left] at this
            exact this
          exact ⟨[], V₁.drop y.length,
            by rw [List.nil_append]; exact (eq_append_drop_of_take_eq hpre).symm⟩
        let dlen := min y.length U₂.length
        have hdlen_ge : 4 * P ≤ dlen := le_min (by omega) (by omega)
        let z := y.drop (y.length - dlen)
        have hz_len : z.length = dlen := by simp only [z, List.length_drop]; omega
        have hz_V1 : z <:+: wordPow r₁' (a₁ * n) := by
          rw [← hV1_pow]; exact (List.drop_suffix _ _).isInfix.trans hy_pre_V1
        have hz_U2 : z <:+: wordPow r₂ (a₂ * m) := by
          rw [← hU2_pow]
          have hy_suf : (U₁ ++ U₂).drop x.length = y := by
            have := congrArg (List.drop x.length) hxy; rw [List.drop_left] at this; exact this
          have hz_eq : U₂.drop (U₂.length - dlen) = z := by
            have := congrArg (List.drop (y.length - dlen)) hy_suf
            rw [List.drop_drop, drop_append_of_ge (by omega)] at this
            have hidx : x.length + (y.length - dlen) - U₁.length = U₂.length - dlen := by omega
            rw [hidx] at this
            exact this
          rw [← hz_eq]
          exact (List.drop_suffix _ _).isInfix
        have hr1'r2_len : r₁'.length = r₂.length :=
          length_eq_of_common_factor_primitive hr₁' hr₂ hz_V1 hz_U2 (by rw [hz_len]; omega)
        have hr1r2_len : r₁.length = r₂.length := hr1r1'_len.symm.trans hr1'r2_len
        have hx_eq : x = V₁.drop y.length ++ V₂ := by
          have := congrArg (List.drop y.length) hyx
          rw [List.drop_append_of_le_length (by omega), List.drop_left] at this
          exact this.symm
        have htake_x : x.take (V₁.length - y.length + r₂'.length) <:+: U₁ := by
          have hpre : (U₁ ++ U₂).take (V₁.length - y.length + r₂'.length) =
              x.take (V₁.length - y.length + r₂'.length) := by
            rw [hxy, List.take_append_of_le_length (by omega)]
          rw [List.take_append_of_le_length (by omega)] at hpre
          rw [← hpre]
          exact (List.take_prefix _ _).isInfix
        have hseamV : r₁' ++ r₂' <:+: x.take (V₁.length - y.length + r₂'.length) := by
          have hdrop_eq : x.take (V₁.length - y.length + r₂'.length) =
              V₁.drop y.length ++ V₂.take r₂'.length := by
            rw [hx_eq, List.take_append, List.length_drop, List.take_of_length_le (by
              rw [List.length_drop]; omega), Nat.add_sub_cancel_left]
          rw [hdrop_eq]
          have hV2_take : V₂.take r₂'.length = r₂' := by
            rw [hV2_pow]
            have : ∃ c, a₂ * m = c + 1 := ⟨a₂ * m - 1, by omega⟩
            obtain ⟨c, hc⟩ := this
            rw [hc, wordPow_succ, List.take_left]
          rw [hV2_take]
          have hV1_end : ∃ pre1, V₁.drop y.length = pre1 ++ r₁' := by
            have hV1' : V₁ = wordPow r₁' (a₁ * n - 1) ++ r₁' := by
              rw [hV1_pow]
              conv_lhs => rw [show a₁ * n = (a₁ * n - 1) + 1 by omega, wordPow_succ_right]
            refine ⟨(wordPow r₁' (a₁ * n - 1)).drop y.length, ?_⟩
            rw [hV1', List.drop_append_of_le_length]
            have := congrArg List.length hV1'; simp only [List.length_append] at this; omega
          obtain ⟨pre1, hpre1⟩ := hV1_end
          exact ⟨pre1, [], by rw [hpre1]; simp [List.append_assoc]⟩
        have hU1_per : HasPeriod r₁.length U₁ := by rw [hU1_pow]; exact hasPeriod_wordPow r₁ _
        have hr1'eq : r₁' = r₂' :=
          eq_of_append_infix_hasPeriod hU1_per hr1r1'_len (hr2r2'_len.trans hr1r2_len.symm)
            (hseamV.trans htake_x)
        have hVtot : V₁ ++ V₂ = wordPow r₁' (a₁ * n + a₂ * m) := by
          rw [hV1_pow, hV2_pow, ← hr1'eq, wordPow_add]
        have hUtot_per : HasPeriod r₁.length (U₁ ++ U₂) := by
          have hrot : WordConjugate (wordPow r₁' (a₁ * n + a₂ * m)) (U₁ ++ U₂) := by
            rw [← hVtot, hxy, hyx]
            exact List.isRotated_append
          obtain ⟨r'', _, _, hUeq⟩ :=
            wordConjugate_wordPow_primitive hr₁' (by omega) hrot
          have hr''len : r''.length = r₁.length := by
            have h1 := congrArg List.length hUeq
            have h2 := congrArg List.length hVtot
            simp only [List.length_append, length_wordPow] at h1 h2
            have : (a₁ * n + a₂ * m) * r''.length = (a₁ * n + a₂ * m) * r₁'.length := by omega
            exact ((Nat.mul_right_inj (by omega)).mp this).trans hr1r1'_len
          rw [hUeq, ← hr''len]
          exact hasPeriod_wordPow r'' _
        exact hne (eq_of_append_infix_hasPeriod hUtot_per rfl hr1r2_len.symm
          (by simpa using hseam 0 (by omega)))
      · have hy_suf_U2 : y <:+: wordPow r₂ (a₂ * m) := by
          rw [← hU2_pow]
          have hy_eq : U₂.drop (x.length - U₁.length) = y := by
            have := congrArg (List.drop x.length) hxy
            rw [drop_append_of_ge (by omega), List.drop_left] at this
            exact this
          rw [← hy_eq]
          exact (List.drop_suffix _ _).isInfix
        have hy_pre_V1 : y <:+: wordPow r₁' (a₁ * n) := by
          rw [← hV1_pow]
          have hy_eq : V₁.take y.length = y := by
            have := congrArg (List.take y.length) hyx
            rw [List.take_append_of_le_length (by omega), List.take_left] at this
            exact this
          rw [← hy_eq]
          exact (List.take_prefix _ _).isInfix
        have hr1'r2_len : r₁'.length = r₂.length :=
          length_eq_of_common_factor_primitive hr₁' hr₂ hy_pre_V1 hy_suf_U2 (by omega)
        have hr1r2_len : r₁.length = r₂.length := hr1r1'_len.symm.trans hr1'r2_len
        have hx_drop : x.drop (V₁.length - y.length) = V₂ := by
          have h1 := congrArg (List.drop V₁.length) hyx
          rw [List.drop_left, drop_append_of_ge (by omega)] at h1
          exact h1.symm
        have hx_eq : x = U₁ ++ U₂.take (x.length - U₁.length) := by
          have := congrArg (List.take x.length) hxy
          rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at this
          exact this.symm
        have hseam_in_V2 : r₁ ++ r₂ <:+: V₂ := by
          rw [← hx_drop, hx_eq, List.drop_append_of_le_length (by omega)]
          have hU2_take : ∃ suf2, U₂.take (x.length - U₁.length) = r₂ ++ suf2 := by
            have hle : r₂.length ≤ x.length - U₁.length := by omega
            refine ⟨(U₂.take (x.length - U₁.length)).drop r₂.length, ?_⟩
            have hpre : (U₂.take (x.length - U₁.length)).take r₂.length = r₂ := by
              rw [List.take_take, min_eq_left hle, hU2_pow]
              have : ∃ c, a₂ * m = c + 1 := ⟨a₂ * m - 1, by omega⟩
              obtain ⟨c, hc⟩ := this
              rw [hc, wordPow_succ, List.take_left]
            exact eq_append_drop_of_take_eq hpre
          have hU1_end : ∃ pre1, U₁.drop (V₁.length - y.length) = pre1 ++ r₁ := by
            have hU1' : U₁ = wordPow r₁ (a₁ * n - 1) ++ r₁ := by
              rw [hU1_pow]
              conv_lhs => rw [show a₁ * n = (a₁ * n - 1) + 1 by omega, wordPow_succ_right]
            refine ⟨(wordPow r₁ (a₁ * n - 1)).drop (V₁.length - y.length), ?_⟩
            rw [hU1', List.drop_append_of_le_length]
            have := congrArg List.length hU1'; simp only [List.length_append] at this; omega
          obtain ⟨pre1, hpre1⟩ := hU1_end
          obtain ⟨suf2, hsuf2⟩ := hU2_take
          exact ⟨pre1, suf2, by rw [hpre1, hsuf2]; simp [List.append_assoc]⟩
        have hV2_per : HasPeriod r₁.length V₂ := by
          rw [hr1r2_len, ← hr2r2'_len, hV2_pow]; exact hasPeriod_wordPow r₂' _
        exact hne (eq_of_append_infix_hasPeriod hV2_per rfl hr1r2_len.symm hseam_in_V2)
  have h6n : 6 * P ≤ (n - 1) * u₁.length := by
    have := Nat.le_mul_of_pos_right (n - 1) hu1pos; omega
  have h6m : 6 * P ≤ (m - 1) * u₂.length := by
    have := Nat.le_mul_of_pos_right (m - 1) hu2pos; omega
  rcases hshort with hx_le | hy_le
  · refine ⟨x, hx_le, Or.inl ?_⟩
    exact comm_of_short_split (by omega) (by omega) hl1 hl2 hxy hyx (by omega) (by omega)
  · refine ⟨y, hy_le, Or.inr ?_⟩
    have hsym := comm_of_short_split (by omega) (by omega) hl1.symm hl2.symm hyx hxy
      (by rw [← hl1]; omega) (by rw [← hl2]; omega)
    exact ⟨hsym.1.symm, hsym.2.symm⟩

/-- Helper: if `r₁ ≠ r₂` are primitive and `q` is a suffix of `u₁^A ++ u₂^B` (dropping a short
prefix `s` with `|s| + |r₁| + p ≤ A * |u₁|` and `|r₂| + p ≤ B * |u₂|`), then `q` cannot have
period `p > 0`. -/
private theorem not_hasPeriod_of_two_roots {r₁ r₂ s : List B} {a₁ a₂ A B' p : ℕ}
    (hr₁ : IsPrimitive r₁) (hr₂ : IsPrimitive r₂) (hne : r₁ ≠ r₂)
    (_ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hp : 0 < p)
    (hA : s.length + r₁.length + p ≤ A * (a₁ * r₁.length))
    (hB : r₂.length + p ≤ B' * (a₂ * r₂.length))
    (hper : HasPeriod p ((wordPow (wordPow r₁ a₁) A ++ wordPow (wordPow r₂ a₂) B').drop s.length)) :
    False := by
  have hpr1 : 0 < r₁.length := List.length_pos_of_ne_nil hr₁.1
  have hpr2 : 0 < r₂.length := List.length_pos_of_ne_nil hr₂.1
  set U₁ := wordPow (wordPow r₁ a₁) A
  set U₂ := wordPow (wordPow r₂ a₂) B'
  have hU1_pow : U₁ = wordPow r₁ (a₁ * A) := by simp only [U₁, ← wordPow_mul]
  have hU2_pow : U₂ = wordPow r₂ (a₂ * B') := by simp only [U₂, ← wordPow_mul]
  have hU1_len : U₁.length = A * (a₁ * r₁.length) := by rw [hU1_pow, length_wordPow]; ring_nf
  have hU2_len : U₂.length = B' * (a₂ * r₂.length) := by rw [hU2_pow, length_wordPow]; ring_nf
  set q := (U₁ ++ U₂).drop s.length
  have hq_eq : q = U₁.drop s.length ++ U₂ := by
    simp only [q]; rw [List.drop_append_of_le_length (by omega)]
  -- `w₁ := U₁.drop s.length` has period `r₁.length` and `p`, length `≥ r₁.length + p`!
  let w₁ := U₁.drop s.length
  have hw1_per_p : HasPeriod p w₁ := by
    have htake := hasPeriod_take hper w₁.length
    have : q.take w₁.length = w₁ := by rw [hq_eq, List.take_left]
    rwa [this] at htake
  have hw1_per_r1 : HasPeriod r₁.length w₁ := by
    rw [show w₁ = (wordPow r₁ (a₁ * A)).drop s.length from by rw [← hU1_pow]]
    exact hasPeriod_drop (hasPeriod_wordPow r₁ _) s.length
  have hw1_len : r₁.length + p ≤ w₁.length := by simp only [w₁, List.length_drop]; omega
  have hg1 : HasPeriod (Nat.gcd r₁.length p) w₁ := fine_wilf hpr1 hp hw1_per_r1 hw1_per_p (by omega)
  have hgcd1 : Nat.gcd r₁.length p = r₁.length := by
    by_contra hne1
    have hlt : Nat.gcd r₁.length p < r₁.length := lt_of_le_of_ne (Nat.gcd_le_left _ hpr1) hne1
    have hpre_sub : w₁.take r₁.length <:+: wordPow r₁ (a₁ * A) :=
      (List.take_prefix _ _).isInfix.trans (hU1_pow ▸ (List.drop_suffix _ _).isInfix)
    have hpre_len : (w₁.take r₁.length).length = r₁.length := by rw [List.length_take]; omega
    obtain ⟨k₁, hk₁⟩ := (factor_wordPow_isRotated hpre_sub hpre_len).symm
    have hprim1' : IsPrimitive (w₁.take r₁.length) := hk₁ ▸ hr₁.rotate k₁
    have hdvd1 : Nat.gcd r₁.length p ∣ (w₁.take r₁.length).length := by
      rw [hpre_len]; exact Nat.gcd_dvd_left _ _
    exact hprim1'.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hpr1) (hpre_len.symm ▸ hlt)
      hdvd1 (hasPeriod_take hg1 r₁.length)
  have hU2_per_p : HasPeriod p U₂ := by
    have hdrop := hasPeriod_drop hper w₁.length
    have : q.drop w₁.length = U₂ := by rw [hq_eq, List.drop_left]
    rwa [this] at hdrop
  have hU2_per_r2 : HasPeriod r₂.length U₂ := by rw [hU2_pow]; exact hasPeriod_wordPow r₂ _
  have hg2 : HasPeriod (Nat.gcd r₂.length p) U₂ := fine_wilf hpr2 hp hU2_per_r2 hU2_per_p (by omega)
  have hB'_pos : 1 ≤ B' := by
    by_contra h0
    have hB0 : B' = 0 := by omega
    subst hB0; simp at hB; omega
  have hA_pos : 1 ≤ A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    subst hA0; simp at hA; omega
  have hgcd2 : Nat.gcd r₂.length p = r₂.length := by
    by_contra hne2
    have hlt : Nat.gcd r₂.length p < r₂.length := lt_of_le_of_ne (Nat.gcd_le_left _ hpr2) hne2
    have hpre : U₂.take r₂.length = r₂ := by
      rw [hU2_pow]
      have : ∃ c, a₂ * B' = c + 1 :=
        ⟨a₂ * B' - 1, by have := Nat.mul_pos (by omega : 0 < a₂) hB'_pos; omega⟩
      obtain ⟨c, hc⟩ := this
      rw [hc, wordPow_succ, List.take_left]
    have hper_r2 : HasPeriod (Nat.gcd r₂.length p) r₂ := by
      have h := hasPeriod_take hg2 r₂.length
      rwa [hpre] at h
    exact hr₂.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hpr2) hlt
      (Nat.gcd_dvd_left _ _) hper_r2
  have hdvd1 : r₁.length ∣ p := hgcd1 ▸ Nat.gcd_dvd_right r₁.length p
  have hdvd2 : r₂.length ∣ p := hgcd2 ▸ Nat.gcd_dvd_right r₂.length p
  obtain ⟨c₁, hc₁⟩ := hdvd1
  obtain ⟨c₂, hc₂⟩ := hdvd2
  have hc1_pos : 1 ≤ c₁ := by
    by_contra h0; have : c₁ = 0 := by omega
    subst this; simp at hc₁; omega
  have hc2_pos : 1 ≤ c₂ := by
    by_contra h0; have : c₂ = 0 := by omega
    subst this; simp at hc₂; omega
  have hpow1 : w₁.drop (w₁.length - p) = wordPow r₁ c₁ := by
    have hU1_split : U₁ = wordPow r₁ (a₁ * A - c₁) ++ wordPow r₁ c₁ := by
      rw [hU1_pow, ← wordPow_add]
      congr 1
      have h1 : c₁ * r₁.length ≤ a₁ * A * r₁.length := by
        rw [Nat.mul_comm c₁, ← hc₁]
        have : p ≤ A * (a₁ * r₁.length) := by omega
        linarith
      have : c₁ ≤ a₁ * A := (Nat.mul_le_mul_right_iff hpr1).mp h1
      omega
    have hle_drop : (wordPow r₁ (a₁ * A - c₁)).length = s.length + (w₁.length - p) := by
      have h1 := congrArg List.length hU1_split
      rw [List.length_append, length_wordPow (r₁) c₁, Nat.mul_comm c₁, ← hc₁] at h1
      simp only [w₁, List.length_drop]
      omega
    have hdrop_eq : w₁.drop (w₁.length - p) = U₁.drop (s.length + (w₁.length - p)) := by
      simp only [w₁, List.drop_drop]
    rw [hdrop_eq, ← hle_drop, hU1_split, List.drop_left]
  have hpow2 : U₂.take p = wordPow r₂ c₂ := by
    have hU2_split : U₂ = wordPow r₂ c₂ ++ wordPow r₂ (a₂ * B' - c₂) := by
      rw [hU2_pow, ← wordPow_add]
      congr 1
      have h1 : c₂ * r₂.length ≤ a₂ * B' * r₂.length := by
        rw [Nat.mul_comm c₂, ← hc₂]
        have : p ≤ B' * (a₂ * r₂.length) := by omega
        linarith
      have : c₂ ≤ a₂ * B' := (Nat.mul_le_mul_right_iff hpr2).mp h1
      omega
    rw [hU2_split, List.take_left' (by rw [length_wordPow, Nat.mul_comm, ← hc₂])]
  have hsub : w₁.drop (w₁.length - p) ++ U₂.take p <:+: q := by
    rw [hq_eq]
    refine ⟨w₁.take (w₁.length - p), U₂.drop p, ?_⟩
    simp only [List.append_assoc]
    rw [List.take_append_drop, ← List.append_assoc, List.take_append_drop]
  have heq_pows : wordPow r₁ c₁ = wordPow r₂ c₂ := by
    rw [← hpow1, ← hpow2]
    exact eq_of_append_infix_hasPeriod hper (by rw [hpow1, length_wordPow, Nat.mul_comm, ← hc₁])
      (by rw [hpow2, length_wordPow, Nat.mul_comm, ← hc₂]) hsub
  exact hne (primitive_root_unique hr₁ hr₂ hc1_pos hc2_pos heq_pows)

/-- Two conjugators of the same nonempty primitive power `U` with `U ++ s = s ++ V` and
`U ++ t = t ++ V`: if `|s| < |U|`, then either `t = s` or `U` is a prefix of `t`. -/
private theorem eq_or_prefix_of_comm_primitive {U V s t : List B} (hU : IsPrimitive U)
    (hs : U ++ s = s ++ V) (ht : U ++ t = t ++ V) (hslen : s.length < U.length) :
    t = s ∨ ∃ t', t = U ++ t' := by
  by_cases htl : U.length ≤ t.length
  · refine Or.inr ⟨t.drop U.length, ?_⟩
    have hpre : t.take U.length = U := by
      have := congrArg (List.take U.length) ht
      rw [List.take_left, List.take_append_of_le_length htl] at this
      exact this.symm
    exact eq_append_drop_of_take_eq hpre
  · left
    have hs_pre : U.take s.length = s := by
      have := congrArg (List.take s.length) hs
      rw [List.take_append_of_le_length (Nat.le_of_lt hslen), List.take_left] at this
      exact this
    have ht_pre : U.take t.length = t := by
      have := congrArg (List.take t.length) ht
      rw [List.take_append_of_le_length (by omega), List.take_left] at this
      exact this
    have hrot_s : U.rotate s.length = V := by
      rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hslen)]
      have hdrop := congrArg (List.drop s.length) hs
      rw [List.drop_append_of_le_length (Nat.le_of_lt hslen), List.drop_left] at hdrop
      rw [hs_pre]; exact hdrop
    have hrot_t : U.rotate t.length = V := by
      rw [List.rotate_eq_drop_append_take (by omega)]
      have hdrop := congrArg (List.drop t.length) ht
      rw [List.drop_append_of_le_length (by omega), List.drop_left] at hdrop
      rw [ht_pre]; exact hdrop
    have hlen_eq : s.length = t.length := by
      suffices ∀ s₁ t₁ : List B, U.rotate s₁.length = V → U.rotate t₁.length = V →
          s₁.length < t₁.length → t₁.length < U.length → False by
        rcases lt_trichotomy s.length t.length with hlt | heq | hgt
        · exact (this s t hrot_s hrot_t hlt (by omega)).elim
        · exact heq
        · exact (this t s hrot_t hrot_s hgt hslen).elim
      intro s₁ t₁ hrots hrott hlt htlt
      let d := t₁.length - s₁.length
      have hd0 : 0 < d := by omega
      have hdlt : d < U.length := by omega
      have hrot_d : U.rotate d = U := by
        have h2 : (U.rotate t₁.length).rotate (U.length - s₁.length) = U.rotate d := by
          rw [List.rotate_rotate, ← List.rotate_mod]
          have : (t₁.length + (U.length - s₁.length)) % U.length = d % U.length := by
            have : t₁.length + (U.length - s₁.length) = d + U.length := by omega
            rw [this, Nat.add_mod_right]
          rw [this, List.rotate_mod]
        have h3 : (U.rotate s₁.length).rotate (U.length - s₁.length) = U := by
          rw [List.rotate_rotate, Nat.add_sub_cancel' (by omega), List.rotate_length]
        rw [← h2, hrott, ← hrots, h3]
      have hU2_per_d : HasPeriod d (U ++ U) := by
        intro i hi
        have hlen2 : (U ++ U).length = U.length + U.length := List.length_append
        have hget : ∀ j (hj : j < U.length + U.length),
            (U ++ U)[j]'(hlen2.symm ▸ hj) =
            U[j % U.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hU.1)) := by
          intro j hj
          simpa [wordPow_succ, wordPow_zero] using
            wordPow_getElem hU.1 2 j (by simpa [length_wordPow] using hj)
        rw [hget i (by omega), hget (i + d) (by omega)]
        have hrot_get : (U.rotate d)[i % U.length]'(by
            rw [List.length_rotate]; exact Nat.mod_lt _ (List.length_pos_of_ne_nil hU.1)) =
            U[i % U.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hU.1)) :=
          List.getElem_of_eq hrot_d _
        rw [List.getElem_rotate] at hrot_get
        rw [← hrot_get]
        congr 1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hU2_per_U : HasPeriod U.length (U ++ U) := by
        simpa [wordPow_succ, wordPow_zero] using hasPeriod_wordPow U 2
      have hg := fine_wilf hd0 (List.length_pos_of_ne_nil hU.1) hU2_per_d hU2_per_U
        (by rw [List.length_append]; omega)
      have hgdvd : Nat.gcd d U.length ∣ U.length := Nat.gcd_dvd_right d U.length
      have hglt : Nat.gcd d U.length < U.length :=
        lt_of_le_of_lt (Nat.gcd_le_left _ hd0) hdlt
      have hperU : HasPeriod (Nat.gcd d U.length) U := by
        have := hasPeriod_take hg U.length
        rwa [List.take_left] at this
      exact hU.not_hasPeriod_of_dvd (Nat.gcd_pos_of_pos_left _ hd0) hglt hgdvd hperU
    rw [← ht_pre, ← hs_pre, hlen_eq]

/-- **Conjugacy Monoid Theorem**: let `M` be a submonoid of `B^* × B^*` such that every
`(u, v) ∈ M` is conjugate.
1. If all nonempty `(u, v) ∈ M` share the same primitive root `r`, then there exists `s` with
   `|s| ≤ |r|` such that `∀ (u, v) ∈ M, u ++ s = s ++ v`.
2. If `(u₁, v₁), (u₂, v₂) ∈ M` have distinct primitive roots `r₁ ≠ r₂`, then there exists `s`
   with `|s| ≤ 2 * (|r₁| + |r₂|)` such that either `∀ (u, v) ∈ M, u ++ s = s ++ v` or
   `∀ (u, v) ∈ M, s ++ u = v ++ s`. -/
theorem conjugacy_monoid_two_roots {M : List B × List B → Prop}
    (hmul : ∀ u₁ v₁ u₂ v₂, M (u₁, v₁) → M (u₂, v₂) → M (u₁ ++ u₂, v₁ ++ v₂))
    (hconj : ∀ u v, M (u, v) → WordConjugate u v)
    {u₁ v₁ u₂ v₂ r₁ r₂ : List B} {a₁ a₂ : ℕ}
    (hM1 : M (u₁, v₁)) (hM2 : M (u₂, v₂))
    (hr₁ : IsPrimitive r₁) (hr₂ : IsPrimitive r₂) (hne : r₁ ≠ r₂)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hu₁ : u₁ = wordPow r₁ a₁) (hu₂ : u₂ = wordPow r₂ a₂) :
    ∃ s : List B, s.length ≤ 2 * (r₁.length + r₂.length) ∧
      ((∀ u v, M (u, v) → u ++ s = s ++ v) ∨ (∀ u v, M (u, v) → s ++ u = v ++ s)) := by
  have hpowM : ∀ {u v}, M (u, v) → ∀ k ≥ 1, M (wordPow u k, wordPow v k) := by
    intro u v hM k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hM
      | succ k' => exact hmul _ _ _ _ hM (ih (by omega))
  have hmix : ∀ n m, WordConjugate (wordPow u₁ n ++ wordPow u₂ m)
      (wordPow v₁ n ++ wordPow v₂ m) := by
    intro n m
    cases n with
    | zero =>
      cases m with
      | zero => exact List.IsRotated.refl []
      | succ m => simpa using hconj _ _ (hpowM hM2 (m + 1) (by omega))
    | succ n =>
      cases m with
      | zero => simpa using hconj _ _ (hpowM hM1 (n + 1) (by omega))
      | succ m =>
        exact hconj _ _ (hmul _ _ _ _ (hpowM hM1 (n + 1) (by omega)) (hpowM hM2 (m + 1) (by omega)))
  obtain ⟨s, hslen, hs12⟩ :=
    exists_common_conjugator_two hr₁ hr₂ hne ha₁ ha₂ hu₁ hu₂ (hconj _ _ hM1) (hconj _ _ hM2) hmix
  -- Helper proving the right-conjugator case; the left-conjugator case follows by reversing words!
  have hright_case : ∀ {M' : List B × List B → Prop}
      {u₁' v₁' u₂' v₂' r₁' r₂' s' : List B} {a₁' a₂' : ℕ},
      (∀ x₁ y₁ x₂ y₂, M' (x₁, y₁) → M' (x₂, y₂) → M' (x₁ ++ x₂, y₁ ++ y₂)) →
      (∀ x y, M' (x, y) → WordConjugate x y) →
      M' (u₁', v₁') → M' (u₂', v₂') →
      IsPrimitive r₁' → IsPrimitive r₂' → r₁' ≠ r₂' → 1 ≤ a₁' → 1 ≤ a₂' →
      u₁' = wordPow r₁' a₁' → u₂' = wordPow r₂' a₂' →
      u₁' ++ s' = s' ++ v₁' → u₂' ++ s' = s' ++ v₂' →
      ∀ u₃ v₃, M' (u₃, v₃) → u₃ ++ s' = s' ++ v₃ := by
    intro M' u₁' v₁' u₂' v₂' r₁' r₂' s' a₁' a₂' hmul' hconj' hM1' hM2' hr₁' hr₂' hne'
      ha₁' ha₂' hu₁' hu₂' hs1' hs2' u₃ v₃ hM3
    by_cases hu3 : u₃ = []
    · subst hu3
      have hv3 : v₃ = [] := List.eq_nil_of_length_eq_zero
        (by simpa using (wordConjugate_length_eq (hconj' [] v₃ hM3)).symm)
      subst hv3; simp
    · obtain ⟨r₃, hr₃, a₃, ha₃, hu₃⟩ := exists_primitive_root hu3
      have hpr1' : 0 < r₁'.length := List.length_pos_of_ne_nil hr₁'.1
      have hpr2' : 0 < r₂'.length := List.length_pos_of_ne_nil hr₂'.1
      have hpr3 : 0 < r₃.length := List.length_pos_of_ne_nil hr₃.1
      have hu3pos : 0 < u₃.length := List.length_pos_of_ne_nil hu3
      have hpowM' : ∀ {u v}, M' (u, v) → ∀ k ≥ 1, M' (wordPow u k, wordPow v k) := by
        intro u v hM k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simpa using hM
          | succ k' => exact hmul' _ _ _ _ hM (ih (by omega))
      set K := s'.length + u₃.length + r₁'.length + r₂'.length + r₃.length + 1
      set B' := 3 * K + 1
      set A := B' * (a₂' * r₂'.length) + 3 * K + 1
      set U := wordPow u₁' A ++ wordPow u₂' B'
      set V := wordPow v₁' A ++ wordPow v₂' B'
      have hK_def : K = s'.length + u₃.length + r₁'.length + r₂'.length + r₃.length + 1 := rfl
      have hB_ge : 3 * K + 1 ≤ B' * (a₂' * r₂'.length) :=
        Nat.le_mul_of_pos_right B' (Nat.mul_pos (by omega) hpr2')
      have hA_ge : B' * (a₂' * r₂'.length) + 3 * K + 1 ≤ A * (a₁' * r₁'.length) :=
        Nat.le_mul_of_pos_right A (Nat.mul_pos (by omega) hpr1')
      have ha1A_pos : 1 ≤ a₁' * A := Nat.mul_pos (by omega) (by omega)
      have ha2B_pos : 1 ≤ a₂' * B' := Nat.mul_pos (by omega) (by omega)
      have hU1_len : (wordPow u₁' A).length = A * (a₁' * r₁'.length) := by
        rw [length_wordPow, hu₁', length_wordPow]
      have hU2_len : (wordPow u₂' B').length = B' * (a₂' * r₂'.length) := by
        rw [length_wordPow, hu₂', length_wordPow]
      have hU_sum : U.length = A * (a₁' * r₁'.length) + B' * (a₂' * r₂'.length) := by
        simp only [U, List.length_append, hU1_len, hU2_len]
      have hMU : M' (U, V) :=
        hmul' _ _ _ _ (hpowM' hM1' A (by omega)) (hpowM' hM2' B' (by omega))
      have hU_comm_s : U ++ s' = s' ++ V := by
        calc U ++ s' = wordPow u₁' A ++ (wordPow u₂' B' ++ s') := by simp [U, List.append_assoc]
          _ = wordPow u₁' A ++ (s' ++ wordPow v₂' B') := by rw [wordPow_comm_of_comm hs2']
          _ = (wordPow u₁' A ++ s') ++ wordPow v₂' B' := by simp [List.append_assoc]
          _ = (s' ++ wordPow v₁' A) ++ wordPow v₂' B' := by rw [wordPow_comm_of_comm hs1']
          _ = s' ++ V := by simp [V, List.append_assoc]
      have hU_prim : IsPrimitive U := by
        constructor
        · intro h0
          have := congrArg List.length h0
          rw [hU_sum, List.length_nil] at this
          omega
        · intro w k hwk
          by_contra hk1
          have hk0 : k ≠ 0 := by
            intro h0; subst h0; simp only [wordPow_zero] at hwk
            have := congrArg List.length hwk; rw [hU_sum, List.length_nil] at this; omega
          have hk2 : 2 ≤ k := by omega
          have hwpos : 0 < w.length := by
            by_contra h0
            have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hw0; simp only [wordPow_nil] at hwk
            have := congrArg List.length hwk; rw [hU_sum, List.length_nil] at this; omega
          have hUlen : U.length = k * w.length := by rw [hwk, length_wordPow]
          have hw_le_half : 2 * w.length ≤ U.length := by
            have := Nat.mul_le_mul_right w.length hk2; omega
          have hw_lt_A : w.length < A * (a₁' * r₁'.length) := by omega
          have hw_pre_U1 : w <:+: wordPow r₁' (a₁' * A) := by
            have h1 : U.take w.length = w := by
              rw [hwk]; conv_lhs => rw [show k = (k - 1) + 1 by omega, wordPow_succ]
              rw [List.take_left]
            have h2 : (wordPow u₁' A).take w.length = w := by
              have h1' : (wordPow u₁' A ++ wordPow u₂' B').take w.length = w := h1
              rwa [List.take_append_of_le_length (by rw [hU1_len]; omega)] at h1'
            rw [hu₁', ← wordPow_mul] at h2
            rw [← h2]; exact (List.take_prefix _ _).isInfix
          by_cases hU2_le_w : B' * (a₂' * r₂'.length) + r₁'.length ≤ w.length
          · have hw_suf_U : U.drop (U.length - w.length) = w := by
              rw [hwk]
              have hU' : wordPow w k = wordPow w (k - 1) ++ w := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, wordPow_succ_right]
              rw [hU', List.length_append, Nat.add_sub_cancel, List.drop_left]
            have hU2_sub_w : wordPow r₂' (a₂' * B') <:+: w := by
              rw [← hw_suf_U]
              have hdropU : U.drop (A * (a₁' * r₁'.length)) = wordPow r₂' (a₂' * B') := by
                simp only [U, hu₁', hu₂', ← wordPow_mul]
                rw [List.drop_left' (by rw [length_wordPow]; ring_nf)]
              rw [← hdropU]
              have heq_d : U.drop (A * (a₁' * r₁'.length)) = (U.drop (U.length - w.length)).drop
                  (A * (a₁' * r₁'.length) - (U.length - w.length)) := by
                rw [List.drop_drop]; congr 1; omega
              rw [heq_d]; exact (List.drop_suffix _ _).isInfix
            have hrlen : r₁'.length = r₂'.length := by
              apply length_eq_of_common_factor_primitive hr₁' hr₂' (hU2_sub_w.trans hw_pre_U1)
                List.infix_rfl
              rw [length_wordPow]
              have : a₂' * B' * r₂'.length = B' * (a₂' * r₂'.length) := by ring
              omega
            have hseam_in_w : r₁' ++ r₂' <:+: w := by
              rw [← hw_suf_U]
              have hdropU_eq : U.drop (U.length - w.length) =
                  (wordPow u₁' A).drop (U.length - w.length) ++ wordPow u₂' B' := by
                change (wordPow u₁' A ++ wordPow u₂' B').drop (U.length - w.length) = _
                rw [List.drop_append_of_le_length (by rw [hU1_len]; omega)]
              rw [hdropU_eq]
              have hU1_end : ∃ pre1, (wordPow u₁' A).drop (U.length - w.length) = pre1 ++ r₁' := by
                have hU1' : wordPow u₁' A = wordPow r₁' (a₁' * A - 1) ++ r₁' := by
                  rw [hu₁', ← wordPow_mul]
                  conv_lhs => rw [show a₁' * A = (a₁' * A - 1) + 1 by omega, wordPow_succ_right]
                refine ⟨(wordPow r₁' (a₁' * A - 1)).drop (U.length - w.length), ?_⟩
                rw [hU1', List.drop_append_of_le_length]
                have := congrArg List.length hU1'; simp only [List.length_append] at this
                omega
              have hU2_beg : ∃ suf2, wordPow u₂' B' = r₂' ++ suf2 := by
                refine ⟨wordPow r₂' (a₂' * B' - 1), ?_⟩
                rw [hu₂', ← wordPow_mul]
                conv_lhs => rw [show a₂' * B' = (a₂' * B' - 1) + 1 by omega, wordPow_succ]
              obtain ⟨pre1, hpre1⟩ := hU1_end
              obtain ⟨suf2, hsuf2⟩ := hU2_beg
              exact ⟨pre1, suf2, by rw [hpre1, hsuf2]; simp [List.append_assoc]⟩
            have hw_per : HasPeriod r₁'.length w := by
              obtain ⟨pre, suf, heq⟩ := hw_pre_U1
              have h1 := hasPeriod_drop (hasPeriod_wordPow r₁' (a₁' * A)) pre.length
              have h2 := hasPeriod_take h1 w.length
              have : ((wordPow r₁' (a₁' * A)).drop pre.length).take w.length = w := by
                rw [← heq, List.append_assoc, List.drop_left, List.take_left]
              rwa [this] at h2
            exact hne' (eq_of_append_infix_hasPeriod hw_per rfl hrlen.symm hseam_in_w)
          · by_cases hw_small : r₂'.length + w.length ≤ B' * (a₂' * r₂'.length)
            · have hper_U : HasPeriod w.length U := by rw [hwk]; exact hasPeriod_wordPow w k
              have hr1_le_K : r₁'.length ≤ K := by rw [hK_def]; omega
              exact not_hasPeriod_of_two_roots (s := []) (A := A) (B' := B')
                hr₁' hr₂' hne' ha₁' ha₂' hwpos
                (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega)
                (by simpa [U, hu₁', hu₂'] using hper_U)
            · have hw_suf_U : U.drop (U.length - w.length) = w := by
                rw [hwk]
                have hU' : wordPow w k = wordPow w (k - 1) ++ w := by
                  conv_lhs => rw [show k = (k - 1) + 1 by omega, wordPow_succ_right]
                rw [hU', List.length_append, Nat.add_sub_cancel, List.drop_left]
              let dlen := min w.length (B' * (a₂' * r₂'.length))
              let z := w.drop (w.length - dlen)
              have hz_U1 : z <:+: wordPow r₁' (a₁' * A) :=
                (List.drop_suffix _ _).isInfix.trans hw_pre_U1
              have hz_U2 : z <:+: wordPow r₂' (a₂' * B') := by
                have hz_eq :
                    (wordPow r₂' (a₂' * B')).drop (B' * (a₂' * r₂'.length) - dlen) = z := by
                  have h1 := congrArg (List.drop (w.length - dlen)) hw_suf_U
                  rw [List.drop_drop] at h1
                  have hge : (wordPow u₁' A).length ≤ U.length - w.length + (w.length - dlen) := by
                    rw [hU1_len, hU_sum]; omega
                  rw [show U = wordPow u₁' A ++ wordPow u₂' B' from rfl,
                    drop_append_of_ge hge] at h1
                  have hidx : U.length - w.length + (w.length - dlen) - (wordPow u₁' A).length =
                      B' * (a₂' * r₂'.length) - dlen := by
                    rw [hU1_len, hU_sum]; omega
                  rw [hidx, hu₂', ← wordPow_mul] at h1
                  exact h1
                rw [← hz_eq]; exact (List.drop_suffix _ _).isInfix
              have hrlen : r₁'.length = r₂'.length :=
                length_eq_of_common_factor_primitive hr₁' hr₂' hz_U1 hz_U2
                  (by simp only [z, List.length_drop, dlen]; omega)
              have hper_U : HasPeriod w.length U := by rw [hwk]; exact hasPeriod_wordPow w k
              have hseam_U1 : r₁' ++ r₂' <:+: wordPow u₁' A := by
                let pos := (wordPow u₁' A).length - r₁'.length - w.length
                have hpos_bound : pos + (r₁'.length + r₂'.length) ≤ (wordPow u₁' A).length := by
                  simp only [pos]; rw [hU1_len]; omega
                have hU_seam : ∀ j (hj : j < r₁'.length + r₂'.length),
                    U[pos + w.length + j]'(by rw [hU_sum]; simp only [pos]; rw [hU1_len]; omega) =
                    (r₁' ++ r₂')[j]'(by rw [List.length_append]; exact hj) := by
                  intro j hj
                  have heq_pos : pos + w.length = (wordPow u₁' A).length - r₁'.length := by
                    simp only [pos]; rw [hU1_len]; omega
                  by_cases hj1 : j < r₁'.length
                  · rw [List.getElem_append_left hj1]
                    simp only [U]
                    rw [List.getElem_append_left (by omega)]
                    have hU1_pow' : wordPow u₁' A = wordPow r₁' (a₁' * A) := by
                      rw [hu₁', ← wordPow_mul]
                    rw [List.getElem_of_eq hU1_pow', wordPow_getElem hr₁'.1 (a₁' * A)]
                    congr 1
                    have hmul : (wordPow u₁' A).length = a₁' * A * r₁'.length := by
                      rw [hU1_pow', length_wordPow]
                    have hidx1 : pos + w.length + j = (a₁' * A - 1) * r₁'.length + j := by
                      have h2 : (a₁' * A - 1) * r₁'.length + r₁'.length = a₁' * A * r₁'.length := by
                        rw [← Nat.add_one_mul, Nat.sub_add_cancel ha1A_pos]
                      omega
                    rw [hidx1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj1]
                  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                    have hU2_pow' : wordPow u₂' B' = wordPow r₂' (a₂' * B') := by
                      rw [hu₂', ← wordPow_mul]
                    rw [List.getElem_of_eq hU2_pow', wordPow_getElem hr₂'.1 (a₂' * B')]
                    congr 1
                    have : pos + w.length + j - (wordPow u₁' A).length = j - r₁'.length := by omega
                    rw [this, Nat.mod_eq_of_lt (by omega)]
                refine ⟨(wordPow u₁' A).take pos,
                  (wordPow u₁' A).drop (pos + (r₁'.length + r₂'.length)), ?_⟩
                have htake_len : ((wordPow u₁' A).take pos).length = pos := by
                  rw [List.length_take]; omega
                apply List.ext_getElem
                · simp only [List.length_append, htake_len, List.length_drop]; omega
                · intro i hi1 hi2
                  by_cases h1 : i < pos
                  · rw [List.getElem_append_left (by
                        simp only [List.length_append, htake_len]; omega),
                      List.getElem_append_left (by omega), List.getElem_take]
                  · by_cases h2 : i < pos + (r₁'.length + r₂'.length)
                    · rw [List.getElem_append_left (by
                          simp only [List.length_append, htake_len]; omega),
                        List.getElem_append_right (by omega)]
                      rw [show (r₁' ++ r₂')[i - ((wordPow u₁' A).take pos).length]'(by
                          rw [List.length_append, htake_len]; omega) =
                          (r₁' ++ r₂')[i - pos]'(by rw [List.length_append]; omega) by
                        congr 1; rw [htake_len]]
                      rw [← hU_seam (i - pos) (by omega)]
                      have hper_i := hper_U i (by rw [hU_sum]; rw [hU1_len] at hi2; omega)
                      have hUi : U[i]'(by rw [hU_sum]; rw [hU1_len] at hi2; omega) =
                          (wordPow u₁' A)[i]'hi2 := by
                        simp only [U]; rw [List.getElem_append_left hi2]
                      rw [← hUi, hper_i]
                      congr 1; omega
                    · rw [List.getElem_append_right (by
                          simp only [List.length_append, htake_len]; omega),
                        List.getElem_drop]
                      congr 1
                      simp only [List.length_append, htake_len]; omega
              have hU1_per : HasPeriod r₁'.length (wordPow u₁' A) := by
                rw [hu₁', ← wordPow_mul]; exact hasPeriod_wordPow r₁' _
              exact hne' (eq_of_append_infix_hasPeriod hU1_per rfl hrlen.symm hseam_U1)
      have hU_ne_r3 : U ≠ r₃ := by
        intro heq
        have := congrArg List.length heq
        rw [hU_sum] at this
        omega
      have hmix3 : ∀ n' m', WordConjugate (wordPow U n' ++ wordPow u₃ m')
          (wordPow V n' ++ wordPow v₃ m') := by
        intro n' m'
        cases n' with
        | zero =>
          cases m' with
          | zero => exact List.IsRotated.refl []
          | succ m' => simpa using hconj' _ _ (hpowM' hM3 (m' + 1) (by omega))
        | succ n' =>
          cases m' with
          | zero => simpa using hconj' _ _ (hpowM' hMU (n' + 1) (by omega))
          | succ m' =>
            exact hconj' _ _ (hmul' _ _ _ _ (hpowM' hMU (n' + 1) (by omega))
              (hpowM' hM3 (m' + 1) (by omega)))
      obtain ⟨t, _, ht13⟩ := exists_common_conjugator_two hU_prim hr₃ hU_ne_r3 le_rfl ha₃
        (wordPow_one U).symm hu₃ (hconj' _ _ hMU) (hconj' _ _ hM3) hmix3
      have hs'_lt_U : s'.length < U.length := by rw [hU_sum]; omega
      rcases ht13 with ⟨htU, htu3⟩ | ⟨htU, htu3⟩
      · rcases eq_or_prefix_of_comm_primitive hU_prim hU_comm_s htU hs'_lt_U with rfl | ⟨t', rfl⟩
        · exact htu3
        · have hU_per : HasPeriod u₃.length U := by
            intro i hi
            have h1 : (u₃ ++ (U ++ t'))[i + u₃.length]'(by simp only [List.length_append]; omega) =
                ((U ++ t') ++ v₃)[i + u₃.length]'(by simp only [List.length_append]; omega) := by
              congr 1
            rw [List.getElem_append_right (by omega)] at h1
            have hL : (U ++ t')[i + u₃.length - u₃.length]'(by
                simp only [List.length_append]; omega) = U[i]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
              congr 1; omega
            have hR : ((U ++ t') ++ v₃)[i + u₃.length]'(by
                simp only [List.length_append]; omega) = U[i + u₃.length]'hi := by
              rw [List.getElem_append_left (by simp only [List.length_append]; omega),
                List.getElem_append_left hi]
            rw [← hL, ← hR]
            exact h1
          exact absurd (by simpa [U, hu₁', hu₂'] using hU_per)
            (not_hasPeriod_of_two_roots (s := []) hr₁' hr₂' hne' ha₁' ha₂' hu3pos
              (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega))
      · have hv3_len : v₃.length = u₃.length := (wordConjugate_length_eq (hconj' _ _ hM3)).symm
        have hper_of_comm : ∀ {w r : List B}, v₃ ++ (w ++ r) = (w ++ r) ++ u₃ →
            HasPeriod u₃.length w := fun {w r} hcomm i hi ↦ by
          have h1 : (v₃ ++ (w ++ r))[i + v₃.length]'(by
              simp only [List.length_append]; omega) =
              ((w ++ r) ++ u₃)[i + v₃.length]'(by
                simp only [List.length_append]; omega) := by congr 1
          rw [List.getElem_append_right (by omega)] at h1
          have hL : (w ++ r)[i + v₃.length - v₃.length]'(by
              simp only [List.length_append]; omega) = w[i]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          have hR : ((w ++ r) ++ u₃)[i + v₃.length]'(by
              simp only [List.length_append]; omega) = w[i + u₃.length]'hi := by
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_left (by omega)]
            congr 1; omega
          rw [← hL, ← hR]
          exact h1
        by_cases hs0 : s' = []
        · subst hs0
          have hUV : U = V := by simpa using hU_comm_s
          rw [← hUV] at htU
          by_cases ht0 : t = []
          · subst ht0
            simpa using htu3
          · have hnil : U ++ [] = [] ++ U := by simp
            rcases eq_or_prefix_of_comm_primitive hU_prim hnil htU.symm
                (List.length_pos_of_ne_nil hU_prim.1) with rfl | ⟨t', rfl⟩
            · exact absurd rfl ht0
            · have hU_per : HasPeriod u₃.length U := hper_of_comm htu3.symm
              exact absurd (by simpa [U, hu₁', hu₂'] using hU_per)
                (not_hasPeriod_of_two_roots (s := []) hr₁' hr₂' hne' ha₁' ha₂' hu3pos
                  (by simp only [List.length_nil, Nat.zero_add]; omega) (by omega))
        · have hs'_pos : 0 < s'.length := List.length_pos_of_ne_nil hs0
          have hs'_pre : U.take s'.length = s' := by
            have := congrArg (List.take s'.length) hU_comm_s
            rw [List.take_append_of_le_length (Nat.le_of_lt hs'_lt_U), List.take_left] at this
            exact this
          set q := U.drop s'.length
          have hUq : U = s' ++ q := eq_append_drop_of_take_eq hs'_pre
          have hVq : V = q ++ s' := by
            have := congrArg (List.drop s'.length) hU_comm_s
            rw [List.drop_append_of_le_length (Nat.le_of_lt hs'_lt_U), List.drop_left] at this
            exact this.symm
          have hV_prim : IsPrimitive V := by
            obtain ⟨k, hk⟩ := hconj' _ _ hMU
            exact hk ▸ hU_prim.rotate k
          have hV_comm_q : V ++ q = q ++ U := by
            rw [hUq, hVq, List.append_assoc]
          have hq_lt_V : q.length < V.length := by
            have h1 := congrArg List.length hVq
            simp only [List.length_append] at h1
            omega
          have hq_pre_t : ∃ r, t = q ++ r := by
            rcases eq_or_prefix_of_comm_primitive hV_prim hV_comm_q htU.symm hq_lt_V with
              rfl | ⟨t', rfl⟩
            · exact ⟨[], by simp⟩
            · exact ⟨s' ++ t', by rw [hVq, List.append_assoc]⟩
          obtain ⟨r, rfl⟩ := hq_pre_t
          have hq_per : HasPeriod u₃.length q := hper_of_comm htu3.symm
          exact absurd (by simpa only [q, U, hu₁', hu₂'] using hq_per)
            (not_hasPeriod_of_two_roots (s := s') hr₁' hr₂' hne' ha₁' ha₂' hu3pos
              (by omega) (by omega))
  rcases hs12 with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
  · exact ⟨s, hslen, Or.inl (hright_case hmul hconj hM1 hM2 hr₁ hr₂ hne ha₁ ha₂ hu₁ hu₂ hs1 hs2)⟩
  · -- Reverse all words to reduce the left-conjugator case to `hright_case`!
    let Mrev : List B × List B → Prop := fun p ↦ M (p.1.reverse, p.2.reverse)
    have hmul_rev : ∀ x₁ y₁ x₂ y₂, Mrev (x₁, y₁) → Mrev (x₂, y₂) → Mrev (x₁ ++ x₂, y₁ ++ y₂) := by
      intro x₁ y₁ x₂ y₂ h1 h2
      simpa only [Mrev, List.reverse_append] using hmul _ _ _ _ h2 h1
    have hconj_rev : ∀ x y, Mrev (x, y) → WordConjugate x y := by
      intro x y h
      obtain ⟨p, q, hp, hq⟩ := wordConjugate_iff_exists_append.mp (hconj _ _ h)
      refine wordConjugate_iff_exists_append.mpr ⟨q.reverse, p.reverse, ?_, ?_⟩
      · have := congrArg List.reverse hp; simpa using this
      · have := congrArg List.reverse hq; simpa using this
    have hrev_pow : ∀ (w : List B) (k : ℕ), (wordPow w k).reverse = wordPow w.reverse k := by
      intro w k
      induction k with
      | zero => rfl
      | succ k ih => rw [wordPow_succ, List.reverse_append, ih, wordPow_succ_right]
    have hprim_rev : ∀ {r : List B}, IsPrimitive r → IsPrimitive r.reverse := by
      intro r hr
      refine ⟨by intro h; exact hr.1 (by simpa using congrArg List.reverse h), fun w k hwk ↦ ?_⟩
      have := congrArg List.reverse hwk
      rw [List.reverse_reverse, hrev_pow] at this
      exact hr.2 w.reverse k this
    have h1rev : Mrev (u₁.reverse, v₁.reverse) := by simpa [Mrev] using hM1
    have h2rev : Mrev (u₂.reverse, v₂.reverse) := by simpa [Mrev] using hM2
    have hne_rev : r₁.reverse ≠ r₂.reverse := fun h ↦ hne (List.reverse_injective h)
    have hs1_rev : u₁.reverse ++ s.reverse = s.reverse ++ v₁.reverse := by
      have := congrArg List.reverse hs1; simpa using this
    have hs2_rev : u₂.reverse ++ s.reverse = s.reverse ++ v₂.reverse := by
      have := congrArg List.reverse hs2; simpa using this
    refine ⟨s, hslen, Or.inr fun u v hMuv ↦ ?_⟩
    have hrev := hright_case hmul_rev hconj_rev h1rev h2rev (hprim_rev hr₁) (hprim_rev hr₂)
      hne_rev ha₁ ha₂ (by rw [hu₁, hrev_pow]) (by rw [hu₂, hrev_pow]) hs1_rev hs2_rev
      u.reverse v.reverse (by simpa [Mrev] using hMuv)
    have := congrArg List.reverse hrev
    simpa using this

/-- **Single-root Conjugacy Monoid Theorem**: if every nonempty `(u, v) ∈ M` has the same primitive
root `r` and every `(u, v) ∈ M` is conjugate, then there exists a single conjugator `s` of length
at most `|r|` such that `∀ (u, v) ∈ M, u ++ s = s ++ v`. -/
theorem conjugacy_monoid_single_root {M : List B × List B → Prop}
    (hmul : ∀ u₁ v₁ u₂ v₂, M (u₁, v₁) → M (u₂, v₂) → M (u₁ ++ u₂, v₁ ++ v₂))
    (hconj : ∀ u v, M (u, v) → WordConjugate u v)
    {r : List B} (hr : IsPrimitive r)
    (hroot : ∀ u v, M (u, v) → u ≠ [] → ∃ a ≥ 1, u = wordPow r a) :
    ∃ s : List B, s.length ≤ r.length ∧ ∀ u v, M (u, v) → u ++ s = s ++ v := by
  by_cases hne : ∃ u₀ v₀, M (u₀, v₀) ∧ u₀ ≠ []
  · obtain ⟨u₀, v₀, hM0, hu0⟩ := hne
    obtain ⟨a₀, ha₀, hu₀eq⟩ := hroot u₀ v₀ hM0 hu0
    obtain ⟨r₀', hr₀', hrr₀, hv₀eq⟩ :=
      wordConjugate_wordPow_primitive hr ha₀ (hu₀eq ▸ hconj _ _ hM0)
    obtain ⟨x, y, hrxy, hr'yx⟩ := wordConjugate_iff_exists_append.mp hrr₀
    refine ⟨x, by rw [hrxy, List.length_append]; omega, fun u v hMuv ↦ ?_⟩
    by_cases hu : u = []
    · subst hu
      have hv : v = [] := List.eq_nil_of_length_eq_zero
        (by simpa using (wordConjugate_length_eq (hconj [] v hMuv)).symm)
      subst hv; simp
    · obtain ⟨a, ha, hueq⟩ := hroot u v hMuv hu
      obtain ⟨r', hr', _, hveq⟩ := wordConjugate_wordPow_primitive hr ha (hueq ▸ hconj _ _ hMuv)
      have hr'_eq : r' = r₀' := by
        by_contra hneq
        have hlen_r' : r'.length = r.length := by
          have := wordConjugate_length_eq (hconj _ _ hMuv)
          rw [hueq, hveq, length_wordPow, length_wordPow] at this
          exact ((Nat.mul_right_inj (by omega)).mp this).symm
        have hlen_r0' : r₀'.length = r.length := by
          have := wordConjugate_length_eq (hconj _ _ hM0)
          rw [hu₀eq, hv₀eq, length_wordPow, length_wordPow] at this
          exact ((Nat.mul_right_inj (by omega)).mp this).symm
        have hcomb : WordConjugate (wordPow r (a₀ + a)) (wordPow r₀' a₀ ++ wordPow r' a) := by
          rw [wordPow_add, ← hu₀eq, ← hueq, ← hv₀eq, ← hveq]
          exact hconj _ _ (hmul _ _ _ _ hM0 hMuv)
        obtain ⟨r'', _, _, hpow_eq⟩ := wordConjugate_wordPow_primitive hr (by omega) hcomb
        have hr''len : r''.length = r.length := by
          have h1 := congrArg List.length hpow_eq
          rw [List.length_append, length_wordPow, length_wordPow, length_wordPow,
            hlen_r0', hlen_r', ← Nat.add_mul] at h1
          exact ((Nat.mul_right_inj (by omega)).mp h1.symm)
        have hper : HasPeriod r.length (wordPow r₀' a₀ ++ wordPow r' a) := by
          rw [hpow_eq, ← hr''len]; exact hasPeriod_wordPow r'' _
        have hseam : r₀' ++ r' <:+: wordPow r₀' a₀ ++ wordPow r' a := by
          refine ⟨wordPow r₀' (a₀ - 1), wordPow r' (a - 1), ?_⟩
          have h1 : wordPow r₀' a₀ = wordPow r₀' (a₀ - 1) ++ r₀' := by
            conv_lhs => rw [show a₀ = (a₀ - 1) + 1 by omega, wordPow_succ_right]
          have h2 : wordPow r' a = r' ++ wordPow r' (a - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega, wordPow_succ]
          rw [h1, h2]; simp [List.append_assoc]
        exact hneq (eq_of_append_infix_hasPeriod hper hlen_r0' hlen_r' hseam).symm
      subst hr'_eq
      rw [hueq, hveq]
      exact wordPow_comm_of_comm (by rw [hrxy, hr'yx, List.append_assoc]) a
  · refine ⟨[], by simp, fun u v hMuv ↦ ?_⟩
    by_cases hu : u = []
    · subst hu
      have hv : v = [] := List.eq_nil_of_length_eq_zero
        (by simpa using (wordConjugate_length_eq (hconj [] v hMuv)).symm)
      subst hv; simp
    · exact absurd ⟨u, v, hMuv, hu⟩ hne

end ConjugacyMonoid

end Papers.arxiv_2605_06269
