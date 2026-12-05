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

public import Papers.arxiv_2605_06269.EditMetrics
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Word Conjugacy, Fine–Wilf Theorem, and Proposition `prop:conj`

This module formalizes word conjugacy (`main.tex:278-282`) via Mathlib's `List.IsRotated` (`~r`),
the Fine–Wilf theorem on periodic words (`main.tex:289`), and Proposition `prop:conj`
(`main.tex:283-285`) together with the Case 1 counterexample to the literal universal-$C$ statement
(`prop_conj_literal_false`) and its sharp existential-$C$ repair (`prop_conj`).

## Main definitions

* `Papers.arxiv_2605_06269.wordPow`: $k$-fold concatenation $u^k$ of a word $u$.
* `Papers.arxiv_2605_06269.WordConjugate`: conjugacy $u \sim v$ (`List.IsRotated`).
* `Papers.arxiv_2605_06269.HasPeriod`: periodicity of a word with period $p$.

## Main results

* `Papers.arxiv_2605_06269.fine_wilf`: Fine and Wilf's theorem for the exact sharp bound
  $p + q - \gcd(p, q)$.
* `Papers.arxiv_2605_06269.prop_conj_literal_false`: counterexample to the literal universal-$C$
  reading of Proposition `prop:conj` (`main.tex:283-285`).
* `Papers.arxiv_2605_06269.prop_conj`: repaired Proposition `prop:conj` for all metrics in
  Table 1.
-/

public section

namespace Papers.arxiv_2605_06269

open Cslib.Algorithms.Lean.EditDistance

/-! ### Word powers and conjugacy -/

section WordPowConjugacy

variable {B : Type*}

/-- The `k`-fold power $u^k$ of a word `u`. -/
@[expose] def wordPow (u : List B) : ℕ → List B
  | 0 => []
  | k + 1 => u ++ wordPow u k

@[simp] theorem wordPow_zero (u : List B) : wordPow u 0 = [] := rfl

@[simp] theorem wordPow_succ (u : List B) (k : ℕ) :
    wordPow u (k + 1) = u ++ wordPow u k := rfl

theorem wordPow_one (u : List B) : wordPow u 1 = u := by
  simp [wordPow]

@[simp] theorem wordPow_nil (k : ℕ) : wordPow ([] : List B) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordPow, ih]

theorem wordPow_add (u : List B) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

theorem wordPow_succ_right (u : List B) (k : ℕ) :
    wordPow u (k + 1) = wordPow u k ++ u := by
  rw [wordPow_add, wordPow_one]

theorem wordPow_mul (u : List B) (m n : ℕ) :
    wordPow u (m * n) = wordPow (wordPow u m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, wordPow_add, wordPow_succ_right, ih]

@[simp] theorem length_wordPow (u : List B) (k : ℕ) :
    (wordPow u k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [wordPow_succ, List.length_append, ih, Nat.succ_mul]
    omega

theorem wordPow_getElem {u : List B} (hu : u ≠ []) (k i : ℕ)
    (hi : i < (wordPow u k).length) :
    (wordPow u k)[i] = u[i % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu)) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [wordPow_succ]
    by_cases hiu : i < u.length
    · rw [List.getElem_append_left hiu]
      congr 1
      exact (Nat.mod_eq_of_lt hiu).symm
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - u.length < (wordPow u k).length := by
        simp only [length_wordPow] at hi ⊢
        rw [Nat.succ_mul] at hi; omega
      rw [ih (i - u.length) hi']
      congr 1
      have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hsub : i - u.length + u.length = i := Nat.sub_add_cancel (by omega)
      conv_rhs => rw [← hsub, Nat.add_mod_right]

/-- Word conjugacy ($u \sim v$, `main.tex:278-280`), reusing Mathlib's `List.IsRotated`. -/
abbrev WordConjugate (u v : List B) : Prop := u ~r v

/-- Conjugate words have equal length. -/
theorem wordConjugate_length_eq {u v : List B} (h : WordConjugate u v) : u.length = v.length := by
  obtain ⟨k, rfl⟩ := h
  simp only [List.length_rotate]

/-- Conjugacy matches the paper's definition `∃ x y, u = x ++ y ∧ v = y ++ x` (`main.tex:279`). -/
theorem wordConjugate_iff_exists_append {u v : List B} :
    WordConjugate u v ↔ ∃ x y, u = x ++ y ∧ v = y ++ x := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h
    refine ⟨u.take (n % u.length), u.drop (n % u.length), (List.take_append_drop _ _).symm, ?_⟩
    rw [List.rotate_eq_drop_append_take_mod]
  · rintro ⟨x, y, rfl, rfl⟩
    exact List.isRotated_append

/-- Conjugacy via a conjugating word: `u ~r v ↔ ∃ s, u ++ s = s ++ v`. -/
theorem wordConjugate_iff_exists_comm {u v : List B} :
    WordConjugate u v ↔ ∃ s, u ++ s = s ++ v := by
  constructor
  · intro h
    obtain ⟨x, y, rfl, rfl⟩ := wordConjugate_iff_exists_append.mp h
    exact ⟨x, by simp [List.append_assoc]⟩
  · rintro ⟨s, hs⟩
    induction hlen : s.length using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      by_cases hu : u = []
      · subst hu
        simp only [List.nil_append] at hs
        have hv : v = [] := by
          have := congrArg List.length hs
          simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hv
        exact List.IsRotated.refl []
      · by_cases hle : s.length ≤ u.length
        · have hpre : u.take s.length = s := by
            have := congrArg (List.take s.length) hs
            rw [List.take_append_of_le_length hle, List.take_left] at this
            exact this
          have hdrop : u.drop s.length ++ s = v := by
            have := congrArg (List.drop s.length) hs
            rw [List.drop_append_of_le_length hle, List.drop_left] at this
            exact this
          refine wordConjugate_iff_exists_append.mpr ⟨s, u.drop s.length, ?_, hdrop.symm⟩
          have htd := (List.take_append_drop s.length u).symm
          rwa [hpre] at htd
        · have hlt : u.length < s.length := by omega
          have hpre : s.take u.length = u := by
            have := congrArg (List.take u.length) hs
            rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at this
            exact this.symm
          have hs_eq : s = u ++ s.drop u.length := by
            have htd := (List.take_append_drop u.length s).symm
            rwa [hpre] at htd
          have hs' : u ++ s.drop u.length = s.drop u.length ++ v := by
            have h1 := congrArg (List.drop u.length) hs
            rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at h1
            exact hs_eq.symm.trans h1
          have hlen' : (s.drop u.length).length < n := by
            have : 0 < u.length := List.length_pos_of_ne_nil hu
            rw [List.length_drop, hlen]; omega
          exact ih _ hlen' (s.drop u.length) hs' rfl

/-- If `u ++ s = s ++ v`, then `u^k ++ s = s ++ v^k` for every `k`. -/
theorem wordPow_comm_of_comm {u v s : List B} (h : u ++ s = s ++ v) (k : ℕ) :
    wordPow u k ++ s = s ++ wordPow v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc wordPow u (k + 1) ++ s
        = u ++ (wordPow u k ++ s) := by simp [List.append_assoc]
      _ = u ++ (s ++ wordPow v k) := by rw [ih]
      _ = (u ++ s) ++ wordPow v k := by simp [List.append_assoc]
      _ = (s ++ v) ++ wordPow v k := by rw [h]
      _ = s ++ wordPow v (k + 1) := by simp [List.append_assoc]

/-- Edit distance between powers of conjugate words is uniformly bounded by `2 * |u|`. -/
theorem wordDist_wordPow_le_of_conjugate [DecidableEq B] (d : EditMetric) {u v : List B}
    (h : WordConjugate u v) (k : ℕ) :
    wordDist d (wordPow u k) (wordPow v k) ≤ 2 * u.length := by
  obtain ⟨x, y, rfl, rfl⟩ := wordConjugate_iff_exists_append.mp h
  have hcomm : wordPow (x ++ y) k ++ x = x ++ wordPow (y ++ x) k :=
    wordPow_comm_of_comm (by simp [List.append_assoc]) k
  calc wordDist d (wordPow (x ++ y) k) (wordPow (y ++ x) k)
      ≤ wordDist d (wordPow (x ++ y) k) (wordPow (x ++ y) k ++ x) +
        wordDist d (wordPow (x ++ y) k ++ x) (wordPow (y ++ x) k) :=
        wordDist_triangle d _ _ _
    _ = wordDist d (wordPow (x ++ y) k ++ []) (wordPow (x ++ y) k ++ x) +
        wordDist d (x ++ wordPow (y ++ x) k) ([] ++ wordPow (y ++ x) k) := by
        rw [hcomm, List.append_nil, List.nil_append]
    _ ≤ wordDist d [] x + wordDist d x [] :=
        Nat.add_le_add (wordDist_append_left_le d _ _ _) (wordDist_append_right_le d _ _ _)
    _ = 2 * x.length := by simp; omega
    _ ≤ 2 * (x ++ y).length := by simp; omega

/-- Edit distance between words with a common conjugator `u ++ s = s ++ v` is at most `2 * |s|`. -/
theorem wordDist_le_two_mul_of_comm [DecidableEq B] (d : EditMetric) {u v s : List B}
    (h : u ++ s = s ++ v) : wordDist d u v ≤ 2 * s.length := by
  calc wordDist d u v
      ≤ wordDist d u (u ++ s) + wordDist d (u ++ s) v := wordDist_triangle d _ _ _
    _ = wordDist d (u ++ []) (u ++ s) + wordDist d (s ++ v) ([] ++ v) := by
        rw [h, List.append_nil, List.nil_append]
    _ ≤ wordDist d [] s + wordDist d s [] :=
        Nat.add_le_add (wordDist_append_left_le d _ _ _) (wordDist_append_right_le d _ _ _)
    _ = 2 * s.length := by simp; omega

/-- Symmetric version: `s ++ u = v ++ s` also implies `wordDist d u v ≤ 2 * |s|`. -/
theorem wordDist_le_two_mul_of_comm_left [DecidableEq B] (d : EditMetric) {u v s : List B}
    (h : s ++ u = v ++ s) : wordDist d u v ≤ 2 * s.length := by
  rw [wordDist_comm]
  exact wordDist_le_two_mul_of_comm d h.symm

end WordPowConjugacy

/-! ### Periodicity and the Fine–Wilf theorem -/

section FineWilf

variable {B : Type*}

/-- A word `w` has period `p` if `w[i] = w[i + p]` for all `i + p < w.length`. -/
@[expose] def HasPeriod (p : ℕ) (w : List B) : Prop :=
  ∀ i (hi : i + p < w.length), w[i]'(by omega) = w[i + p]

theorem hasPeriod_mod_eq {p : ℕ} {w : List B} (hp : 0 < p) (h : HasPeriod p w)
    {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (hmod : i % p = j % p) :
    w[i] = w[j] := by
  suffices ∀ d, ∀ i (hi : i + d * p < w.length), w[i]'(by omega) = w[i + d * p] by
    have hdvd_sub : ∀ {a b : ℕ}, a ≤ b → a % p = b % p → p ∣ (b - a) := by
      intro a b hab h
      rw [Nat.dvd_iff_mod_eq_zero]
      have h1 : (a % p + (b - a) % p) % p = a % p := by
        rw [← Nat.add_mod, Nat.add_sub_cancel' hab, h]
      have hlt1 : a % p < p := Nat.mod_lt a hp
      have hlt2 : (b - a) % p < p := Nat.mod_lt (b - a) hp
      by_cases hsum : a % p + (b - a) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have hsub : a % p + (b - a) % p - p < p := by omega
        have hmod2 : (a % p + (b - a) % p) % p = a % p + (b - a) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
        rw [hmod2] at h1; omega
    rcases le_total i j with hij | hji
    · obtain ⟨d, hd⟩ := hdvd_sub hij hmod
      rw [Nat.mul_comm] at hd
      have hjEq : j = i + d * p := by omega
      subst hjEq
      exact this d i hj
    · obtain ⟨d, hd⟩ := hdvd_sub hji hmod.symm
      rw [Nat.mul_comm] at hd
      have hiEq : i = j + d * p := by omega
      subst hiEq
      exact (this d j hi).symm
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by rw [Nat.succ_mul] at hi; omega)
    have h2 := h (i + d * p) (by rw [Nat.succ_mul] at hi; omega)
    rw [h1, h2]
    congr 1
    rw [Nat.succ_mul]; omega

theorem hasPeriod_wordPow (u : List B) (k : ℕ) : HasPeriod u.length (wordPow u k) := by
  intro i hi
  by_cases hu : u = []
  · subst hu; simp at hi
  · rw [wordPow_getElem hu k i (by omega), wordPow_getElem hu k (i + u.length) hi]
    congr 1
    rw [Nat.add_mod_right]

theorem hasPeriod_drop {p : ℕ} {w : List B} (h : HasPeriod p w) (k : ℕ) :
    HasPeriod p (w.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, List.getElem_drop]
  have := h (k + i) (by omega)
  convert this using 2; omega

theorem hasPeriod_take {p : ℕ} {w : List B} (h : HasPeriod p w) (k : ℕ) :
    HasPeriod p (w.take k) := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getElem_take]
  exact h i (by omega)

/-- **Fine and Wilf's theorem** (`main.tex:289`): if a word `w` of length at least
$p + q - \gcd(p, q)$ has periods `p > 0` and `q > 0`, then `w` has period $\gcd(p, q)$. -/
theorem fine_wilf {w : List B} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h1 : HasPeriod p w) (h2 : HasPeriod q w) (hlen : p + q - Nat.gcd p q ≤ w.length) :
    HasPeriod (Nat.gcd p q) w := by
  induction hsum : p + q using Nat.strong_induction_on generalizing p q w with
  | _ s ih =>
    by_cases hpq : p = q
    · subst hpq
      simpa [Nat.gcd_self] using h1
    · wlog hlt : p < q generalizing p q
      · have hgt : q < p := by omega
        rw [Nat.gcd_comm]
        exact this hq hp h2 h1 (by rw [Nat.gcd_comm]; omega) (by omega) (Ne.symm hpq) hgt
      · let q' := q - p
        have hq' : 0 < q' := by omega
        have hgcd : Nat.gcd p q' = Nat.gcd p q := by
          have : q = q' + p := by omega
          conv_rhs => rw [this, Nat.gcd_add_self_right]
        let w' := w.drop p
        have hw'1 : HasPeriod p w' := hasPeriod_drop h1 p
        have hw'2 : HasPeriod q' w' := by
          intro i hi
          rw [List.length_drop] at hi
          rw [List.getElem_drop, List.getElem_drop]
          have hstep1 : w[i]'(by omega) = w[i + p]'(by omega) := h1 i (by omega)
          have hstep2 : w[i]'(by omega) = w[i + q]'(by omega) := h2 i (by omega)
          have hidx : p + i = i + p := by omega
          have hidx2 : p + (i + q') = i + q := by omega
          rw [show w[p + i]'(by omega) = w[i + p]'(by omega) by congr 1, ← hstep1, hstep2]
          congr 1; omega
        have hw'len : p + q' - Nat.gcd p q' ≤ w'.length := by
          rw [List.length_drop, hgcd]; omega
        have hwg' : HasPeriod (Nat.gcd p q) w' := by
          rw [← hgcd]
          exact ih (p + q') (by omega) hp hq' hw'1 hw'2 hw'len rfl
        set g := Nat.gcd p q
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left q hp
        have hgdvd : g ∣ p := Nat.gcd_dvd_left p q
        have hgle : p + g ≤ q := by
          have hgdvdq : g ∣ q := Nat.gcd_dvd_right p q
          have hd : g ∣ (q - p) := Nat.dvd_sub hgdvdq hgdvd
          have : g ≤ q - p := Nat.le_of_dvd (by omega) hd
          omega
        intro i hi
        by_cases hip : p ≤ i
        · have hi' : i - p + g < w'.length := by rw [List.length_drop]; omega
          have := hwg' (i - p) hi'
          rw [List.getElem_drop, List.getElem_drop] at this
          convert this using 2 <;> omega
        · by_cases higp : p ≤ i + g
          · have hip_lt : i + p < w.length := by omega
            have h1i : w[i]'(by omega) = w[i + p]'hip_lt := h1 i hip_lt
            have hmod : (i + p - p) % g = (i + g - p) % g := by
              have hsub1 : i + p - p = i := by omega
              rw [hsub1]
              obtain ⟨c, hc⟩ := hgdvd
              have hmod1 : (i + g - p + p) % g = (i + g - p) % g := by
                rw [hc, Nat.add_mul_mod_self_left]
              rw [Nat.sub_add_cancel higp] at hmod1
              rw [← hmod1, Nat.add_mod_right]
            have h2i := hasPeriod_mod_eq hgpos hwg'
              (i := i + p - p) (j := i + g - p)
              (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) hmod
            rw [List.getElem_drop, List.getElem_drop] at h2i
            rw [h1i]
            convert h2i using 2 <;> omega
          · have hip_lt : i + p < w.length := by omega
            have higp_lt : i + g + p < w.length := by omega
            have h1i : w[i]'(by omega) = w[i + p]'hip_lt := h1 i hip_lt
            have h2i : w[i + g]'(by omega) = w[i + g + p]'higp_lt := h1 (i + g) higp_lt
            have h3i := hwg' i (by rw [List.length_drop]; omega)
            rw [List.getElem_drop, List.getElem_drop] at h3i
            rw [h1i, h2i]
            convert h3i using 2 <;> omega

/-- A contiguous factor of `wordPow u k` of length `u.length` is a rotation of `u`. -/
theorem factor_wordPow_isRotated {u w : List B} {k : ℕ} (hsub : w <:+: wordPow u k)
    (hlen : w.length = u.length) : WordConjugate w u := by
  by_cases hu : u = []
  · subst hu
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hw
    exact List.IsRotated.refl []
  · obtain ⟨pre, suf, heq⟩ := hsub
    suffices u.rotate (pre.length % u.length) = w by
      exact List.IsRotated.symm ⟨pre.length % u.length, this⟩
    apply List.ext_getElem
    · rw [List.length_rotate, hlen]
    · intro i hi1 hi2
      rw [List.length_rotate] at hi1
      have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hget_w : (wordPow u k)[pre.length + i]'(by
          rw [← heq, List.length_append, List.length_append]; omega) = w[i]'hi2 := by
        rw [List.getElem_of_eq heq.symm,
          List.getElem_append_left (by rw [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        congr 1; omega
      rw [← hget_w, wordPow_getElem hu k (pre.length + i), List.getElem_rotate]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]

end FineWilf

/-! ### Proposition `prop:conj` (`main.tex:283-285`) -/

section PropConj

/-- **Case 1 counterexample (`main.tex:283-285`)**: under the literal reading of Proposition
`prop:conj` where `C ∈ ℕ` is universally quantified outside the equivalence, the `⇐` direction
fails for `C = 0`, `x = [true]`, `x' = [false]`, `u = v = [true]`, `y = y' = []`. -/
theorem prop_conj_literal_false (d : EditMetric) :
    ¬ ∀ (x y x' y' u v : List Bool) (C : ℕ),
      (∃ I : Set ℕ, I.Infinite ∧
        ∀ k ∈ I, wordDist d (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y') ≤ C) ↔
      WordConjugate u v := by
  intro hall
  have hiff := hall [true] [] [false] [] [true] [true] 0
  obtain ⟨I, hIinf, hI⟩ := hiff.mpr (List.IsRotated.refl [true])
  obtain ⟨k, hk⟩ := hIinf.nonempty
  have h0 : wordDist d ([true] ++ wordPow [true] k ++ [])
      ([false] ++ wordPow [true] k ++ []) = 0 := Nat.eq_zero_of_le_zero (hI k hk)
  have heq : [true] ++ wordPow [true] k ++ [] = [false] ++ wordPow [true] k ++ [] :=
    (wordDist_eq_zero_iff d _ _).mp h0
  simp at heq

/-- Pigeonhole on an indel edit script: if `s` is an indel script of cost at most `M` and
`|s.src| > (M + 1) * L`, then `s.src` and `s.tgt` share a contiguous factor of length at least `L`.
-/
private theorem exists_common_factor_of_indelScript {B : Type*} [DecidableEq B] :
    ∀ (s : EditScript B) (L : ℕ), s.IsIndel →
      (s.cost Costs.indel + 1) * L < s.src.length →
      ∃ w : List B, L ≤ w.length ∧ w <:+: s.src ∧ w <:+: s.tgt := by
  intro s
  induction hlen : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro L his hbig
    -- Split `s` into its maximal leading run of exact-match `sub a a` ops and the remainder.
    suffices ∀ (t : EditScript B), t.IsIndel →
        ∃ (p : List B) (r : EditScript B),
          t = p.map (fun a ↦ EditOp.sub a a) ++ r ∧ EditScript.IsIndel r ∧
          (r = [] ∨ ∃ o r', r = o :: r' ∧ (∀ a, o ≠ .sub a a)) by
      have hp_all : ∀ p : List B,
          EditScript.src (p.map (fun a ↦ EditOp.sub a a)) = p ∧
          EditScript.tgt (p.map (fun a ↦ EditOp.sub a a)) = p ∧
          EditScript.cost Costs.indel (p.map (fun a ↦ EditOp.sub a a)) = 0 := by
        intro p
        induction p with
        | nil => simp
        | cons a p ihp =>
          simp [EditScript.src_cons, EditScript.tgt_cons, EditScript.cost_cons,
            EditOp.src, EditOp.tgt, EditOp.cost, ihp.1, ihp.2.1, ihp.2.2]
      obtain ⟨p, r, htr, hr_indel, hr⟩ := this s his
      obtain ⟨hp_src, hp_tgt, hp_cost⟩ := hp_all p
      by_cases hpL : L ≤ p.length
      · refine ⟨p, hpL, ?_, ?_⟩
        · rw [htr, EditScript.src_append, hp_src]
          exact ⟨[], r.src, by simp⟩
        · rw [htr, EditScript.tgt_append, hp_tgt]
          exact ⟨[], r.tgt, by simp⟩
      · rcases hr with rfl | ⟨o, r', rfl, ho⟩
        · rw [htr, List.append_nil, hp_src, hp_cost] at hbig
          omega
        · have his_o : ∀ a b, o = .sub a b → a = b := (EditScript.isIndel_cons.mp hr_indel).1
          have hr_isIndel : EditScript.IsIndel r' := (EditScript.isIndel_cons.mp hr_indel).2
          have ho_cost : o.cost Costs.indel = 1 := by
            cases o with
            | del a => rfl
            | ins b => rfl
            | sub a b =>
              have hab := his_o a b rfl
              subst hab
              exact absurd rfl (ho a)
          have ho_src_le : o.src.length ≤ 1 := by
            cases o <;> simp [EditOp.src]
          have hsc : EditScript.cost Costs.indel s = 1 + EditScript.cost Costs.indel r' := by
            rw [htr, EditScript.cost_append, hp_cost, EditScript.cost_cons, ho_cost]
            omega
          have hss : (EditScript.src s).length =
              p.length + o.src.length + (EditScript.src r').length := by
            rw [htr, EditScript.src_append, hp_src, EditScript.src_cons,
              List.length_append, List.length_append]
            omega
          have hr_big : (EditScript.cost Costs.indel r' + 1) * L < (EditScript.src r').length := by
            rw [hsc, hss] at hbig
            have hmul : (1 + EditScript.cost Costs.indel r' + 1) * L =
                (EditScript.cost Costs.indel r' + 1) * L + L := by
              rw [Nat.add_comm 1 (EditScript.cost Costs.indel r'), Nat.add_mul, Nat.one_mul]
            omega
          have hr_len : r'.length < n := by
            rw [← hlen, htr, List.length_append, List.length_cons, List.length_map]
            omega
          obtain ⟨w, hwL, hw1, hw2⟩ := ih r'.length hr_len r' rfl L hr_isIndel hr_big
          refine ⟨w, hwL, ?_, ?_⟩
          · rw [htr, EditScript.src_append, EditScript.src_cons]
            obtain ⟨a, b, hab⟩ := hw1
            exact ⟨EditScript.src (p.map fun a ↦ EditOp.sub a a) ++ o.src ++ a, b,
              by rw [← hab]; simp [List.append_assoc]⟩
          · rw [htr, EditScript.tgt_append, EditScript.tgt_cons]
            obtain ⟨a, b, hab⟩ := hw2
            exact ⟨EditScript.tgt (p.map fun a ↦ EditOp.sub a a) ++ o.tgt ++ a, b,
              by rw [← hab]; simp [List.append_assoc]⟩
    intro t
    induction t with
    | nil => intro ht; exact ⟨[], [], rfl, ht, Or.inl rfl⟩
    | cons o t iht =>
      intro ht
      cases o with
      | del a =>
        exact ⟨[], .del a :: t, rfl, ht, Or.inr ⟨.del a, t, rfl, fun _ h ↦ nomatch h⟩⟩
      | ins b =>
        exact ⟨[], .ins b :: t, rfl, ht, Or.inr ⟨.ins b, t, rfl, fun _ h ↦ nomatch h⟩⟩
      | sub a b =>
        rw [EditScript.isIndel_cons] at ht
        have hab : a = b := ht.1 a b rfl
        subst hab
        obtain ⟨p, r, htr, hr_i, hr⟩ := iht ht.2
        exact ⟨a :: p, r, by simp [htr], hr_i, hr⟩

/-- Trimming a contiguous factor of `x ++ M ++ y` of length `≥ |x| + |y| + L` yields a contiguous
factor of `M` of length `≥ L`. -/
private theorem factor_middle_of_factor_append {B : Type*} {x M y w : List B}
    (hsub : w <:+: x ++ M ++ y) :
    ∃ (a b : ℕ), a ≤ x.length ∧ b ≤ y.length ∧
      (w.drop a).take (w.length - a - b) <:+: M := by
  obtain ⟨pre, suf, heq⟩ := hsub
  let a := x.length - pre.length
  let b := y.length - suf.length
  refine ⟨a, b, Nat.sub_le _ _, Nat.sub_le _ _, ?_⟩
  by_cases hlen0 : w.length ≤ a + b
  · have hz : w.length - a - b = 0 := by omega
    rw [hz, List.take_zero]
    exact ⟨[], M, by simp⟩
  · set core := (w.drop a).take (w.length - a - b)
    have htot : pre.length + w.length + suf.length = x.length + M.length + y.length := by
      have := congrArg List.length heq
      simp only [List.length_append] at this
      omega
    refine ⟨M.take (pre.length + a - x.length),
      M.drop (pre.length + a - x.length + core.length), ?_⟩
    have hcore_len : core.length = w.length - a - b := by
      simp only [core, List.length_take, List.length_drop]
      omega
    have htake_len : (M.take (pre.length + a - x.length)).length = pre.length + a - x.length := by
      rw [List.length_take]; omega
    apply List.ext_getElem
    · simp only [List.length_append, List.length_drop, htake_len, hcore_len]
      omega
    · intro i hi1 hi2
      have hidx : x.length + i < (x ++ M ++ y).length := by
        simp only [List.length_append]; omega
      have hM : (x ++ M ++ y)[x.length + i]'hidx = M[i]'hi2 := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        congr 1; omega
      by_cases h1 : i < pre.length + a - x.length
      · rw [List.getElem_append_left (by simp only [List.length_append, htake_len]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
      · by_cases h2 : i < pre.length + a - x.length + core.length
        · rw [List.getElem_append_left (by simp only [List.length_append, htake_len]; omega),
            List.getElem_append_right (by omega)]
          simp only [core, List.getElem_take, List.getElem_drop]
          have hW : (pre ++ w ++ suf)[x.length + i]'(by rw [heq]; exact hidx) =
              w[a + (i - (M.take (pre.length + a - x.length)).length)]'(by
                rw [htake_len]; omega) := by
            rw [List.getElem_append_left (by simp only [List.length_append]; omega),
              List.getElem_append_right (by omega)]
            congr 1
            rw [htake_len]
            omega
          rw [← hW, ← hM]
          congr 1
        · rw [List.getElem_append_right (by simp only [List.length_append, htake_len]; omega),
            List.getElem_drop]
          congr 1
          simp only [List.length_append, htake_len]
          omega

private theorem exists_gt_of_infinite {I : Set ℕ} (hI : I.Infinite) (K : ℕ) :
    ∃ k ∈ I, K < k := by
  by_contra h
  push Not at h
  exact hI ((Finset.range (K + 1)).finite_toSet.subset fun k hk ↦ by
    simp only [Finset.mem_coe, Finset.mem_range]
    have := h k hk; omega)

/-- **Proposition `prop:conj` (repaired)** (`main.tex:283-285`): for any words
$x, y, x', y', u, v$ and any metric $d \in \{d_{lcs}, d_l, d_{dl}\}$, there exist a constant
$C \in \mathbb{N}$ and an infinite subset $I \subseteq \mathbb{N}$ with
$d(x u^k y, x' v^k y') \le C$ for all $k \in I$ if and only if $u$ and $v$ are conjugate. -/
theorem prop_conj {B : Type*} [DecidableEq B] (d : EditMetric) (x y x' y' u v : List B) :
    (∃ C : ℕ, ∃ I : Set ℕ, I.Infinite ∧
      ∀ k ∈ I, wordDist d (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y') ≤ C) ↔
    WordConjugate u v := by
  constructor
  · rintro ⟨C, I, hIinf, hI⟩
    have hIlcs : ∀ k ∈ I,
        wordDist .lcs (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y') ≤ 2 * C := fun k hk ↦
      (wordDist_equiv_lcs d _ _).2.trans (Nat.mul_le_mul_left 2 (hI k hk))
    -- Step 1: `|u| = |v|`
    have hlen_eq : u.length = v.length := by
      by_contra hne
      let K := x.length + y.length + x'.length + y'.length + 2 * C + 1
      obtain ⟨k, hkI, hkge⟩ := exists_gt_of_infinite hIinf K
      have hbd := length_le_add_wordDist .lcs (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y')
      have hdle := hIlcs k hkI
      simp only [List.length_append, length_wordPow] at hbd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : k * u.length + k ≤ k * v.length := by
          have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at this; omega
        omega
      · have : k * v.length + k ≤ k * u.length := by
          have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hgt)
          rw [Nat.mul_succ] at this; omega
        omega
    -- Step 2: if `u = []` then `v = []`
    by_cases hu : u = []
    · subst hu
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_eq.symm)
      subst hv
      exact List.IsRotated.refl []
    · -- Step 3: pick large `k ∈ I`, apply indel pigeonhole for a common factor of length `|u|`
      have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
      let L := x.length + y.length + x'.length + y'.length + u.length
      let K := (2 * C + 1) * L + 1
      obtain ⟨k, hkI, hkgt⟩ := exists_gt_of_infinite hIinf K
      let X := x ++ wordPow u k ++ y
      let Y := x' ++ wordPow v k ++ y'
      let s := EditScript.splitSubs (optScript Costs.indel X Y)
      have hs_indel : s.IsIndel := EditScript.isIndel_splitSubs _
      have hs_src : s.src = X := (EditScript.src_splitSubs _).trans (src_optScript _ _ _)
      have hs_tgt : s.tgt = Y := (EditScript.tgt_splitSubs _).trans (tgt_optScript _ _ _)
      have hs_cost : s.cost Costs.indel ≤ 2 * C := by
        rw [EditScript.cost_indel_splitSubs, cost_optScript]
        exact hIlcs k hkI
      have hbig : (s.cost Costs.indel + 1) * L < s.src.length := by
        rw [hs_src]
        have hmul : (s.cost Costs.indel + 1) * L ≤ (2 * C + 1) * L :=
          Nat.mul_le_mul_right L (by omega)
        have hku : K < k * u.length := by
          have := Nat.mul_le_mul_left k hupos
          omega
        simp only [X, List.length_append, length_wordPow]
        omega
      obtain ⟨w, hwL, hwX, hwY⟩ := exists_common_factor_of_indelScript s L hs_indel hbig
      rw [hs_src] at hwX
      rw [hs_tgt] at hwY
      obtain ⟨a₁, b₁, ha₁, hb₁, hsub1⟩ := factor_middle_of_factor_append hwX
      obtain ⟨a₂, b₂, ha₂, hb₂, hsub2⟩ := factor_middle_of_factor_append hwY
      let a := max a₁ a₂
      let b := max b₁ b₂
      let z := (w.drop a).take u.length
      have hz_len : z.length = u.length := by
        simp only [z, List.length_take, List.length_drop]
        omega
      have hz_sub_core : ∀ a' b', a' ≤ a → b' ≤ b →
          z <:+: (w.drop a').take (w.length - a' - b') := fun a' b' ha' hb' ↦ by
        let core := (w.drop a').take (w.length - a' - b')
        have hz_eq : z = (core.drop (a - a')).take u.length := by
          apply List.ext_getElem
          · simp only [z, core, List.length_take, List.length_drop]
            omega
          · intro i hi1 hi2
            simp only [z, core, List.getElem_take, List.getElem_drop]
            congr 1; omega
        rw [hz_eq]
        exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
      have hzU : z <:+: wordPow u k :=
        (hz_sub_core a₁ b₁ (le_max_left _ _) (le_max_left _ _)).trans hsub1
      have hzV : z <:+: wordPow v k :=
        (hz_sub_core a₂ b₂ (le_max_right _ _) (le_max_right _ _)).trans hsub2
      have hzu : WordConjugate z u := factor_wordPow_isRotated hzU hz_len
      have hzv : WordConjugate z v := factor_wordPow_isRotated hzV (hz_len.trans hlen_eq)
      exact hzu.symm.trans hzv
  · intro hconj
    refine ⟨wordDist d x x' + 2 * u.length + wordDist d y y', Set.univ, Set.infinite_univ, ?_⟩
    intro k _
    calc wordDist d (x ++ wordPow u k ++ y) (x' ++ wordPow v k ++ y')
        ≤ wordDist d (x ++ wordPow u k) (x' ++ wordPow v k) + wordDist d y y' :=
          wordDist_append_le d _ _ _ _
      _ ≤ (wordDist d x x' + wordDist d (wordPow u k) (wordPow v k)) + wordDist d y y' :=
          Nat.add_le_add_right (wordDist_append_le d _ _ _ _) _
      _ ≤ wordDist d x x' + 2 * u.length + wordDist d y y' := by
          have := wordDist_wordPow_le_of_conjugate d hconj k
          omega

end PropConj


end Papers.arxiv_2605_06269
