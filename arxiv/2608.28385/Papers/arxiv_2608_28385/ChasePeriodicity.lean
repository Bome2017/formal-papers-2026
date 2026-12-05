module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, "Separating Words with
   Automata in the Half-adversarial Case", arXiv:2608.28385, https://arxiv.org/abs/2608.28385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_28385.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_28385.NumberTheory

/-!
# Fine–Wilf Periodicity and Disjoint-Window Occurrence Automata

This module develops the combinatorial periodicity and automaton ingredients for the unconditional
`O(m^(1/3) (log₂ m)^3)` separating-words upper bound in `Papers.arxiv_2608_28385.Chase`:

1. **Fine and Wilf's periodicity lemma** (`hasPeriod_gcd`) and the construction of an
   `(l / 2)`-aperiodic distinguishing subword of length `l` or `l + 1`
   (`exists_aperiodic_distinguishing_subword`).
2. **Disjoint-window aligned occurrence counter DFAs** (`disjointWindowDFA`) of size `2 * q * p`
   computing the number of occurrences of `w` at indices `j ≡ r (mod q)` modulo a prime `p`.
-/

public section

namespace Papers.arxiv_2608_28385

section Periodicity

variable {α : Type*}

/-- A word `s` has period `d > 0` if `s[k] = s[k + d]` for every `k + d < s.length`. -/
def HasPeriod (s : List α) (d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, (hk : k + d < s.length) → s[k]'(by omega) = s[k + d]'hk

/-- A word `s` is `half`-aperiodic if it has no period `d` with `0 < d ≤ half`. -/
def IsAperiodic (s : List α) (half : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ half → ¬ HasPeriod s d

private theorem hasPeriod_sub {s : List α} {d₁ d₂ : ℕ}
    (hlt : d₁ < d₂) (h₁ : HasPeriod s d₁) (h₂ : HasPeriod s d₂) (hlen : d₁ + d₂ ≤ s.length) :
    HasPeriod s (d₂ - d₁) := by
  have hd₁ : 0 < d₁ := h₁.1
  have hd₂ : 0 < d₂ := h₂.1
  refine ⟨by omega, fun k hk => ?_⟩
  by_cases hk2 : k + d₂ < s.length
  · have e1 := h₂.2 k hk2
    have e2 := h₁.2 (k + (d₂ - d₁)) (by omega)
    have hidx : k + (d₂ - d₁) + d₁ = k + d₂ := by omega
    have e2' : s[k + (d₂ - d₁)]'hk = s[k + d₂]'hk2 := by
      simpa [hidx] using e2
    exact e1.trans e2'.symm
  · have hk1 : d₁ ≤ k := by omega
    have e1 := h₁.2 (k - d₁) (by omega)
    have hidx1 : k - d₁ + d₁ = k := by omega
    have e1' : s[k - d₁]'(by omega) = s[k]'(by omega) := by
      simpa [hidx1] using e1
    have hidx2 : k - d₁ + d₂ = k + (d₂ - d₁) := by omega
    have e2 := h₂.2 (k - d₁) (by omega)
    have e2' : s[k - d₁]'(by omega) = s[k + (d₂ - d₁)]'hk := by
      simpa [hidx2] using e2
    exact e1'.symm.trans e2'

/-- Fine and Wilf's periodicity lemma: if `s` has periods `d₁` and `d₂` with `d₁ + d₂ ≤ s.length`,
then `s` has period `Nat.gcd d₁ d₂`. -/
theorem hasPeriod_gcd {s : List α} {d₁ d₂ : ℕ}
    (h₁ : HasPeriod s d₁) (h₂ : HasPeriod s d₂) (hlen : d₁ + d₂ ≤ s.length) :
    HasPeriod s (Nat.gcd d₁ d₂) := by
  suffices h : ∀ n a b : ℕ, a + b = n →
      HasPeriod s a → HasPeriod s b → a + b ≤ s.length → HasPeriod s (Nat.gcd a b) from
    h (d₁ + d₂) d₁ d₂ rfl h₁ h₂ hlen
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hsum ha hb hlen'
    have ha_pos : 0 < a := ha.1
    have hb_pos : 0 < b := hb.1
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsub := hasPeriod_sub hlt ha hb hlen'
      have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := (Nat.gcd_sub_self_right (le_of_lt hlt)).symm
      rw [hgcd]
      exact ih (a + (b - a)) (by omega) a (b - a) rfl ha hsub (by omega)
    · simpa [Nat.gcd_self] using ha
    · have hsub := hasPeriod_sub hgt hb ha (by omega)
      rw [Nat.gcd_comm]
      have hgcd : Nat.gcd b a = Nat.gcd b (a - b) := (Nat.gcd_sub_self_right (le_of_lt hgt)).symm
      rw [hgcd]
      exact ih (b + (a - b)) (by omega) b (a - b) rfl hb hsub (by omega)

/-- Periodicity extends to every multiple of a period. -/
private theorem hasPeriod_mod {s : List α} {d : ℕ} (hd : HasPeriod s d) :
    ∀ {i j : ℕ} (hi : i < s.length) (hj : j < s.length), i % d = j % d → s[i]'hi = s[j]'hj := by
  have hstep : ∀ (k : ℕ) {i : ℕ} (hi : i + k * d < s.length),
      s[i]'(by omega) = s[i + k * d]'hi := by
    intro k
    induction k with
    | zero => intro i hi; simp
    | succ k ih =>
      intro i hi
      have hidx : i + k * d + d = i + (k + 1) * d := by ring
      have h1 := ih (i := i) (by omega)
      have h2 := hd.2 (i + k * d) (by omega)
      exact h1.trans (by simpa [hidx] using h2)
  intro i j hi hj hmod
  have hd_pos : 0 < d := hd.1
  have hdiv : i = i % d + (i / d) * d := by
    have h1 := Nat.div_add_mod i d
    have h2 : d * (i / d) = (i / d) * d := Nat.mul_comm d (i / d)
    omega
  have hdiv' : j = j % d + (j / d) * d := by
    have h1 := Nat.div_add_mod j d
    have h2 : d * (j / d) = (j / d) * d := Nat.mul_comm d (j / d)
    omega
  have h1 := hstep (i / d) (i := i % d) (by omega)
  have h2 := hstep (j / d) (i := j % d) (by omega)
  have e1 : s[i % d]'(by omega) = s[i]'hi := by simpa [← hdiv] using h1
  have e2 : s[j % d]'(by omega) = s[j]'hj := by simpa [← hdiv'] using h2
  have e3 : s[i % d]'(by omega) = s[j % d]'(by omega) := by simp [hmod]
  exact e1.symm.trans (e3.trans e2)

/-- Extracting a slice `(u.drop a).take len` has length `len` when `a + len ≤ u.length`. -/
private theorem slice_length {u : List α} {a len : ℕ} (h : a + len ≤ u.length) :
    ((u.drop a).take len).length = len := by
  rw [List.length_take, List.length_drop]
  omega

/-- Indexing into a slice `(u.drop a).take len`. -/
private theorem slice_getElem {u : List α} {a len k : ℕ}
    (h : a + len ≤ u.length) (hk : k < len) :
    ((u.drop a).take len)[k]'(by rw [slice_length h]; exact hk) = u[a + k]'(by omega) := by
  rw [List.getElem_take, List.getElem_drop]

/-- Two distinct occurrences of a `half`-aperiodic word `w` in `u` are at distance `> half`. -/
theorem aperiodic_occurrences_separated {u w : List α} {half j₁ j₂ : ℕ}
    (hap : IsAperiodic w half)
    (hj₁ : j₁ + w.length ≤ u.length) (hj₂ : j₂ + w.length ≤ u.length)
    (h₁ : (u.drop j₁).take w.length = w) (h₂ : (u.drop j₂).take w.length = w)
    (hlt : j₁ < j₂) :
    half < j₂ - j₁ := by
  by_contra hle
  have hd_pos : 0 < j₂ - j₁ := by omega
  have hd_le : j₂ - j₁ ≤ half := by omega
  apply hap (j₂ - j₁) hd_pos hd_le
  refine ⟨hd_pos, fun k hk => ?_⟩
  have e1 : w[k]'(by omega) = u[j₂ + k]'(by omega) := by
    have := slice_getElem hj₂ (k := k) (by omega)
    simpa [h₂] using this
  have e2 : w[k + (j₂ - j₁)]'hk = u[j₁ + (k + (j₂ - j₁))]'(by omega) := by
    have := slice_getElem hj₁ (k := k + (j₂ - j₁)) hk
    simpa [h₁] using this
  rw [e1, e2]
  congr 1
  omega

/-- A length-`l` subword of a word with minimal period `d ≤ l / 2` still has minimal period `d`. -/
private theorem subword_min_period {u : List α} {a b i l d : ℕ}
    (hai : a ≤ i) (hab : a ≤ b) (hbi : b ≤ i) (hil : i + l ≤ u.length)
    (hd_pos : 0 < d) (hd_le : 2 * d ≤ l)
    (hper_big : HasPeriod ((u.drop a).take (i + l - a)) d)
    (hmin_w : ∀ d', 0 < d' → d' < d → ¬ HasPeriod ((u.drop i).take l) d') :
    HasPeriod ((u.drop b).take l) d ∧
      ∀ d', 0 < d' → d' < d → ¬ HasPeriod ((u.drop b).take l) d' := by
  have hbig_len : a + (i + l - a) ≤ u.length := by omega
  have hbl : b + l ≤ u.length := by omega
  have hper_b : HasPeriod ((u.drop b).take l) d := by
    refine ⟨hd_pos, fun k hk => ?_⟩
    rw [slice_length hbl] at hk
    rw [slice_getElem hbl (by omega), slice_getElem hbl hk]
    have h1 := hper_big.2 (b - a + k) (by rw [slice_length hbig_len]; omega)
    rw [slice_getElem hbig_len (by omega), slice_getElem hbig_len (by omega)] at h1
    convert h1 using 2 <;> omega
  refine ⟨hper_b, fun d' hd'_pos hd'_lt hper' => ?_⟩
  have hgcd : HasPeriod ((u.drop b).take l) (Nat.gcd d' d) :=
    hasPeriod_gcd hper' hper_b (by rw [slice_length hbl]; omega)
  set g := Nat.gcd d' d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hd'_pos
  have hg_lt : g < d := lt_of_le_of_lt (Nat.gcd_le_left d hd'_pos) hd'_lt
  apply hmin_w g hg_pos hg_lt
  refine ⟨hg_pos, fun k hk => ?_⟩
  rw [slice_length hil] at hk
  rw [slice_getElem hil (by omega), slice_getElem hil hk]
  let r := ((i + k) - b) % d
  have hr_lt : r < d := Nat.mod_lt _ hd_pos
  have h1 : u[i + k]'(by omega) = u[b + r]'(by omega) := by
    have hmod_eq : (i + k - a) % d = (b + r - a) % d := by
      have hsub1 : i + k - a = (b - a) + (i + k - b) := by omega
      have hsub2 : b + r - a = (b - a) + r := by omega
      rw [hsub1, hsub2]
      dsimp only [r]
      rw [Nat.add_mod, Nat.add_mod (b - a), Nat.mod_mod]
    have := hasPeriod_mod hper_big (i := i + k - a) (j := b + r - a)
      (by rw [slice_length hbig_len]; omega) (by rw [slice_length hbig_len]; omega) hmod_eq
    rw [slice_getElem hbig_len (by omega), slice_getElem hbig_len (by omega)] at this
    convert this using 2 <;> omega
  have h2 : u[b + r]'(by omega) = u[b + r + g]'(by omega) := by
    have := hgcd.2 r (by rw [slice_length hbl]; omega)
    rw [slice_getElem hbl (by omega), slice_getElem hbl (by omega)] at this
    convert this using 2; omega
  have h3 : u[b + r + g]'(by omega) = u[i + (k + g)]'(by omega) := by
    have hmod_eq : (b + r + g - a) % d = (i + (k + g) - a) % d := by
      have hsub1 : b + r + g - a = ((b - a) + r) + g := by omega
      have hsub2 : i + (k + g) - a = ((b - a) + (i + k - b)) + g := by omega
      rw [hsub1, hsub2]
      have hmid : ((b - a) + r) % d = ((b - a) + (i + k - b)) % d := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.add_mod (b - a), Nat.mod_mod]
      rw [Nat.add_mod _ g, hmid, ← Nat.add_mod]
    have := hasPeriod_mod hper_big (i := b + r + g - a) (j := i + (k + g) - a)
      (by rw [slice_length hbig_len]; omega) (by rw [slice_length hbig_len]; omega) hmod_eq
    rw [slice_getElem hbig_len (by omega), slice_getElem hbig_len (by omega)] at this
    convert this using 2 <;> omega
  exact h1.trans (h2.trans h3)

/-- Extending a word of minimal period `d ≤ l / 2` on the right by one period-breaking letter
yields an `(l / 2)`-aperiodic word of length `l + 1`. -/
private theorem aperiodic_of_break_right {w : List α} {l d : ℕ}
    (hw_len : w.length = l + 1) (hd_pos : 0 < d) (hd_le : d ≤ l / 2)
    (hper : HasPeriod (w.take l) d)
    (hmin : ∀ d', 0 < d' → d' < d → ¬ HasPeriod (w.take l) d')
    (hbreak : w[l]'(by omega) ≠ w[l - d]'(by omega)) :
    IsAperiodic w (l / 2) := by
  intro d' hd'_pos hd'_le hper'
  have htake_len : (w.take l).length = l := List.length_take_of_le (by omega)
  have hper'_take : HasPeriod (w.take l) d' := by
    refine ⟨hd'_pos, fun k hk => ?_⟩
    rw [htake_len] at hk
    rw [List.getElem_take, List.getElem_take]
    exact hper'.2 k (by omega)
  have hgcd := hasPeriod_gcd hper hper'_take (by rw [htake_len]; omega)
  have hd_dvd : d ∣ d' := by
    have hge : d ≤ Nat.gcd d d' := by
      by_contra hlt
      exact hmin (Nat.gcd d d') (Nat.gcd_pos_of_pos_left d' hd_pos) (by omega) hgcd
    have hle : Nat.gcd d d' ≤ d := Nat.gcd_le_left d' hd_pos
    have heq : Nat.gcd d d' = d := le_antisymm hle hge
    rw [← heq]
    exact Nat.gcd_dvd_right d d'
  have hmod : (l - d') % d = (l - d) % d := by
    obtain ⟨c, hc⟩ := hd_dvd
    have hc_pos : 1 ≤ c := by
      rcases eq_or_ne c 0 with rfl | hne
      · omega
      · omega
    have hmul : (c - 1) * d + d = d' := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hc_pos, Nat.mul_comm, ← hc]
    have h3 : (l - d') + (c - 1) * d = l - d := by omega
    rw [← h3, Nat.add_mul_mod_self_right]
  have e1 : w[l - d']'(by omega) = w[l - d]'(by omega) := by
    have := hasPeriod_mod hper (i := l - d') (j := l - d)
      (by rw [htake_len]; omega) (by rw [htake_len]; omega) hmod
    simpa [List.getElem_take] using this
  have e2 : w[l - d']'(by omega) = w[l]'(by omega) := by
    have := hper'.2 (l - d') (by omega)
    convert this using 2
    omega
  exact hbreak (e2.symm.trans e1)

/-- Extending a word of minimal period `d ≤ l / 2` on the left by one period-breaking letter
yields an `(l / 2)`-aperiodic word of length `l + 1`. -/
private theorem aperiodic_of_break_left {w : List α} {l d : ℕ}
    (hw_len : w.length = l + 1) (hd_pos : 0 < d) (hd_le : d ≤ l / 2)
    (hper : HasPeriod (w.drop 1) d)
    (hmin : ∀ d', 0 < d' → d' < d → ¬ HasPeriod (w.drop 1) d')
    (hbreak : w[0]'(by omega) ≠ w[d]'(by omega)) :
    IsAperiodic w (l / 2) := by
  intro d' hd'_pos hd'_le hper'
  have hdrop_len : (w.drop 1).length = l := by simp [hw_len]
  have hper'_drop : HasPeriod (w.drop 1) d' := by
    refine ⟨hd'_pos, fun k hk => ?_⟩
    rw [hdrop_len] at hk
    rw [List.getElem_drop, List.getElem_drop]
    have := hper'.2 (1 + k) (by omega)
    convert this using 2
    omega
  have hgcd := hasPeriod_gcd hper hper'_drop (by rw [hdrop_len]; omega)
  have hd_dvd : d ∣ d' := by
    have hge : d ≤ Nat.gcd d d' := by
      by_contra hlt
      exact hmin (Nat.gcd d d') (Nat.gcd_pos_of_pos_left d' hd_pos) (by omega) hgcd
    have hle : Nat.gcd d d' ≤ d := Nat.gcd_le_left d' hd_pos
    have heq : Nat.gcd d d' = d := le_antisymm hle hge
    rw [← heq]
    exact Nat.gcd_dvd_right d d'
  have hmod : (d' - 1) % d = (d - 1) % d := by
    obtain ⟨c, hc⟩ := hd_dvd
    have hc_pos : 1 ≤ c := by
      rcases eq_or_ne c 0 with rfl | hne
      · omega
      · omega
    have hmul : (c - 1) * d + d = d' := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hc_pos, Nat.mul_comm, ← hc]
    have h1 : d' - 1 = (d - 1) + (c - 1) * d := by omega
    rw [h1, Nat.add_mul_mod_self_right]
  have e1 : w[d']'(by omega) = w[d]'(by omega) := by
    have := hasPeriod_mod hper (i := d' - 1) (j := d - 1)
      (by rw [hdrop_len]; omega) (by rw [hdrop_len]; omega) hmod
    rw [List.getElem_drop, List.getElem_drop] at this
    convert this using 2 <;> omega
  have e2 : w[0]'(by omega) = w[d']'(by omega) := by
    have := hper'.2 0 (by omega)
    simpa using this
  exact hbreak (e2.trans e1)

/-- **Aperiodic Distinguishing Subword Lemma**: If `u` and `v` of length `m` agree on their first
`2 * l` and last `2 * l` positions and first differ at index `i`, then there exists an
`(l / 2)`-aperiodic word `w` of length `l` or `l + 1` occurring at some position `pos` in exactly
one of `u` and `v`. -/
theorem exists_aperiodic_distinguishing_subword {u v : List Bool} {m l i : ℕ}
    (hu : u.length = m) (hv : v.length = m) (hl : 4 ≤ l)
    (hi_lo : 2 * l ≤ i) (hi_hi : i + 2 * l ≤ m)
    (hpref : ∀ j (hj : j < i), u[j]'(by omega) = v[j]'(by omega))
    (hdiff : u[i]'(by omega) ≠ v[i]'(by omega)) :
    ∃ (w : List Bool), (w.length = l ∨ w.length = l + 1) ∧ IsAperiodic w (l / 2) ∧
      ∃ pos : ℕ, pos + w.length ≤ m ∧
        (((u.drop pos).take w.length = w ∧ (v.drop pos).take w.length ≠ w) ∨
         ((v.drop pos).take w.length = w ∧ (u.drop pos).take w.length ≠ w)) := by
  let w0 := (u.drop i).take l
  have hw0_len : w0.length = l := slice_length (by omega)
  by_cases hap : IsAperiodic w0 (l / 2)
  · refine ⟨w0, Or.inl hw0_len, hap, i, by omega, Or.inl ⟨by rw [hw0_len], ?_⟩⟩
    intro heq
    have h0 : ((v.drop i).take w0.length)[0]'(by rw [slice_length (by omega)]; omega) =
        w0[0]'(by omega) := by simp [heq]
    rw [slice_getElem (by omega) (by omega)] at h0
    have hv0 : v[i + 0]'(by omega) = v[i]'(by omega) := by simp
    have hu0 : w0[0]'(by omega) = u[i]'(by omega) := by
      simp [w0]
    exact hdiff (hu0.symm.trans (h0.symm.trans hv0))
  · have hex_d : ∃ d, 0 < d ∧ d ≤ l / 2 ∧ HasPeriod w0 d := by
      unfold IsAperiodic at hap
      push Not at hap
      exact hap
    classical
    let d := Nat.find hex_d
    obtain ⟨hd_pos, hd_le, hper_w0⟩ := Nat.find_spec hex_d
    have hmin_w0 : ∀ d', 0 < d' → d' < d → ¬ HasPeriod w0 d' := by
      intro d' hd'_pos hd'_lt hper'
      exact Nat.find_min hex_d hd'_lt ⟨hd'_pos, by omega, hper'⟩
    have hex_a : ∃ a, a ≤ i ∧ HasPeriod ((u.drop a).take (i + l - a)) d :=
      ⟨i, le_rfl, by simpa [w0, Nat.add_sub_cancel_left] using hper_w0⟩
    let a := Nat.find hex_a
    obtain ⟨hai, hper_big⟩ := Nat.find_spec hex_a
    have hmin_a : ∀ a', a' < a → ¬ (a' ≤ i ∧ HasPeriod ((u.drop a').take (i + l - a')) d) :=
      fun a' hlt => Nat.find_min hex_a hlt
    by_cases hia : l ≤ i - a
    · let w := (v.drop (i - l)).take (l + 1)
      have hw_len : w.length = l + 1 := slice_length (by omega)
      have htake_eq : w.take l = (u.drop (i - l)).take l := by
        apply List.ext_getElem
        · rw [List.length_take_of_le (by omega), slice_length (by omega)]
        · intro k hk1 hk2
          rw [List.length_take_of_le (by omega)] at hk1
          rw [List.getElem_take, slice_getElem (by omega) (by omega),
            slice_getElem (by omega) hk1]
          exact (hpref (i - l + k) (by omega)).symm
      obtain ⟨hper_p, hmin_p⟩ := subword_min_period (u := u) (a := a) (b := i - l) (i := i)
        (l := l) (d := d) hai (by omega) (by omega) (by omega) hd_pos (by omega) hper_big hmin_w0
      rw [← htake_eq] at hper_p hmin_p
      have hbreak : w[l]'(by omega) ≠ w[l - d]'(by omega) := by
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)]
        have hidx1 : i - l + l = i := by omega
        have hidx2 : i - l + (l - d) = i - d := by omega
        have heq_v : v[i - l + (l - d)]'(by omega) = u[i - d]'(by omega) := by
          have := (hpref (i - d) (by omega)).symm
          convert this using 2
        have heq_u : u[i - d]'(by omega) = u[i]'(by omega) := by
          have h1 := hper_big.2 (i - d - a) (by rw [slice_length (by omega)]; omega)
          rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at h1
          convert h1 using 2 <;> omega
        rw [heq_v, heq_u]
        intro h
        apply hdiff
        convert h.symm using 2
        exact hidx1.symm
      have hap_w : IsAperiodic w (l / 2) :=
        aperiodic_of_break_right hw_len hd_pos hd_le hper_p hmin_p hbreak
      refine ⟨w, Or.inr hw_len, hap_w, i - l, by omega, Or.inr ⟨by rw [hw_len], ?_⟩⟩
      intro heq
      have hl_eq : ((u.drop (i - l)).take w.length)[l]'(by rw [slice_length (by omega)]; omega) =
          w[l]'(by omega) := by simp [heq]
      rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at hl_eq
      apply hdiff
      convert hl_eq using 2 <;> omega
    · have ha_pos : 0 < a := by omega
      have hbreak_u : u[a - 1]'(by omega) ≠ u[a - 1 + d]'(by omega) := by
        intro heq
        apply hmin_a (a - 1) (by omega)
        refine ⟨by omega, hd_pos, fun k hk => ?_⟩
        rw [slice_length (by omega)] at hk
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) hk]
        cases k with
        | zero => simpa using heq
        | succ k' =>
          have h1 := hper_big.2 k' (by rw [slice_length (by omega)]; omega)
          rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at h1
          convert h1 using 2 <;> omega
      let w := (u.drop (a - 1)).take (l + 1)
      have hw_len : w.length = l + 1 := slice_length (by omega)
      have hdrop_eq : w.drop 1 = (u.drop a).take l := by
        apply List.ext_getElem
        · rw [List.length_drop, hw_len, slice_length (by omega)]
          omega
        · intro k hk1 hk2
          rw [List.length_drop, hw_len] at hk1
          rw [List.getElem_drop, slice_getElem (by omega) (by omega),
            slice_getElem (by omega) (by omega)]
          congr 1
          omega
      obtain ⟨hper_s, hmin_s⟩ := subword_min_period (u := u) (a := a) (b := a) (i := i)
        (l := l) (d := d) hai le_rfl hai (by omega) hd_pos (by omega) hper_big hmin_w0
      rw [← hdrop_eq] at hper_s hmin_s
      have hbreak : w[0]'(by omega) ≠ w[d]'(by omega) := by
        rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)]
        simpa using hbreak_u
      have hap_w : IsAperiodic w (l / 2) :=
        aperiodic_of_break_left hw_len hd_pos hd_le hper_s hmin_s hbreak
      refine ⟨w, Or.inr hw_len, hap_w, a - 1, by omega, Or.inl ⟨by rw [hw_len], ?_⟩⟩
      intro heq
      have hidx_lt : i - (a - 1) < l + 1 := by omega
      have hi_eq : ((v.drop (a - 1)).take w.length)[i - (a - 1)]'(by
          rw [slice_length (by omega)]; omega) = w[i - (a - 1)]'(by omega) := by simp [heq]
      rw [slice_getElem (by omega) (by omega), slice_getElem (by omega) (by omega)] at hi_eq
      apply hdiff
      convert hi_eq.symm using 2 <;> omega

end Periodicity

section DisjointWindowDFA

/-- Count of occurrences of `w` in `u` starting at positions `j ≡ r (mod q)` with `j + |w| ≤ |u|`.
-/
def alignedOccCount (w u : List Bool) (q r : ℕ) : ℕ :=
  ((Finset.range u.length).filter
    fun j => j + w.length ≤ u.length ∧ j % q = r ∧ (u.drop j).take w.length = w).card

/-- Expressing `alignedOccCount` as a residue filter on the set of all occurrences of `w` in `u`. -/
theorem alignedOccCount_eq_filter (w u : List Bool) (q r : ℕ) :
    alignedOccCount w u q r =
      (((Finset.range u.length).filter
        fun j => j + w.length ≤ u.length ∧ (u.drop j).take w.length = w).filter
        (· % q = r)).card := by
  unfold alignedOccCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩,
    fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Disjoint-window aligned occurrence counter DFA (`2 * q * p` states):
for `2 ≤ |w|`, `r < q`, and `0 < p`, this DFA tracks `(pos % q, ok, count % p)` and computes
`alignedOccCount w u q r % p` in its third coordinate whenever `w.length ≤ q`. -/
def disjointWindowDFA (w : List Bool) (hw : 2 ≤ w.length) (q : ℕ)
    (r : ℕ) (hr : r < q) (p : ℕ) (hp : 0 < p) :
    DFA Bool (Fin q × Bool × Fin p) where
  step s x :=
    let pos := s.1.val
    let ok := s.2.1
    let cnt := s.2.2
    let d := (pos + q - r) % q
    let nextPos : Fin q := ⟨(pos + 1) % q, Nat.mod_lt _ (by omega)⟩
    if hd0 : d = 0 then
      (nextPos, decide (x = w[0]'(by omega)), cnt)
    else if hdlt : d + 1 < w.length then
      (nextPos, ok && decide (x = w[d]'(by omega)), cnt)
    else if hdeq : d + 1 = w.length then
      let matched := ok && decide (x = w[d]'(by omega))
      let nextCnt : Fin p := if matched then ⟨(cnt.val + 1) % p, Nat.mod_lt _ hp⟩ else cnt
      (nextPos, false, nextCnt)
    else
      (nextPos, false, cnt)
  start := (⟨0, by omega⟩, false, ⟨0, hp⟩)
  accept := Set.univ

private theorem disjointWindowDFA_eval_inv (w : List Bool) (hw : 2 ≤ w.length)
    (q : ℕ) (hq : w.length ≤ q) (r : ℕ) (hr : r < q) (p : ℕ) (hp : 0 < p) (u : List Bool) :
    let st := (disjointWindowDFA w hw q r hr p hp).eval u
    st.1.val = u.length % q ∧
    st.2.2.val = alignedOccCount w u q r % p ∧
    (if _ : r ≤ u.length then
      let d := (u.length - r) % q
      if _ : 1 ≤ d ∧ d < w.length then
        st.2.1 = decide ((u.drop (u.length - d)).take d = w.take d)
      else
        st.2.1 = false
    else
      st.2.1 = false) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [disjointWindowDFA], by simp [disjointWindowDFA, alignedOccCount], ?_⟩
    by_cases hge : r ≤ 0
    · have hr0 : r = 0 := by omega
      subst hr0
      simp [disjointWindowDFA]
    · simp [disjointWindowDFA, hge]
  | append_singleton xs x ih =>
    set M := disjointWindowDFA w hw q r hr p hp
    set st := M.eval xs
    obtain ⟨hpos, hcnt, hok⟩ := ih
    rw [DFA.eval_append_singleton]
    have hlen_succ : (xs ++ [x]).length = xs.length + 1 := by simp
    have hpos_next : (M.step st x).1.val = (xs ++ [x]).length % q := by
      have h1 : (M.step st x).1.val = (st.1.val + 1) % q := by
        dsimp [M, disjointWindowDFA]
        split_ifs <;> rfl
      rw [h1, hpos, hlen_succ, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd_mod : (st.1.val + q - r) % q =
        if r ≤ xs.length then (xs.length - r) % q else (xs.length + q - r) % q := by
      rw [hpos]
      split_ifs with hle
      · have h1 : xs.length = r + (xs.length - r) := by omega
        have h2 : xs.length % q + q - r = (xs.length % q + (q - r)) := by omega
        rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_lhs => rw [h1]
        rw [show r + (xs.length - r) + (q - r) = (xs.length - r) + q by omega,
          Nat.add_mod_right]
      · have hlt : xs.length < q := by omega
        rw [Nat.mod_eq_of_lt hlt]
    have hcount_step : ∀ (P : Prop) [Decidable P],
        (P ↔ (w.length ≤ xs.length + 1 ∧ (xs.length + 1 - w.length) % q = r ∧
          ((xs ++ [x]).drop (xs.length + 1 - w.length)).take w.length = w)) →
        alignedOccCount w (xs ++ [x]) q r =
          alignedOccCount w xs q r + if P then 1 else 0 := by
      intro P _ hP
      unfold alignedOccCount
      rw [hlen_succ]
      have hset : (Finset.range (xs.length + 1)).filter
          (fun j => j + w.length ≤ xs.length + 1 ∧ j % q = r ∧
            ((xs ++ [x]).drop j).take w.length = w) =
          ((Finset.range xs.length).filter
            (fun j => j + w.length ≤ xs.length ∧ j % q = r ∧
              (xs.drop j).take w.length = w)) ∪
          (if P then {xs.length + 1 - w.length} else ∅) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj_lt, hj_le, hj_mod, hj_eq⟩
          by_cases hlt : j + w.length ≤ xs.length
          · left
            refine ⟨by omega, hlt, hj_mod, ?_⟩
            have hdrop : ((xs ++ [x]).drop j).take w.length = (xs.drop j).take w.length := by
              rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            rwa [← hdrop]
          · right
            have hjeq : j = xs.length + 1 - w.length := by omega
            subst hjeq
            have hp : P := hP.mpr ⟨by omega, hj_mod, hj_eq⟩
            simp [hp]
        · intro h
          rcases h with ⟨hj_lt, hj_le, hj_mod, hj_eq⟩ | hnew
          · refine ⟨by omega, by omega, hj_mod, ?_⟩
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            exact hj_eq
          · split_ifs at hnew with hp
            · rw [Finset.mem_singleton] at hnew
              subst hnew
              obtain ⟨h1, h2, h3⟩ := hP.mp hp
              exact ⟨by omega, by omega, h2, h3⟩
            · simp at hnew
      rw [hset]
      split_ifs with hp
      · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
        rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_filter, Finset.mem_range]
        intro ⟨_, hle, _, _⟩
        omega
      · simp
    by_cases hge : r ≤ xs.length
    · simp only [hge, dite_true] at hok
      simp only [hge, ite_true] at hd_mod
      set d := (xs.length - r) % q
      have hd_lt_q : d < q := Nat.mod_lt _ (by omega)
      have hd_le_xs : d ≤ xs.length := le_trans (Nat.mod_le (xs.length - r) q) (by omega)
      have hge_succ : r ≤ (xs ++ [x]).length := by omega
      have hd_succ : ((xs ++ [x]).length - r) % q = (d + 1) % q := by
        rw [hlen_succ, show xs.length + 1 - r = (xs.length - r) + 1 by omega]
        dsimp only [d]
        rw [Nat.mod_add_mod]
      -- Helper: if `d + 1 ≠ w.length`, no aligned window ends at `xs ++ [x]`
      have hno_window : ∀ (hne_end : d + 1 ≠ w.length),
          alignedOccCount w (xs ++ [x]) q r = alignedOccCount w xs q r := by
        intro hne_end
        have := hcount_step False (by
          simp only [false_iff, not_and]
          intro h1 h2 _
          have hxs_mod1 : xs.length % q = (r + d) % q := by
            have h1' : xs.length = r + (xs.length - r) := by omega
            conv_lhs => rw [h1']
            rw [Nat.add_mod, Nat.add_mod r d]
            dsimp only [d]
            rw [Nat.mod_mod]
          have hxs_mod2 : xs.length % q = (r + (w.length - 1)) % q := by
            have h1' : xs.length = (xs.length + 1 - w.length) + (w.length - 1) := by omega
            conv_lhs => rw [h1']
            rw [Nat.add_mod, h2, Nat.add_mod_mod]
          have hmod_eq : r + d ≡ r + (w.length - 1) [MOD q] := hxs_mod1.symm.trans hxs_mod2
          have hcancel : d ≡ w.length - 1 [MOD q] := Nat.ModEq.add_left_cancel' r hmod_eq
          have heq_d : d = w.length - 1 := by
            change d % q = (w.length - 1) % q at hcancel
            rw [Nat.mod_eq_of_lt hd_lt_q, Nat.mod_eq_of_lt (by omega)] at hcancel
            exact hcancel
          omega)
        simpa using this
      by_cases hd0 : d = 0
      · have hstep_eq : M.step st x =
            (⟨(st.1.val + 1) % q, Nat.mod_lt _ (by omega)⟩,
              decide (x = w[0]'(by omega)), st.2.2) := by
          dsimp [M, disjointWindowDFA]
          simp [hd_mod, hd0]
        refine ⟨hpos_next, ?_, ?_⟩
        · rw [hstep_eq, hno_window (by omega)]
          exact hcnt
        · rw [hstep_eq]
          simp only [hge_succ, dite_true, hd_succ, hd0]
          have h1_mod : (0 + 1) % q = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1_mod]
          split_ifs with hcond
          · have hleft : ((xs ++ [x]).drop ((xs ++ [x]).length - 1)).take 1 = [x] := by
              rw [hlen_succ, Nat.add_sub_cancel, List.drop_left]
              simp
            have htake1 : w.take 1 = [w[0]'(by omega)] := by
              cases w with
              | nil => simp at hw
              | cons a rest => simp
            rw [hleft, htake1]
            simp
          · omega
      · by_cases hdlt : d + 1 < w.length
        · have hok_eq : st.2.1 = decide ((xs.drop (xs.length - d)).take d = w.take d) := by
            split_ifs at hok with hcond
            · exact hok
            · omega
          have hstep_eq : M.step st x =
              (⟨(st.1.val + 1) % q, Nat.mod_lt _ (by omega)⟩,
                st.2.1 && decide (x = w[d]'(by omega)), st.2.2) := by
            dsimp [M, disjointWindowDFA]
            simp [hd_mod, hd0, hdlt]
          refine ⟨hpos_next, ?_, ?_⟩
          · rw [hstep_eq, hno_window (by omega)]
            exact hcnt
          · rw [hstep_eq]
            simp only [hge_succ, dite_true, hd_succ]
            have hmod_eq : (d + 1) % q = d + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hmod_eq]
            split_ifs with hcond
            · rw [hok_eq]
              have hdrop_eq : ((xs ++ [x]).drop ((xs ++ [x]).length - (d + 1))).take (d + 1) =
                  (xs.drop (xs.length - d)).take d ++ [x] := by
                rw [hlen_succ, show xs.length + 1 - (d + 1) = xs.length - d by omega,
                  List.drop_append_of_le_length (by omega)]
                have hdl : (xs.drop (xs.length - d)).length = d := by rw [List.length_drop]; omega
                rw [List.take_append, hdl, Nat.add_sub_cancel_left]
                rw [List.take_of_length_le (by omega : (xs.drop (xs.length - d)).length ≤ d + 1),
                  List.take_of_length_le (by omega : (xs.drop (xs.length - d)).length ≤ d)]
                simp
              have htake_w : w.take (d + 1) = w.take d ++ [w[d]'(by omega)] :=
                List.take_succ_eq_append_getElem (by omega)
              rw [hdrop_eq]
              have hlen_l : ((xs.drop (xs.length - d)).take d).length = (w.take d).length := by
                rw [List.length_take, List.length_drop, List.length_take]
                omega
              have hiff : ((xs.drop (xs.length - d)).take d = w.take d ∧
                  x = w[d]'(by omega)) ↔
                  (xs.drop (xs.length - d)).take d ++ [x] = w.take (d + 1) := by
                rw [htake_w]
                exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => by
                  have ⟨h1, h2⟩ := List.append_inj h hlen_l
                  exact ⟨h1, by simpa using h2⟩⟩
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact hiff
            · omega
        · by_cases hdeq : d + 1 = w.length
          · have hok_eq : st.2.1 = decide ((xs.drop (xs.length - d)).take d = w.take d) := by
              split_ifs at hok with hcond
              · exact hok
              · omega
            set matched := st.2.1 && decide (x = w[d]'(by omega))
            have hstep_eq : M.step st x =
                (⟨(st.1.val + 1) % q, Nat.mod_lt _ (by omega)⟩, false,
                  if matched then ⟨(st.2.2.val + 1) % p, Nat.mod_lt _ hp⟩ else st.2.2) := by
              dsimp [M, disjointWindowDFA]
              simp [hd_mod, hd0, hdeq, matched]
            have hmatched_iff : (matched = true) ↔
                (w.length ≤ xs.length + 1 ∧ (xs.length + 1 - w.length) % q = r ∧
                  ((xs ++ [x]).drop (xs.length + 1 - w.length)).take w.length = w) := by
              have hlen_ok : w.length ≤ xs.length + 1 := by omega
              have hmod_ok : (xs.length + 1 - w.length) % q = r := by
                have hdiv : xs.length - r = q * ((xs.length - r) / q) + d := by
                  have := Nat.div_add_mod (xs.length - r) q
                  omega
                have hcomm : ((xs.length - r) / q) * q = q * ((xs.length - r) / q) :=
                  Nat.mul_comm _ _
                have hsub : xs.length + 1 - w.length = r + ((xs.length - r) / q) * q := by omega
                rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
              have hdrop_eq : ((xs ++ [x]).drop (xs.length + 1 - w.length)).take w.length =
                  (xs.drop (xs.length - d)).take d ++ [x] := by
                rw [show xs.length + 1 - w.length = xs.length - d by omega,
                  List.drop_append_of_le_length (by omega)]
                have hdl : (xs.drop (xs.length - d)).length = d := by rw [List.length_drop]; omega
                rw [← hdeq, List.take_append, hdl, Nat.add_sub_cancel_left]
                rw [List.take_of_length_le (by omega : (xs.drop (xs.length - d)).length ≤ d + 1),
                  List.take_of_length_le (by omega : (xs.drop (xs.length - d)).length ≤ d)]
                simp
              have hw_eq : w = w.take d ++ [w[d]'(by omega)] := by
                have := List.take_succ_eq_append_getElem (l := w) (i := d) (by omega)
                rw [hdeq, List.take_length] at this
                exact this
              simp only [matched, hok_eq, Bool.and_eq_true, decide_eq_true_eq, hlen_ok, hmod_ok,
                true_and, hdrop_eq]
              have hlen_l : ((xs.drop (xs.length - d)).take d).length = (w.take d).length := by
                rw [List.length_take, List.length_drop, List.length_take]
                omega
              constructor
              · rintro ⟨h1, h2⟩
                rw [h1, h2, ← hw_eq]
              · intro h
                rw [hw_eq] at h
                have ⟨h1, h2⟩ := List.append_inj h hlen_l
                exact ⟨h1, by simpa using h2⟩
            refine ⟨hpos_next, ?_, ?_⟩
            · have hcs := hcount_step (matched = true) hmatched_iff
              rw [hstep_eq, hcs]
              cases matched
              · simp [hcnt]
              · simp [hcnt, Nat.add_mod]
            · rw [hstep_eq]
              simp only [hge_succ, dite_true, hd_succ]
              have hnot : ¬ (1 ≤ (d + 1) % q ∧ (d + 1) % q < w.length) := by
                by_cases hqw : w.length = q
                · rw [hdeq, hqw, Nat.mod_self]
                  omega
                · rw [Nat.mod_eq_of_lt (by omega)]
                  omega
              simp [hnot]
          · have hstep_eq : M.step st x =
                (⟨(st.1.val + 1) % q, Nat.mod_lt _ (by omega)⟩, false, st.2.2) := by
              dsimp [M, disjointWindowDFA]
              simp [hd_mod, hd0, hdlt, hdeq]
            refine ⟨hpos_next, ?_, ?_⟩
            · rw [hstep_eq, hno_window hdeq]
              exact hcnt
            · rw [hstep_eq]
              simp only [hge_succ, dite_true, hd_succ]
              have hnot : ¬ (1 ≤ (d + 1) % q ∧ (d + 1) % q < w.length) := by
                by_cases htop : d + 1 = q
                · rw [htop, Nat.mod_self]; omega
                · rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp [hnot]
    · simp only [hge, dite_false] at hok
      simp only [hge, ite_false] at hd_mod
      have hne0 : (xs.length + q - r) % q ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hstep_cnt : (M.step st x).2.2 = st.2.2 := by
        dsimp [M, disjointWindowDFA]
        simp [hd_mod, hne0, hok]
      have hstep_ok : (M.step st x).2.1 = false := by
        dsimp [M, disjointWindowDFA]
        simp [hd_mod, hne0, hok]
      have hno : alignedOccCount w (xs ++ [x]) q r = alignedOccCount w xs q r := by
        have := hcount_step False (by
          simp only [false_iff, not_and]
          intro h1 h2 _
          have hlt : xs.length + 1 - w.length < r := by omega
          have hmod_eq : (xs.length + 1 - w.length) % q = xs.length + 1 - w.length :=
            Nat.mod_eq_of_lt (by omega)
          omega)
        simpa using this
      refine ⟨hpos_next, by rw [hstep_cnt, hno]; exact hcnt, ?_⟩
      by_cases hge_succ : r ≤ (xs ++ [x]).length
      · simp only [hge_succ, dite_true]
        have hzero : ((xs ++ [x]).length - r) % q = 0 := by
          have hz : (xs ++ [x]).length - r = 0 := by omega
          rw [hz]
          exact Nat.zero_mod q
        rw [hzero]
        split_ifs with hcond
        · omega
        · exact hstep_ok
      · simp only [hge_succ, dite_false]
        exact hstep_ok

/-- If two words `u, v` of length `≤ m` (`m ≥ 2`) differ in `alignedOccCount w · q r` (for
`2 ≤ w.length ≤ q` and `r < q`), then they are separated by a DFA of size
`≤ 2 * q * ((32 ^ 4 + 4) * log₂ m)`. -/
theorem sep_le_of_alignedOccCount_ne {u v w : List Bool} {m q r : ℕ}
    (hm : 2 ≤ m) (hu : u.length ≤ m) (hv : v.length ≤ m)
    (hw : 2 ≤ w.length) (hq : w.length ≤ q) (hr : r < q)
    (hne : alignedOccCount w u q r ≠ alignedOccCount w v q r) :
    (sep u v : ℝ) ≤ 2 * (q : ℝ) * (((32 ^ 4 + 4 : ℕ) : ℝ) * Real.logb 2 m) := by
  have hcu : alignedOccCount w u q r ≤ m := by
    calc alignedOccCount w u q r ≤ (Finset.range u.length).card := Finset.card_filter_le _ _
      _ = u.length := Finset.card_range _
      _ ≤ m := hu
  have hcv : alignedOccCount w v q r ≤ m := by
    calc alignedOccCount w v q r ≤ (Finset.range v.length).card := Finset.card_filter_le _ _
      _ = v.length := Finset.card_range _
      _ ≤ m := hv
  obtain ⟨p, hp_prime, hp_le, hmod⟩ := exists_prime_mod_ne hm hcu hcv hne
  let M := disjointWindowDFA w hw q r hr p hp_prime.pos
  have heval_ne : M.eval u ≠ M.eval v := by
    intro heq
    have h1 := (disjointWindowDFA_eval_inv w hw q hq r hr p hp_prime.pos u).2.1
    have h2 := (disjointWindowDFA_eval_inv w hw q hq r hr p hp_prime.pos v).2.1
    apply hmod
    rw [← h1, ← h2, heq]
  have hsep : sep u v ≤ Fintype.card (Fin q × Bool × Fin p) := sep_le_of_eval_ne heval_ne
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fin] at hsep
  have hcast : (sep u v : ℝ) ≤ 2 * (q : ℝ) * (p : ℝ) := by
    have : sep u v ≤ 2 * q * p := by linarith
    exact_mod_cast this
  nlinarith

end DisjointWindowDFA

end Papers.arxiv_2608_28385
