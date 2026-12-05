module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Yamano, Tetsuo Shibuya, "Improved
   Approximation Ratios for the Shortest Common Superstring Problem with Reverse Complements",
   arXiv:2601.15814, https://arxiv.org/abs/2601.15814, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2026.15. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15814.Defs

import Mathlib.Data.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite String Periodicity, Fine–Wilf, and Weak Overlap Lemma (`arXiv:2601.15814`)

Combinatorics on finite words for Section 2.2 of Ryosuke Yamano and Tetsuo Shibuya,
*"Improved Approximation Ratios for the Shortest Common Superstring Problem with Reverse
Complements"* (`arXiv:2601.15814`, `main.tex` lines 304–368).

## Main definitions

* `IsFactor`, `HasPeriod`, `factor`, `period`: finite string factors and minimal periods.
* `IsCyclicShift`, `StringsEquiv`, `IsPrimitive`: cyclic shift equivalence and primitivity.

## Main results

* `fine_wilf`: strong Fine–Wilf periodicity lemma (`p + q - gcd p q ≤ |w|` implies period `gcd`).
* `isPrimitive_factor`: the minimal factor of any nonempty string is primitive.
* `period_rc`, `stringsEquiv_rc`: invariance of minimal period and equivalence under reverse
  complement.
* `ov_lt_period_add_period`, `ov_le_period_add_period`: weak overlap lemma (Blum et al.,
  `lm:overlap weak lemma`, `main.tex` lines 365–367).
-/

namespace Papers.arxiv_2601_15814

public section

section FinitePeriodicity

variable {α : Type*}

/-- A string `x` is a factor of `s` if `s = x^i y` for some `i ≥ 1` and some (possibly empty)
prefix `y` of `x` (`main.tex` line 306). -/
def IsFactor (s x : List α) : Prop :=
  ∃ (i : ℕ) (y : List α), 1 ≤ i ∧ y <+: x ∧ s = (List.replicate i x).flatten ++ y

/-- A positive integer `p` is a period of `s` if `s[i] = s[i + p]` for all valid indices. -/
def HasPeriod (s : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i : ℕ, i + p < s.length → s[i]? = s[i + p]?

theorem hasPeriod_mk {s : List α} {p : ℕ} (hp : 0 < p)
    (hper : ∀ i : ℕ, i + p < s.length → s[i]? = s[i + p]?) : HasPeriod s p :=
  ⟨hp, hper⟩

theorem HasPeriod.pos {s : List α} {p : ℕ} (h : HasPeriod s p) : 0 < p := h.1

theorem HasPeriod.getElem?_eq {s : List α} {p : ℕ} (h : HasPeriod s p)
    {i : ℕ} (hi : i + p < s.length) : s[i]? = s[i + p]? :=
  h.2 i hi

/-- Cyclic shift relation on strings (`main.tex` line 313): `u = e ++ f` and `v = f ++ e`. -/
def IsCyclicShift (u v : List α) : Prop :=
  ∃ e f : List α, u = e ++ f ∧ v = f ++ e

/-- A nonempty string `u` is primitive if it is not a nontrivial power `v^k` (`k ≥ 2`). -/
def IsPrimitive (u : List α) : Prop :=
  u ≠ [] ∧ ∀ v : List α, ∀ k : ℕ, 1 ≤ k → u = (List.replicate k v).flatten → k = 1

theorem IsPrimitive.ne_nil {u : List α} (h : IsPrimitive u) : u ≠ [] := h.1

theorem IsPrimitive.eq_one {u v : List α} {k : ℕ} (h : IsPrimitive u)
    (hk : 1 ≤ k) (heq : u = (List.replicate k v).flatten) : k = 1 :=
  h.2 v k hk heq

theorem isCyclicShift_refl (u : List α) : IsCyclicShift u u :=
  ⟨u, [], by simp, by simp⟩

theorem isCyclicShift_symm {u v : List α} (h : IsCyclicShift u v) : IsCyclicShift v u := by
  rcases h with ⟨e, f, rfl, rfl⟩
  exact ⟨f, e, rfl, rfl⟩

theorem isCyclicShift_length {u v : List α} (h : IsCyclicShift u v) : u.length = v.length := by
  rcases h with ⟨e, f, rfl, rfl⟩
  simp [Nat.add_comm]

theorem isCyclicShift_trans {u v w : List α}
    (h1 : IsCyclicShift u v) (h2 : IsCyclicShift v w) : IsCyclicShift u w := by
  rcases h1 with ⟨e₁, f₁, rfl, hvf⟩
  rcases h2 with ⟨e₂, f₂, hve, rfl⟩
  have heq : f₁ ++ e₁ = e₂ ++ f₂ := hvf.symm.trans hve
  by_cases hle : f₁.length ≤ e₂.length
  · obtain ⟨m, hm1, hm2⟩ : ∃ m, e₂ = f₁ ++ m ∧ e₁ = m ++ f₂ := by
      refine ⟨e₂.drop f₁.length, ?_, ?_⟩
      · have ht := congrArg (List.take f₁.length) heq
        rw [List.take_left, List.take_append_of_le_length hle] at ht
        conv_lhs => rw [← List.take_append_drop f₁.length e₂]
        rw [← ht]
      · have hd := congrArg (List.drop f₁.length) heq
        rw [List.drop_left, List.drop_append_of_le_length hle] at hd
        exact hd
    refine ⟨e₁.take m.length, f₂ ++ f₁, ?_, ?_⟩
    · rw [hm2, List.take_left, List.append_assoc]
    · rw [hm1, hm2, List.take_left, List.append_assoc]
  · push Not at hle
    obtain ⟨m, hm1, hm2⟩ : ∃ m, f₁ = e₂ ++ m ∧ f₂ = m ++ e₁ := by
      refine ⟨f₁.drop e₂.length, ?_, ?_⟩
      · have ht := congrArg (List.take e₂.length) heq
        rw [List.take_append_of_le_length (le_of_lt hle), List.take_left] at ht
        conv_lhs => rw [← List.take_append_drop e₂.length f₁]
        rw [ht]
      · have hd := congrArg (List.drop e₂.length) heq
        rw [List.drop_append_of_le_length (le_of_lt hle), List.drop_left] at hd
        exact hd.symm
    refine ⟨e₁ ++ e₂, m, ?_, ?_⟩
    · rw [hm1, List.append_assoc]
    · rw [hm2, List.append_assoc]

theorem isCyclicShift_rotate (u : List α) (k : ℕ) : IsCyclicShift u (u.rotate k) := by
  by_cases hu : u = []
  · subst hu; exact isCyclicShift_refl []
  · have hrot : u.rotate k = u.drop (k % u.length) ++ u.take (k % u.length) := by
      rw [List.rotate_eq_drop_append_take_mod]
    refine ⟨u.take (k % u.length), u.drop (k % u.length), ?_, hrot⟩
    exact (List.take_append_drop _ _).symm

theorem isCyclicShift_iff_exists_rotate {u v : List α} :
    IsCyclicShift u v ↔ ∃ k : ℕ, v = u.rotate k := by
  constructor
  · rintro ⟨e, f, rfl, rfl⟩
    refine ⟨e.length, ?_⟩
    by_cases hlen : (e ++ f).length = 0
    · simp only [List.length_append, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at hlen
      rcases hlen with ⟨rfl, rfl⟩; simp
    · rw [List.rotate_eq_drop_append_take_mod]
      by_cases hf : f = []
      · subst hf; simp
      · have hmod : e.length % (e ++ f).length = e.length :=
          Nat.mod_eq_of_lt (by
            rw [List.length_append]
            have := List.length_pos_iff.mpr hf
            omega)
        rw [hmod, List.drop_left, List.take_left]
  · rintro ⟨k, rfl⟩
    exact isCyclicShift_rotate u k

theorem isCyclicShift_rc {comp : α → α} {u v : List α} (h : IsCyclicShift u v) :
    IsCyclicShift (rc comp u) (rc comp v) := by
  rcases h with ⟨e, f, rfl, rfl⟩
  exact ⟨rc comp f, rc comp e, rc_append comp e f, rc_append comp f e⟩

theorem hasPeriod_iff_drop_eq_take {s : List α} {p : ℕ} (hp : 0 < p) (hple : p ≤ s.length) :
    HasPeriod s p ↔ s.take (s.length - p) = s.drop p := by
  constructor
  · intro ⟨_, hper⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < s.length - p
    · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
      have h := hper i (by omega)
      simpa [Nat.add_comm] using h
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_drop,
        List.getElem?_eq_none (by omega)]
  · intro heq
    refine ⟨hp, fun i hi ↦ ?_⟩
    have hlt : i < s.length - p := by omega
    have hget := congrArg (fun l ↦ l[i]?) heq
    rw [List.getElem?_take_of_lt hlt, List.getElem?_drop] at hget
    simpa [Nat.add_comm] using hget

theorem hasPeriod_mod {s : List α} {p : ℕ} (h : HasPeriod s p)
    {i j : ℕ} (hi : i < s.length) (hj : j < s.length) (hmod : i % p = j % p) :
    s[i]? = s[j]? := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hmod.symm (by omega)).symm
  obtain ⟨k, hk⟩ : ∃ k, j = i + k * p := by
    refine ⟨(j - i) / p, ?_⟩
    have hdvd : p ∣ (j - i) := by
      have h1 := Nat.div_add_mod i p
      have h2 := Nat.div_add_mod j p
      refine ⟨j / p - i / p, ?_⟩
      have hdiv : i / p ≤ j / p := Nat.div_le_div_right hij
      rw [Nat.mul_sub_left_distrib]
      omega
    have := Nat.div_mul_cancel hdvd
    omega
  subst hk
  induction k with
  | zero => simp
  | succ m ih =>
    have h1 : i + m * p < s.length := by
      have := h.1
      nlinarith
    have h2 : (i + m * p) + p = i + (m + 1) * p := by ring
    have hstep := ih h1 (by rw [Nat.add_mul_mod_self_right]) (by omega)
    exact hstep.trans (by rw [← h2]; exact h.2 (i + m * p) (by omega))

theorem hasPeriod_of_dvd {s : List α} {d p : ℕ} (hd : HasPeriod s d)
    (hp : 0 < p) (hdvd : d ∣ p) : HasPeriod s p := by
  refine ⟨hp, fun i hi ↦ hasPeriod_mod hd (by omega) hi ?_⟩
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.add_mul_mod_self_left]

/-- Length of `k` concatenated copies of `x`. -/
theorem replicate_flatten_length (k : ℕ) (x : List α) :
    (List.replicate k x).flatten.length = k * x.length := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

/-- Character lookup in `k` concatenated copies of `x`. -/
theorem replicate_flatten_getElem? (k : ℕ) (x : List α)
    (i : ℕ) (hi : i < k * x.length) :
    (List.replicate k x).flatten[i]? = x[i % x.length]? := by
  induction k generalizing i with
  | zero => simp at hi
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < x.length
    · rw [List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
    · rw [List.getElem?_append_right (by omega)]
      have hsub : i - x.length < m * x.length := by
        rw [Nat.succ_mul] at hi; omega
      rw [ih (i - x.length) hsub]
      congr 1
      have hmod : i = (i - x.length) + x.length := by omega
      conv_rhs => rw [hmod, Nat.add_mod_right]

theorem isFactor_iff_hasPeriod {s x : List α} (hs : s ≠ []) :
    IsFactor s x ↔ x ≠ [] ∧ x <+: s ∧ HasPeriod s x.length := by
  constructor
  · rintro ⟨i, y, hi1, hy, rfl⟩
    have hx_ne : x ≠ [] := by
      intro h; subst h
      have hy0 : y = [] := List.prefix_nil.mp hy
      subst hy0
      have : (List.replicate i ([] : List α)).flatten = [] := by
        induction i with
        | zero => rfl
        | succ m _ => simp
      simp [this] at hs
    have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx_ne
    have hpref : x <+: (List.replicate i x).flatten ++ y := by
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
      exact List.prefix_append x _
    refine ⟨hx_ne, hpref, hx_pos, fun j hj ↦ ?_⟩
    have hget : ∀ n < ((List.replicate i x).flatten ++ y).length,
        ((List.replicate i x).flatten ++ y)[n]? = x[n % x.length]? := by
      intro n hn
      by_cases hlt : n < i * x.length
      · rw [List.getElem?_append_left (by rw [replicate_flatten_length]; exact hlt)]
        exact replicate_flatten_getElem? i x n hlt
      · rw [List.getElem?_append_right (by rw [replicate_flatten_length]; omega),
          replicate_flatten_length]
        obtain ⟨z, hxz⟩ := hy
        set r := n - i * x.length
        have hylt : r < y.length := by
          rw [List.length_append, replicate_flatten_length] at hn; omega
        have hyget : y[r]? = x[r]? := by
          rw [← hxz, List.getElem?_append_left hylt]
        rw [hyget]
        have hylt2 : r < x.length := by
          rw [← hxz, List.length_append]; omega
        have h1 : n = x.length * i + r := by rw [Nat.mul_comm]; omega
        have hmod : n % x.length = r := by
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hylt2]
        rw [hmod]
    rw [hget j (by omega), hget (j + x.length) hj, Nat.add_mod_right]
  · rintro ⟨hx_ne, hx_pref, hper⟩
    have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx_ne
    have hx_le : x.length ≤ s.length := hx_pref.length_le
    refine ⟨s.length / x.length, x.take (s.length % x.length),
      Nat.div_pos hx_le hx_pos, List.take_prefix _ _, ?_⟩
    apply List.ext_getElem?
    intro j
    have hlen_rhs : ((List.replicate (s.length / x.length) x).flatten ++
        x.take (s.length % x.length)).length = s.length := by
      rw [List.length_append, replicate_flatten_length, List.length_take,
        Nat.min_eq_left (le_of_lt (Nat.mod_lt _ hx_pos)), Nat.mul_comm, Nat.div_add_mod]
    by_cases hj : j < s.length
    · have hmod_lt : j % x.length < x.length := Nat.mod_lt _ hx_pos
      have hsj : s[j]? = x[j % x.length]? := by
        have h1 := hasPeriod_mod hper hj (lt_of_lt_of_le hmod_lt hx_le) (Nat.mod_mod _ _).symm
        rw [h1]
        obtain ⟨u, rfl⟩ := hx_pref
        rw [List.getElem?_append_left hmod_lt]
      rw [hsj]
      by_cases hlt : j < (s.length / x.length) * x.length
      · rw [List.getElem?_append_left (by rw [replicate_flatten_length]; exact hlt)]
        exact (replicate_flatten_getElem? _ x j hlt).symm
      · rw [List.getElem?_append_right (by rw [replicate_flatten_length]; omega),
          replicate_flatten_length]
        have hrem : j - (s.length / x.length) * x.length < s.length % x.length := by
          have := Nat.div_add_mod s.length x.length
          rw [Nat.mul_comm] at hlt ⊢
          omega
        rw [List.getElem?_take_of_lt hrem]
        congr 1
        set r := j - (s.length / x.length) * x.length
        have h1 : j = x.length * (s.length / x.length) + r := by
          rw [Nat.mul_comm]; omega
        have hlt2 : r < x.length := lt_trans hrem (Nat.mod_lt _ hx_pos)
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [hlen_rhs]; omega)]

/-- Strong Fine–Wilf Periodicity Lemma: if a string `w` has periods `p` and `q` and
`p + q - gcd p q ≤ |w|`, then `w` has period `gcd p q`. -/
theorem fine_wilf {w : List α} {p q : ℕ}
    (hp : HasPeriod w p) (hq : HasPeriod w q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) :
    HasPeriod w (Nat.gcd p q) := by
  induction hn : p + q using Nat.strong_induction_on generalizing w p q with
  | _ n ih =>
    have step : ∀ {w : List α} {p q : ℕ},
        HasPeriod w p → HasPeriod w q → q < p →
        p + q - Nat.gcd p q ≤ w.length → p + q = n →
        HasPeriod w (Nat.gcd p q) := by
      intro w p q hp hq hgt hlen hn
      set d := Nat.gcd p q
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp.1
      have hd_dvd_p : d ∣ p := Nat.gcd_dvd_left p q
      have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right p q
      have hdiff_ge_d : d ≤ p - q := by
        rcases hd_dvd_p with ⟨kp, hkp⟩
        rcases hd_dvd_q with ⟨kq, hkq⟩
        have hlt_k : kq < kp := by nlinarith
        have hsub : p - q = d * (kp - kq) := by
          rw [hkp, hkq, ← Nat.mul_sub_left_distrib]
        rw [hsub]
        exact Nat.le_mul_of_pos_right d (by omega)
      have hgcd_sub : Nat.gcd (p - q) q = d := by
        rw [Nat.gcd_comm, Nat.gcd_sub_self_right (le_of_lt hgt), Nat.gcd_comm]
      let w' := w.drop q
      have hw'_len : w'.length = w.length - q := List.length_drop
      have hw'_hq : HasPeriod w' q := by
        refine ⟨hq.1, fun i hi ↦ ?_⟩
        rw [hw'_len] at hi
        simp only [w', List.getElem?_drop]
        have := hq.2 (q + i) (by omega)
        simpa [Nat.add_assoc] using this
      have hw'_hpq : HasPeriod w' (p - q) := by
        refine ⟨by omega, fun i hi ↦ ?_⟩
        rw [hw'_len] at hi
        simp only [w', List.getElem?_drop]
        have h1 := hq.2 i (by omega)
        have h2 := hp.2 i (by omega)
        have hidx : q + (i + (p - q)) = i + p := by omega
        rw [hidx, ← h2, h1, Nat.add_comm]
      have hw'_hd : HasPeriod w' d := by
        rw [← hgcd_sub]
        have hlen' : (p - q) + q - Nat.gcd (p - q) q ≤ w'.length := by
          rw [hgcd_sub, hw'_len]
          have : d ≤ p := Nat.gcd_le_left q hp.1
          omega
        have hq_pos : 0 < q := hq.1
        exact ih ((p - q) + q) (by omega) hw'_hpq hw'_hq hlen' rfl
      refine ⟨hd_pos, fun i hi ↦ ?_⟩
      by_cases hiq : q ≤ i
      · have h := hw'_hd.2 (i - q) (by rw [hw'_len]; omega)
        simp only [w', List.getElem?_drop] at h
        have h1 : q + (i - q) = i := by omega
        have h2 : q + (i - q + d) = i + d := by omega
        rw [h1, h2] at h
        exact h
      · push Not at hiq
        have h2q : 2 * q ≤ w.length := by omega
        have hstep1 : w[i]? = w'[i]? := by
          simp only [w', List.getElem?_drop]
          simpa [Nat.add_comm] using hq.2 i (by omega)
        by_cases hid : i + d < q
        · have hstep2 : w[i + d]? = w'[i + d]? := by
            simp only [w', List.getElem?_drop]
            simpa [Nat.add_comm] using hq.2 (i + d) (by omega)
          rw [hstep1, hstep2]
          exact hw'_hd.2 i (by rw [hw'_len]; omega)
        · push Not at hid
          have hstep2 : w[i + d]? = w'[i + d - q]? := by
            simp only [w', List.getElem?_drop]
            congr 1; omega
          rw [hstep1, hstep2]
          refine hasPeriod_mod hw'_hd (by rw [hw'_len]; omega) (by rw [hw'_len]; omega) ?_
          rcases hd_dvd_q with ⟨kq, hkq⟩
          have hkq_pos : 1 ≤ kq := by
            rcases Nat.eq_zero_or_pos kq with rfl | hpos
            · simp at hkq; have := hq.1; omega
            · exact hpos
          have hmul : (kq - 1) * d + d = q := by
            have h1 : (kq - 1) * d + 1 * d = (kq - 1 + 1) * d := (Nat.add_mul (kq - 1) 1 d).symm
            rw [Nat.one_mul, Nat.sub_add_cancel hkq_pos] at h1
            rw [h1, Nat.mul_comm, ← hkq]
          have heq : i = (i + d - q) + (kq - 1) * d := by omega
          conv_lhs => rw [heq, Nat.add_mul_mod_self_right]
    by_cases hpq : p = q
    · subst hpq; simpa using hp
    · rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [Nat.gcd_comm]
        exact step hq hp hlt (by rw [Nat.gcd_comm]; omega) (by omega)
      · exact step hp hq hgt hlen hn

/-- Backwards period propagation: if `s` has period `p`, its suffix `v` has length `≥ p` and
period `d ∣ p`, then the whole string `s` has period `d`. -/
theorem hasPeriod_of_suffix {s v : List α} {p d : ℕ}
    (hs : HasPeriod s p) (hv : v <:+ s) (hlen : p ≤ v.length)
    (hvd : HasPeriod v d) (hdvd : d ∣ p) : HasPeriod s d := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨hvd.1, fun i hi ↦ ?_⟩
  have shift_into : ∀ n < (u ++ v).length,
      ∃ k, u.length ≤ n + k * p ∧ n + k * p < (u ++ v).length := by
    intro n hn
    by_cases h : u.length ≤ n
    · exact ⟨0, by simpa using h, by simpa using hn⟩
    · push Not at h
      set k := (u.length - n + p - 1) / p
      refine ⟨k, ?_, ?_⟩
      · have hdiv := Nat.div_add_mod (u.length - n + p - 1) p
        have hmod := Nat.mod_lt (u.length - n + p - 1) hs.1
        have hmul : k * p + (u.length - n + p - 1) % p = u.length - n + p - 1 := by
          rw [Nat.mul_comm]; exact hdiv
        omega
      · have hle : k * p ≤ u.length - n + p - 1 := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le _ _
        simp only [List.length_append] at hn ⊢
        omega
  obtain ⟨k₁, h1l, h1r⟩ := shift_into i (by omega)
  obtain ⟨k₂, h2l, h2r⟩ := shift_into (i + d) hi
  have heq1 : (u ++ v)[i]? = (u ++ v)[i + k₁ * p]? :=
    hasPeriod_mod hs (by omega) h1r (by rw [Nat.add_mul_mod_self_right])
  have heq2 : (u ++ v)[i + d]? = (u ++ v)[(i + d) + k₂ * p]? :=
    hasPeriod_mod hs hi h2r (by rw [Nat.add_mul_mod_self_right])
  rw [heq1, heq2, List.getElem?_append_right h1l, List.getElem?_append_right h2l]
  refine hasPeriod_mod hvd (by simp at h1r; omega) (by simp at h2r; omega) ?_
  rcases hdvd with ⟨m, rfl⟩
  have h1 : (i + k₁ * (d * m) - u.length) + u.length = i + (k₁ * m) * d := by
    rw [Nat.sub_add_cancel h1l]; ring
  have h2 : (i + d + k₂ * (d * m) - u.length) + u.length = i + (1 + k₂ * m) * d := by
    rw [Nat.sub_add_cancel h2l]; ring
  have hmod1 : ((i + k₁ * (d * m) - u.length) + u.length) % d = i % d := by
    rw [h1, Nat.add_mul_mod_self_right]
  have hmod2 : ((i + d + k₂ * (d * m) - u.length) + u.length) % d = i % d := by
    rw [h2, Nat.add_mul_mod_self_right]
  have hmod_eq : ((i + k₁ * (d * m) - u.length) + u.length) % d =
      ((i + d + k₂ * (d * m) - u.length) + u.length) % d := hmod1.trans hmod2.symm
  have cancel_mod : ∀ a b c : ℕ, (a + c) % d = (b + c) % d → a % d = b % d := by
    intro a b c h
    have ha := Nat.mod_lt a hvd.1
    have hb := Nat.mod_lt b hvd.1
    have h1' : (a % d + c % d) % d = (b % d + c % d) % d := by
      simpa [Nat.add_mod] using h
    by_cases hlt1 : a % d + c % d < d <;> by_cases hlt2 : b % d + c % d < d
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1'; omega
    · have hlt2' : b % d + c % d - d < d := by have := Nat.mod_lt c hvd.1; omega
      have h2' : (b % d + c % d) % d = b % d + c % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2']
      rw [Nat.mod_eq_of_lt hlt1, h2'] at h1'; omega
    · have hlt1' : a % d + c % d - d < d := by have := Nat.mod_lt c hvd.1; omega
      have h1'' : (a % d + c % d) % d = a % d + c % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1']
      rw [h1'', Nat.mod_eq_of_lt hlt2] at h1'; omega
    · have hlt1' : a % d + c % d - d < d := by have := Nat.mod_lt c hvd.1; omega
      have hlt2' : b % d + c % d - d < d := by have := Nat.mod_lt c hvd.1; omega
      have h1'' : (a % d + c % d) % d = a % d + c % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt1']
      have h2' : (b % d + c % d) % d = b % d + c % d - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2']
      rw [h1'', h2'] at h1'; omega
  exact cancel_mod _ _ u.length hmod_eq

/-- Forwards period propagation: if `s` has period `p`, its prefix `v` has length `≥ p` and
period `d ∣ p`, then the whole string `s` has period `d`. -/
theorem hasPeriod_of_prefix {s v : List α} {p d : ℕ}
    (hs : HasPeriod s p) (hv : v <+: s) (hlen : p ≤ v.length)
    (hvd : HasPeriod v d) (hdvd : d ∣ p) : HasPeriod s d := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨hvd.1, fun i hi ↦ ?_⟩
  have h1 : (v ++ u)[i]? = (v ++ u)[i % p]? :=
    hasPeriod_mod hs (by omega) (lt_of_lt_of_le (Nat.mod_lt i hs.1) (by simp; omega))
      (Nat.mod_mod i p).symm
  have h2 : (v ++ u)[i + d]? = (v ++ u)[(i + d) % p]? :=
    hasPeriod_mod hs hi (lt_of_lt_of_le (Nat.mod_lt (i + d) hs.1) (by simp; omega))
      (Nat.mod_mod (i + d) p).symm
  rw [h1, h2, List.getElem?_append_left (lt_of_lt_of_le (Nat.mod_lt i hs.1) hlen),
    List.getElem?_append_left (lt_of_lt_of_le (Nat.mod_lt (i + d) hs.1) hlen)]
  refine hasPeriod_mod hvd (lt_of_lt_of_le (Nat.mod_lt i hs.1) hlen)
    (lt_of_lt_of_le (Nat.mod_lt (i + d) hs.1) hlen) ?_
  rw [Nat.mod_mod_of_dvd i hdvd, Nat.mod_mod_of_dvd (i + d) hdvd, Nat.add_mod_right]

/-- Period invariance under substrings: if `s` has period `p` and `v` is a substring of `s`,
then `v` also has period `p`. -/
theorem hasPeriod_of_infix {s v : List α} {p : ℕ}
    (hs : HasPeriod s p) (hv : v <:+: s) : HasPeriod v p := by
  obtain ⟨u, w, rfl⟩ := hv
  refine ⟨hs.1, fun i hi ↦ ?_⟩
  have h := hs.2 (u.length + i) (by simp; omega)
  have hlhs : (u ++ v ++ w)[u.length + i]? = v[i]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show u.length + i - u.length = i by omega, List.getElem?_append_left (by omega)]
  have hrhs : (u ++ v ++ w)[u.length + i + p]? = v[i + p]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show u.length + i + p - u.length = i + p by omega, List.getElem?_append_left hi]
  rw [← hlhs, ← hrhs]
  exact h

/-- Period invariance under reverse complement: `HasPeriod (rc comp s) p ↔ HasPeriod s p`. -/
theorem hasPeriod_rc_iff {comp : α → α} (hcomp : Function.Involutive comp)
    {s : List α} {p : ℕ} : HasPeriod (rc comp s) p ↔ HasPeriod s p := by
  have forward : ∀ (t : List α), HasPeriod t p → HasPeriod (rc comp t) p := by
    intro t ⟨hp, hper⟩
    refine ⟨hp, fun i hi ↦ ?_⟩
    rw [rc_length] at hi
    rw [rc_getElem?_of_lt comp (by omega), rc_getElem?_of_lt comp hi]
    have hidx : t.length - 1 - (i + p) + p = t.length - 1 - i := by omega
    have h := hper (t.length - 1 - (i + p)) (by omega)
    rw [hidx] at h
    rw [h]
  exact ⟨fun h ↦ by simpa [rc_rc hcomp] using forward (rc comp s) h, forward s⟩

end FinitePeriodicity

section MinimalFactor

variable {α : Type*} [DecidableEq α]

/-- The shortest factor `factor(s) = pref(s, s)` of a finite string `s` (`main.tex` line 307). -/
def factor (s : List α) : List α :=
  pref s s

/-- The minimal period `period(s) = |factor(s)| = dist(s, s)` of `s` (`main.tex` line 307). -/
def period (s : List α) : ℕ :=
  dist s s

theorem period_eq_dist (s : List α) : period s = dist s s := by
  unfold period; rfl

@[simp]
theorem factor_length (s : List α) : (factor s).length = period s :=
  pref_length s s

theorem factor_isPrefix (s : List α) : factor s <+: s :=
  ⟨ovStr s s, pref_append_ovStr s s⟩

theorem factor_eq_take (s : List α) : factor s = s.take (period s) := by
  obtain ⟨u, hu⟩ := factor_isPrefix s
  have h := congrArg (List.take (factor s).length) hu
  rw [List.take_left, factor_length] at h
  exact h

theorem period_pos {s : List α} (hs : s ≠ []) : 0 < period s :=
  dist_pos hs s

theorem period_le_length (s : List α) : period s ≤ s.length := by
  have := dist_add_ov s s
  unfold period
  omega

theorem factor_ne_nil {s : List α} (hs : s ≠ []) : factor s ≠ [] :=
  List.ne_nil_of_length_pos (by rw [factor_length]; exact period_pos hs)

/-- `factor s` is indeed a period of `s`. -/
theorem hasPeriod_period {s : List α} (hs : s ≠ []) : HasPeriod s (period s) := by
  rw [hasPeriod_iff_drop_eq_take (period_pos hs) (period_le_length s)]
  have h1 : s.length - period s = ov s s := by
    have := dist_add_ov s s
    unfold period
    omega
  have h2 : s.length - ov s s = period s := by
    have := dist_add_ov s s
    unfold period
    omega
  rw [h1, ← h2, ← ovStr_eq_take]
  exact (drop_eq_ovStr s s).symm

/-- `factor s` is a factor of `s`. -/
theorem isFactor_factor {s : List α} (hs : s ≠ []) : IsFactor s (factor s) := by
  rw [isFactor_iff_hasPeriod hs]
  exact ⟨factor_ne_nil hs, factor_isPrefix s, by rw [factor_length]; exact hasPeriod_period hs⟩

/-- Minimality: any period `p ≤ |s|` of `s` satisfies `period s ≤ p`. -/
theorem period_le_of_hasPeriod {s : List α} {p : ℕ}
    (hp : HasPeriod s p) (hple : p ≤ s.length) : period s ≤ p := by
  have hp_pos : 0 < p := hp.1
  have hdt := (hasPeriod_iff_drop_eq_take hp_pos hple).mp hp
  set k := s.length - p
  have hk_lt : k < s.length := by omega
  have hmatch : s.drop (s.length - k) = s.take k := by
    have hsub : s.length - k = p := by omega
    rw [hsub, hdt]
  have hle := le_ov_of_drop_take hk_lt hk_lt hmatch
  have hsum := dist_add_ov s s
  unfold period
  omega

/-- Minimality: any factor `x` of `s` satisfies `period s ≤ |x|`. -/
theorem period_le_of_isFactor {s x : List α} (hs : s ≠ []) (hx : IsFactor s x) :
    period s ≤ x.length := by
  rw [isFactor_iff_hasPeriod hs] at hx
  exact period_le_of_hasPeriod hx.2.2 hx.2.1.length_le

/-- Uniqueness of the shortest factor: any factor `x` of `s` of length `period s` equals
`factor s`. -/
theorem factor_eq_of_isFactor_of_length {s x : List α} (hs : s ≠ [])
    (hx : IsFactor s x) (hlen : x.length = period s) : x = factor s := by
  rw [isFactor_iff_hasPeriod hs] at hx
  have h1 : x = s.take (period s) := by
    obtain ⟨u, rfl⟩ := hx.2.1
    rw [← hlen, List.take_left]
  exact h1.trans (factor_eq_take s).symm

/-- `factor s` is always primitive (`s ≠ []`). -/
theorem isPrimitive_factor {s : List α} (hs : s ≠ []) : IsPrimitive (factor s) := by
  refine ⟨factor_ne_nil hs, fun v k hk heq ↦ ?_⟩
  by_contra hne
  have hk2 : 2 ≤ k := by omega
  have hv_ne : v ≠ [] := by
    intro hv; subst hv
    have : (List.replicate k ([] : List α)).flatten = [] := by
      induction k with
      | zero => rfl
      | succ m _ => simp
    exact factor_ne_nil hs (heq.trans this)
  have hlen : (factor s).length = k * v.length := by
    rw [heq, replicate_flatten_length]
  have hv_lt : v.length < period s := by
    have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv_ne
    rw [factor_length] at hlen
    nlinarith
  have hper_v : HasPeriod (factor s) v.length := by
    have hfac : IsFactor (factor s) v := ⟨k, [], hk, List.nil_prefix, by simpa using heq⟩
    exact ((isFactor_iff_hasPeriod (factor_ne_nil hs)).mp hfac).2.2
  have hdvd : v.length ∣ period s := ⟨k, by rw [← factor_length s, hlen, Nat.mul_comm]⟩
  have hs_v : HasPeriod s v.length :=
    hasPeriod_of_prefix (hasPeriod_period hs) (factor_isPrefix s)
      (by rw [factor_length]) hper_v hdvd
  have hle := period_le_of_hasPeriod hs_v (le_trans (le_of_lt hv_lt) (period_le_length s))
  omega

/-- Minimal period is invariant under reverse complement: `period(s̄^R) = period(s)`. -/
theorem period_rc {comp : α → α} (hcomp : Function.Involutive comp) (s : List α) :
    period (rc comp s) = period s := by
  unfold period
  have h1 := dist_add_ov s s
  have h2 := dist_add_ov (rc comp s) (rc comp s)
  rw [rc_length, ov_rc hcomp s s] at h2
  omega

/-- Two finite strings are equivalent if their minimal factors are cyclic shifts of each other
(`main.tex` lines 311–313). -/
def StringsEquiv (x y : List α) : Prop :=
  IsCyclicShift (factor x) (factor y)

theorem stringsEquiv_iff {x y : List α} :
    StringsEquiv x y ↔ IsCyclicShift (factor x) (factor y) :=
  Iff.rfl

theorem stringsEquiv_refl (x : List α) : StringsEquiv x x :=
  isCyclicShift_refl _

theorem stringsEquiv_symm {x y : List α} (h : StringsEquiv x y) : StringsEquiv y x :=
  isCyclicShift_symm h

theorem stringsEquiv_trans {x y z : List α}
    (h1 : StringsEquiv x y) (h2 : StringsEquiv y z) : StringsEquiv x z :=
  isCyclicShift_trans h1 h2

/-- Any substring of length `period s` inside `s` is a cyclic shift of `factor s`. -/
theorem isCyclicShift_factor_of_sub_length {s : List α} (hs : s ≠ [])
    {pos : ℕ} (hpos : pos + period s ≤ s.length) :
    IsCyclicShift (factor s) ((s.drop pos).take (period s)) := by
  set p := period s
  have hp_pos : 0 < p := period_pos hs
  have hp_le : p ≤ s.length := period_le_length s
  have hper : HasPeriod s p := hasPeriod_period hs
  rw [isCyclicShift_iff_exists_rotate]
  refine ⟨pos % p, ?_⟩
  apply List.ext_getElem?
  intro i
  have hlen1 : ((s.drop pos).take p).length = p := by simp; omega
  have hlen2 : ((factor s).rotate (pos % p)).length = p := by
    rw [List.length_rotate, factor_length]
  by_cases hi : i < p
  · rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
    rw [List.rotate_eq_drop_append_take_mod, factor_length, Nat.mod_mod]
    have hmod_lt : pos % p < p := Nat.mod_lt pos hp_pos
    have hget_f : ∀ j < p, (factor s)[j]? = s[j]? := by
      intro j hj
      rw [factor_eq_take s, List.getElem?_take_of_lt hj]
    by_cases hbranch : i < p - pos % p
    · rw [List.getElem?_append_left (by simp [factor_length]; omega), List.getElem?_drop,
        hget_f _ (by omega)]
      refine hasPeriod_mod hper (by omega) (by omega) ?_
      rw [Nat.add_mod pos i, Nat.add_mod (pos % p) i, Nat.mod_mod]
    · rw [List.getElem?_append_right (by simp [factor_length]; omega),
        List.length_drop, factor_length, List.getElem?_take_of_lt (by omega),
        hget_f _ (by omega)]
      refine hasPeriod_mod hper (by omega) (by omega) ?_
      have hsub : (i - (p - pos % p)) + p = pos % p + i := by omega
      rw [← Nat.add_mod_right (i - (p - pos % p)) p, hsub, Nat.add_mod pos i,
        Nat.add_mod (pos % p) i, Nat.mod_mod]
  · rw [List.getElem?_eq_none (by rw [hlen1]; omega), List.getElem?_eq_none (by rw [hlen2]; omega)]

/-- The minimal factor of `s̄^R` is a cyclic shift of `rc (factor s)`. -/
theorem isCyclicShift_factor_rc {comp : α → α} (hcomp : Function.Involutive comp)
    {s : List α} (hs : s ≠ []) :
    IsCyclicShift (rc comp (factor s)) (factor (rc comp s)) := by
  have hp_eq : period (rc comp s) = period s := period_rc hcomp s
  have hle : period s ≤ s.length := period_le_length s
  have hfac_eq : factor (rc comp s) = rc comp (s.drop (s.length - period s)) := by
    have h := rc_drop comp s (s.length - period s)
    have hsub : s.length - (s.length - period s) = period s := by omega
    rw [hsub] at h
    rw [h, ← hp_eq]
    exact factor_eq_take (rc comp s)
  have hsuf : s.drop (s.length - period s) = (s.drop (s.length - period s)).take (period s) := by
    rw [List.take_of_length_le (by simp; omega)]
  rw [hfac_eq, hsuf]
  exact isCyclicShift_rc (isCyclicShift_factor_of_sub_length hs (by omega))

/-- Equivalence of strings is preserved under reverse complement. -/
theorem stringsEquiv_rc {comp : α → α} (hcomp : Function.Involutive comp)
    {x y : List α} (hx : x ≠ []) (hy : y ≠ []) (h : StringsEquiv x y) :
    StringsEquiv (rc comp x) (rc comp y) :=
  isCyclicShift_trans (isCyclicShift_symm (isCyclicShift_factor_rc hcomp hx))
    (isCyclicShift_trans (isCyclicShift_rc h) (isCyclicShift_factor_rc hcomp hy))

/-- Strong weak-overlap lemma (Blum et al. 1994, `lm:overlap weak lemma`, `main.tex` lines 365–367):
if `x` and `y` are nonempty inequivalent strings, then `ov(x, y) < period(x) + period(y)`. -/
theorem ov_lt_period_add_period {x y : List α} (hx : x ≠ []) (hy : y ≠ [])
    (hineq : ¬ StringsEquiv x y) :
    ov x y < period x + period y := by
  by_contra hge
  push Not at hge
  set v := ovStr x y
  set p := period x
  set q := period y
  set d := Nat.gcd p q
  have hv_len : v.length = ov x y := ovStr_length x y
  have hv_suf : v <:+ x := ⟨pref x y, pref_append_ovStr x y⟩
  have hv_pref : v <+: y := ⟨suff x y, ovStr_append_suff x y⟩
  have hvp : HasPeriod v p := hasPeriod_of_infix (hasPeriod_period hx) hv_suf.isInfix
  have hvq : HasPeriod v q := hasPeriod_of_infix (hasPeriod_period hy) hv_pref.isInfix
  have hvd : HasPeriod v d := fine_wilf hvp hvq (by omega)
  have hxp : HasPeriod x d :=
    hasPeriod_of_suffix (hasPeriod_period hx) hv_suf (by omega) hvd (Nat.gcd_dvd_left p q)
  have hyq : HasPeriod y d :=
    hasPeriod_of_prefix (hasPeriod_period hy) hv_pref (by omega) hvd (Nat.gcd_dvd_right p q)
  have hp_le_d : p ≤ d := period_le_of_hasPeriod hxp
    (le_trans (Nat.gcd_le_left q (period_pos hx)) (period_le_length x))
  have hq_le_d : q ≤ d := period_le_of_hasPeriod hyq
    (le_trans (Nat.gcd_le_right p (period_pos hy)) (period_le_length y))
  have hd_le_p : d ≤ p := Nat.gcd_le_left q (period_pos hx)
  have hd_le_q : d ≤ q := Nat.gcd_le_right p (period_pos hy)
  have hpq : p = q := by omega
  have hv_prefix_eq : factor y = (x.drop (x.length - v.length)).take p := by
    have hv_eq : x.drop (x.length - v.length) = v := by
      rw [hv_len]; exact drop_eq_ovStr x y
    rw [hv_eq, hpq]
    have hvy : v.take q = y.take q := by
      rw [show v = y.take (ov x y) from ovStr_eq_take x y, List.take_take,
        Nat.min_eq_left (by omega)]
    rw [hvy]
    exact factor_eq_take y
  have hshift := isCyclicShift_factor_of_sub_length hx (pos := x.length - v.length)
    (by have := ov_le_left x y; omega)
  rw [← hv_prefix_eq] at hshift
  exact hineq hshift

/-- Weak overlap lemma (`lm:overlap weak lemma`, `main.tex` lines 365–367):
if `x` and `y` are nonempty inequivalent strings, then `ov(x, y) ≤ period(x) + period(y)`. -/
theorem ov_le_period_add_period {x y : List α} (hx : x ≠ []) (hy : y ≠ [])
    (hineq : ¬ StringsEquiv x y) :
    ov x y ≤ period x + period y :=
  le_of_lt (ov_lt_period_add_period hx hy hineq)

end MinimalFactor

end

end Papers.arxiv_2601_15814
