module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Frontier Certificates for Erdős Problem 414", arXiv:2609.22298 (v1),
   https://arxiv.org/abs/2609.22298. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22298.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Facts for Erdős Problem 414 (`arXiv:2609.22298v1`, Section 2)

This module formalizes Section 2 ("Elementary facts, kernel-checked") and the parity and
component counterexample consequences from Section 5 of Mian and Siddique, *Kernel-Checked
Frontier Certificates for Erdős Problem 414* (`arXiv:2609.22298v1`):

- **Lemma 2.1 (`\label{lem:equiv}`)**: Coalescence $\sim$ (`Coal`) is an equivalence relation on
  $\mathbb{N}$ (`coal_refl`, `coal_symm`, `coal_trans`, `coal_equivalence`).
- **Lemma 2.2 (`\label{lem:parity}`)**: For $n \ge 1$, $\tau(n)$ is odd if and only if $n$ is a
  square (`odd_card_divisors_iff`, `odd_tau_iff`, `even_card_divisors_iff`). Consequently
  $h(n) \equiv n \pmod 2$ unless $n$ is a square (`h_eq_of_parity`), and
  $h(n) \not\equiv n \pmod 2$ when $n$ is a square (`h_ne_of_parity_square`), together with the
  iterated orbit parity consequence (`iterate_h_mod_two_of_not_isSquare`,
  `exists_isSquare_iterate_of_coal_of_parity`).
- **Lemma 2.3 (`\label{lem:sqrt}`)**: $\tau(n) \le 2 \lfloor\sqrt{n}\rfloor$
  (`card_divisors_le_two_mul_sqrt`, `tau_le_two_mul_sqrt`) and
  $h(n) < (\lfloor\sqrt{n}\rfloor + 2)^2$ (`h_lt_sqrt_add_two_sq`), together with the window bound
  $\tau(m) < W$ whenever $4N \le W^2$ and $m < N$ (`card_divisors_lt_of_lt`, `tau_lt_of_lt`).
-/

public section

namespace Papers.arxiv_2609_22298

/-! ### Lemma 2.1: Coalescence is an equivalence relation -/

/-- Reflexivity of orbit coalescence (`arXiv:2609.22298v1`, Lemma 2.1, `coal_refl`). -/
theorem coal_refl (a : ℕ) : Coal a a :=
  ⟨0, 0, rfl⟩

/-- Symmetry of orbit coalescence (`arXiv:2609.22298v1`, Lemma 2.1, `coal_symm`). -/
theorem coal_symm {a b : ℕ} (hab : Coal a b) : Coal b a := by
  rcases hab with ⟨i, j, hij⟩
  exact ⟨j, i, hij.symm⟩

/-- Transitivity of orbit coalescence (`arXiv:2609.22298v1`, Lemma 2.1, `coal_trans`):
from $h^{[i]}(a) = h^{[j]}(b)$ and $h^{[k]}(b) = h^{[l]}(c)$ one has
$h^{[k + i]}(a) = h^{[j + l]}(c)$. -/
theorem coal_trans {a b c : ℕ} (hab : Coal a b) (hbc : Coal b c) : Coal a c := by
  rcases hab with ⟨i, j, hij⟩
  rcases hbc with ⟨k, l, hkl⟩
  refine ⟨k + i, j + l, ?_⟩
  rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply, add_comm k j,
    Function.iterate_add_apply, hkl, ← Function.iterate_add_apply]

/-- **Lemma 2.1 (`\label{lem:equiv}`)**: Orbit coalescence $\sim$ (`Coal`) is an equivalence
relation on $\mathbb{N}$. -/
theorem coal_equivalence : Equivalence Coal :=
  ⟨coal_refl, coal_symm, coal_trans⟩

/-- In any non-coalescing pair $a \not\sim b$, at least one of $a, b$ misses the orbit of $1$
(`arXiv:2609.22298v1`, Section 5, item 4). -/
theorem not_coal_one_or_not_coal_one_of_not_coal {a b : ℕ} (hab : ¬ Coal a b) :
    ¬ Coal a 1 ∨ ¬ Coal b 1 := by
  by_contra h
  push Not at h
  exact hab (coal_trans h.1 (coal_symm h.2))

/-! ### Lemma 2.2: Parity of $\tau(n)$ and one-step / iterated parity of $h(n)$ -/

private theorem card_divisors_eq_two_mul_lt_add {n : ℕ} (hn0 : n ≠ 0) :
    n.divisors.card = 2 * (n.divisors.filter (fun d => d < n / d)).card +
      (if IsSquare n then 1 else 0) := by
  let s_lt := n.divisors.filter (fun d => d < n / d)
  let s_eq := n.divisors.filter (fun d => d = n / d)
  let s_gt := n.divisors.filter (fun d => n / d < d)
  have hdisj1 : Disjoint s_lt (s_eq ∪ s_gt) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [s_lt, s_eq, s_gt, Finset.mem_filter, Finset.mem_union] at hd1 hd2
    omega
  have hdisj2 : Disjoint s_eq s_gt := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [s_eq, s_gt, Finset.mem_filter] at hd1 hd2
    omega
  have hunion : n.divisors = s_lt ∪ (s_eq ∪ s_gt) := by
    ext d
    simp only [s_lt, s_eq, s_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy d (n / d) with h | h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr (Or.inl ⟨hd, h⟩)
      · exact Or.inr (Or.inr ⟨hd, h⟩)
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hcard : n.divisors.card = s_lt.card + s_eq.card + s_gt.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    omega
  have hbij : s_lt.card = s_gt.card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [s_lt, s_gt, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hd_dvd, _⟩, hlt⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hnd0 : 0 < n / d := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hmul; exact hn0 hmul.symm)
      have hdiv : n / (n / d) = d := Nat.div_eq_of_eq_mul_left hnd0 hmul.symm
      exact ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hn0⟩, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [s_lt, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1.1
      have hnd0 : 0 < n / d₁ := by omega
      have hmul_eq : d₁ * (n / d₁) = d₂ * (n / d₁) := calc
        d₁ * (n / d₁) = n := h1
        _ = d₂ * (n / d₂) := h2.symm
        _ = d₂ * (n / d₁) := by rw [heq]
      exact Nat.eq_of_mul_eq_mul_right hnd0 hmul_eq
    · intro e he
      simp only [s_gt, Finset.mem_filter, Nat.mem_divisors] at he
      rcases he with ⟨⟨he_dvd, _⟩, hlt⟩
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' he_dvd
      have hne0 : 0 < n / e := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hmul; exact hn0 hmul.symm)
      have hdiv : n / (n / e) = e := Nat.div_eq_of_eq_mul_left hne0 hmul.symm
      refine ⟨n / e, ?_, hdiv⟩
      simp only [s_lt, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd, hn0⟩, by omega⟩
  have hs_eq_sq : ∀ d, d ∈ s_eq ↔ d * d = n := by
    intro d
    simp only [s_eq, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd_dvd, _⟩, heq⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      rwa [← heq] at hmul
    · intro hmul
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, zero_mul] at hmul; exact hn0 hmul.symm)
      refine ⟨⟨⟨d, hmul.symm⟩, hn0⟩, ?_⟩
      rw [← hmul, Nat.mul_div_cancel_left d hd0]
  have hs_eq_card : s_eq.card = if IsSquare n then 1 else 0 := by
    by_cases hsq : IsSquare n
    · obtain ⟨r, hr⟩ := hsq
      have hsq' : IsSquare n := ⟨r, hr⟩
      have hs_eq : s_eq = {r} := by
        ext d
        rw [hs_eq_sq, Finset.mem_singleton]
        exact ⟨fun h => by nlinarith, fun h => by subst h; exact hr.symm⟩
      simp [hsq', hs_eq]
    · have hs_eq : s_eq = ∅ := by
        by_contra hne
        obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact hsq ⟨d, ((hs_eq_sq d).mp hd).symm⟩
      simp [hsq, hs_eq]
  change n.divisors.card = 2 * s_lt.card + (if IsSquare n then 1 else 0)
  rw [hcard, hbij, hs_eq_card]
  omega

/-- **Lemma 2.2 (`\label{lem:parity}`, part 1, `odd_card_divisors_iff`)**: For $n \ge 1$,
$\tau(n) = |n.\mathrm{divisors}|$ is odd if and only if $n$ is a square. -/
theorem odd_card_divisors_iff {n : ℕ} (hn : 1 ≤ n) :
    Odd n.divisors.card ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by omega
  rw [card_divisors_eq_two_mul_lt_add hn0]
  by_cases hsq : IsSquare n
  · simp only [hsq, ↓reduceIte, iff_true]
    exact ⟨_, rfl⟩
  · simp only [hsq, ↓reduceIte, add_zero, iff_false, Nat.not_odd_iff_even]
    exact ⟨_, by ring⟩

/-- Equivalence `Odd (tau n) ↔ IsSquare n` for $n \ge 1$. -/
theorem odd_tau_iff {n : ℕ} (hn : 1 ≤ n) :
    Odd (tau n) ↔ IsSquare n := by
  rw [tau_def]
  exact odd_card_divisors_iff hn

/-- Complementary characterization: for $n \ge 1$, $\tau(n)$ is even if and only if $n$ is not a
square. -/
theorem even_card_divisors_iff {n : ℕ} (hn : 1 ≤ n) :
    Even n.divisors.card ↔ ¬ IsSquare n := by
  rw [← Nat.not_odd_iff_even, odd_card_divisors_iff hn]

/-- **Lemma 2.2 (`\label{lem:parity}`, part 2, `h_eq_of_parity`)**: For $n \ge 1$, if $n$ is not
a square, then $h(n) \equiv n \pmod 2$. -/
theorem h_eq_of_parity {n : ℕ} (hn : 1 ≤ n) (hsq : ¬ IsSquare n) :
    h n % 2 = n % 2 := by
  have hev : Even n.divisors.card := (even_card_divisors_iff hn).mpr hsq
  rcases hev with ⟨k, hk⟩
  rw [h_def, hk]
  omega

/-- **Lemma 2.2 (`\label{lem:parity}`, part 3, `h_ne_of_parity_square`)**: For $n \ge 1$, if $n$
is a square, then $h(n) \not\equiv n \pmod 2$. -/
theorem h_ne_of_parity_square {n : ℕ} (hn : 1 ≤ n) (hsq : IsSquare n) :
    h n % 2 ≠ n % 2 := by
  have hodd : Odd n.divisors.card := (odd_card_divisors_iff hn).mpr hsq
  rcases hodd with ⟨k, hk⟩
  rw [h_def, hk]
  omega

/-- Along any orbit segment containing no squares, the parity of $h^{[i]}(a)$ equals the parity of
$a$ (`arXiv:2609.22298v1`, Section 2 and Section 5, item 2). -/
theorem iterate_h_mod_two_of_not_isSquare {a i : ℕ} (ha : 1 ≤ a)
    (hsq : ∀ k < i, ¬ IsSquare ((h^[k]) a)) :
    (h^[i]) a % 2 = a % 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hi_pos : 1 ≤ (h^[i]) a := iterate_h_pos ha i
    have hi_not_sq : ¬ IsSquare ((h^[i]) a) := hsq i (Nat.lt_succ_self i)
    rw [h_eq_of_parity hi_pos hi_not_sq]
    exact ih (fun k hk => hsq k (Nat.lt_succ_of_lt hk))

/-- Iterated parity obstruction (Li's Proposition 6.2, `arXiv:2609.22298v1`, Section 2 and Section
5, item 2): if $h^{[i]}(a) = h^{[j]}(b)$ for positive $a, b$ of opposite parity, then at least one
of the two orbit segments passes through a square before meeting. -/
theorem exists_isSquare_iterate_of_iterate_eq_of_parity {a b i j : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (heq : (h^[i]) a = (h^[j]) b) (hpar : a % 2 ≠ b % 2) :
    (∃ k < i, IsSquare ((h^[k]) a)) ∨ (∃ k < j, IsSquare ((h^[k]) b)) := by
  by_contra hnone
  push Not at hnone
  have ha_mod : (h^[i]) a % 2 = a % 2 :=
    iterate_h_mod_two_of_not_isSquare ha hnone.1
  have hb_mod : (h^[j]) b % 2 = b % 2 :=
    iterate_h_mod_two_of_not_isSquare hb hnone.2
  apply hpar
  rw [← ha_mod, ← hb_mod, heq]

/-- If positive $a, b$ of opposite parity coalesce, then a square lies on the orbit of $a$ or on
the orbit of $b$ (`arXiv:2609.22298v1`, Section 5, item 2). -/
theorem exists_isSquare_iterate_of_coal_of_parity {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Coal a b) (hpar : a % 2 ≠ b % 2) :
    (∃ k, IsSquare ((h^[k]) a)) ∨ (∃ k, IsSquare ((h^[k]) b)) := by
  rcases hab with ⟨i, j, hij⟩
  rcases exists_isSquare_iterate_of_iterate_eq_of_parity ha hb hij hpar with
    ⟨k, _, hk⟩ | ⟨k, _, hk⟩
  · exact Or.inl ⟨k, hk⟩
  · exact Or.inr ⟨k, hk⟩

/-- Equivalently, a pair of positive integers of opposite parity with no square on either orbit
does not coalesce (`arXiv:2609.22298v1`, Section 5, item 2). -/
theorem not_coal_of_not_isSquare_iterate_of_parity {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsqa : ∀ k, ¬ IsSquare ((h^[k]) a)) (hsqb : ∀ k, ¬ IsSquare ((h^[k]) b))
    (hpar : a % 2 ≠ b % 2) :
    ¬ Coal a b := by
  intro hab
  rcases exists_isSquare_iterate_of_coal_of_parity ha hb hab hpar with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hsqa k hk
  · exact hsqb k hk

/-! ### Lemma 2.3: Integer square-root bound and window bound -/

/-- **Lemma 2.3 (`\label{lem:sqrt}`, part 1, `card_divisors_le_two_mul_sqrt`)**: For all
$n \in \mathbb{N}$, $\tau(n) = |n.\mathrm{divisors}| \le 2 \lfloor\sqrt{n}\rfloor$. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [card_divisors_eq_two_mul_lt_add hn0]
    by_cases hsq : IsSquare n
    · simp only [hsq, ↓reduceIte]
      rcases hsq with ⟨r, rfl⟩
      have hr0 : 0 < r := by
        by_contra hle
        have : r = 0 := by omega
        subst this
        exact hn0 rfl
      rw [Nat.sqrt_eq r]
      have hsub : (r * r).divisors.filter (fun d => d < r * r / d) ⊆ Finset.Ico 1 r := by
        intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hlt⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, zero_dvd_iff] at hd_dvd; exact hn0 hd_dvd)
        have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hd_dvd
        have hd_lt : d < r := by nlinarith
        exact Finset.mem_Ico.mpr ⟨hd0, hd_lt⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    · simp only [hsq, ↓reduceIte, add_zero]
      have hsub : n.divisors.filter (fun d => d < n / d) ⊆ Finset.Icc 1 n.sqrt := by
        intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hd_dvd, _⟩, hlt⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
          rw [h0, zero_dvd_iff] at hd_dvd; exact hn0 hd_dvd)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hsqrt : n < (n.sqrt + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt n
        have hd_le : d ≤ n.sqrt := by nlinarith
        exact Finset.mem_Icc.mpr ⟨hd0, hd_le⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega

/-- Integer square-root bound in terms of `tau`: $\tau(n) \le 2 \lfloor\sqrt{n}\rfloor$. -/
theorem tau_le_two_mul_sqrt (n : ℕ) :
    tau n ≤ 2 * n.sqrt := by
  rw [tau_def]
  exact card_divisors_le_two_mul_sqrt n

/-- **Lemma 2.3 (`\label{lem:sqrt}`, part 2, `h_lt_sqrt_add_two_sq`)**: For all
$n \in \mathbb{N}$, $h(n) < (\lfloor\sqrt{n}\rfloor + 2)^2$, so orbits under $h$ skip no square
annulus $[k^2, (k + 1)^2)$. -/
theorem h_lt_sqrt_add_two_sq (n : ℕ) :
    h n < (n.sqrt + 2) ^ 2 := by
  have htau : n.divisors.card ≤ 2 * n.sqrt := card_divisors_le_two_mul_sqrt n
  have hn : n < (n.sqrt + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  rw [h_def]
  nlinarith

/-- Sharpness of the $+2$ offset in the integer form of Lemma 2.3 (`arXiv:2609.22298v1`, proof of
Lemma 2.3: "$h(12) = 18 \ge (3 + 1)^2$"). -/
theorem h_twelve_ge_sqrt_add_one_sq :
    ((12 : ℕ).sqrt + 1) ^ 2 ≤ h 12 := by
  have hsq : (12 : ℕ).sqrt = 3 := Nat.sqrt_add_eq (a := 3) 3 (by decide)
  rw [hsq]
  decide

/-- **Window bound (`arXiv:2609.22298v1`, Section 2, line 85, `card_divisors_lt_of_lt`)**:
If $4N \le W^2$ and $m < N$, then $\tau(m) < W$. -/
theorem card_divisors_lt_of_lt {N W m : ℕ} (hW : 4 * N ≤ W ^ 2) (hm : m < N) :
    m.divisors.card < W := by
  have htau : m.divisors.card ≤ 2 * m.sqrt := card_divisors_le_two_mul_sqrt m
  have hsqrt : m.sqrt ^ 2 ≤ m := by
    simpa [sq] using Nat.sqrt_le m
  nlinarith

/-- Window bound in terms of `tau`: if $4N \le W^2$ and $m < N$, then $\tau(m) < W$. -/
theorem tau_lt_of_lt {N W m : ℕ} (hW : 4 * N ≤ W ^ 2) (hm : m < N) :
    tau m < W := by
  rw [tau_def]
  exact card_divisors_lt_of_lt hW hm

end Papers.arxiv_2609_22298
