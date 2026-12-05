module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Vieta jumping and small
   norms in quadratic number fields", arXiv:2601.15229, https://arxiv.org/abs/2601.15229.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15229.Basic
import Papers.arxiv_2601_15229.SmallNorms

import Mathlib.Tactic

/-!
# Third Solution of IMO 1988 and the `(x^2 + 2 y^2) / (2 x y + 1)` Classification

Formalization under standard Lean axioms of the concluding subsection of Section 4 of Franz
Lemmermeyer, *Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 896–924).

We prove the third algebraic-number-field solution of the 1988 International Mathematical Olympiad
problem via small norms in $\mathbb{Q}(\sqrt{k^2 - 4})$ and classify positive integers of the
form $(x^2 + 2 y^2) / (2 x y + 1)$ as squares or twice squares, together with negative-integer
counterexamples showing that positivity cannot be omitted.

## Main declarations

- `Papers.arxiv_2601_15229.imoConic_pos_k_isSquare_third`: algebraic-number-field proof that
  $x^2 - k x y + y^2 = k$ with $k > 0$ implies $k$ is a square.
- `Papers.arxiv_2601_15229.imo1988_third_solution_int`,
  `Papers.arxiv_2601_15229.imo1988_third_solution_nat`: third solution of IMO 1988 over
  $\mathbb{Z}$ and $\mathbb{N}$.
- `Papers.arxiv_2601_15229.final_prop_neg_counterexample`: counterexamples $(1, -1) \mapsto -3$
  and $(2, -1) \mapsto -2$ when positivity is omitted in the Final Proposition.
- `Papers.arxiv_2601_15229.final_prop_pell_identity`,
  `Papers.arxiv_2601_15229.sq_sub_two_ne_sq_add_two`: completed-square identity
  $(x - k y)^2 - (k^2 - 2) y^2 = x^2 - 2 k x y + 2 y^2$ and proof that $k^2 - 2 \ne n^2 + 2$
  for $k \ge 3$.
- `Papers.arxiv_2601_15229.final_prop_pos_int`, `Papers.arxiv_2601_15229.final_prop_pos_nat`,
  `Papers.arxiv_2601_15229.final_prop_mul_nonneg`: classification of $(x^2 + 2 y^2) / (2 x y + 1)$
  as a square or twice a square for $x, y > 0$ (and more generally $x y \ge 0$).

## Source correspondence

- Third solution of IMO 1988 (`vieta-buq.tex`, lines 896–911):
  `imoConic_pos_k_isSquare_third`, `imo1988_third_solution_int`, `imo1988_third_solution_nat`.
- Final Proposition (`vieta-buq.tex`, lines 913–918): `final_prop_neg_counterexample`,
  `final_prop_pell_identity`, `sq_sub_two_ne_sq_add_two`, `final_prop_pos_int`,
  `final_prop_pos_nat`, `final_prop_mul_nonneg`.

## Formalization Notes

- Third solution of IMO 1988 (`vieta-buq.tex`, lines 901–911, `arXiv:2601.15229v1`): for even
  $k = 2n$ (line 904), the text invokes Proposition `\label{th4}` ($\nu < 2n - 2$, $n \ge 2$) at
  $\nu = 2n > 2n - 2$, requiring the extended range $\nu < 2n + 1$ for $n \ge 3$
  (`prop_th4_extended`) plus separate checks for $n = 1, 2$; for odd $k$ (line 911), the text
  invokes Proposition `\label{th4b}` ($|x^2 - m y^2| = \nu$, $n \ge 7$) for
  $\frac{1}{2}(2x - k y + y\sqrt{m}) \in \mathcal{O}_k$, requiring the quadratic-order norm-form
  version (`prop_th4b_order`) and separate checks for $k \in \{1, 3, 5\}$.
- Final Proposition (`vieta-buq.tex`, lines 913–918, `arXiv:2601.15229v1`): omits positivity
  ($x, y > 0$ or $x y \ge 0$), failing at $(x, y) = (1, -1)$ ($k = -3$) and $(2, -1)$ ($k = -2$)
  (`final_prop_neg_counterexample`); and line 913 attributes the proof to Proposition `\label{th5}`
  ($m = n^2 + 2$), whereas completing the square on $x^2 - 2kxy + 2y^2 = k$ yields
  $(x - ky)^2 - (k^2 - 2)y^2 = k$ with radicand $k^2 - 2 \ne n^2 + 2$ for $k \ge 3$
  (`final_prop_pell_identity`, `sq_sub_two_ne_sq_add_two`).
-/

@[expose] public section

namespace Papers.arxiv_2601_15229

/-! ### Third solution of IMO 1988 via quadratic number fields -/

/-- Algebraic-number-field proof that any integral point $(x, y) \in \mathbb{Z}^2$ on
$\mathcal{C}_k : x^2 - k x y + y^2 = k$ with $k > 0$ forces $k$ to be a perfect square. -/
theorem imoConic_pos_k_isSquare_third {k x y : ℤ} (hk : 0 < k) (h : imoConic k x y) :
    IsSquare k := by
  rw [imoConic_iff] at h
  rcases Int.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul] at hk h ⊢
    have hn_pos : 0 < n := by omega
    rcases lt_trichotomy n 2 with hn1 | rfl | hn3
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      have hsq : (x - y) ^ 2 = 2 := by linarith
      have hmod : ((x - y) % 4 * ((x - y) % 4)) % 4 = 2 := by
        rw [← Int.mul_emod, ← sq, hsq]; norm_num
      set r := (x - y) % 4
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
      have hr1 : r < 4 := Int.emod_lt_of_pos _ (by decide)
      interval_cases r <;> norm_num at hmod
    · exact ⟨2, by norm_num⟩
    · obtain ⟨nN, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      have hnN : 3 ≤ nN := by exact_mod_cast hn3
      have hnorm : |(x - (nN : ℤ) * y) ^ 2 - ((nN : ℤ) ^ 2 - 1) * y ^ 2| = 2 * (nN : ℤ) := by
        have hid :
            (x - (nN : ℤ) * y) ^ 2 - ((nN : ℤ) ^ 2 - 1) * y ^ 2 =
              x ^ 2 - (2 * (nN : ℤ)) * x * y + y ^ 2 := by ring
        rw [hid, h, abs_of_pos (by omega)]
      rcases prop_th4_extended hnN (by omega : 0 < 2 * (nN : ℤ))
          (by omega : 2 * (nN : ℤ) < 2 * (nN : ℤ) + 1) hnorm with hsq | heq_bad
      · exact hsq
      · exfalso; omega
  · have hn_nonneg : 0 ≤ n := by omega
    rcases lt_trichotomy n 2 with hn_lt2 | rfl | hn_gt2
    · rcases eq_or_lt_of_le hn_nonneg with rfl | hn_pos
      · exact ⟨1, by norm_num⟩
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        exfalso
        have h5 : (2 * x - 3 * y) ^ 2 = 5 * y ^ 2 + 12 := by linarith
        have hmod : ((2 * x - 3 * y) % 5 * ((2 * x - 3 * y) % 5)) % 5 = 2 := by
          rw [← Int.mul_emod, ← sq, h5, Int.mul_add_emod_self_left]; norm_num
        set r := (2 * x - 3 * y) % 5
        have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
        have hr1 : r < 5 := Int.emod_lt_of_pos _ (by decide)
        interval_cases r <;> norm_num at hmod
    · exfalso
      have h3 : (2 * x - 5 * y) ^ 2 = 3 * (7 * y ^ 2) + 20 := by linarith
      have hmod : ((2 * x - 5 * y) % 3 * ((2 * x - 5 * y) % 3)) % 3 = 2 := by
        rw [← Int.mul_emod, ← sq, h3, Int.mul_add_emod_self_left]; norm_num
      set r := (2 * x - 5 * y) % 3
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
      have hr1 : r < 3 := Int.emod_lt_of_pos _ (by decide)
      interval_cases r <;> norm_num at hmod
    · obtain ⟨kN, hkN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 * n + 1)
      have hkN_ge : 7 ≤ kN := by omega
      have hkN_odd : Odd kN := ⟨n.natAbs, by omega⟩
      have hnorm : |(2 * x - (kN : ℤ) * y) ^ 2 - ((kN : ℤ) ^ 2 - 4) * y ^ 2| = 4 * (kN : ℤ) := by
        have hk_eq : (kN : ℤ) = 2 * n + 1 := hkN.symm
        have hid :
            (2 * x - (kN : ℤ) * y) ^ 2 - ((kN : ℤ) ^ 2 - 4) * y ^ 2 =
              4 * (x ^ 2 - (2 * n + 1) * x * y + y ^ 2) := by
          rw [hk_eq]; ring
        rw [hid, h, hk_eq, abs_of_pos (by omega)]
      have hpar : (2 * x - (kN : ℤ) * y) % 2 = y % 2 := by
        have hk_eq : (kN : ℤ) = 2 * n + 1 := hkN.symm
        rw [hk_eq]
        have : 2 * x - (2 * n + 1) * y = 2 * (x - n * y - y) + y := by ring
        rw [this]; omega
      rcases prop_th4b_order hkN_ge hkN_odd hpar (by omega : (kN : ℤ) < (kN : ℤ) + 2) hnorm with
        heq_bad | hsq
      · exfalso; omega
      · rwa [hkN]

/-- Third solution of the IMO 1988 problem over $\mathbb{Z}$ via quadratic number fields: if
$a, b > 0$ and $a b + 1 \mid a^2 + b^2$, then $(a^2 + b^2) / (a b + 1)$ is a square. -/
theorem imo1988_third_solution_int {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  set k : ℤ := (a ^ 2 + b ^ 2) / (a * b + 1)
  have hmul : (a * b + 1) * k = a ^ 2 + b ^ 2 := Int.mul_ediv_cancel' hdvd
  have hk_pos : 0 < k := by
    have hnum : 0 < a ^ 2 + b ^ 2 := by nlinarith
    have hden : 0 < a * b + 1 := by nlinarith
    nlinarith
  have hconic : imoConic k a b := by rw [imoConic_iff]; linarith
  exact imoConic_pos_k_isSquare_third hk_pos hconic

/-- Third solution of the IMO 1988 problem over $\mathbb{N}$ via quadratic number fields. -/
theorem imo1988_third_solution_nat {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdvd : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    IsSquare ((a ^ 2 + b ^ 2) / (a * b + 1)) := by
  obtain ⟨r, hr⟩ := imo1988_third_solution_int (Int.natCast_pos.mpr ha)
    (Int.natCast_pos.mpr hb) (by exact_mod_cast hdvd)
  have hmul := Int.mul_ediv_cancel'
    (by exact_mod_cast hdvd : ((a : ℤ) * b + 1) ∣ (a : ℤ) ^ 2 + (b : ℤ) ^ 2)
  rw [hr] at hmul
  have hnat : a ^ 2 + b ^ 2 = (r.natAbs * r.natAbs) * (a * b + 1) := by
    zify; rw [abs_mul_abs_self]; linear_combination -hmul
  exact ⟨r.natAbs, Nat.div_eq_of_eq_mul_left (by omega : 0 < a * b + 1) hnat⟩

/-! ### Final Proposition: `(x^2 + 2 y^2) / (2 x y + 1)` and sign counterexamples -/

/-- Counterexample showing that the unamended Final Proposition fails without positivity:
$(x, y) = (1, -1)$ gives $(1^2 + 2(-1)^2) / (2(1)(-1) + 1) = -3$, and $(x, y) = (2, -1)$ gives
$(2^2 + 2(-1)^2) / (2(2)(-1) + 1) = -2$, neither of which is a square or twice a square. -/
theorem final_prop_neg_counterexample :
    ((2 : ℤ) * 1 * (-1) + 1 ∣ 1 ^ 2 + 2 * (-1) ^ 2) ∧
      ((1 ^ 2 + 2 * (-1) ^ 2) / ((2 : ℤ) * 1 * (-1) + 1) = -3) ∧
      (¬ IsSquare (-3 : ℤ) ∧ ¬ ∃ m : ℤ, (-3 : ℤ) = 2 * m ^ 2) ∧
      ((2 : ℤ) * 2 * (-1) + 1 ∣ 2 ^ 2 + 2 * (-1) ^ 2) ∧
      ((2 ^ 2 + 2 * (-1) ^ 2) / ((2 : ℤ) * 2 * (-1) + 1) = -2) ∧
      (¬ IsSquare (-2 : ℤ) ∧ ¬ ∃ m : ℤ, (-2 : ℤ) = 2 * m ^ 2) := by
  refine ⟨⟨-3, by norm_num⟩, by norm_num, ⟨?_, ?_⟩, ⟨-2, by norm_num⟩, by norm_num, ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩; nlinarith [sq_nonneg m]
  · rintro ⟨m, hm⟩; nlinarith [sq_nonneg m]
  · rintro ⟨m, hm⟩; nlinarith [sq_nonneg m]
  · rintro ⟨m, hm⟩; nlinarith [sq_nonneg m]

/-- Completing the square on $x^2 - 2 k x y + 2 y^2 = k$ produces the Pell-type equation
$(x - k y)^2 - (k^2 - 2) y^2 = k$ with radicand $k^2 - 2$. -/
theorem final_prop_pell_identity (k x y : ℤ) :
    (x - k * y) ^ 2 - (k ^ 2 - 2) * y ^ 2 = x ^ 2 - 2 * k * x * y + 2 * y ^ 2 := by
  ring

/-- For $k \ge 3$, the radicand $k^2 - 2$ is never of the form $n^2 + 2$ ($n \in \mathbb{Z}$). -/
theorem sq_sub_two_ne_sq_add_two {k : ℤ} (hk : 3 ≤ k) (n : ℤ) :
    k ^ 2 - 2 ≠ n ^ 2 + 2 := by
  intro h
  have hdiff : (k - n) * (k + n) = 4 := by linear_combination h
  have h1 : (k - n).natAbs ∣ 4 := by
    refine ⟨(k + n).natAbs, ?_⟩
    zify; rw [← abs_mul, hdiff]; norm_num
  have hle_nat : (k - n).natAbs ≤ 4 := Nat.le_of_dvd (by decide) h1
  have hle : |k - n| ≤ 4 := by
    have : ((k - n).natAbs : ℤ) ≤ 4 := Int.ofNat_le.mpr hle_nat
    rwa [← Int.abs_eq_natAbs] at this
  have habs := abs_le.mp hle
  have hk_cases : k - n = -4 ∨ k - n = -3 ∨ k - n = -2 ∨ k - n = -1 ∨
      k - n = 0 ∨ k - n = 1 ∨ k - n = 2 ∨ k - n = 3 ∨ k - n = 4 := by omega
  rcases hk_cases with h | h | h | h | h | h | h | h | h <;>
    · rw [h] at hdiff; omega

private lemma final_prop_diophantine_pos {k x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (heq : x ^ 2 - 2 * k * x * y + 2 * y ^ 2 = k) :
    IsSquare k ∨ ∃ m : ℤ, k = 2 * m ^ 2 := by
  have hk_pos : 0 < k := by
    have h1 : k * (2 * x * y + 1) = x ^ 2 + 2 * y ^ 2 := by linear_combination -heq
    have hnum : 0 < x ^ 2 + 2 * y ^ 2 := by nlinarith
    have hden : 0 < 2 * x * y + 1 := by nlinarith
    nlinarith
  rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
  · exact Or.inl ⟨1, by norm_num⟩
  suffices hdesc :
      ∀ s : ℕ, ∀ a b : ℤ, 0 < a → 0 < b → a + b = s →
        a ^ 2 - 2 * k * a * b + 2 * b ^ 2 = k → IsSquare k ∨ ∃ m : ℤ, k = 2 * m ^ 2 by
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
    exact hdesc s x y hx hy hs heq
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha hb hsum hab
    rcases lt_or_ge (k * b) a with hgt_kb | hle_kb
    · let a' : ℤ := 2 * k * b - a
      have ha'_lt : a' < a := by dsimp [a']; linarith
      have ha'_nonneg : 0 ≤ a' := by
        by_contra hneg
        have ha_ge : 2 * k * b + 1 ≤ a := by dsimp [a'] at hneg; omega
        have h1 : 2 * k * b + 1 ≤ a * (a - 2 * k * b) := by nlinarith
        have h2 : a ^ 2 - 2 * k * a * b + 2 * b ^ 2 = a * (a - 2 * k * b) + 2 * b ^ 2 := by ring
        nlinarith [sq_pos_of_pos hb]
      rcases eq_or_lt_of_le ha'_nonneg with ha'0 | ha'_pos
      · right
        have ha_eq : a = 2 * k * b := by dsimp [a'] at ha'0; omega
        rw [ha_eq] at hab
        have : 2 * b ^ 2 = k := by linarith
        exact ⟨b, this.symm⟩
      · obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a' + b)
        have hab' : a' ^ 2 - 2 * k * a' * b + 2 * b ^ 2 = k := by
          dsimp [a']; linear_combination hab
        exact ih s' (by omega) a' b ha'_pos hb hs' hab'
    · rcases lt_or_ge (k * a) (2 * b) with hlt_2b | hge_2b
      · let b' : ℤ := k * a - b
        have hb'_lt : b' < b := by dsimp [b']; omega
        have hb'_nonneg : 0 ≤ b' := by
          by_contra hneg
          have hb_ge : k * a + 1 ≤ b := by dsimp [b'] at hneg; omega
          have h1 : 2 * k * a + 2 ≤ 2 * b * (b - k * a) := by nlinarith
          have h2 : a ^ 2 - 2 * k * a * b + 2 * b ^ 2 = a ^ 2 + 2 * b * (b - k * a) := by ring
          nlinarith [sq_pos_of_pos ha]
        rcases eq_or_lt_of_le hb'_nonneg with hb'0 | hb'_pos
        · left
          have hb_eq : b = k * a := by dsimp [b'] at hb'0; omega
          rw [hb_eq] at hab
          exact ⟨a, by rw [← sq]; linarith⟩
        · obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a + b')
          have hab' : a ^ 2 - 2 * k * a * b' + 2 * b' ^ 2 = k := by
            dsimp [b']; linear_combination hab
          exact ih s' (by omega) a b' ha hb'_pos hs' hab'
      · exfalso
        have h1 : a ^ 2 ≤ k * a * b := by nlinarith
        have h2 : 2 * b ^ 2 ≤ k * a * b := by nlinarith
        nlinarith

/-- Repaired Final Proposition over $\mathbb{Z}$ for positive integers: if $x, y > 0$ satisfy
$2 x y + 1 \mid x^2 + 2 y^2$, then $k = (x^2 + 2 y^2) / (2 x y + 1)$ is either a square or twice
a square. -/
theorem final_prop_pos_int {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hdvd : 2 * x * y + 1 ∣ x ^ 2 + 2 * y ^ 2) :
    let k := (x ^ 2 + 2 * y ^ 2) / (2 * x * y + 1)
    IsSquare k ∨ ∃ m : ℤ, k = 2 * m ^ 2 := by
  dsimp only
  set k : ℤ := (x ^ 2 + 2 * y ^ 2) / (2 * x * y + 1)
  have hmul : (2 * x * y + 1) * k = x ^ 2 + 2 * y ^ 2 := Int.mul_ediv_cancel' hdvd
  exact final_prop_diophantine_pos hx hy (by linear_combination -hmul)

/-- Repaired Final Proposition over $\mathbb{N}$: for positive natural numbers $x, y$ such that
$2 x y + 1 \mid x^2 + 2 y^2$, the quotient $(x^2 + 2 y^2) / (2 x y + 1)$ is either a square or
twice a square. -/
theorem final_prop_pos_nat {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hdvd : 2 * x * y + 1 ∣ x ^ 2 + 2 * y ^ 2) :
    let k := (x ^ 2 + 2 * y ^ 2) / (2 * x * y + 1)
    IsSquare k ∨ ∃ m : ℕ, k = 2 * m ^ 2 := by
  dsimp only
  have hxZ : (0 : ℤ) < x := Int.natCast_pos.mpr hx
  have hyZ : (0 : ℤ) < y := Int.natCast_pos.mpr hy
  have hdvdZ : 2 * (x : ℤ) * y + 1 ∣ (x : ℤ) ^ 2 + 2 * (y : ℤ) ^ 2 := by exact_mod_cast hdvd
  have hmul := Int.mul_ediv_cancel' hdvdZ
  rcases final_prop_pos_int hxZ hyZ hdvdZ with ⟨r, hr⟩ | ⟨m, hm⟩
  · left
    rw [hr] at hmul
    have hnat : x ^ 2 + 2 * y ^ 2 = (r.natAbs * r.natAbs) * (2 * x * y + 1) := by
      zify; rw [abs_mul_abs_self]; linear_combination -hmul
    exact ⟨r.natAbs, Nat.div_eq_of_eq_mul_left (by omega : 0 < 2 * x * y + 1) hnat⟩
  · right
    rw [hm] at hmul
    have hnat : x ^ 2 + 2 * y ^ 2 = (2 * m.natAbs ^ 2) * (2 * x * y + 1) := by
      zify; rw [sq_abs]; linear_combination -hmul
    exact ⟨m.natAbs, Nat.div_eq_of_eq_mul_left (by omega : 0 < 2 * x * y + 1) hnat⟩

/-- Repaired Final Proposition for all integer pairs $(x, y)$ with $x y \ge 0$: if $x y \ge 0$ and
$2 x y + 1 \mid x^2 + 2 y^2$, then $(x^2 + 2 y^2) / (2 x y + 1)$ is a square or twice a square. -/
theorem final_prop_mul_nonneg {x y : ℤ} (hxy : 0 ≤ x * y)
    (hdvd : 2 * x * y + 1 ∣ x ^ 2 + 2 * y ^ 2) :
    let k := (x ^ 2 + 2 * y ^ 2) / (2 * x * y + 1)
    IsSquare k ∨ ∃ m : ℤ, k = 2 * m ^ 2 := by
  dsimp only
  rcases eq_or_lt_of_le hxy with h0 | hpos
  · rcases mul_eq_zero.mp h0.symm with rfl | rfl
    · right
      simp only [mul_zero, zero_mul, zero_add, Int.ediv_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact ⟨y, by ring⟩
    · left
      simp only [mul_zero, zero_add, Int.ediv_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact ⟨x, by ring⟩
  · rcases mul_pos_iff.mp hpos with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact final_prop_pos_int hx hy hdvd
    · have hdvd' : 2 * (-x) * (-y) + 1 ∣ (-x) ^ 2 + 2 * (-y) ^ 2 := by
        simpa [mul_neg, neg_mul, neg_sq] using hdvd
      have heq_quot :
          ((-x) ^ 2 + 2 * (-y) ^ 2) / (2 * (-x) * (-y) + 1) =
            (x ^ 2 + 2 * y ^ 2) / (2 * x * y + 1) := by
        ring_nf
      rw [← heq_quot]
      exact final_prop_pos_int (by omega) (by omega) hdvd'

end Papers.arxiv_2601_15229
