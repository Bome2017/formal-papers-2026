module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Discrepancy
public import PaperLib.NumberTheory.Farey.Neighbors
public import PaperLib.NumberTheory.Farey.Sequence
public import PaperLib.NumberTheory.Farey.Subinterval
public import PaperLib.NumberTheory.Farey.TotientAsymptotics
public import Mathlib.Data.Int.ModEq

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary Estimates: Primitive Progressions, Uniform Farey Counts, and Farey Gaps

This module formalizes the first three auxiliary lemmas in Section 3 of Ricky Cipollini's
preprint *Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem*
(`arXiv:2607.23302`), together with the elementary divisor-sum bound used in Section 4:

- **Primitive progressions** (`lem:primitive-progression`): `exists_modEq_primitive_progression`
  and `exists_modEq_primitive_progression_neg` show that integer solutions $q$ to
  $h q - s p = e$ and $s p - h q = e$ lie in a single residue class modulo $s$;
  `primitiveProgFinset`, `mem_primitiveProgFinset`, `mem_primitiveProgFinset_neg`,
  `abs_card_primitiveProgFinset_sub_le`, and the sign-flipped version
  `abs_card_primitiveProgFinset_neg_sub_le` give the exact `O(τ(e))` bound for coprime
  solutions with $A < q < B$.
- **Uniform Farey count** (`lem:farey-count`): `abs_card_fareyFinset_Ioo_sub_le` and
  `abs_card_fareyFinset_interval_sub_le`, deriving the uniform `O(n (log n + 1))` count in any
  subinterval $J \subseteq [0, 1]$ from `PaperLib.NumberTheory.Farey.Discrepancy` and
  `PaperLib.NumberTheory.Farey.TotientAsymptotics`.
- **Farey gaps** (`lem:farey-gaps`): `farey_gap_identities` and
  `exists_isConsecutiveFarey_enclosing`, bridging `Rat.IsConsecutiveFarey` to the enclosing-gap
  construction used in Section 4.
- **Divisor-sum bound**: `sum_card_divisors_Ico_le`, proving
  $\sum_{1 \le e < X} \tau(e) \le X (\log X + 1)$ for $X \ge 1$.

## Main declarations

- `Papers.arxiv_2607_23302.primitiveProgFinset`,
  `Papers.arxiv_2607_23302.mem_primitiveProgFinset`,
  `Papers.arxiv_2607_23302.mem_primitiveProgFinset_neg`
- `Papers.arxiv_2607_23302.exists_modEq_primitive_progression`
- `Papers.arxiv_2607_23302.exists_modEq_primitive_progression_neg`
- `Papers.arxiv_2607_23302.abs_card_primitiveProgFinset_sub_le`
- `Papers.arxiv_2607_23302.abs_card_primitiveProgFinset_neg_sub_le`
- `Papers.arxiv_2607_23302.abs_card_fareyFinset_Ioo_sub_le`
- `Papers.arxiv_2607_23302.abs_card_fareyFinset_interval_sub_le`
- `Papers.arxiv_2607_23302.farey_gap_identities`
- `Papers.arxiv_2607_23302.exists_isConsecutiveFarey_enclosing`
- `Papers.arxiv_2607_23302.sum_card_divisors_Ico_le`

## Source correspondence

- `Erdos1005.tex`:
  - Section 3, `\label{lem:primitive-progression}`: `primitiveProgFinset`,
    `mem_primitiveProgFinset`, `mem_primitiveProgFinset_neg`,
    `exists_modEq_primitive_progression`, `exists_modEq_primitive_progression_neg`,
    `abs_card_primitiveProgFinset_sub_le`, `abs_card_primitiveProgFinset_neg_sub_le`.
  - Section 3, `\label{lem:farey-count}`: `abs_card_fareyFinset_Ioo_sub_le`,
    `abs_card_fareyFinset_interval_sub_le`.
  - Section 3, `\label{lem:farey-gaps}`: `farey_gap_identities`,
    `exists_isConsecutiveFarey_enclosing`.
  - Section 4 (divisor-sum remainder bound): `sum_card_divisors_Ico_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

open scoped ArithmeticFunction.Moebius

/-! ### Primitive Progressions -/

/-- The finite set of integers $q \in (A, B)$ for which there exists $p \in \mathbb{Z}$ with
$h q - s p = e$ and $\gcd(p, q) = 1$. -/
noncomputable def primitiveProgFinset (h : ℤ) (s e : ℕ) (A B : ℝ) : Finset ℤ :=
  (Finset.Ioo ⌊A⌋ ⌈B⌉).filter fun q : ℤ ↦
    A < (q : ℝ) ∧ (q : ℝ) < B ∧ (s : ℤ) ∣ (h * q - (e : ℤ)) ∧
      Nat.Coprime (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs

/-- Definitional unfolding of `primitiveProgFinset`. -/
lemma primitiveProgFinset_def (h : ℤ) (s e : ℕ) (A B : ℝ) :
    primitiveProgFinset h s e A B =
      (Finset.Ioo ⌊A⌋ ⌈B⌉).filter fun q : ℤ ↦
        A < (q : ℝ) ∧ (q : ℝ) < B ∧ (s : ℤ) ∣ (h * q - (e : ℤ)) ∧
          Nat.Coprime (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs :=
  rfl

/-- Membership characterization for `primitiveProgFinset` when `0 < s`. -/
theorem mem_primitiveProgFinset {h : ℤ} {s e : ℕ} (hs : 0 < s) {A B : ℝ} {q : ℤ} :
    q ∈ primitiveProgFinset h s e A B ↔
      A < (q : ℝ) ∧ (q : ℝ) < B ∧
        ∃ p : ℤ, h * q - (s : ℤ) * p = (e : ℤ) ∧ Nat.Coprime p.natAbs q.natAbs := by
  rw [primitiveProgFinset_def, Finset.mem_filter, Finset.mem_Ioo]
  have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
  constructor
  · rintro ⟨_, hAq, hqB, hdvd, hcop⟩
    refine ⟨hAq, hqB, (h * q - (e : ℤ)) / (s : ℤ), ?_, hcop⟩
    have hmul := Int.mul_ediv_cancel' hdvd
    linarith
  · rintro ⟨hAq, hqB, p, hp, hcop⟩
    have hdvd : (s : ℤ) ∣ (h * q - (e : ℤ)) := ⟨p, by linarith⟩
    have hp_eq : (h * q - (e : ℤ)) / (s : ℤ) = p := by
      rw [show h * q - (e : ℤ) = (s : ℤ) * p by linarith, Int.mul_ediv_cancel_left p hs0]
    exact ⟨⟨Int.floor_lt.mpr hAq, Int.lt_ceil.mpr hqB⟩, hAq, hqB, hdvd, hp_eq ▸ hcop⟩

/-- Membership characterization for `primitiveProgFinset (-h)` when `0 < s`. -/
theorem mem_primitiveProgFinset_neg {h : ℤ} {s e : ℕ} (hs : 0 < s) {A B : ℝ} {q : ℤ} :
    q ∈ primitiveProgFinset (-h) s e A B ↔
      A < (q : ℝ) ∧ (q : ℝ) < B ∧
        ∃ p : ℤ, (s : ℤ) * p - h * q = (e : ℤ) ∧ Nat.Coprime p.natAbs q.natAbs := by
  rw [mem_primitiveProgFinset hs]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨p, hp, hcop⟩
    refine ⟨-p, by linarith, ?_⟩
    simpa [Int.natAbs_neg] using hcop
  · rintro ⟨p, hp, hcop⟩
    refine ⟨-p, by linarith, ?_⟩
    simpa [Int.natAbs_neg] using hcop

private noncomputable def congruenceIntervalFinset (h : ℤ) (s : ℕ) (rhs : ℤ) (A B : ℝ) :
    Finset ℤ :=
  (Finset.Ioo ⌊A⌋ ⌈B⌉).filter fun q : ℤ ↦
    A < (q : ℝ) ∧ (q : ℝ) < B ∧ (s : ℤ) ∣ (h * q - rhs)

private lemma mem_congruenceIntervalFinset {h : ℤ} {s : ℕ} {rhs : ℤ} {A B : ℝ} {q : ℤ} :
    q ∈ congruenceIntervalFinset h s rhs A B ↔
      A < (q : ℝ) ∧ (q : ℝ) < B ∧ (s : ℤ) ∣ (h * q - rhs) := by
  rw [congruenceIntervalFinset, Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨fun hq ↦ hq.2, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨Int.floor_lt.mpr h1, Int.lt_ceil.mpr h2⟩, h1, h2, h3⟩⟩

private lemma abs_card_Ioo_sub_le (X Y : ℝ) (hXY : X < Y) :
    |((Finset.Ioo ⌊X⌋ ⌈Y⌉).card : ℝ) - (Y - X)| ≤ 1 := by
  have hfl_lt : ⌊X⌋ < ⌈Y⌉ := by
    have h1 : (⌊X⌋ : ℝ) ≤ X := Int.floor_le X
    have h2 : Y ≤ (⌈Y⌉ : ℝ) := Int.le_ceil Y
    exact Int.cast_lt.mp (lt_of_le_of_lt h1 (lt_of_lt_of_le hXY h2))
  have hcard : (Finset.Ioo ⌊X⌋ ⌈Y⌉).card = (⌈Y⌉ - ⌊X⌋ - 1).toNat := by
    rw [Int.card_Ioo]
  have hcast : ((Finset.Ioo ⌊X⌋ ⌈Y⌉).card : ℝ) = (⌈Y⌉ : ℝ) - (⌊X⌋ : ℝ) - 1 := by
    rw [hcard]
    have hnn : 0 ≤ ⌈Y⌉ - ⌊X⌋ - 1 := by omega
    have hZ : (((⌈Y⌉ - ⌊X⌋ - 1).toNat : ℤ) : ℝ) = ((⌈Y⌉ - ⌊X⌋ - 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, hZ]
    push_cast
    ring
  rw [hcast]
  have hX1 : X - 1 < (⌊X⌋ : ℝ) := Int.sub_one_lt_floor X
  have hX2 : (⌊X⌋ : ℝ) ≤ X := Int.floor_le X
  have hY1 : Y ≤ (⌈Y⌉ : ℝ) := Int.le_ceil Y
  have hY2 : (⌈Y⌉ : ℝ) < Y + 1 := Int.ceil_lt_add_one Y
  rw [abs_le]
  constructor <;> linarith

/-- Residue-class characterization of integer solutions to $h q - s p = e$: when $(h, s) = 1$
and $s \ge 1$, the integers $q$ solving $h q - s p = e$ for some $p \in \mathbb{Z}$ form a
single residue class modulo $s$. -/
theorem exists_modEq_primitive_progression {h : ℤ} {s : ℕ} (hs : 0 < s)
    (hcop : Nat.Coprime h.natAbs s) (e : ℤ) :
    ∃ q₀ : ℤ, ∀ q : ℤ, (∃ p : ℤ, h * q - (s : ℤ) * p = e) ↔ q ≡ q₀ [ZMOD (s : ℤ)] := by
  have hcopZ : IsCoprime h (s : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact hcop
  rcases hcopZ with ⟨u, v, huv⟩
  refine ⟨u * e, fun q ↦ ?_⟩
  have hq₀ : h * (u * e) ≡ e [ZMOD (s : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨v * e, ?_⟩
    calc e - h * (u * e) = (1 - u * h) * e := by ring
      _ = (v * (s : ℤ)) * e := by rw [show 1 - u * h = v * (s : ℤ) by linarith]
      _ = (s : ℤ) * (v * e) := by ring
  constructor
  · rintro ⟨p, hp⟩
    have hq_mod : h * q ≡ e [ZMOD (s : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-p, by linarith⟩
    have hmul : h * q ≡ h * (u * e) [ZMOD (s : ℤ)] := hq_mod.trans hq₀.symm
    have hgcd : Int.gcd (s : ℤ) h = 1 := by
      simpa [Int.gcd, Int.natAbs_natCast] using hcop.symm.gcd_eq_one
    have hcancel := hmul.cancel_left_div_gcd (Nat.cast_pos.mpr hs)
    simpa [hgcd] using hcancel
  · intro hq
    have hmod : h * q ≡ e [ZMOD (s : ℤ)] := (hq.mul_left h).trans hq₀
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨p, hp⟩
    exact ⟨-p, by linarith⟩

/-- Sign-flipped residue-class characterization of integer solutions to $s p - h q = e$: when
$(h, s) = 1$ and $s \ge 1$, the integers $q$ solving $s p - h q = e$ for some $p \in \mathbb{Z}$
form a single residue class modulo $s$. -/
theorem exists_modEq_primitive_progression_neg {h : ℤ} {s : ℕ} (hs : 0 < s)
    (hcop : Nat.Coprime h.natAbs s) (e : ℤ) :
    ∃ q₀ : ℤ, ∀ q : ℤ, (∃ p : ℤ, (s : ℤ) * p - h * q = e) ↔ q ≡ q₀ [ZMOD (s : ℤ)] := by
  rcases exists_modEq_primitive_progression (h := -h) hs
      (by simpa [Int.natAbs_neg] using hcop) e with ⟨q₀, hq₀⟩
  refine ⟨q₀, fun q ↦ ?_⟩
  have hneg : (∃ p : ℤ, (s : ℤ) * p - h * q = e) ↔ ∃ p : ℤ, (-h) * q - (s : ℤ) * p = e :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨-p, by linarith⟩, fun ⟨p, hp⟩ ↦ ⟨-p, by linarith⟩⟩
  rw [hneg, hq₀ q]

private lemma abs_card_congruenceIntervalFinset_sub_le {h : ℤ} {s : ℕ} (hs : 0 < s)
    (hcop : Nat.Coprime h.natAbs s) (rhs : ℤ) {A B : ℝ} (hAB : A < B) :
    |((congruenceIntervalFinset h s rhs A B).card : ℝ) - (B - A) / (s : ℝ)| ≤ 1 := by
  rcases exists_modEq_primitive_progression hs hcop rhs with ⟨q₀, hq₀⟩
  have hcong_eq : ∀ q : ℤ, (s : ℤ) ∣ (h * q - rhs) ↔ (s : ℤ) ∣ (q - q₀) := by
    intro q
    have hdvd : (s : ℤ) ∣ (h * q - rhs) ↔ ∃ p : ℤ, h * q - (s : ℤ) * p = rhs :=
      ⟨fun ⟨p, hp⟩ ↦ ⟨p, by linarith⟩, fun ⟨p, hp⟩ ↦ ⟨p, by linarith⟩⟩
    rw [hdvd, hq₀ q, Int.modEq_iff_dvd, ← Int.dvd_neg, neg_sub]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  set X : ℝ := (A - (q₀ : ℝ)) / (s : ℝ)
  set Y : ℝ := (B - (q₀ : ℝ)) / (s : ℝ)
  have hXY : X < Y := div_lt_div_of_pos_right (sub_lt_sub_right hAB _) hs_pos
  have hbij : (congruenceIntervalFinset h s rhs A B).card = (Finset.Ioo ⌊X⌋ ⌈Y⌉).card := by
    refine Finset.card_bij (fun q _ ↦ (q - q₀) / (s : ℤ))
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun k hk ↦ ?_)
    · rw [mem_congruenceIntervalFinset] at hq
      rcases hq with ⟨hAq, hqB, hdvd⟩
      rcases (hcong_eq q).mp hdvd with ⟨k, hk⟩
      have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
      have hdiv : (q - q₀) / (s : ℤ) = k := by
        rw [hk, Int.mul_ediv_cancel_left k hs0]
      have hq_eq : (q : ℝ) = (q₀ : ℝ) + (s : ℝ) * (k : ℝ) := by
        exact_mod_cast (by linarith : q = q₀ + (s : ℤ) * k)
      have hXk : X < (k : ℝ) := by
        rw [hq_eq] at hAq
        rw [div_lt_iff₀ hs_pos]
        linarith
      have hkY : (k : ℝ) < Y := by
        rw [hq_eq] at hqB
        rw [lt_div_iff₀ hs_pos]
        linarith
      rw [Finset.mem_Ioo, hdiv]
      exact ⟨Int.floor_lt.mpr hXk, Int.lt_ceil.mpr hkY⟩
    · rw [mem_congruenceIntervalFinset] at hq₁ hq₂
      rcases (hcong_eq q₁).mp hq₁.2.2 with ⟨k₁, hk₁⟩
      rcases (hcong_eq q₂).mp hq₂.2.2 with ⟨k₂, hk₂⟩
      have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
      have h1 : (q₁ - q₀) / (s : ℤ) = k₁ := by rw [hk₁, Int.mul_ediv_cancel_left k₁ hs0]
      have h2 : (q₂ - q₀) / (s : ℤ) = k₂ := by rw [hk₂, Int.mul_ediv_cancel_left k₂ hs0]
      rw [h1, h2] at heq
      rw [← sub_add_cancel q₁ q₀, ← sub_add_cancel q₂ q₀, hk₁, hk₂, heq]
    · rw [Finset.mem_Ioo] at hk
      have hXk : X < (k : ℝ) := Int.floor_lt.mp hk.1
      have hkY : (k : ℝ) < Y := Int.lt_ceil.mp hk.2
      set q : ℤ := q₀ + (s : ℤ) * k
      have hq_mem : q ∈ congruenceIntervalFinset h s rhs A B := by
        rw [mem_congruenceIntervalFinset]
        have hq_cast : (q : ℝ) = (q₀ : ℝ) + (s : ℝ) * (k : ℝ) := by push_cast [q]; ring
        have hAq : A < (q : ℝ) := by
          rw [div_lt_iff₀ hs_pos] at hXk
          rw [hq_cast]
          linarith
        have hqB : (q : ℝ) < B := by
          rw [lt_div_iff₀ hs_pos] at hkY
          rw [hq_cast]
          linarith
        have hdvd : (s : ℤ) ∣ (q - q₀) := ⟨k, by dsimp [q]; ring⟩
        exact ⟨hAq, hqB, (hcong_eq q).mpr hdvd⟩
      refine ⟨q, hq_mem, ?_⟩
      have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
      rw [show q - q₀ = (s : ℤ) * k by dsimp [q]; ring, Int.mul_ediv_cancel_left k hs0]
  rw [hbij]
  have hYX : Y - X = (B - A) / (s : ℝ) := by
    dsimp [X, Y]
    ring
  rw [← hYX]
  exact abs_card_Ioo_sub_le X Y hXY

/-- Primitive progression estimate: for $(h, s) = 1$ with $s \ge 1$, $e \ge 1$, and real $A < B$,
the count of integers $q \in (A, B)$ solving $h q - s p = e$ with $(p, q) = 1$ equals
$\frac{\varphi(e)}{e} \frac{B - A}{s}$ up to an error bounded by $\tau(e)$. -/
theorem abs_card_primitiveProgFinset_sub_le {h : ℤ} {s e : ℕ} (hs : 0 < s) (he : 0 < e)
    (hcop : Nat.Coprime h.natAbs s) {A B : ℝ} (hAB : A < B) :
    |((primitiveProgFinset h s e A B).card : ℝ) -
        ((e.totient : ℝ) / (e : ℝ)) * ((B - A) / (s : ℝ))| ≤ (e.divisors.card : ℝ) := by
  have hs0 : (s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne'
  have hmob_sum : ((primitiveProgFinset h s e A B).card : ℝ) =
      ∑ d ∈ e.divisors,
        (ArithmeticFunction.moebius d : ℝ) *
          ((congruenceIntervalFinset h s ((e / d : ℕ) : ℤ)
            (A / (d : ℝ)) (B / (d : ℝ))).card : ℝ) := by
    let Q := congruenceIntervalFinset h s (e : ℤ) A B
    have hsum_mu : ∀ g : ℕ, (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) =
        if g = 1 then 1 else 0 := by
      intro g
      rcases eq_or_ne g 0 with rfl | hg0
      · simp
      · have hmul : (∑ d ∈ g.divisors, ArithmeticFunction.moebius d) =
            ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) g := by
          rw [ArithmeticFunction.mul_apply,
            ← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ ArithmeticFunction.moebius d)]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp2 : p.2 ≠ 0 := by
            rintro h2
            rw [Nat.mem_divisorsAntidiagonal] at hp
            exact hg0 (by rw [← hp.1, h2, mul_zero])
          simp [ArithmeticFunction.zeta_apply_ne hp2]
        rw [hmul, ArithmeticFunction.moebius_mul_coe_zeta]
        simp [ArithmeticFunction.one_apply]
    have hsum_q : ((primitiveProgFinset h s e A B).card : ℤ) =
        ∑ q ∈ Q, ∑ d ∈ (Nat.gcd (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs).divisors,
          ArithmeticFunction.moebius d := by
      have hfilter : primitiveProgFinset h s e A B =
          Q.filter fun q ↦ Nat.gcd (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs = 1 := by
        ext q
        simp [Q, primitiveProgFinset_def, congruenceIntervalFinset, Nat.coprime_iff_gcd_eq_one,
          and_assoc]
      rw [hfilter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hsum_mu]
      split_ifs <;> simp
    have hdvd_e : ∀ q ∈ Q, ∀ d ∈ (Nat.gcd (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs).divisors,
        d ∈ e.divisors := by
      intro q hq d hd
      rw [mem_congruenceIntervalFinset] at hq
      have hd_gcd := Nat.dvd_of_mem_divisors hd
      have hd_p : d ∣ ((h * q - (e : ℤ)) / (s : ℤ)).natAbs :=
        hd_gcd.trans (Nat.gcd_dvd_left _ _)
      have hd_q : d ∣ q.natAbs := hd_gcd.trans (Nat.gcd_dvd_right _ _)
      have hdZ_p : (d : ℤ) ∣ (h * q - (e : ℤ)) / (s : ℤ) := Int.natCast_dvd.mpr hd_p
      have hdZ_q : (d : ℤ) ∣ q := Int.natCast_dvd.mpr hd_q
      have he_eq : (e : ℤ) = h * q - (s : ℤ) * ((h * q - (e : ℤ)) / (s : ℤ)) := by
        have hmul := Int.mul_ediv_cancel' hq.2.2
        linarith
      have hdZ_e : (d : ℤ) ∣ (e : ℤ) := by
        rw [he_eq]
        exact dvd_sub (dvd_mul_of_dvd_right hdZ_q h) (dvd_mul_of_dvd_right hdZ_p (s : ℤ))
      exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp hdZ_e, he.ne'⟩
    have hswap : ((primitiveProgFinset h s e A B).card : ℤ) =
        ∑ d ∈ e.divisors, ArithmeticFunction.moebius d *
          ((Q.filter fun q ↦
            d ∣ ((h * q - (e : ℤ)) / (s : ℤ)).natAbs ∧ d ∣ q.natAbs).card : ℤ) := by
      rw [hsum_q]
      have hre : ∀ q ∈ Q,
          ∑ d ∈ (Nat.gcd (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs).divisors,
            ArithmeticFunction.moebius d =
          ∑ d ∈ e.divisors,
            if d ∣ ((h * q - (e : ℤ)) / (s : ℤ)).natAbs ∧ d ∣ q.natAbs then
              ArithmeticFunction.moebius d else 0 := by
        intro q hq
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · intro ⟨⟨hd1, hd2⟩, hne⟩
          have hd_mem := hdvd_e q hq d (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd1 hd2, hne⟩)
          exact ⟨Nat.mem_divisors.mp hd_mem, hd1, hd2⟩
        · intro ⟨⟨_, _⟩, hd⟩
          have hd_ne : Nat.gcd (((h * q - (e : ℤ)) / (s : ℤ)).natAbs) q.natAbs ≠ 0 := by
            intro h0
            have hq0 : q = 0 := by
              have hq_nat : q.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0
              exact Int.natAbs_eq_zero.mp hq_nat
            have hp0 : (h * q - (e : ℤ)) / (s : ℤ) = 0 :=
              Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h0)
            rw [mem_congruenceIntervalFinset] at hq
            have hmul := Int.mul_ediv_cancel' hq.2.2
            have hp0' : (h * 0 - (e : ℤ)) / (s : ℤ) = 0 := by simpa [hq0] using hp0
            rw [hq0, hp0', mul_zero, mul_zero, zero_sub] at hmul
            omega
          exact ⟨hd, hd_ne⟩
      rw [Finset.sum_congr rfl hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_d : ∀ d ∈ e.divisors,
        (Q.filter fun q ↦ d ∣ ((h * q - (e : ℤ)) / (s : ℤ)).natAbs ∧ d ∣ q.natAbs).card =
          (congruenceIntervalFinset h s ((e / d : ℕ) : ℤ) (A / (d : ℝ)) (B / (d : ℝ))).card := by
      intro d hd
      have hd_dvd : d ∣ e := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hd_neZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
      refine Finset.card_bij (fun q _ ↦ q / (d : ℤ))
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun q' hq' ↦ ?_)
      · rw [Finset.mem_filter, mem_congruenceIntervalFinset] at hq
        rcases hq with ⟨⟨hAq, hqB, hdvd_s⟩, hd_p, hd_q⟩
        have hdZ_q : (d : ℤ) ∣ q := Int.natCast_dvd.mpr hd_q
        have hdZ_p : (d : ℤ) ∣ (h * q - (e : ℤ)) / (s : ℤ) := Int.natCast_dvd.mpr hd_p
        rcases hdZ_q with ⟨q', hq'⟩
        rcases hdZ_p with ⟨p', hp'⟩
        have hq_div : q / (d : ℤ) = q' := by rw [hq', Int.mul_ediv_cancel_left q' hd_neZ]
        rw [hq_div, mem_congruenceIntervalFinset]
        have hq_cast : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by exact_mod_cast hq'
        have hd_e : (e : ℤ) = (d : ℤ) * ((e / d : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
        have hrel : (d : ℤ) * (h * q' - ((e / d : ℕ) : ℤ)) = (d : ℤ) * ((s : ℤ) * p') := by
          have hmul := Int.mul_ediv_cancel' hdvd_s
          calc (d : ℤ) * (h * q' - ((e / d : ℕ) : ℤ))
              = h * ((d : ℤ) * q') - (d : ℤ) * ((e / d : ℕ) : ℤ) := by ring
            _ = h * q - (e : ℤ) := by rw [← hq', ← hd_e]
            _ = (s : ℤ) * ((h * q - (e : ℤ)) / (s : ℤ)) := hmul.symm
            _ = (s : ℤ) * ((d : ℤ) * p') := by rw [hp']
            _ = (d : ℤ) * ((s : ℤ) * p') := by ring
        have hrel' : h * q' - ((e / d : ℕ) : ℤ) = (s : ℤ) * p' :=
          mul_left_cancel₀ hd_neZ hrel
        exact ⟨(div_lt_iff₀' hd_posR).mpr (by linarith),
          (lt_div_iff₀' hd_posR).mpr (by linarith), ⟨p', hrel'⟩⟩
      · rw [Finset.mem_filter] at hq₁ hq₂
        rcases Int.natCast_dvd.mpr hq₁.2.2 with ⟨k₁, hk₁⟩
        rcases Int.natCast_dvd.mpr hq₂.2.2 with ⟨k₂, hk₂⟩
        rw [hk₁, hk₂, Int.mul_ediv_cancel_left k₁ hd_neZ,
          Int.mul_ediv_cancel_left k₂ hd_neZ] at heq
        rw [hk₁, hk₂, heq]
      · rw [mem_congruenceIntervalFinset] at hq'
        rcases hq' with ⟨hAq', hq'B, ⟨p', hp'⟩⟩
        set q : ℤ := (d : ℤ) * q'
        have hq_cast : (q : ℝ) = (d : ℝ) * (q' : ℝ) := by push_cast [q]; ring
        have hd_e : (e : ℤ) = (d : ℤ) * ((e / d : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
        have hp_eq : h * q - (e : ℤ) = (s : ℤ) * ((d : ℤ) * p') := by
          calc h * q - (e : ℤ)
              = h * ((d : ℤ) * q') - (d : ℤ) * ((e / d : ℕ) : ℤ) := by rw [← hd_e]
            _ = (d : ℤ) * (h * q' - ((e / d : ℕ) : ℤ)) := by ring
            _ = (d : ℤ) * ((s : ℤ) * p') := by rw [hp']
            _ = (s : ℤ) * ((d : ℤ) * p') := by ring
        have hdvd_s : (s : ℤ) ∣ (h * q - (e : ℤ)) := ⟨(d : ℤ) * p', hp_eq⟩
        have hdiv_p : (h * q - (e : ℤ)) / (s : ℤ) = (d : ℤ) * p' := by
          rw [hp_eq, Int.mul_ediv_cancel_left _ hs0]
        refine ⟨q, Finset.mem_filter.mpr ⟨mem_congruenceIntervalFinset.mpr
          ⟨(div_lt_iff₀' hd_posR).mp hAq' |>.trans_eq hq_cast.symm,
            hq_cast.symm ▸ (lt_div_iff₀' hd_posR).mp hq'B, hdvd_s⟩,
          Int.natCast_dvd.mp ⟨p', hdiv_p⟩, Int.natCast_dvd.mp ⟨q', rfl⟩⟩, ?_⟩
        dsimp [q]
        exact Int.mul_ediv_cancel_left q' hd_neZ
    have hreal := congrArg (Int.cast : ℤ → ℝ) hswap
    push_cast at hreal
    rw [hreal]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hcard_d d hd]
  have hmain : ((e.totient : ℝ) / (e : ℝ)) * ((B - A) / (s : ℝ)) =
      ∑ d ∈ e.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((B / (d : ℝ) - A / (d : ℝ)) / (s : ℝ)) := by
    rw [← Nat.sum_divisors_moebius_div_self e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hmob_sum, hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ d ∈ e.divisors,
        ((ArithmeticFunction.moebius d : ℝ) *
          ((congruenceIntervalFinset h s ((e / d : ℕ) : ℤ) (A / (d : ℝ)) (B / (d : ℝ))).card : ℝ) -
        (ArithmeticFunction.moebius d : ℝ) * ((B / (d : ℝ) - A / (d : ℝ)) / (s : ℝ)))|
      ≤ ∑ d ∈ e.divisors,
          |(ArithmeticFunction.moebius d : ℝ) *
            ((congruenceIntervalFinset h s ((e / d : ℕ) : ℤ)
              (A / (d : ℝ)) (B / (d : ℝ))).card : ℝ) -
          (ArithmeticFunction.moebius d : ℝ) * ((B / (d : ℝ) - A / (d : ℝ)) / (s : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ e.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
        have hABd : A / (d : ℝ) < B / (d : ℝ) := div_lt_div_of_pos_right hAB hd_posR
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have herr := abs_card_congruenceIntervalFinset_sub_le hs hcop ((e / d : ℕ) : ℤ) hABd
        rw [← mul_sub, abs_mul]
        calc
          |(ArithmeticFunction.moebius d : ℝ)| *
              |((congruenceIntervalFinset h s ((e / d : ℕ) : ℤ) (A / (d : ℝ)) (B / (d : ℝ))).card :
                  ℝ) - (B / (d : ℝ) - A / (d : ℝ)) / (s : ℝ)|
            ≤ 1 * 1 := mul_le_mul hmu herr (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    _ = (e.divisors.card : ℝ) := by simp

/-- Sign-flipped primitive progression estimate (for $s p - h q = e$): for $(h, s) = 1$ with
$s \ge 1$, $e \ge 1$, and real $A < B$, the count of $q \in (A, B)$ solving $s p - h q = e$ with
$(p, q) = 1$ equals $\frac{\varphi(e)}{e} \frac{B - A}{s}$ up to an error bounded by $\tau(e)$. -/
theorem abs_card_primitiveProgFinset_neg_sub_le {h : ℤ} {s e : ℕ} (hs : 0 < s) (he : 0 < e)
    (hcop : Nat.Coprime h.natAbs s) {A B : ℝ} (hAB : A < B) :
    |((primitiveProgFinset (-h) s e A B).card : ℝ) -
        ((e.totient : ℝ) / (e : ℝ)) * ((B - A) / (s : ℝ))| ≤ (e.divisors.card : ℝ) :=
  abs_card_primitiveProgFinset_sub_le hs he (by simpa [Int.natAbs_neg] using hcop) hAB

/-! ### Uniform Farey Count -/

/-- Uniform Farey count on open intervals: for every $n \ge 1$ and all $0 \le u \le v \le 1$,
$\bigl|\#(\mathcal{F}_n \cap (u, v)) - \frac{3}{\pi^2}(v - u)n^2\bigr| \le$
$6 n (\log n + 1) + 4 n + 1$. -/
theorem abs_card_fareyFinset_Ioo_sub_le {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    |(((Rat.fareyFinset n).filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) < v).card : ℝ) -
        3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2| ≤
      6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 1 := by
  classical
  have hpoint : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |(Rat.fareyCount n x : ℝ) - 3 / Real.pi ^ 2 * x * (n : ℝ) ^ 2| ≤
        3 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 2 * (n : ℝ) := by
    intro x hx0 hx1
    have hdisc := Rat.abs_fareyDiscrepancy_le_log hn hx0 hx1
    rw [Rat.fareyDiscrepancy_def] at hdisc
    have htot := Nat.abs_sum_totient_Ioc_sub_le hn le_rfl zero_le_one le_rfl
    simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add, one_pow, zero_pow (by decide : 2 ≠ 0),
      sub_zero, mul_one] at htot
    rw [← Nat.cast_sum, ← Rat.fareyCount_one n] at htot
    have hsplit : (Rat.fareyCount n x : ℝ) - 3 / Real.pi ^ 2 * x * (n : ℝ) ^ 2 =
        ((Rat.fareyCount n x : ℝ) - x * (Rat.fareyCount n 1 : ℝ)) +
          x * ((Rat.fareyCount n 1 : ℝ) - 3 / Real.pi ^ 2 * (n : ℝ) ^ 2) := by
      ring
    rw [hsplit]
    calc
      |((Rat.fareyCount n x : ℝ) - x * (Rat.fareyCount n 1 : ℝ)) +
          x * ((Rat.fareyCount n 1 : ℝ) - 3 / Real.pi ^ 2 * (n : ℝ) ^ 2)|
        ≤ |(Rat.fareyCount n x : ℝ) - x * (Rat.fareyCount n 1 : ℝ)| +
            |x * ((Rat.fareyCount n 1 : ℝ) - 3 / Real.pi ^ 2 * (n : ℝ) ^ 2)| :=
          abs_add_le _ _
      _ = |(Rat.fareyCount n x : ℝ) - x * (Rat.fareyCount n 1 : ℝ)| +
            x * |(Rat.fareyCount n 1 : ℝ) - 3 / Real.pi ^ 2 * (n : ℝ) ^ 2| := by
          rw [abs_mul, abs_of_nonneg hx0]
      _ ≤ (n : ℝ) * (Real.log (n : ℝ) + 1) +
            1 * ((n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2)) := by
          gcongr
      _ = 3 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 2 * (n : ℝ) := by ring
  let F := Rat.fareyFinset n
  let IocSet := F.filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) ≤ v
  let IooSet := F.filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) < v
  let EqV := F.filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) = v
  have hIoc_eq : IocSet.card + Rat.fareyCount n u = Rat.fareyCount n v := by
    rw [Rat.fareyCount_def, Rat.fareyCount_def]
    let A := F.filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ u
    let B := F.filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ v
    have hdisj : Disjoint IocSet A := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [IocSet, A, Finset.mem_filter] at hr1 hr2
      linarith
    have hunion : IocSet ∪ A = B := by
      ext r
      simp only [IocSet, A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hr, hur, hrv⟩ | ⟨hr, hr0, hru⟩)
        · have hr0 : 0 < r := Rat.cast_pos (K := ℝ).mp (lt_of_le_of_lt hu0 hur)
          exact ⟨hr, hr0, hrv⟩
        · exact ⟨hr, hr0, hru.trans huv⟩
      · rintro ⟨hr, hr0, hrv⟩
        rcases le_or_gt (r : ℝ) u with hru | hur
        · exact Or.inr ⟨hr, hr0, hru⟩
        · exact Or.inl ⟨hr, hur, hrv⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hIoo_eq : IooSet.card + EqV.card = IocSet.card := by
    have hdisj : Disjoint IooSet EqV := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [IooSet, EqV, Finset.mem_filter] at hr1 hr2
      linarith
    have hunion : IooSet ∪ EqV = IocSet := by
      ext r
      simp only [IooSet, EqV, IocSet, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hr, hur, hrv⟩ | ⟨hr, hur, hrv⟩)
        · exact ⟨hr, hur, hrv.le⟩
        · exact ⟨hr, hur, hrv.le⟩
      · rintro ⟨hr, hur, hrv⟩
        rcases lt_or_eq_of_le hrv with hlt | heq
        · exact Or.inl ⟨hr, hur, hlt⟩
        · exact Or.inr ⟨hr, hur, heq⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hEqV_le : EqV.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h1 r₂ h2 ↦
    Rat.cast_injective ((Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm)
  have hdiff : (IooSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2 =
      ((Rat.fareyCount n v : ℝ) - 3 / Real.pi ^ 2 * v * (n : ℝ) ^ 2) -
        ((Rat.fareyCount n u : ℝ) - 3 / Real.pi ^ 2 * u * (n : ℝ) ^ 2) - (EqV.card : ℝ) := by
    have h1 : (IocSet.card : ℝ) + (Rat.fareyCount n u : ℝ) = (Rat.fareyCount n v : ℝ) := by
      exact_mod_cast hIoc_eq
    have h2 : (IooSet.card : ℝ) + (EqV.card : ℝ) = (IocSet.card : ℝ) := by
      exact_mod_cast hIoo_eq
    linarith
  rw [show ((F.filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) < v).card : ℝ) = (IooSet.card : ℝ) from rfl,
    hdiff]
  have hv_err := hpoint v (hu0.trans huv) hv1
  have hu_err := hpoint u hu0 (huv.trans hv1)
  have hEqV_R : |(EqV.card : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hEqV_le
  calc
    |((Rat.fareyCount n v : ℝ) - 3 / Real.pi ^ 2 * v * (n : ℝ) ^ 2) -
        ((Rat.fareyCount n u : ℝ) - 3 / Real.pi ^ 2 * u * (n : ℝ) ^ 2) - (EqV.card : ℝ)|
      ≤ |((Rat.fareyCount n v : ℝ) - 3 / Real.pi ^ 2 * v * (n : ℝ) ^ 2) -
          ((Rat.fareyCount n u : ℝ) - 3 / Real.pi ^ 2 * u * (n : ℝ) ^ 2)| + |(EqV.card : ℝ)| :=
        abs_sub _ _
    _ ≤ (|(Rat.fareyCount n v : ℝ) - 3 / Real.pi ^ 2 * v * (n : ℝ) ^ 2| +
          |(Rat.fareyCount n u : ℝ) - 3 / Real.pi ^ 2 * u * (n : ℝ) ^ 2|) + |(EqV.card : ℝ)| := by
        gcongr
        exact abs_sub _ _
    _ ≤ (3 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 2 * (n : ℝ)) +
          (3 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 2 * (n : ℝ)) + 1 := by
        gcongr
    _ = 6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 1 := by ring

/-- Endpoint-independent uniform Farey count for any interval $J \subseteq [0, 1]$ with
$(u, v) \subseteq J \subseteq [u, v]$. -/
theorem abs_card_fareyFinset_interval_sub_le {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) {J : Set ℝ}
    (hsub : Set.Ioo u v ⊆ J) (hsup : J ⊆ Set.Icc u v) :
    |((Rat.fareySlice n J).card : ℝ) -
        3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2| ≤
      6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 3 := by
  classical
  let F := Rat.fareyFinset n
  let IooSet := F.filter fun r : ℚ ↦ u < (r : ℝ) ∧ (r : ℝ) < v
  let JSet := Rat.fareySlice n J
  let Bdry := F.filter fun r : ℚ ↦ (r : ℝ) = u ∨ (r : ℝ) = v
  have hsub_fin : IooSet ⊆ JSet := fun r hr ↦ by
    simp only [IooSet, Finset.mem_filter] at hr
    exact Rat.mem_fareySlice.mpr ⟨hr.1, hsub hr.2⟩
  have hsup_fin : JSet ⊆ IooSet ∪ Bdry := fun r hr ↦ by
    rcases Rat.mem_fareySlice.mp hr with ⟨hrF, hrJ⟩
    simp only [IooSet, Bdry, Finset.mem_union, Finset.mem_filter]
    rcases hsup hrJ with ⟨hur, hrv⟩
    rcases lt_or_eq_of_le hur with hu_lt | hu_eq
    · rcases lt_or_eq_of_le hrv with hv_lt | hv_eq
      · exact Or.inl ⟨hrF, hu_lt, hv_lt⟩
      · exact Or.inr ⟨hrF, Or.inr hv_eq⟩
    · exact Or.inr ⟨hrF, Or.inl hu_eq.symm⟩
  have hBdry_le : Bdry.card ≤ 2 := by
    have hsplit : Bdry =
        (F.filter fun r : ℚ ↦ (r : ℝ) = u) ∪ (F.filter fun r : ℚ ↦ (r : ℝ) = v) := by
      ext r
      simp [Bdry, Finset.mem_union, Finset.mem_filter, and_or_left]
    rw [hsplit]
    have h1 : (F.filter fun r : ℚ ↦ (r : ℝ) = u).card ≤ 1 :=
      Finset.card_le_one.mpr fun r₁ h1 r₂ h2 ↦
        Rat.cast_injective ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have h2 : (F.filter fun r : ℚ ↦ (r : ℝ) = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun r₁ h1 r₂ h2 ↦
        Rat.cast_injective ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hcard_le1 : IooSet.card ≤ JSet.card := Finset.card_le_card hsub_fin
  have hcard_le2 : JSet.card ≤ IooSet.card + 2 :=
    (Finset.card_le_card hsup_fin).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hBdry_le _))
  have hdiff_abs : |(JSet.card : ℝ) - (IooSet.card : ℝ)| ≤ 2 := by
    rw [abs_le]
    have h1 : (IooSet.card : ℝ) ≤ (JSet.card : ℝ) := by exact_mod_cast hcard_le1
    have h2 : (JSet.card : ℝ) ≤ (IooSet.card : ℝ) + 2 := by exact_mod_cast hcard_le2
    constructor <;> linarith
  have hIoo := abs_card_fareyFinset_Ioo_sub_le hn hu0 huv hv1
  have htri : (JSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2 =
      ((JSet.card : ℝ) - (IooSet.card : ℝ)) +
        ((IooSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2) := by
    ring
  change |(JSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2| ≤ _
  rw [htri]
  calc
    |((JSet.card : ℝ) - (IooSet.card : ℝ)) +
        ((IooSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2)|
      ≤ |(JSet.card : ℝ) - (IooSet.card : ℝ)| +
          |(IooSet.card : ℝ) - 3 / Real.pi ^ 2 * (v - u) * (n : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ 2 + (6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 1) := by gcongr
    _ = 6 * (n : ℝ) * (Real.log (n : ℝ) + 1) + 4 * (n : ℝ) + 3 := by ring

/-! ### Farey Gaps -/

/-- Farey gap identities: if `r < r'` are consecutive in `Rat.fareyFinset Q`, then
`r'.num * r.den - r.num * r'.den = 1`, `Q < r.den + r'.den`, and
`r' - r = 1 / (r.den * r'.den)`. -/
theorem farey_gap_identities {Q : ℕ} {r r' : ℚ} (h : Rat.IsConsecutiveFarey Q r r') :
    r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 ∧
      Q < r.den + r'.den ∧
      r' - r = 1 / ((r.den : ℚ) * (r'.den : ℚ)) :=
  ⟨by simpa [Int.areFareyNeighbors_iff] using h.areFareyNeighbors_reducedPair,
    h.lt_add_den,
    h.sub_eq_inv_mul_den⟩

/-- Enclosing Farey gap: if `Q ≥ 1` and `(α, β) ⊆ (0, 1)` contains no element of
`Rat.fareyFinset Q`, then there is a consecutive Farey pair `r₀ < r₁` of order `Q` with
`r₀ ≤ α` and `β ≤ r₁`. -/
theorem exists_isConsecutiveFarey_enclosing {Q : ℕ} (hQ : 1 ≤ Q) {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β ≤ 1)
    (hnone : ∀ r ∈ Rat.fareyFinset Q, ¬ (α < (r : ℝ) ∧ (r : ℝ) < β)) :
    ∃ r₀ r₁ : ℚ, Rat.IsConsecutiveFarey Q r₀ r₁ ∧ (r₀ : ℝ) ≤ α ∧ β ≤ (r₁ : ℝ) := by
  let S := (Rat.fareyFinset Q).filter fun r : ℚ ↦ (r : ℝ) ≤ α
  have hS_ne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Rat.zero_mem_fareyFinset hQ, by simp [hα0.le]⟩⟩
  set r₀ := S.max' hS_ne
  have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hS_ne
  have hr₀_fin : r₀ ∈ Rat.fareyFinset Q := (Finset.mem_filter.mp hr₀_mem).1
  have hr₀_le : (r₀ : ℝ) ≤ α := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_lt1 : r₀ < 1 := by exact_mod_cast hr₀_le.trans_lt (hαβ.trans_le hβ1)
  have hr₀_half : r₀ ∈ Rat.fareyHalfOpenFinset Q :=
    Rat.mem_fareyHalfOpenFinset.mpr
      ⟨⟨(Rat.mem_fareyFinset.mp hr₀_fin).1.1, hr₀_lt1⟩, (Rat.mem_fareyFinset.mp hr₀_fin).2⟩
  set r₁ := Rat.fareySucc Q r₀
  have hcons : Rat.IsConsecutiveFarey Q r₀ r₁ := Rat.isConsecutiveFarey_fareySucc hr₀_half
  have hr₁_ge : β ≤ (r₁ : ℝ) := by
    by_contra! hr₁_lt
    rcases le_or_gt (r₁ : ℝ) α with hr₁_le | hr₁_gt
    · have hr₁_S : r₁ ∈ S := Finset.mem_filter.mpr ⟨hcons.right_mem, hr₁_le⟩
      exact not_lt_of_ge (Finset.le_max' S r₁ hr₁_S) hcons.lt
    · exact hnone r₁ hcons.right_mem ⟨hr₁_gt, hr₁_lt⟩
  exact ⟨r₀, r₁, hcons, hr₀_le, hr₁_ge⟩

/-! ### Divisor-Sum Bound -/

/-- Divisor-sum bound: for every real $X \ge 1$,
$\sum_{1 \le e < X} \tau(e) \le X (\log X + 1)$. -/
theorem sum_card_divisors_Ico_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ e ∈ Finset.Ico 1 ⌈X⌉₊, (e.divisors.card : ℝ) ≤ X * (Real.log X + 1) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hceil_pos : 1 ≤ ⌈X⌉₊ := Nat.one_le_ceil_iff.mpr hX_pos
  set N : ℕ := ⌈X⌉₊ - 1
  have hIco : Finset.Ico 1 ⌈X⌉₊ = Finset.Icc 1 N := by
    ext e
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco]
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · rw [hN0]
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
    have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
    positivity
  · have hNX : (N : ℝ) < X := Nat.lt_ceil.mp (by omega)
    have hsum_nat : ∑ e ∈ Finset.Icc 1 N, e.divisors.card = ∑ d ∈ Finset.Icc 1 N, N / d := by
      have hdiv : ∀ e ∈ Finset.Icc 1 N,
          e.divisors.card = ∑ d ∈ Finset.Icc 1 N, if d ∣ e then 1 else 0 := by
        intro e he
        have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
        have heN : e ≤ N := (Finset.mem_Icc.mp he).2
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, by omega⟩),
          (Nat.le_of_dvd (by omega) hd).trans heN⟩, hd⟩, fun ⟨_, hd⟩ ↦ ⟨hd, by omega⟩⟩
      calc
        ∑ e ∈ Finset.Icc 1 N, e.divisors.card
          = ∑ e ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ e then 1 else 0 :=
            Finset.sum_congr rfl hdiv
        _ = ∑ d ∈ Finset.Icc 1 N, ∑ e ∈ Finset.Icc 1 N, if d ∣ e then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ d ∈ Finset.Icc 1 N, N / d := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hset : (Finset.Icc 1 N).filter (fun e ↦ d ∣ e) =
                (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
              constructor
              · rintro ⟨⟨he1, heN⟩, k, rfl⟩
                refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, rfl⟩
                by_contra! hk0
                have hk_eq : k = 0 := by omega
                subst hk_eq
                omega
              · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
                have hdk : d * k ≤ N := by
                  rw [mul_comm]
                  exact (Nat.le_div_iff_mul_le hd1).mp hkN
                exact ⟨⟨Nat.mul_pos hd1 hk1, hdk⟩, dvd_mul_right d k⟩
            rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
              Nat.card_Icc, Nat.add_sub_cancel]
    have hsum_real : ∑ e ∈ Finset.Icc 1 N, (e.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    calc
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          exact Nat.cast_div_le
      _ ≤ ∑ d ∈ Finset.Icc 1 N, X * (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hNX.le hd_pos.le
      _ = X * (harmonic N : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ X * (Real.log (N : ℝ) + 1) := by
          have hh : (harmonic N : ℝ) ≤ Real.log (N : ℝ) + 1 := by
            linarith [harmonic_le_one_add_log N]
          exact mul_le_mul_of_nonneg_left hh hX_pos.le
      _ ≤ X * (Real.log X + 1) := by
          have hlog_le : Real.log (N : ℝ) ≤ Real.log X :=
            Real.log_le_log (Nat.cast_pos.mpr hN_pos) hNX.le
          gcongr

end Papers.arxiv_2607_23302
