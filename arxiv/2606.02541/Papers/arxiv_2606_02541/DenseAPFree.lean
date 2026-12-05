module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02541.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense AP-Free Sets, Extremal Density `δ_k(N)`, and Color Augmentation

Section 2.0 preliminaries from Jacob Fox and Zach Hunter,
*Three-color van der Waerden numbers grow super-exponentially* (`arXiv:2606.02541`),
formalized under standard Lean axioms:

1. **Erdős–Turán base-`p` construction**: `erTurSet`, `erTurSet_isKAPFree`,
   `card_erTurSet_inter_range`, and `card_erTurSet_inter_range_ge`.
2. **Extremal AP-free sizes and cyclic prime-product sets**: `maxAPFreeCard` (`r_k(N)`),
   `le_maxAPFreeCard_of_prime_pow`, `exists_zmod_kapFree_prime_pow`, and
   `exists_zmod_kapFree_prime_prod`.
3. **Monotone density `δ_k(N)` and color augmentation**: `apFreeDensity`,
   `le_apFreeDensity_of_le_div_two_pow`, `exists_disjoint_kapFree_union_dense`,
   `exists_union_kapFree_dense`, and `exists_coloring_add_colors`.

## Main declarations

- `erTurSet`, `erTurSet_isKAPFree`, `card_erTurSet_inter_range`, `card_erTurSet_inter_range_ge`
- `maxAPFreeCard`, `le_maxAPFreeCard_of_prime_pow`, `exists_zmod_kapFree_prime_pow`,
  `exists_zmod_kapFree_prime_prod`
- `apFreeDensity`, `le_apFreeDensity_of_le_div_two_pow`, `isKAPFree_zmod_of_Ico`,
  `exists_disjoint_kapFree_union_dense`, `exists_union_kapFree_dense`, `exists_coloring_add_colors`

## Source correspondence

- `main_5_.tex`, Section 2 (`\label{sec:dense}`, L284–336):
  - `\label{szemcor}`: `le_maxAPFreeCard_of_prime_pow`
  - Unlabelled prime-product cyclic lemma (L296–301): `exists_zmod_kapFree_prime_prod`
  - `\label{generaldeltakbound}`: `le_apFreeDensity_of_le_div_two_pow`
  - `\label{lemmatwosets0}`: `exists_disjoint_kapFree_union_dense`
  - `\label{coruniondense0}`: `exists_union_kapFree_dense`
  - `\label{addscolors general}`: `exists_coloring_add_colors`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

/-! ### Dense `k`-AP-free sets, extremal density `δ_k(N)`, and adding colors -/

section DenseAPFreeSets

/-- The Erdős–Turán set `T_p` of nonnegative integers with no digit `p - 1` in base `p`. -/
def erTurSet (p : ℕ) : Set ℕ := {x : ℕ | ∀ j : ℕ, (x / p ^ j) % p ≠ p - 1}

/-- Definitional formula for `erTurSet`. -/
theorem erTurSet_def (p : ℕ) : erTurSet p = {x : ℕ | ∀ j : ℕ, (x / p ^ j) % p ≠ p - 1} := rfl

/-- Membership characterization for `erTurSet`. -/
@[simp, grind =] theorem erTurSet_mem_iff {p x : ℕ} :
    x ∈ erTurSet p ↔ ∀ j : ℕ, (x / p ^ j) % p ≠ p - 1 := Iff.rfl

/-- Bounded decidable characterization of membership in `erTurSet p`. -/
theorem erTurSet_mem_iff_bounded {p x : ℕ} :
    x ∈ erTurSet p ↔ 2 ≤ p ∧ ∀ j ∈ Finset.range x, (x / p ^ j) % p ≠ p - 1 := by
  refine ⟨fun h ↦ ⟨?_, fun j _ ↦ h j⟩, fun ⟨hp, h⟩ j ↦ ?_⟩
  · by_contra hp2; rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · exact absurd (h 1) (by simp)
    · exact absurd (Nat.mod_one x) (by simpa using h 0)
  · by_cases hjx : j < x
    · exact h j (Finset.mem_range.mpr hjx)
    · have hpow : x < p ^ j := lt_of_lt_of_le Nat.lt_two_pow_self
        (le_trans (Nat.pow_le_pow_left hp x)
          (Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : x ≤ j)))
      rw [Nat.div_eq_of_lt hpow, Nat.zero_mod]; omega

instance instDecidablePredMemErTurSet (p : ℕ) : DecidablePred (· ∈ erTurSet p) :=
  fun _ ↦ decidable_of_iff' _ erTurSet_mem_iff_bounded

private lemma dvd_pow_of_forall_digit_zero {p d : ℕ} (hp : 2 ≤ p) :
    ∀ m : ℕ, (∀ i < m, (d / p ^ i) % p = 0) → p ^ m ∣ d := by
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; obtain ⟨q, hq⟩ := ih (fun i hi ↦ hm i (Nat.lt_succ_of_lt hi))
    have hqm : q % p = 0 := by
      have := hm m (Nat.lt_succ_self m)
      rwa [hq, Nat.mul_div_cancel_left q (pow_pos (by omega) m)] at this
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hqm; exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩

private lemma exists_least_nonzero_digit {p d : ℕ} (hp : 2 ≤ p) (hd : d ≠ 0) :
    ∃ i : ℕ, p ^ i ∣ d ∧ (d / p ^ i) % p ≠ 0 := by
  have hex : ∃ i : ℕ, (d / p ^ i) % p ≠ 0 := by
    by_contra h0; push Not at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (dvd_pow_of_forall_digit_zero hp d fun i _ ↦ h0 i)
    have := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp d); omega
  classical
  let i := Nat.find hex
  refine ⟨i, dvd_pow_of_forall_digit_zero hp i (fun m hm ↦ ?_), Nat.find_spec hex⟩
  by_contra hne; exact Nat.find_min hex hm hne

private lemma exists_digit_mul_add_eq_sub_one {p : ℕ} (hp : p.Prime)
    (a q : ℕ) (hq : q % p ≠ 0) : ∃ j : Fin p, (a + j.1 * q) % p = p - 1 := by
  let f : Fin p → Fin p := fun j ↦ ⟨(a + j.1 * q) % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    suffices hlt : ∀ j₁ j₂ : Fin p, j₁.1 < j₂.1 → f j₁ ≠ f j₂ by
      intro j₁ j₂ heq; rcases lt_trichotomy j₁.1 j₂.1 with h | h | h
      · exact absurd heq (hlt j₁ j₂ h)
      · exact Fin.ext h
      · exact absurd heq.symm (hlt j₂ j₁ h)
    intro j₁ j₂ h12 heq
    have hmod : (a + j₁.1 * q) ≡ (a + j₂.1 * q) [MOD p] := by
      simpa [Nat.ModEq, f] using congrArg Fin.val heq
    have hdvd_z : (p : ℤ) ∣ ((j₂.1 - j₁.1 : ℕ) : ℤ) * (q : ℤ) := by
      have hz := (Nat.modEq_iff_dvd).mp hmod
      have hsub : ((a + j₂.1 * q : ℕ) : ℤ) - ((a + j₁.1 * q : ℕ) : ℤ) =
          ((j₂.1 - j₁.1 : ℕ) : ℤ) * (q : ℤ) := by
        have : j₁.1 ≤ j₂.1 := h12.le; push_cast [this]; ring
      rwa [hsub] at hz
    have hpdvd := (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hdvd_z)).resolve_right
      (fun h ↦ hq (Nat.mod_eq_zero_of_dvd h))
    have hle := Nat.le_of_dvd (by omega) hpdvd; omega
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj ⟨p - 1, Nat.sub_lt hp.pos one_pos⟩
  exact ⟨j, congrArg Fin.val hj⟩

/-- For any prime `p`, the Erdős–Turán set `erTurSet p` is `p`-AP-free. -/
theorem erTurSet_isKAPFree {p : ℕ} (hp : p.Prime) : IsKAPFree p (erTurSet p) := by
  intro a d hd
  obtain ⟨i, ⟨q, hq⟩, hi_nz⟩ := exists_least_nonzero_digit hp.two_le hd
  have hq_nz : q % p ≠ 0 := by rwa [hq, Nat.mul_div_cancel_left q (pow_pos hp.pos i)] at hi_nz
  obtain ⟨j, hj⟩ := exists_digit_mul_add_eq_sub_one hp (a / p ^ i) q hq_nz
  refine ⟨j, fun hm ↦ ?_⟩
  have hdiv : (a + j.1 * d) / p ^ i = a / p ^ i + j.1 * q := by
    rw [show j.1 * d = (j.1 * q) * p ^ i by rw [hq]; ring,
      Nat.add_mul_div_right _ _ (pow_pos hp.pos i)]
  have hdigit : ((a + j.1 * d) / p ^ i) % p ≠ p - 1 := by simpa [nsmul_eq_mul] using hm i
  rw [hdiv, hj] at hdigit; exact hdigit rfl

private lemma erTurSet_add_mul_iff {p r q : ℕ} (hp : 2 ≤ p) (hr : r < p) :
    r + p * q ∈ erTurSet p ↔ r ≠ p - 1 ∧ q ∈ erTurSet p := by
  have hdiv_step (j : ℕ) : (r + p * q) / p ^ (j + 1) = q / p ^ j := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, add_comm, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hr, add_zero]
  refine ⟨fun h ↦ ⟨?_, fun j ↦ by rw [← hdiv_step]; exact h (j + 1)⟩, fun ⟨hr', hq⟩ j ↦ ?_⟩
  · have h0 := h 0; simp only [pow_zero, Nat.div_one] at h0
    rwa [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at h0
  · cases j with
    | zero => simpa [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr] using hr'
    | succ j => rw [hdiv_step]; exact hq j

private lemma div_pow_mul_pow_add_mod {p t d y j : ℕ} (hp : 2 ≤ p) (hy : y < p ^ t) :
    ((d * p ^ t + y) / p ^ j) % p =
      if j < t then (y / p ^ j) % p else (d / p ^ (j - t)) % p := by
  split_ifs with hjt
  · have ht_split : p ^ t = (p * p ^ (t - 1 - j)) * p ^ j := by
      conv_lhs => rw [show t = 1 + (t - 1 - j) + j by omega]; rw [pow_add, pow_add, pow_one]
    have hmul : d * p ^ t + y = (d * p ^ (t - 1 - j)) * p * p ^ j + y := by rw [ht_split]; ring
    rw [hmul, add_comm ((d * p ^ (t - 1 - j)) * p * p ^ j) y,
      Nat.add_mul_div_right _ _ (pow_pos (by omega) j), add_comm,
      show d * p ^ (t - 1 - j) * p = p * (d * p ^ (t - 1 - j)) by ring, Nat.mul_add_mod]
  · have hj_split : p ^ j = p ^ t * p ^ (j - t) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hj_split, ← Nat.div_div_eq_div_mul, mul_comm d (p ^ t),
      Nat.mul_add_div (pow_pos (by omega) t), Nat.div_eq_of_lt hy, add_zero]

private lemma erTurSet_mul_pow_add_iff {p t d y : ℕ} (hp : 2 ≤ p) (hy : y < p ^ t) :
    d * p ^ t + y ∈ erTurSet p ↔ d ∈ erTurSet p ∧ y ∈ erTurSet p := by
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hd, hy'⟩ j ↦ ?_⟩
  · have hjt := h (j + t)
    rwa [div_pow_mul_pow_add_mod hp hy, ite_eq_right (by omega), Nat.add_sub_cancel] at hjt
  · by_cases hjt : j < t
    · have hj := h j; rwa [div_pow_mul_pow_add_mod hp hy, ite_eq_left hjt] at hj
    · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hy
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hjt))), Nat.zero_mod]; omega
  · rw [div_pow_mul_pow_add_mod hp hy]; split_ifs; exacts [hy' j, hd (j - t)]

/-- Exact count of `erTurSet p ∩ [0, p ^ t)`: `((range (p ^ t)).filter (· ∈ erTurSet p)).card
= (p - 1) ^ t` for `2 ≤ p`. -/
theorem card_erTurSet_inter_range {p t : ℕ} (hp : 2 ≤ p) :
    ((Finset.range (p ^ t)).filter (· ∈ erTurSet p)).card = (p - 1) ^ t := by
  induction t with
  | zero =>
    have h0 : 0 ∈ erTurSet p := fun j ↦ by rw [Nat.zero_div, Nat.zero_mod]; omega
    rw [pow_zero, Finset.range_one, Finset.filter_singleton]; split_ifs; simp
  | succ t ih =>
    let S := Finset.range (p - 1) ×ˢ ((Finset.range (p ^ t)).filter (· ∈ erTurSet p))
    let f : ℕ × ℕ → ℕ := fun rq ↦ rq.1 + p * rq.2
    have himg : S.image f = (Finset.range (p ^ (t + 1))).filter (· ∈ erTurSet p) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter, S, f]
      constructor
      · rintro ⟨⟨r, q⟩, ⟨hr, hqt, hq⟩, rfl⟩
        have hlt : r + p * q < p ^ (t + 1) :=
          calc r + p * q < p + p * q := Nat.add_lt_add_right (by omega) _
            _ = p * (q + 1) := by ring
            _ ≤ p * p ^ t := Nat.mul_le_mul_left p hqt
            _ = p ^ (t + 1) := (pow_succ' _ _).symm
        exact ⟨hlt, (erTurSet_add_mul_iff hp (by omega)).mpr ⟨by omega, hq⟩⟩
      · rintro ⟨hx, hxT⟩
        have hmod := Nat.mod_lt x (by omega : 0 < p)
        have hsplit := (erTurSet_add_mul_iff hp hmod).mp (by rwa [Nat.mod_add_div x p])
        refine ⟨(x % p, x / p), ⟨by omega, ?_, hsplit.2⟩, Nat.mod_add_div x p⟩
        rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hx
    have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
      rintro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ heq
      have h1 : r₁ < p := by have := Finset.mem_range.mp (Finset.mem_product.mp h₁).1; omega
      have h2 : r₂ < p := by have := Finset.mem_range.mp (Finset.mem_product.mp h₂).1; omega
      have hdiv := congrArg (· / p) heq; dsimp only [f] at hdiv heq
      rw [add_comm r₁, add_comm r₂, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] at hdiv
      have hq : q₁ = q₂ := by omega
      subst hq; exact Prod.ext (by omega) rfl
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, ih,
      pow_succ']

private lemma lt_sub_one_mem_erTurSet {p d : ℕ} (hp : 2 ≤ p) (hd : d < p - 1) : d ∈ erTurSet p := by
  intro j; cases j with
  | zero => rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]; omega
  | succ j =>
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.succ_ne_zero j) p)),
      Nat.zero_mod]; omega

private lemma card_erTurSet_inter_range_mul_pow {p t d : ℕ} (hp : 2 ≤ p) (hd : d ≤ p - 1) :
    ((Finset.range (d * p ^ t)).filter (· ∈ erTurSet p)).card = d * (p - 1) ^ t := by
  let S := Finset.range d ×ˢ ((Finset.range (p ^ t)).filter (· ∈ erTurSet p))
  let f : ℕ × ℕ → ℕ := fun ay ↦ ay.1 * p ^ t + ay.2
  have hpt_pos : 0 < p ^ t := pow_pos (by omega) t
  have himg : S.image f = (Finset.range (d * p ^ t)).filter (· ∈ erTurSet p) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_filter, S, f]
    constructor
    · rintro ⟨⟨a, y⟩, ⟨ha, hy, hyT⟩, rfl⟩
      have hlt : a * p ^ t + y < d * p ^ t :=
        calc a * p ^ t + y < a * p ^ t + p ^ t := Nat.add_lt_add_left hy _
          _ = (a + 1) * p ^ t := (Nat.succ_mul a _).symm
          _ ≤ d * p ^ t := Nat.mul_le_mul_right _ ha
      exact ⟨hlt, (erTurSet_mul_pow_add_iff hp hy).mpr ⟨lt_sub_one_mem_erTurSet hp (by omega), hyT⟩⟩
    · rintro ⟨hx, hxT⟩
      have hdiv_lt := (Nat.div_lt_iff_lt_mul hpt_pos).mpr hx; have hmod_lt := Nat.mod_lt x hpt_pos
      have heq := Nat.div_add_mod x (p ^ t); rw [mul_comm] at heq
      exact ⟨(x / p ^ t, x % p ^ t), ⟨hdiv_lt, hmod_lt,
        ((erTurSet_mul_pow_add_iff hp hmod_lt).mp (heq.symm ▸ hxT)).2⟩, heq⟩
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, y₁⟩ h₁ ⟨a₂, y₂⟩ h₂ heq
    have hy₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₁).2).1
    have hy₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h₂).2).1
    have hdiv := congrArg (· / p ^ t) heq; dsimp only [f] at hdiv heq
    rw [mul_comm a₁, mul_comm a₂, Nat.mul_add_div hpt_pos, Nat.mul_add_div hpt_pos,
      Nat.div_eq_of_lt hy₁, Nat.div_eq_of_lt hy₂] at hdiv
    have ha : a₁ = a₂ := by omega
    subst ha; exact Prod.ext rfl (by omega)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    card_erTurSet_inter_range hp]

/-- Lower bound for `|erTurSet p ∩ [0, N)|` when `N ≤ p ^ t`. -/
theorem card_erTurSet_inter_range_ge {p : ℕ} (hp : 2 ≤ p) :
    ∀ {t N : ℕ}, N ≤ p ^ t →
      (1 - 1 / (p : ℝ)) ^ t * (N : ℝ) ≤ (((Finset.range N).filter (· ∈ erTurSet p)).card : ℝ) := by
  intro t; induction t with
  | zero =>
    intro N hN; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hN) with rfl | rfl
    · simp
    · have h0 : 0 ∈ erTurSet p := fun j ↦ by rw [Nat.zero_div, Nat.zero_mod]; omega
      rw [Finset.range_one, Finset.filter_singleton]; split_ifs; simp
  | succ t ih =>
    intro N hN; let d := N / p ^ t; let r := N % p ^ t
    have hpt_pos : 0 < p ^ t := pow_pos (by omega) t
    have hN_eq : N = d * p ^ t + r := by
      simpa [d, r, mul_comm] using (Nat.div_add_mod N (p ^ t)).symm
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hsub_mul : (1 - 1 / (p : ℝ)) * (p : ℝ) = ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp
    have h01 : 0 ≤ 1 - 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      have := div_le_one_of_le₀ hp1 hp_pos.le; have : 0 ≤ 1 / (p : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    by_cases hd_ge : p - 1 ≤ d
    · have hsub_pts : (Finset.range ((p - 1) * p ^ t)).filter (· ∈ erTurSet p) ⊆
          (Finset.range N).filter (· ∈ erTurSet p) := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
        have hdm : d * p ^ t ≤ N := by dsimp [d]; exact Nat.div_mul_le_self N (p ^ t)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hx1)
            (le_trans (Nat.mul_le_mul_right _ hd_ge) hdm)), hx2⟩
      have hcard_ge : (p - 1) ^ (t + 1) ≤ ((Finset.range N).filter (· ∈ erTurSet p)).card :=
        calc (p - 1) ^ (t + 1) = (p - 1) * (p - 1) ^ t := pow_succ' _ _
          _ = ((Finset.range ((p - 1) * p ^ t)).filter (· ∈ erTurSet p)).card :=
              (card_erTurSet_inter_range_mul_pow hp le_rfl).symm
          _ ≤ ((Finset.range N).filter (· ∈ erTurSet p)).card := Finset.card_le_card hsub_pts
      have hpow_le := calc (1 - 1 / (p : ℝ)) ^ (t + 1) * (N : ℝ)
          ≤ (1 - 1 / (p : ℝ)) ^ (t + 1) * ((p : ℝ) ^ (t + 1)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (pow_nonneg h01.1 (t + 1))
        _ = ((p - 1 : ℕ) : ℝ) ^ (t + 1) := by rw [← mul_pow, hsub_mul]
      exact le_trans hpow_le (by exact_mod_cast hcard_ge)
    · push Not at hd_ge
      let S₁ := (Finset.range (d * p ^ t)).filter (· ∈ erTurSet p)
      let S₂ := ((Finset.range r).filter (· ∈ erTurSet p)).image (fun y ↦ d * p ^ t + y)
      have hsub1 : S₁ ⊆ (Finset.range N).filter (· ∈ erTurSet p) := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hN_eq ▸ Nat.lt_add_right r
          (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)), (Finset.mem_filter.mp hx).2⟩
      have hsub2 : S₂ ⊆ (Finset.range N).filter (· ∈ erTurSet p) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hyr := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (erTurSet_mul_pow_add_iff hp (lt_trans hyr (Nat.mod_lt N hpt_pos))).mpr
            ⟨lt_sub_one_mem_erTurSet hp hd_ge, (Finset.mem_filter.mp hy).2⟩⟩
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩; omega
      have hinj2 : Set.InjOn (fun y ↦ d * p ^ t + y) ((Finset.range r).filter (· ∈ erTurSet p)) :=
        fun (y₁ : ℕ) _ (y₂ : ℕ) _ h ↦ Nat.add_left_cancel h
      have hcard_ge : d * (p - 1) ^ t + ((Finset.range r).filter (· ∈ erTurSet p)).card ≤
          ((Finset.range N).filter (· ∈ erTurSet p)).card := by
        rw [← card_erTurSet_inter_range_mul_pow hp hd_ge.le, ← Finset.card_image_of_injOn hinj2,
          ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hbase_le : (1 - 1 / (p : ℝ)) ^ (t + 1) ≤ (1 - 1 / (p : ℝ)) ^ t :=
        (pow_succ (1 - 1 / (p : ℝ)) t).symm ▸ mul_le_of_le_one_right (pow_nonneg h01.1 t) h01.2
      have hpow_mul : (1 - 1 / (p : ℝ)) ^ t * (p : ℝ) ^ t = ((p - 1 : ℕ) : ℝ) ^ t := by
        rw [← mul_pow, hsub_mul]
      calc (1 - 1 / (p : ℝ)) ^ (t + 1) * (N : ℝ)
          ≤ (1 - 1 / (p : ℝ)) ^ t * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hbase_le (Nat.cast_nonneg N)
        _ = (d : ℝ) * ((1 - 1 / (p : ℝ)) ^ t * (p : ℝ) ^ t) +
              (1 - 1 / (p : ℝ)) ^ t * (r : ℝ) := by
            rw [show (N : ℝ) = (d : ℝ) * (p : ℝ) ^ t + (r : ℝ) by exact_mod_cast hN_eq]; ring
        _ ≤ (d : ℝ) * ((p - 1 : ℕ) : ℝ) ^ t +
              (((Finset.range r).filter (· ∈ erTurSet p)).card : ℝ) := by
            rw [hpow_mul]; exact add_le_add le_rfl (ih (Nat.mod_lt N hpt_pos).le)
        _ ≤ (((Finset.range N).filter (· ∈ erTurSet p)).card : ℝ) := by exact_mod_cast hcard_ge

/-- Extremal size `r_k(N)` of a `k`-AP-free subset of `{1, ..., N}`. -/
noncomputable def maxAPFreeCard (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = m}

/-- Definitional formula for `maxAPFreeCard`. -/
theorem maxAPFreeCard_def (k N : ℕ) :
    maxAPFreeCard k N =
      sSup {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = m} :=
  rfl

private lemma bddAbove_maxAPFreeCard_set (k N : ℕ) :
    BddAbove {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = m} :=
  ⟨N, fun _ ⟨S, hS, _, hcard⟩ ↦ hcard ▸ (Finset.card_le_card hS).trans (by simp)⟩

/-- Upper bound `maxAPFreeCard k N ≤ N`. -/
theorem maxAPFreeCard_le (k N : ℕ) : maxAPFreeCard k N ≤ N := by
  by_cases hne :
      {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = m}.Nonempty
  · exact csSup_le hne fun _ ⟨S, hS, _, hcard⟩ ↦ hcard ▸ (Finset.card_le_card hS).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [maxAPFreeCard_def, hne]; simp

/-- Exact value `r_k(0) = 0`. -/
@[simp, grind =] theorem maxAPFreeCard_zero_right (k : ℕ) : maxAPFreeCard k 0 = 0 :=
  Nat.eq_zero_of_le_zero (maxAPFreeCard_le k 0)

/-- Exact value `r_1(N) = 0`. -/
@[simp, grind =] theorem maxAPFreeCard_one_left (N : ℕ) : maxAPFreeCard 1 N = 0 := by
  apply Nat.eq_zero_of_le_zero
  by_cases hne :
      {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree 1 (S : Set ℕ) ∧ S.card = m}.Nonempty
  · refine csSup_le hne ?_; rintro m ⟨S, _, hS, rfl⟩
    suffices S = ∅ by simp [this]
    ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    obtain ⟨j, hj⟩ := hS x 1 one_ne_zero
    rw [show j.1 = 0 by omega, zero_smul, add_zero] at hj; exact hj hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [maxAPFreeCard_def, hne]; simp

/-- Every `k`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `maxAPFreeCard k N`. -/
theorem card_le_maxAPFreeCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : IsKAPFree k (S : Set ℕ)) : S.card ≤ maxAPFreeCard k N :=
  le_csSup (bddAbove_maxAPFreeCard_set k N) ⟨S, hS, hfree, rfl⟩

/-- Attainment of `maxAPFreeCard k N` whenever `1 ≤ k`. -/
theorem exists_subset_Icc_card_eq_maxAPFreeCard {k N : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = maxAPFreeCard k N := by
  have hne : {m : ℕ |
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree k (S : Set ℕ) ∧ S.card = m}.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, by simpa using isKAPFree_empty (G := ℕ) hk, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_maxAPFreeCard_set k N)

/-- Monotonicity of `maxAPFreeCard k N` in the forbidden progression length `k`. -/
theorem maxAPFreeCard_mono_length {k₁ k₂ N : ℕ} (hk : k₁ ≤ k₂) :
    maxAPFreeCard k₁ N ≤ maxAPFreeCard k₂ N := by
  by_cases h1 : 1 ≤ k₁
  · obtain ⟨S, hS, hfree, hcard⟩ := exists_subset_Icc_card_eq_maxAPFreeCard (N := N) h1
    exact hcard ▸ card_le_maxAPFreeCard hS (hfree.mono hk)
  · have hk0 : k₁ = 0 := by omega
    subst hk0
    have hemp : {m : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ IsKAPFree 0 (S : Set ℕ) ∧
        S.card = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, _, hS, _⟩; obtain ⟨j, _⟩ := hS 0 1 one_ne_zero; exact Nat.not_lt_zero _ j.2
    rw [maxAPFreeCard_def, hemp]; simp

/-- Erdős–Turán interval lower bound: for prime `p`, `t : ℕ`, and `N ≤ p ^ t`,
`r_p(N) ≥ (1 - 1 / p) ^ t * N`. -/
theorem le_maxAPFreeCard_of_prime_pow {p t N : ℕ} (hp : p.Prime) (hN : N ≤ p ^ t) :
    (1 - 1 / (p : ℝ)) ^ t * (N : ℝ) ≤ (maxAPFreeCard p N : ℝ) := by
  let A := (Finset.range N).filter (· ∈ erTurSet p); let S := A.image (· + 1)
  have hS_sub : S ⊆ Finset.Icc 1 N := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_free : IsKAPFree p (S : Set ℕ) := by
    rw [Finset.coe_image]
    exact isKAPFree_image_add_nat hp.one_le
      ((erTurSet_isKAPFree hp).subset fun x hx ↦ (Finset.mem_filter.mp hx).2)
  calc (1 - 1 / (p : ℝ)) ^ t * (N : ℝ) ≤ (A.card : ℝ) := card_erTurSet_inter_range_ge hp.two_le hN
    _ = (S.card : ℝ) := by rw [Finset.card_image_of_injective A Nat.succ_injective]
    _ ≤ (maxAPFreeCard p N : ℝ) := by exact_mod_cast card_le_maxAPFreeCard hS_sub hS_free

private lemma mod_div_pow_eq_div_mod {n p i : ℕ} (hp : 0 < p) :
    ((n % p ^ (i + 1)) / p ^ i) % p = (n / p ^ i) % p := by
  have hdecomp : n = (n / p ^ (i + 1) * p) * p ^ i + n % p ^ (i + 1) := by
    calc n = p ^ (i + 1) * (n / p ^ (i + 1)) + n % p ^ (i + 1) := (Nat.div_add_mod n _).symm
      _ = (n / p ^ (i + 1) * p) * p ^ i + n % p ^ (i + 1) := by rw [pow_succ']; ring
  have hdiv : n / p ^ i = (n / p ^ (i + 1)) * p + (n % p ^ (i + 1)) / p ^ i := by
    conv_lhs => rw [hdecomp]
    rw [add_comm, Nat.add_mul_div_right _ _ (pow_pos hp i), add_comm]
  rw [hdiv, mul_comm (n / p ^ (i + 1)) p, Nat.mul_add_mod]

/-- Prime-power cyclic Erdős–Turán set: for prime `p` and `e : ℕ`, there is a `p`-AP-free
subset `S ⊆ ZMod (p ^ e)` of size `(p - 1) ^ e`. -/
theorem exists_zmod_kapFree_prime_pow {p e : ℕ} (hp : p.Prime) :
    ∃ S : Finset (ZMod (p ^ e)), IsKAPFree p (S : Set (ZMod (p ^ e))) ∧ S.card = (p - 1) ^ e := by
  let A := (Finset.range (p ^ e)).filter (· ∈ erTurSet p)
  let S := A.image (Nat.cast : ℕ → ZMod (p ^ e)); have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod (p ^ e)) (A : Set ℕ) := fun x hx y hy hxy ↦ by
    have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hylt := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hv
  refine ⟨S, fun a d hd ↦ ?_,
    by rw [Finset.card_image_of_injOn hinj, card_erTurSet_inter_range hp.two_le]⟩
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
  have hd_lt : d.val < p ^ e := ZMod.val_lt d
  obtain ⟨i, ⟨q, hq⟩, hi_nz⟩ := exists_least_nonzero_digit hp.two_le hd_pos.ne'
  have hi_lt : i < e := by
    by_contra hge; push Not at hge
    have := Nat.le_of_dvd hd_pos (dvd_trans (Nat.pow_dvd_pow p hge) ⟨q, hq⟩); omega
  have hq_nz : q % p ≠ 0 := by rwa [hq, Nat.mul_div_cancel_left q (pow_pos hp.pos i)] at hi_nz
  obtain ⟨j, hj⟩ := exists_digit_mul_add_eq_sub_one hp (a.val / p ^ i) q hq_nz
  refine ⟨j, fun hm ↦ ?_⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨x, hxA, hxEq⟩
  have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
  have hxval : (a + j.1 • d).val = x := by rw [← hxEq, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
  have hapval : (a + j.1 • d).val = (a.val + j.1 * d.val) % p ^ e := by
    rw [show a + j.1 • d = ((a.val + j.1 * d.val : ℕ) : ZMod (p ^ e)) by simp [nsmul_eq_mul],
      ZMod.val_natCast]
  have hmod_pe : x % p ^ (i + 1) = (a.val + j.1 * d.val) % p ^ (i + 1) := by
    rw [← hxval, hapval, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hi_lt)]
  have hdiv_mod : (x / p ^ i) % p = p - 1 := by
    calc (x / p ^ i) % p = ((x % p ^ (i + 1)) / p ^ i) % p := (mod_div_pow_eq_div_mod hp.pos).symm
      _ = (((a.val + j.1 * d.val) % p ^ (i + 1)) / p ^ i) % p := by rw [hmod_pe]
      _ = ((a.val + j.1 * d.val) / p ^ i) % p := mod_div_pow_eq_div_mod hp.pos
      _ = (a.val / p ^ i + j.1 * q) % p := by
          rw [show j.1 * d.val = (j.1 * q) * p ^ i by rw [hq]; ring,
            Nat.add_mul_div_right _ _ (pow_pos hp.pos i)]
      _ = p - 1 := hj
  exact (Finset.mem_filter.mp hxA).2 i hdiv_mod

private lemma prime_dvd_finset_prod_nat {ι : Type*} {q : ℕ} (hq : q.Prime)
    {s : Finset ι} {f : ι → ℕ} (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd (by simpa using hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd; rcases hq.dvd_mul.mp hdvd with hqa | hqs
    exacts [⟨a, Finset.mem_insert_self a s, hqa⟩,
      let ⟨i, hi, hqi⟩ := ih hqs; ⟨i, Finset.mem_insert_of_mem hi, hqi⟩]

/-- Cyclic prime-product `k`-AP-free set: for `1 ≤ s` primes `p_1, ..., p_s ≤ k`, setting
`N = ∏ i, p_i` and `m = min_i p_i`, there exists a `k`-AP-free subset `S ⊆ ZMod N` of size
`∏ i, (p_i - 1) ≥ (1 - 1 / m) ^ s * N`. -/
theorem exists_zmod_kapFree_prime_prod {k s : ℕ} (hs : 1 ≤ s) (p : Fin s → ℕ)
    (hp : ∀ i, (p i).Prime) (hpk : ∀ i, p i ≤ k) :
    let N := ∏ i : Fin s, p i
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) p
    ∃ S : Finset (ZMod N), IsKAPFree k (S : Set (ZMod N)) ∧
      S.card = ∏ i : Fin s, (p i - 1) ∧ (1 - 1 / (m : ℝ)) ^ s * (N : ℝ) ≤ (S.card : ℝ) := by
  intro N m; have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne_zero
  have hpow : ∀ q : N.primeFactors,
      ∃ Sq : Finset (ZMod ((q : ℕ) ^ (N.factorization q))),
        IsKAPFree k (Sq : Set (ZMod ((q : ℕ) ^ (N.factorization q)))) ∧
        Sq.card = (q - 1) ^ (N.factorization q) := fun q ↦ by
    have hqp := Nat.prime_of_mem_primeFactors q.2
    obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod_nat hqp (Nat.dvd_of_mem_primeFactors q.2)
    obtain ⟨Sq, hSq_free, hSq_card⟩ := exists_zmod_kapFree_prime_pow (e := N.factorization q) hqp
    exact ⟨Sq, hSq_free.mono ((Nat.prime_dvd_prime_iff_eq hqp (hp i)).mp hi ▸ hpk i), hSq_card⟩
  choose Sq hSq_free hSq_card using hpow
  let S_pi := Fintype.piFinset Sq; let e := (ZMod.equivPi N hN_ne).symm.toAddEquiv
  let S : Finset (ZMod N) := S_pi.map e.toEquiv.toEmbedding
  have hS_free : IsKAPFree k (S : Set (ZMod N)) := isKAPFree_finset_map_addEquiv e <| by
    have hset : (S_pi : Set (∀ q : N.primeFactors, ZMod ((q : ℕ) ^ (N.factorization q)))) =
        {x | ∀ q : N.primeFactors, x q ∈ (Sq q : Set _)} := by ext x; simp [S_pi]
    exact hset ▸ isKAPFree_pi (G := fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ (N.factorization q)))
      (fun q ↦ (Sq q : Set _)) hSq_free
  have hfact : ∀ q ∈ N.primeFactors,
      N.factorization q = (Finset.univ.filter fun i : Fin s ↦ p i = q).card := fun q _ ↦ by
    rw [Nat.factorization_prod (fun i _ ↦ (hp i).ne_zero), Finsupp.finsetSum_apply]
    simp only [Nat.Prime.factorization (hp _), Finsupp.single_apply, Finset.card_filter]
  have hS_card : S.card = ∏ i : Fin s, (p i - 1) := by
    calc S.card = S_pi.card := Finset.card_map _
      _ = ∏ q : N.primeFactors, (Sq q).card := Fintype.card_piFinset Sq
      _ = ∏ q ∈ N.primeFactors, (q - 1) ^ (N.factorization q) := by
          rw [← Finset.prod_coe_sort N.primeFactors (fun q ↦ (q - 1) ^ (N.factorization q))]
          exact Finset.prod_congr rfl fun q _ ↦ hSq_card q
      _ = ∏ q ∈ N.primeFactors, ∏ i ∈ Finset.univ.filter (fun i ↦ p i = q), (p i - 1) := by
          refine Finset.prod_congr rfl fun q hq ↦ ?_; rw [hfact q hq, ← Finset.prod_const]
          exact Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = ∏ i : Fin s, (p i - 1) := Finset.prod_fiberwise_of_maps_to (fun i _ ↦
            Nat.mem_primeFactors.mpr ⟨hp i, Finset.dvd_prod_of_mem p (Finset.mem_univ i), hN_ne⟩)
            (fun i ↦ p i - 1)
  have hm_ge : 2 ≤ m := Finset.le_inf' _ _ fun i _ ↦ (hp i).two_le
  have hm_le : ∀ i : Fin s, m ≤ p i := fun i ↦ Finset.inf'_le p (Finset.mem_univ i)
  have hreal : (1 - 1 / (m : ℝ)) ^ s * (N : ℝ) ≤ (S.card : ℝ) := by
    have hfactor : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        (1 - 1 / (m : ℝ)) * (p i : ℝ) ≤ ((p i - 1 : ℕ) : ℝ) := fun i _ ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hpi_pos : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
      have := one_div_le_one_div_of_le hm_pos (Nat.cast_le.mpr (hm_le i))
      rw [show ((p i - 1 : ℕ) : ℝ) = (1 - 1 / (p i : ℝ)) * (p i : ℝ) by
        rw [Nat.cast_sub (hp i).one_lt.le, Nat.cast_one]; field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) hpi_pos.le
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ (1 - 1 / (m : ℝ)) * (p i : ℝ) := fun i _ ↦ by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by linarith)
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hL : ∏ i : Fin s, ((1 - 1 / (m : ℝ)) * (p i : ℝ)) =
        (1 - 1 / (m : ℝ)) ^ s * (N : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; simp [N]
    have hR : (∏ i : Fin s, ((p i - 1 : ℕ) : ℝ)) = (S.card : ℝ) := by rw [hS_card]; push_cast; rfl
    exact hL ▸ hR ▸ Finset.prod_le_prod₀ hnonneg hfactor
  exact ⟨S, hS_free, hS_card, hreal⟩

/-- Monotone density `δ_k(N) = min_{1 ≤ M ≤ N} r_k(M) / M` (and `0` for `N = 0`). -/
noncomputable def apFreeDensity (k N : ℕ) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) (fun M ↦ (maxAPFreeCard k M : ℝ) / (M : ℝ))
  else 0

/-- Definitional formula for `apFreeDensity`. -/
theorem apFreeDensity_def (k N : ℕ) : apFreeDensity k N = if hN : 1 ≤ N then
    (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) (fun M ↦ (maxAPFreeCard k M : ℝ) / (M : ℝ))
  else 0 := rfl

/-- Exact value `δ_k(0) = 0`. -/
@[simp, grind =] theorem apFreeDensity_zero_right (k : ℕ) : apFreeDensity k 0 = 0 := by
  simp [apFreeDensity]

/-- Infimum expression for `apFreeDensity k N` when `1 ≤ N`. -/
theorem apFreeDensity_eq_inf' {k N : ℕ} (hN : 1 ≤ N) :
    apFreeDensity k N = (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN)
      (fun M ↦ (maxAPFreeCard k M : ℝ) / (M : ℝ)) := by simp [apFreeDensity, hN]

/-- Upper bound `δ_k(N) ≤ r_k(M) / M` for any `1 ≤ M ≤ N`. -/
theorem apFreeDensity_le_div {k M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    apFreeDensity k N ≤ (maxAPFreeCard k M : ℝ) / (M : ℝ) :=
  (apFreeDensity_eq_inf' (le_trans hM hMN)).symm ▸ Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hM, hMN⟩)

/-- Lower-bound characterization for `apFreeDensity k N` when `1 ≤ N`. -/
theorem le_apFreeDensity_iff {k N : ℕ} (hN : 1 ≤ N) {c : ℝ} :
    c ≤ apFreeDensity k N ↔ ∀ M ∈ Finset.Icc 1 N, c ≤ (maxAPFreeCard k M : ℝ) / (M : ℝ) := by
  rw [apFreeDensity_eq_inf' hN, Finset.le_inf'_iff]

/-- Nonnegativity `0 ≤ δ_k(N)`. -/
theorem apFreeDensity_nonneg (k N : ℕ) : 0 ≤ apFreeDensity k N := by
  by_cases hN : 1 ≤ N
  · rw [le_apFreeDensity_iff hN]; intro M _; positivity
  · rw [show N = 0 by omega]; simp

/-- Upper bound `δ_k(N) ≤ 1`. -/
theorem apFreeDensity_le_one (k N : ℕ) : apFreeDensity k N ≤ 1 := by
  by_cases hN : 1 ≤ N
  · refine le_trans (apFreeDensity_le_div le_rfl hN) ?_
    exact_mod_cast (by simpa using maxAPFreeCard_le k 1 : (maxAPFreeCard k 1 : ℝ) / (1 : ℝ) ≤ 1)
  · rw [show N = 0 by omega]; simp

/-- Exact value `δ_1(N) = 0`. -/
@[simp, grind =] theorem apFreeDensity_one_left (N : ℕ) : apFreeDensity 1 N = 0 := by
  by_cases hN : 1 ≤ N
  · exact le_antisymm (by simpa using apFreeDensity_le_div (k := 1) le_rfl hN)
      (apFreeDensity_nonneg 1 N)
  · rw [show N = 0 by omega]; simp

/-- Antitonicity `δ_k(N) ≤ δ_k(M)` for `1 ≤ M ≤ N`. -/
theorem apFreeDensity_antitone {k M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    apFreeDensity k N ≤ apFreeDensity k M := by
  rw [le_apFreeDensity_iff hM]
  exact fun m hm ↦ apFreeDensity_le_div (Finset.mem_Icc.mp hm).1
    (le_trans (Finset.mem_Icc.mp hm).2 hMN)

private lemma exists_prime_ge_half_le_self {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (k : ℝ) / 2 ≤ (p : ℝ) ∧ p ≤ k := by
  by_cases hk2 : k = 2
  · subst hk2; exact ⟨2, Nat.prime_two, by norm_num, le_rfl⟩
  · obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
    refine ⟨p, hp, ?_, by omega⟩
    have h1 : (k : ℝ) ≤ 2 * ((k / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k ≤ 2 * (k / 2 + 1))
    have h2 : ((k / 2 + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnp
    linarith

/-- Bertrand-postulate density lower bound: for `k ≥ 2`, `t : ℕ`, and `1 ≤ N ≤ (k / 2) ^ t`,
`δ_k(N) ≥ (1 - 2 / k) ^ t`. -/
theorem le_apFreeDensity_of_le_div_two_pow {k t N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hNt : (N : ℝ) ≤ ((k : ℝ) / 2) ^ t) : (1 - 2 / (k : ℝ)) ^ t ≤ apFreeDensity k N := by
  obtain ⟨p, hp, hkp, hpk⟩ := exists_prime_ge_half_le_self hk
  rw [le_apFreeDensity_iff hN]; intro M hm; rcases Finset.mem_Icc.mp hm with ⟨hM1, hMN⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hM_pt : M ≤ p ^ t := by
    have hMr := le_trans (by exact_mod_cast hMN : (M : ℝ) ≤ (N : ℝ))
      (le_trans hNt (pow_le_pow_left₀ (by positivity) hkp t))
    exact_mod_cast (show (M : ℝ) ≤ ((p ^ t : ℕ) : ℝ) by simpa using hMr)
  have hszem := le_maxAPFreeCard_of_prime_pow hp hM_pt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hfrac : 1 / (p : ℝ) ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ hp_pos hk_pos]; linarith
  have hnonneg : 0 ≤ 1 - 2 / (k : ℝ) := by
    have := (div_le_one hk_pos).mpr (by exact_mod_cast hk : (2 : ℝ) ≤ k); linarith
  calc (1 - 2 / (k : ℝ)) ^ t ≤ (1 - 1 / (p : ℝ)) ^ t := pow_le_pow_left₀ hnonneg (by linarith) t
    _ ≤ (maxAPFreeCard p M : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hszem
    _ ≤ (maxAPFreeCard k M : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast maxAPFreeCard_mono_length (N := M) hpk)
          hM_pos.le

/-- Half-interval cyclic embedding preserves `k`-AP-freeness: if `A ⊆ [0, L)` is `k`-AP-free
(`2 ≤ k`) with `l + L ≤ N` and `L ≤ (N + 1) / 2`, then its shifted image `{l + x mod N | x ∈ A}`
is `k`-AP-free in `ZMod N`. -/
theorem isKAPFree_zmod_of_Ico {k N l L : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hlL : l + L ≤ N) (hL : L ≤ (N + 1) / 2) {A : Finset ℕ} (hAL : A ⊆ Finset.range L)
    (hA : IsKAPFree k (A : Set ℕ)) :
    IsKAPFree k ((A.image (fun x ↦ ((l + x : ℕ) : ZMod N)) : Finset (ZMod N)) : Set (ZMod N)) := by
  let S := A.image (fun x ↦ ((l + x : ℕ) : ZMod N)); have : NeZero N := ⟨by omega⟩
  have hS_mem : ∀ z ∈ S, l ≤ z.val ∧ z.val < l + L := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, hxA, rfl⟩
    have := Finset.mem_range.mp (hAL hxA); rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  have hhalf : ∀ (a d : ZMod N), d ≠ 0 → d.val ≤ N / 2 → ∃ j : Fin k, a + j.1 • d ∉ S := by
    intro a d hd hd_half; by_contra h_all; push Not at h_all
    have haS : a ∈ S := by simpa using h_all ⟨0, by omega⟩
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h0 ↦ hd ((ZMod.val_eq_zero d).mp h0)
    have hstep : ∀ j : ℕ, j < k →
        (a + j • d).val = a.val + j * d.val ∧ a.val + j * d.val < l + L := fun j ↦ by
      induction j with
      | zero => intro _; simpa using (hS_mem a haS).2
      | succ j ih =>
        intro hj1; obtain ⟨ih_val, ih_lt⟩ := ih (by omega)
        have hcast : a + (j + 1) • d = ((a.val + j * d.val + d.val : ℕ) : ZMod N) := by
          have h1 : a + j • d = ((a.val + j * d.val : ℕ) : ZMod N) := by simp [← ih_val]
          calc a + (j + 1) • d = (a + j • d) + d := by rw [add_nsmul, one_nsmul, add_assoc]
            _ = ((a.val + j * d.val : ℕ) : ZMod N) + ((d.val : ℕ) : ZMod N) := by
                rw [h1, ZMod.natCast_zmod_val]
            _ = ((a.val + j * d.val + d.val : ℕ) : ZMod N) := (Nat.cast_add _ _).symm
        have hval_mod : (a + (j + 1) • d).val = (a.val + j * d.val + d.val) % N := by
          rw [hcast, ZMod.val_natCast]
        have hno_wrap : a.val + j * d.val + d.val < N := by
          by_contra hwrap; push Not at hwrap; have : N / 2 + (N + 1) / 2 = N := by omega
          have hdiv1 : (a.val + j * d.val + d.val) / N = 1 := by
            have := Nat.div_pos hwrap hN
            have := Nat.div_lt_of_lt_mul (by omega : a.val + j * d.val + d.val < N * 2); omega
          have hdm := Nat.div_add_mod (a.val + j * d.val + d.val) N
          rw [hdiv1, mul_one, ← hval_mod] at hdm
          have hm1 : l ≤ (a + (j + 1) • d).val := (hS_mem _ (h_all ⟨j + 1, hj1⟩)).1; omega
        have hval_eq : (a + (j + 1) • d).val = a.val + (j + 1) * d.val := by
          rw [hval_mod, Nat.mod_eq_of_lt hno_wrap, Nat.succ_mul]; omega
        exact ⟨hval_eq, hval_eq ▸ (hS_mem _ (h_all ⟨j + 1, hj1⟩)).2⟩
    rcases Finset.mem_image.mp haS with ⟨x₀, hx₀, hx₀Eq⟩
    have hx₀_lt := Finset.mem_range.mp (hAL hx₀)
    have ha_eq : a.val = l + x₀ := by rw [← hx₀Eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [isKAPFree_nat_iff] at hA; obtain ⟨j, hj, hjnot⟩ := hA x₀ d.val hd_pos; apply hjnot
    rcases Finset.mem_image.mp (h_all ⟨j, hj⟩) with ⟨x, hxA, hxEq⟩
    have := Finset.mem_range.mp (hAL hxA)
    have h1 : (a + j • d).val = l + (x₀ + j * d.val) := by rw [(hstep j hj).1, ha_eq]; omega
    have h2 : (a + j • d).val = l + x := by
      rw [← hxEq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact (show x = x₀ + j * d.val by omega) ▸ hxA
  intro a d hd; by_cases hd_half : d.val ≤ N / 2
  · exact hhalf a d hd hd_half
  · have hnd_ne : -d ≠ 0 := neg_ne_zero.mpr hd
    have hnd_val : (-d).val = N - d.val := by
      have hsum : ((-d + d : ZMod N)).val = 0 := by simp
      rw [show (-d + d) = ((((-d).val + d.val : ℕ)) : ZMod N) by simp, ZMod.val_natCast] at hsum
      have := Nat.pos_of_ne_zero fun h0 ↦ hnd_ne ((ZMod.val_eq_zero (-d)).mp h0)
      have := ZMod.val_lt (-d); have := ZMod.val_lt d
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hsum
      rcases c with _ | _ | c
      · omega
      · omega
      · rw [show c + 1 + 1 = c + 2 by ring] at hc
        have h2N : N * 2 ≤ N * (c + 2) := Nat.mul_le_mul_left N (by omega)
        omega
    obtain ⟨j, hj⟩ := hhalf (a + (k - 1) • d) (-d) hnd_ne (by rw [hnd_val]; omega)
    refine ⟨⟨k - 1 - j.1, by omega⟩, fun hm ↦ hj ?_⟩
    have heq : a + (k - 1) • d + j.1 • (-d) = a + (k - 1 - j.1) • d :=
      calc a + (k - 1) • d + j.1 • (-d)
          = a + ((k - 1 - j.1) + j.1) • d + j.1 • (-d) := by
              rw [show (k - 1 - j.1) + j.1 = k - 1 by omega]
        _ = (a + (k - 1 - j.1) • d) + (j.1 • d + j.1 • (-d)) := by rw [add_nsmul]; abel
        _ = a + (k - 1 - j.1) • d := by rw [← nsmul_add, add_neg_cancel, smul_zero, add_zero]
    rwa [heq]

private lemma shift_Icc_sub_one_kapFree {k N M l : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M)
    (hlM : l + M ≤ N) (hMN : M ≤ (N + 1) / 2) :
    ∃ S : Finset (ZMod N), IsKAPFree k (S : Set (ZMod N)) ∧
      S.card = maxAPFreeCard k M ∧ (∀ z ∈ S, l ≤ z.val ∧ z.val < l + M) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
    exists_subset_Icc_card_eq_maxAPFreeCard (k := k) (N := M) (by omega)
  let B := A.image (· - 1)
  have hB_sub : B ⊆ Finset.range M := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have := Finset.mem_Icc.mp (hA_sub hy); exact Finset.mem_range.mpr (by omega)
  have hB_free : IsKAPFree k (B : Set ℕ) := by
    rw [isKAPFree_nat_iff] at hA_free ⊢; intro a d hd
    obtain ⟨j, hj, hmem⟩ := hA_free (a + 1) d hd; refine ⟨j, hj, fun hmemB ↦ ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hmemB) with ⟨y, hyA, _⟩
    have := (Finset.mem_Icc.mp (hA_sub hyA)).1; exact hmem ((show y = a + 1 + j * d by omega) ▸ hyA)
  let S := B.image (fun x ↦ ((l + x : ℕ) : ZMod N))
  have hinjB : Set.InjOn (fun x ↦ ((l + x : ℕ) : ZMod N)) (B : Set ℕ) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have := Finset.mem_range.mp (hB_sub hx₁); have := Finset.mem_range.mp (hB_sub hx₂)
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hinjA : Set.InjOn (· - 1) (A : Set ℕ) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have := (Finset.mem_Icc.mp (hA_sub hy₁)).1; have := (Finset.mem_Icc.mp (hA_sub hy₂)).1
    dsimp only at heq; omega
  refine ⟨S, isKAPFree_zmod_of_Ico hk (by omega) hlM hMN hB_sub hB_free,
    by rw [Finset.card_image_of_injOn hinjB, Finset.card_image_of_injOn hinjA, hA_card],
    fun z hz ↦ ?_⟩
  rcases Finset.mem_image.mp hz with ⟨x, hxB, rfl⟩
  have := Finset.mem_range.mp (hB_sub hxB); rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two-set cyclic covering lemma: for positive `k` and `N`, there exist disjoint `k`-AP-free
subsets `S₁, S₂ ⊆ ZMod N` whose union has size at least `δ_k(N) * N`. -/
theorem exists_disjoint_kapFree_union_dense {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ∃ S₁ S₂ : Finset (ZMod N), Disjoint S₁ S₂ ∧
      IsKAPFree k (S₁ : Set (ZMod N)) ∧ IsKAPFree k (S₂ : Set (ZMod N)) ∧
      apFreeDensity k N * (N : ℝ) ≤ ((S₁ ∪ S₂).card : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1; exact ⟨∅, ∅, Finset.disjoint_empty_left _, Finset.coe_empty ▸ isKAPFree_empty le_rfl,
      Finset.coe_empty ▸ isKAPFree_empty le_rfl, by simp⟩
  · have hk2 : 2 ≤ k := by omega
    let N₁ := (N + 1) / 2; let N₂ := N - N₁
    obtain ⟨S₁, hS₁_free, hS₁_card, hS₁_mem⟩ :=
      shift_Icc_sub_one_kapFree (N := N) (l := 0) hk2 (by omega) (by omega) le_rfl
    have hb1 : apFreeDensity k N * (N₁ : ℝ) ≤ (maxAPFreeCard k N₁ : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast (by omega : 1 ≤ N₁))).mp
        (apFreeDensity_le_div (by omega) (by omega))
    by_cases hN₂0 : N₂ = 0
    · refine ⟨S₁, ∅, Finset.disjoint_empty_right _, hS₁_free,
        Finset.coe_empty ▸ isKAPFree_empty hk, ?_⟩
      have hNN₁ : N = N₁ := by omega
      calc apFreeDensity k N * (N : ℝ) = apFreeDensity k N * (N₁ : ℝ) := by rw [hNN₁]
        _ ≤ (maxAPFreeCard k N₁ : ℝ) := hb1
        _ = ((S₁ ∪ ∅).card : ℝ) := by rw [Finset.union_empty, hS₁_card]
    · have hN₂_pos : 1 ≤ N₂ := Nat.pos_of_ne_zero hN₂0
      obtain ⟨S₂, hS₂_free, hS₂_card, hS₂_mem⟩ :=
        shift_Icc_sub_one_kapFree (N := N) (l := N₁) hk2 hN₂_pos (by omega) (by omega)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have := (hS₁_mem z hz1).2; have := (hS₂_mem z hz2).1; omega
      have hb2 : apFreeDensity k N * (N₂ : ℝ) ≤ (maxAPFreeCard k N₂ : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hN₂_pos)).mp (apFreeDensity_le_div hN₂_pos (by omega))
      refine ⟨S₁, S₂, hdisj, hS₁_free, hS₂_free, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card]; push_cast
      rw [show (N : ℝ) = (N₁ : ℝ) + (N₂ : ℝ) by exact_mod_cast (by omega : N = N₁ + N₂), mul_add]
      exact add_le_add hb1 hb2

/-- `2s`-translate covering corollary: for positive `k, N` and `s : ℕ`, there exist `2s`
`k`-AP-free subsets `T : Fin (2 * s) → Finset (ZMod N)` covering all but at most
`(1 - δ_k(N)) ^ s * N` elements of `ZMod N`. -/
theorem exists_union_kapFree_dense {k N : ℕ} (s : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    ∃ T : Fin (2 * s) → Finset (ZMod N),
      (∀ j : Fin (2 * s), IsKAPFree k (T j : Set (ZMod N))) ∧
      (N : ℝ) - ((Finset.univ.biUnion T).card : ℝ) ≤ (1 - apFreeDensity k N) ^ s * (N : ℝ) ∧
      (1 - (1 - apFreeDensity k N) ^ s) * (N : ℝ) ≤ ((Finset.univ.biUnion T).card : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨S₁, S₂, _, hS₁, hS₂, hcard⟩ := exists_disjoint_kapFree_union_dense hk hN
  let U₀ := S₁ ∪ S₂; let comp := Finset.univ \ U₀
  let uncov (t : Fin s → ZMod N) := Finset.univ.filter fun x ↦ ∀ i, x - t i ∈ comp
  have hfiber : ∀ x : ZMod N,
      (Finset.univ.filter fun t : Fin s → ZMod N ↦ x ∈ uncov t).card = comp.card ^ s := fun x ↦ by
    let φ : (Fin s → ZMod N) ≃ (Fin s → ZMod N) :=
      ⟨fun t i ↦ x - t i, fun u i ↦ x - u i, fun _ ↦ funext fun _ ↦ by simp,
        fun _ ↦ funext fun _ ↦ by simp⟩
    have himg : (Finset.univ.filter fun t : Fin s → ZMod N ↦ x ∈ uncov t).image φ =
        Fintype.piFinset (fun _ : Fin s ↦ comp) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, uncov]
      exact ⟨fun ⟨t, ht, hEq⟩ i ↦ hEq ▸ ht i,
        fun hu ↦ ⟨φ.symm u, fun i ↦ by simpa [φ] using hu i, φ.apply_symm_apply u⟩⟩
    rw [← Finset.card_image_of_injective _ φ.injective, himg, Fintype.card_piFinset,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ t : Fin s → ZMod N, ((uncov t).card : ℝ) = (N : ℝ) * (comp.card : ℝ) ^ s := by
    have hnat : ∑ t : Fin s → ZMod N, (uncov t).card = N * comp.card ^ s :=
      calc ∑ t : Fin s → ZMod N, (uncov t).card
          = ∑ t : Fin s → ZMod N, ∑ x : ZMod N, if x ∈ uncov t then 1 else 0 :=
            Finset.sum_congr rfl fun t _ ↦ by simp
        _ = ∑ x : ZMod N, ∑ t : Fin s → ZMod N, if x ∈ uncov t then 1 else 0 := Finset.sum_comm
        _ = ∑ x : ZMod N, (Finset.univ.filter fun t : Fin s → ZMod N ↦ x ∈ uncov t).card :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
        _ = ∑ _x : ZMod N, comp.card ^ s := Finset.sum_congr rfl fun x _ ↦ hfiber x
        _ = N * comp.card ^ s := by simp [ZMod.card]
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hex_t : ∃ t : Fin s → ZMod N,
      ((uncov t).card : ℝ) ≤ (N : ℝ) * ((comp.card : ℝ) / (N : ℝ)) ^ s := by
    by_contra hgt; push Not at hgt
    have hlt :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ 0⟩) (fun t _ ↦ hgt t)
    have hlhs : ∑ _t : Fin s → ZMod N, (N : ℝ) * ((comp.card : ℝ) / (N : ℝ)) ^ s =
        (N : ℝ) * (comp.card : ℝ) ^ s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow, div_pow]; field_simp
    linarith
  obtain ⟨t, ht_le⟩ := hex_t
  let T : Fin (2 * s) → Finset (ZMod N) := fun j ↦
    if hj : j.1 < s then S₁.image (t ⟨j.1, hj⟩ + ·) else S₂.image (t ⟨j.1 - s, by omega⟩ + ·)
  have hT_free : ∀ j : Fin (2 * s), IsKAPFree k (T j : Set (ZMod N)) := fun j ↦ by
    dsimp only [T]; split_ifs
    exacts [isKAPFree_finset_image_addLeft _ hS₁, isKAPFree_finset_image_addLeft _ hS₂]
  have huncov_eq : Finset.univ \ Finset.univ.biUnion T = uncov t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists,
      Finset.mem_filter, uncov, comp, U₀, Finset.mem_union, not_or]
    constructor
    · intro h i; refine ⟨fun hm ↦ h ⟨i.1, by omega⟩ ?_, fun hm ↦ h ⟨s + i.1, by omega⟩ ?_⟩
      · simp only [T, dite_eq_left i.2]; exact Finset.mem_image.mpr ⟨x - t i, hm, by abel⟩
      · simp only [T, dite_eq_right (show ¬ (s + i.1 < s) by omega)]
        refine Finset.mem_image.mpr ⟨x - t i, hm, ?_⟩
        rw [show (⟨s + i.1 - s, by omega⟩ : Fin s) = i from Fin.ext (by simp)]; abel
    · intro h j hm; dsimp only [T] at hm; split_ifs at hm with hj
      · rcases Finset.mem_image.mp hm with ⟨y, hy, hyEq⟩
        exact (h ⟨j.1, hj⟩).1 ((show y = x - t ⟨j.1, hj⟩ by rw [← hyEq]; abel) ▸ hy)
      · rcases Finset.mem_image.mp hm with ⟨y, hy, hyEq⟩
        exact (h ⟨j.1 - s, by omega⟩).2
          ((show y = x - t ⟨j.1 - s, by omega⟩ by rw [← hyEq]; abel) ▸ hy)
  have hcomp_le : (comp.card : ℝ) / (N : ℝ) ≤ 1 - apFreeDensity k N := by
    have hsum_U : (comp.card : ℝ) + (U₀.card : ℝ) = (N : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_univ, ZMod.card] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U₀) : comp.card + U₀.card = N)
    rw [div_le_iff₀ hN_pos]; linarith
  have hdiff_card : (N : ℝ) - ((Finset.univ.biUnion T).card : ℝ) = ((uncov t).card : ℝ) := by
    have hsum_c : (uncov t).card + (Finset.univ.biUnion T).card = N := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.biUnion T))
      rwa [huncov_eq, Finset.card_univ, ZMod.card] at h1
    have h1 : ((uncov t).card : ℝ) + ((Finset.univ.biUnion T).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_c
    linarith
  have huncov_le : ((uncov t).card : ℝ) ≤ (1 - apFreeDensity k N) ^ s * (N : ℝ) := by
    have hpow := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hcomp_le s; nlinarith
  exact ⟨T, hT_free, hdiff_card ▸ huncov_le, by linarith⟩

/-- Color-augmentation lemma: given a `k`-AP-free `(r - 2s)`-coloring of `ZMod N`, there is a
`k`-AP-free `r`-coloring of `ZMod N` in which the old colors `[r - 2s]` have density at most
`(1 - δ_k(N)) ^ s`. -/
theorem exists_coloring_add_colors {k s N r : ℕ} [NeZero N] (hk : 1 ≤ k)
    (c : ZMod N → Fin (r - 2 * s)) (hc : IsKAPFreeColoring k c) :
    ∃ c' : ZMod N → Fin r, IsKAPFreeColoring k c' ∧
      ((Finset.univ.filter fun x : ZMod N ↦ (c' x).1 < r - 2 * s).card : ℝ) / (N : ℝ) ≤
        (1 - apFreeDensity k N) ^ s ∧
      ((Finset.univ.filter fun x : ZMod N ↦ (c' x).1 < r - 2 * s).card : ℝ) ≤
        (1 - apFreeDensity k N) ^ s * (N : ℝ) := by
  classical
  have hN : 1 ≤ N := NeZero.pos N
  have hlt_r : 0 < r - 2 * s := Nat.pos_of_ne_zero (fun h0 ↦ by have := (c 0).2; omega)
  obtain ⟨T, hT_free, hT_uncov, _⟩ := exists_union_kapFree_dense s hk hN
  let hit (x : ZMod N) : Finset (Fin (2 * s)) := Finset.univ.filter fun j ↦ x ∈ T j
  let c' : ZMod N → Fin r := fun x ↦
    if hx : (hit x).Nonempty then
      ⟨(r - 2 * s) + ((hit x).min' hx).1, by have := ((hit x).min' hx).2; omega⟩
    else ⟨(c x).1, by have := (c x).2; omega⟩
  have hc'_free : IsKAPFreeColoring k c' := fun i ↦ by
    by_cases hi : i.1 < r - 2 * s
    · refine (hc ⟨i.1, hi⟩).subset fun x hx ↦ ?_
      dsimp only [Set.mem_ofPred_eq, c'] at hx ⊢; split_ifs at hx with hne
      · exfalso; have := congrArg Fin.val hx; dsimp only at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hx; dsimp only at this; exact this)
    · let j : Fin (2 * s) := ⟨i.1 - (r - 2 * s), by have := i.2; omega⟩
      refine (hT_free j).subset fun x hx ↦ ?_
      dsimp only [Set.mem_ofPred_eq, c'] at hx; split_ifs at hx with hne
      · have hmin : (hit x).min' hne = j := Fin.ext (by
          have hv := congrArg Fin.val hx; dsimp only at hv; dsimp only [j]; omega)
        have hmem := (hit x).min'_mem hne; rw [hmin] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · exfalso; have hv := congrArg Fin.val hx; dsimp only at hv; have := (c x).2; omega
  have hfilter_sub : Finset.univ.filter (fun x : ZMod N ↦ (c' x).1 < r - 2 * s) ⊆
      Finset.univ \ Finset.univ.biUnion T := fun x hx ↦ by
    have hlt := (Finset.mem_filter.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hmem ↦ ?_⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩
    have hne : (hit x).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    simp only [c', dite_eq_left hne] at hlt; omega
  have hcard_diff : ((Finset.univ \ Finset.univ.biUnion T).card : ℝ) =
      (N : ℝ) - ((Finset.univ.biUnion T).card : ℝ) := by
    have hsum : ((Finset.univ \ Finset.univ.biUnion T).card : ℝ) +
        ((Finset.univ.biUnion T).card : ℝ) = (N : ℝ) := by
      exact_mod_cast (by simpa [Finset.card_univ, ZMod.card] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.biUnion T)))
    linarith
  have hcard_le : ((Finset.univ.filter fun x : ZMod N ↦ (c' x).1 < r - 2 * s).card : ℝ) ≤
      (1 - apFreeDensity k N) ^ s * (N : ℝ) :=
    calc ((Finset.univ.filter fun x : ZMod N ↦ (c' x).1 < r - 2 * s).card : ℝ)
        ≤ ((Finset.univ \ Finset.univ.biUnion T).card : ℝ) :=
          by exact_mod_cast Finset.card_le_card hfilter_sub
      _ = (N : ℝ) - ((Finset.univ.biUnion T).card : ℝ) := hcard_diff
      _ ≤ (1 - apFreeDensity k N) ^ s * (N : ℝ) := hT_uncov
  exact ⟨c', hc'_free, (div_le_iff₀ (by exact_mod_cast hN)).mpr hcard_le, hcard_le⟩

end DenseAPFreeSets

end Papers.arxiv_2606_02541
