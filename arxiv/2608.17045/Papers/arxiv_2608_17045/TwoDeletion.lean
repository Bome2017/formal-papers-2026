module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17045.RecordBox

/-!
# Exact Two-Deletion Reduction, Hard Patterns, and Prime-Crossing Certificates

This module formalizes the exact maximin capacity reduction for two-deletion transitions
($L_-(H, H') = 2$), the half-capacity repair criterion, the classification of gcd-hard
two-deletion exponent patterns, and the positional prime-crossing half certificate from
Subsection 5.3 and Subsection 6.1 of Marco Mantovanelli,
*Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive Highly Composite
Numbers* (`arXiv:2608.17045`), under standard Lean axioms. (The left-packing water-filling
functional and source-profile packing certificates of Subsection 6.2 are formalized in
`Papers.arxiv_2608_17045.PackingCertificate`.)

## Main declarations

- **Two-deletion prime structure and target repair**:
  `deletionDist_eq_two_iff`, `coprime_mul_div_gcd_of_eq_gcd_mul`,
  `factorization_of_eq_gcd_mul_prime_mul_prime`, `deletionDist_eq_two_dichotomy`, `targetGain`,
  `feasibleRepairDivisors`, `targetRepair`.
- **Exact two-deletion reduction and half criterion**:
  `HasDeletionOrder`, `admissibleGeodesicsOrder`, `betaOrder`, `betaOrder_eq`,
  `betaGeo_eq_max_betaOrder`, `betaGeo_eq_betaOrder_self`, `exact_two_deletion_reduction`,
  `one_half_le_betaOrder_iff`, `one_half_le_betaGeo_iff_targetRepair`,
  `exists_half_safe_geodesic_iff_one_half_le_betaGeo`,
  `exists_half_safe_geodesic_iff_targetRepair`.
- **Hard two-deletion patterns**:
  `card_divisors_gcd_div_eq_mul_levels`, `hard_two_deletion_levels`,
  `hard_two_deletion_patterns_distinct`, `hard_two_deletion_patterns_same`.
- **Prime-crossing half certificate**:
  `prime_dvd_div_gcd_iff_factorization_lt`, `prime_crossing_half_betaOrder`,
  `prime_crossing_half_certificate`, `prime_crossing_support_equality`.

## Source correspondence

Subsection 5.3 and Subsection 6.1 of
`hcn_transition_geometry.tex`:
- `\label{eq:l2-gcd-data}`, `\label{eq:target-repair-function}`:
  `deletionDist_eq_two_iff`, `deletionDist_eq_two_dichotomy`, `targetGain`,
  `feasibleRepairDivisors`, `targetRepair`.
- `\label{thm:l2-reduction}`, `\label{eq:l2-full-capacity}`:
  `HasDeletionOrder`, `admissibleGeodesicsOrder`, `betaOrder`, `betaOrder_eq`,
  `betaGeo_eq_max_betaOrder`, `betaGeo_eq_betaOrder_self`, `exact_two_deletion_reduction`.
- `\label{cor:l2-half-criterion}`, `\label{eq:l2-half-criterion}`:
  `one_half_le_betaOrder_iff`, `one_half_le_betaGeo_iff_targetRepair`,
  `exists_half_safe_geodesic_iff_targetRepair`.
- `\label{lem:hard-l2-patterns}`, `\label{eq:hard-22}`:
  `card_divisors_gcd_div_eq_mul_levels`, `hard_two_deletion_levels`,
  `hard_two_deletion_patterns_distinct`, `hard_two_deletion_patterns_same`.
- `\label{thm:prime-crossing}`,
  `\label{eq:prime-crossing-equality}`:
  `prime_crossing_half_betaOrder`, `prime_crossing_half_certificate`,
  `prime_crossing_support_equality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Two-Deletion Prime Structure and Target Repair Function -/

private lemma exists_prime_mul_prime_of_primeFactorsList_length_two {k : ℕ} (hk : 0 < k)
    (hlen : k.primeFactorsList.length = 2) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ k = r * s := by
  cases hps : k.primeFactorsList with
  | nil => simp [hps] at hlen
  | cons r tl =>
    cases tl with
    | nil => simp [hps] at hlen
    | cons s tl' =>
      cases tl' with
      | nil =>
        have hr : r.Prime :=
          Nat.prime_of_mem_primeFactorsList (hps ▸ List.mem_cons_self)
        have hs : s.Prime :=
          Nat.prime_of_mem_primeFactorsList (hps ▸ List.mem_cons_of_mem r List.mem_cons_self)
        have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList hk.ne'
        rw [hps] at hprod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        exact ⟨r, s, hr, hs, hprod.symm⟩
      | cons _ _ => simp [hps] at hlen

/-- Unified multiplicative characterization of two-deletion transitions: for positive `m` and `n`,
`deletionDist m n = 2` holds if and only if `m = Nat.gcd m n * r * s` for two primes `r, s`
(not necessarily distinct). -/
theorem deletionDist_eq_two_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    deletionDist m n = 2 ↔ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ m = Nat.gcd m n * r * s := by
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmg_pos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hg_pos
  rw [← primeFactorsList_div_gcd_length hm.ne' hn.ne']
  refine ⟨fun hlen ↦ ?_, fun ⟨r, s, hr, hs, hm_eq⟩ ↦ ?_⟩
  · obtain ⟨r, s, hr, hs, hk⟩ :=
      exists_prime_mul_prime_of_primeFactorsList_length_two hmg_pos hlen
    refine ⟨r, s, hr, hs, ?_⟩
    calc
      m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
      _ = g * r * s := by rw [hk, mul_assoc]
  · have hdiv_eq : m / g = r * s := by
      conv_lhs => rw [hm_eq]
      rw [mul_assoc, Nat.mul_div_cancel_left _ hg_pos]
    rw [hdiv_eq]
    have hperm := Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hr,
      Nat.primeFactorsList_prime hs]
    rfl

/-- Coprimality between the deleted factor `r * s = m / Nat.gcd m n` and the inserted factor
`n / Nat.gcd m n`. -/
theorem coprime_mul_div_gcd_of_eq_gcd_mul {m n r s : ℕ} (hm : 0 < m)
    (h : m = Nat.gcd m n * r * s) : Nat.Coprime (r * s) (n / Nat.gcd m n) := by
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have hdiv : m / Nat.gcd m n = r * s :=
    Nat.eq_of_mul_eq_mul_left hg_pos
      ((Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).trans (h.trans (mul_assoc _ r s)))
  rw [← hdiv]
  exact Nat.coprime_div_gcd_div_gcd hg_pos

/-- Primewise exponent equations when `m = Nat.gcd m n * r * s` for primes `r, s`. -/
theorem factorization_of_eq_gcd_mul_prime_mul_prime {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r.Prime) (hs : s.Prime) (h : m = Nat.gcd m n * r * s) :
    ((r ≠ s → m.factorization r = n.factorization r + 1 ∧
        m.factorization s = n.factorization s + 1) ∧
      (r = s → m.factorization r = n.factorization r + 2) ∧
      ∀ p : ℕ, p ≠ r → p ≠ s → m.factorization p ≤ n.factorization p) := by
  have hcop := coprime_mul_div_gcd_of_eq_gcd_mul hm h
  let g := Nat.gcd m n
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_left n hm).ne'
  have hC_pos : 0 < n / g :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) (Nat.gcd_pos_of_pos_left n hm)
  have hn_eq : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hm_f : ∀ p, m.factorization p =
      g.factorization p + r.factorization p + s.factorization p := fun p ↦ by
    have hm_g : m = g * r * s := h
    conv_lhs => rw [hm_g]
    rw [Nat.factorization_mul (mul_ne_zero hg_ne hr.ne_zero) hs.ne_zero,
      Nat.factorization_mul hg_ne hr.ne_zero, Finsupp.coe_add, Finsupp.coe_add,
      Pi.add_apply, Pi.add_apply]
  have hn_f : ∀ p, n.factorization p = g.factorization p + (n / g).factorization p := fun p ↦ by
    conv_lhs => rw [hn_eq]
    rw [Nat.factorization_mul hg_ne hC_pos.ne', Finsupp.coe_add, Pi.add_apply]
  have hr_cop : ¬ r ∣ (n / g) := fun hdvd ↦
    hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right r s) hdvd)
  have hs_cop : ¬ s ∣ (n / g) := fun hdvd ↦
    hs.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left s r) hdvd)
  have hCr : (n / g).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_cop
  have hCs : (n / g).factorization s = 0 := Nat.factorization_eq_zero_of_not_dvd hs_cop
  refine ⟨fun hrs ↦ ⟨?_, ?_⟩, fun hrs ↦ ?_, fun p hpr hps ↦ ?_⟩
  · have hmr := hm_f r; have hnr := hn_f r
    simp only [hr.factorization, hs.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hrs] at hmr
    rw [hCr] at hnr; omega
  · have hms := hm_f s; have hns := hn_f s
    simp only [hr.factorization, hs.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hrs.symm] at hms
    rw [hCs] at hns; omega
  · subst hrs
    have hmr := hm_f r; have hnr := hn_f r
    simp only [hr.factorization, Finsupp.single_eq_same] at hmr
    rw [hCr] at hnr; omega
  · have hmp := hm_f p; have hnp := hn_f p
    simp only [hr.factorization, hs.factorization, Finsupp.single_eq_of_ne hpr,
      Finsupp.single_eq_of_ne hps] at hmp
    omega

/-- Exact prime-coordinate dichotomy for `deletionDist m n = 2`: either two distinct primes drop by
`1` in exponent, or a single prime drops by `2`. -/
theorem deletionDist_eq_two_dichotomy {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : deletionDist m n = 2) :
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧
        m.factorization r = n.factorization r + 1 ∧
        m.factorization s = n.factorization s + 1 ∧
        m = Nat.gcd m n * r * s ∧
        ∀ p : ℕ, p ≠ r → p ≠ s → m.factorization p ≤ n.factorization p) ∨
      (∃ r : ℕ, r.Prime ∧
        m.factorization r = n.factorization r + 2 ∧
        m = Nat.gcd m n * r * r ∧
        ∀ p : ℕ, p ≠ r → m.factorization p ≤ n.factorization p) := by
  obtain ⟨r, s, hr, hs, hm_eq⟩ := (deletionDist_eq_two_iff hm hn).mp hd
  obtain ⟨hdist, hsame, hother⟩ :=
    factorization_of_eq_gcd_mul_prime_mul_prime hm hn hr hs hm_eq
  by_cases hrs : r = s
  · subst hrs
    exact Or.inr ⟨r, hr, hsame rfl, hm_eq, fun p hpr ↦ hother p hpr hpr⟩
  · exact Or.inl ⟨r, s, hr, hs, hrs, (hdist hrs).1, (hdist hrs).2, hm_eq, hother⟩

/-- Relative divisor gain $\Gamma_g(Q) = d(g Q) / d(g)$ of inserting a target factor `Q` onto
`g`. -/
def targetGain (g Q : ℕ) : ℚ := ((g * Q).divisors.card : ℚ) / (g.divisors.card : ℚ)

/-- Definitional unfolding of `targetGain`. -/
theorem targetGain_def (g Q : ℕ) :
    targetGain g Q = ((g * Q).divisors.card : ℚ) / (g.divisors.card : ℚ) := rfl

/-- At `Q = 1`, `targetGain g 1 = 1` for every `0 < g`. -/
@[simp, grind =] theorem targetGain_one {g : ℕ} (hg : 0 < g) : targetGain g 1 = 1 := by
  have hne : (g.divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg.ne'⟩).ne'
  rw [targetGain_def, mul_one, div_self hne]

/-- For positive `g` and `Q`, `0 < targetGain g Q`. -/
theorem targetGain_pos {g Q : ℕ} (hg : 0 < g) (hQ : 0 < Q) : 0 < targetGain g Q := by
  have hgQ_pos : 0 < (g * Q).divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (mul_pos hg hQ).ne'⟩
  have hg_pos : 0 < g.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg.ne'⟩
  rw [targetGain_def]
  exact div_pos (by exact_mod_cast hgQ_pos) (by exact_mod_cast hg_pos)

/-- Monotonicity of `targetGain g` under divisibility for positive `g, Q₁, Q₂`. -/
theorem targetGain_le_of_dvd {g Q₁ Q₂ : ℕ} (hg : 0 < g) (hQ₂ : 0 < Q₂) (hdvd : Q₁ ∣ Q₂) :
    targetGain g Q₁ ≤ targetGain g Q₂ := by
  rw [targetGain_def, targetGain_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card
    (Nat.divisors_subset_of_dvd (mul_pos hg hQ₂).ne' (mul_dvd_mul_left g hdvd))

/-- Finite set of ceiling-feasible partial target factors $Q \mid C$ satisfying $Q \le C / s$. -/
def feasibleRepairDivisors (s C : ℕ) : Finset ℕ :=
  C.divisors.filter fun Q ↦ Q ≤ C / s

/-- Definitional unfolding of `feasibleRepairDivisors`. -/
theorem feasibleRepairDivisors_def (s C : ℕ) :
    feasibleRepairDivisors s C = C.divisors.filter fun Q ↦ Q ≤ C / s := rfl

/-- Membership characterization for `feasibleRepairDivisors s C`. -/
@[simp, grind =] theorem mem_feasibleRepairDivisors_iff {s C Q : ℕ} :
    Q ∈ feasibleRepairDivisors s C ↔ Q ∣ C ∧ C ≠ 0 ∧ Q ≤ C / s := by
  rw [feasibleRepairDivisors_def, Finset.mem_filter, Nat.mem_divisors, and_assoc]

/-- Multiplicative form of membership in `feasibleRepairDivisors s C` when `0 < s` and `0 < C`. -/
theorem mem_feasibleRepairDivisors_iff_mul_le {s C Q : ℕ} (hs : 0 < s) (hC : 0 < C) :
    Q ∈ feasibleRepairDivisors s C ↔ Q ∣ C ∧ Q * s ≤ C := by
  rw [mem_feasibleRepairDivisors_iff, Nat.le_div_iff_mul_le hs]
  exact ⟨fun ⟨hd, _, hle⟩ ↦ ⟨hd, hle⟩, fun ⟨hd, hle⟩ ↦ ⟨hd, hC.ne', hle⟩⟩

/-- Every `Q ∈ feasibleRepairDivisors s C` is strictly positive. -/
theorem pos_of_mem_feasibleRepairDivisors {s C Q : ℕ} (hQ : Q ∈ feasibleRepairDivisors s C) :
    0 < Q :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp hQ).1

/-- Feasibility of `Q = 1` in any two-deletion transition `m = g * r * s < n = g * C`. -/
theorem one_mem_feasibleRepairDivisors_of_lt {m n r s : ℕ} (hm : 0 < m) (hmn : m < n)
    (hr : r.Prime) (hs : s.Prime) (h : m = Nat.gcd m n * r * s) :
    1 ∈ feasibleRepairDivisors s (n / Nat.gcd m n) := by
  let g := Nat.gcd m n
  let C := n / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hn_eq : g * C = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hn_eq; omega
  rw [mem_feasibleRepairDivisors_iff_mul_le hs.pos hC_pos]
  refine ⟨one_dvd C, ?_⟩
  have hrs_lt_C : r * s < C := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    have hgm : g * (r * s) = m := (h.trans (mul_assoc g r s)).symm
    rw [hgm, hn_eq]
    exact hmn
  calc
    1 * s = s := one_mul s
    _ ≤ r * s := Nat.le_mul_of_pos_left s hr.pos
    _ ≤ C := hrs_lt_C.le

/-- Nonemptiness of `feasibleRepairDivisors s (n / Nat.gcd m n)` when `m = g * r * s < n`. -/
theorem feasibleRepairDivisors_nonempty_of_lt {m n r s : ℕ} (hm : 0 < m) (hmn : m < n)
    (hr : r.Prime) (hs : s.Prime) (h : m = Nat.gcd m n * r * s) :
    (feasibleRepairDivisors s (n / Nat.gcd m n)).Nonempty :=
  ⟨1, one_mem_feasibleRepairDivisors_of_lt hm hmn hr hs h⟩

/-- Target repair function $R_s(C; g) = \max_{Q \mid C,\, Q \le C / s} \Gamma_g(Q)$, returning `0`
only when `feasibleRepairDivisors s C` is empty. -/
def targetRepair (s C g : ℕ) : ℚ :=
  if h : (feasibleRepairDivisors s C).Nonempty then
    (feasibleRepairDivisors s C).sup' h (targetGain g)
  else 0

/-- Definitional unfolding of `targetRepair`. -/
theorem targetRepair_def (s C g : ℕ) :
    targetRepair s C g =
      if h : (feasibleRepairDivisors s C).Nonempty then
        (feasibleRepairDivisors s C).sup' h (targetGain g)
      else 0 := rfl

/-- Expression of `targetRepair s C g` as `Finset.sup'` when `feasibleRepairDivisors s C` is
nonempty. -/
theorem targetRepair_eq_sup' {s C g : ℕ} (hne : (feasibleRepairDivisors s C).Nonempty) :
    targetRepair s C g = (feasibleRepairDivisors s C).sup' hne (targetGain g) := by
  rw [targetRepair_def]; split_ifs; rfl

/-- Degenerate value `targetRepair s C g = 0` when `feasibleRepairDivisors s C` is empty. -/
theorem targetRepair_of_not_nonempty {s C g : ℕ}
    (h : ¬ (feasibleRepairDivisors s C).Nonempty) : targetRepair s C g = 0 := by
  rw [targetRepair_def]; split_ifs; rfl

/-- Every feasible divisor `Q ∈ feasibleRepairDivisors s C` gives a lower bound on
`targetRepair s C g`. -/
theorem le_targetRepair_of_mem {s C g Q : ℕ} (hQ : Q ∈ feasibleRepairDivisors s C) :
    targetGain g Q ≤ targetRepair s C g := by
  have hne : (feasibleRepairDivisors s C).Nonempty := ⟨Q, hQ⟩
  rw [targetRepair_eq_sup' hne]
  exact Finset.le_sup' (targetGain g) hQ

/-- Upper-bound equivalence for `targetRepair s C g` when `feasibleRepairDivisors s C` is
nonempty. -/
theorem targetRepair_le_iff {s C g : ℕ} (hne : (feasibleRepairDivisors s C).Nonempty) {B : ℚ} :
    targetRepair s C g ≤ B ↔ ∀ Q ∈ feasibleRepairDivisors s C, targetGain g Q ≤ B := by
  rw [targetRepair_eq_sup' hne, Finset.sup'_le_iff]

/-- Attainment of `targetRepair s C g` at some `Q ∈ feasibleRepairDivisors s C`. -/
theorem exists_mem_feasibleRepairDivisors_targetGain_eq {s C g : ℕ}
    (hne : (feasibleRepairDivisors s C).Nonempty) :
    ∃ Q ∈ feasibleRepairDivisors s C, targetGain g Q = targetRepair s C g := by
  rw [targetRepair_eq_sup' hne]
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_mem_eq_sup' hne (targetGain g)
  exact ⟨Q, hQ, hmax.symm⟩

/-- In any two-deletion transition `m = g * r * s < n`, `1 ≤ targetRepair s (n / g) g`. -/
theorem one_le_targetRepair_of_lt {m n r s : ℕ} (hm : 0 < m) (hmn : m < n)
    (hr : r.Prime) (hs : s.Prime) (h : m = Nat.gcd m n * r * s) :
    1 ≤ targetRepair s (n / Nat.gcd m n) (Nat.gcd m n) := by
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  calc
    (1 : ℚ) = targetGain (Nat.gcd m n) 1 := (targetGain_one hg_pos).symm
    _ ≤ targetRepair s (n / Nat.gcd m n) (Nat.gcd m n) :=
      le_targetRepair_of_mem (one_mem_feasibleRepairDivisors_of_lt hm hmn hr hs h)

/-! ### Exact Two-Deletion Reduction -/

/-- A path `γ` executes deletion order `r | s` if there exist step indices `i₁ < i₂` along `γ`
such that step `i₁` divides by `r` and step `i₂` divides by `s`. -/
def HasDeletionOrder (r s : ℕ) (γ : List ℕ) : Prop :=
  ∃ i₁ i₂ : ℕ, ∃ (_ : i₁ < i₂) (_ : i₂ + 1 < γ.length),
    γ[i₁] = γ[i₁ + 1] * r ∧ γ[i₂] = γ[i₂ + 1] * s

/-- Definitional unfolding of `HasDeletionOrder`. -/
theorem hasDeletionOrder_def (r s : ℕ) (γ : List ℕ) :
    HasDeletionOrder r s γ =
      (∃ i₁ i₂ : ℕ, ∃ (_ : i₁ < i₂) (_ : i₂ + 1 < γ.length),
        γ[i₁] = γ[i₁ + 1] * r ∧ γ[i₂] = γ[i₂ + 1] * s) := rfl

/-- Equivalence form of `HasDeletionOrder`. -/
@[simp, grind =] theorem hasDeletionOrder_iff {r s : ℕ} {γ : List ℕ} :
    HasDeletionOrder r s γ ↔
      ∃ i₁ i₂ : ℕ, ∃ (_ : i₁ < i₂) (_ : i₂ + 1 < γ.length),
        γ[i₁] = γ[i₁ + 1] * r ∧ γ[i₂] = γ[i₂ + 1] * s := Iff.rfl

instance instDecidablePredHasDeletionOrder (r s : ℕ) :
    DecidablePred (HasDeletionOrder r s) := fun γ ↦
  decidable_of_iff
    (∃ i₂ : Fin (γ.length - 1), ∃ i₁ : Fin i₂.1,
      γ[i₁.1] = γ[i₁.1 + 1] * r ∧ γ[i₂.1] = γ[i₂.1 + 1] * s)
    (by
      rw [hasDeletionOrder_iff]
      refine ⟨fun ⟨i₂, i₁, hdiv⟩ ↦ ⟨i₁.1, i₂.1, i₁.2, by omega, hdiv⟩,
        fun ⟨i₁, i₂, hlt, hi₂, hdiv⟩ ↦ ⟨⟨i₂, by omega⟩, ⟨i₁, hlt⟩, hdiv⟩⟩)

/-- Finite set of `H'`-admissible geodesics from `H` to `H'` realizing deletion order `r | s`. -/
def admissibleGeodesicsOrder (H H' r s : ℕ) : Finset (List ℕ) :=
  (admissibleGeodesics H' H H').filter (HasDeletionOrder r s)

/-- Definitional unfolding of `admissibleGeodesicsOrder`. -/
theorem admissibleGeodesicsOrder_def (H H' r s : ℕ) :
    admissibleGeodesicsOrder H H' r s =
      (admissibleGeodesics H' H H').filter (HasDeletionOrder r s) := rfl

/-- Membership characterization for `admissibleGeodesicsOrder`. -/
@[simp, grind =] theorem mem_admissibleGeodesicsOrder {H H' r s : ℕ} {γ : List ℕ} :
    γ ∈ admissibleGeodesicsOrder H H' r s ↔
      IsAdmissibleGeodesic H' H H' γ ∧ HasDeletionOrder r s γ := by
  rw [admissibleGeodesicsOrder_def, Finset.mem_filter, mem_admissibleGeodesics]

/-- Normalized optimal capacity $\beta_{r \mid s}$ among `H'`-admissible geodesics realizing
deletion order `r | s`. -/
def betaOrder (H H' r s : ℕ) : ℚ :=
  (((admissibleGeodesicsOrder H H' r s).sup geodesicCap : ℕ) : ℚ) / (H.divisors.card : ℚ)

/-- Definitional unfolding of `betaOrder`. -/
theorem betaOrder_def (H H' r s : ℕ) :
    betaOrder H H' r s =
      (((admissibleGeodesicsOrder H H' r s).sup geodesicCap : ℕ) : ℚ) /
        (H.divisors.card : ℚ) := rfl

private lemma div_gcd_step_insertion {n u q : ℕ} (hu : 0 < u) (hn : 0 < n) (hq : q.Prime)
    (hlt : u.factorization q < n.factorization q) :
    (u * q) / Nat.gcd (u * q) n = u / Nat.gcd u n := by
  have huq_pos : 0 < u * q := mul_pos hu hq.pos
  have h1_pos : 0 < (u * q) / Nat.gcd (u * q) n :=
    Nat.div_pos (Nat.le_of_dvd huq_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n huq_pos)
  have h2_pos : 0 < u / Nat.gcd u n :=
    Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left n hu)
  refine Nat.eq_of_factorization_eq h1_pos.ne' h2_pos.ne' fun p ↦ ?_
  rw [factorization_div_gcd huq_pos.ne' hn.ne', factorization_div_gcd hu.ne' hn.ne',
    Nat.factorization_mul hu.ne' hq.ne_zero, hq.factorization, Finsupp.coe_add, Pi.add_apply]
  by_cases hpq : p = q
  · subst hpq; simp only [Finsupp.single_eq_same]; omega
  · simp only [Finsupp.single_eq_of_ne hpq, add_zero]

private lemma div_gcd_step_deletion {n v p : ℕ} (hv : 0 < v) (hn : 0 < n) (hp : p.Prime)
    (hlt : n.factorization p < (v * p).factorization p) :
    (v * p) / Nat.gcd (v * p) n = (v / Nat.gcd v n) * p := by
  have hvp_pos : 0 < v * p := mul_pos hv hp.pos
  have h1_pos : 0 < (v * p) / Nat.gcd (v * p) n :=
    Nat.div_pos (Nat.le_of_dvd hvp_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left n hvp_pos)
  have h2_pos : 0 < v / Nat.gcd v n :=
    Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left n hv)
  have hv_le : n.factorization p ≤ v.factorization p := by
    rw [Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same] at hlt
    omega
  refine Nat.eq_of_factorization_eq h1_pos.ne' (mul_pos h2_pos hp.pos).ne' fun q ↦ ?_
  rw [factorization_div_gcd hvp_pos.ne' hn.ne', Nat.factorization_mul h2_pos.ne' hp.ne_zero,
    Finsupp.coe_add, Pi.add_apply, factorization_div_gcd hv.ne' hn.ne',
    Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization, Finsupp.coe_add, Pi.add_apply]
  by_cases hqp : q = p
  · subst hqp; simp only [Finsupp.single_eq_same]; omega
  · simp only [Finsupp.single_eq_of_ne hqp, add_zero]

private lemma geodesic_div_gcd_dvd_and_card_le {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hj : j < γ.length),
      (γ[j] / Nat.gcd γ[j] n) ∣ (γ[i] / Nat.gcd γ[i] n) ∧
        (γ[j] / Nat.gcd γ[j] n = γ[i] / Nat.gcd γ[i] n →
          (γ[i]).divisors.card ≤ (γ[j]).divisors.card) := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have hij_d : i + d < γ.length := by omega
    obtain ⟨hdvd, hcard⟩ := ih (Nat.le_add_right i d) hij_d
    have hmo := (List.isChain_iff_getElem.mp hγ.isChain_monotone) (i + d) (by omega)
    rw [isMonotoneStep_iff] at hmo
    rcases hmo with ⟨hu_pos, hv_pos, q, hq, ⟨hmul, hlt⟩ | ⟨hdiv, hlt⟩⟩
    · have heq : γ[i + (d + 1)] / Nat.gcd γ[i + (d + 1)] n =
          γ[i + d] / Nat.gcd γ[i + d] n := by
        have hidx : i + (d + 1) = i + d + 1 := by omega
        simp only [hidx, hmul]
        exact div_gcd_step_insertion hu_pos hγ.pos_right hq hlt
      refine ⟨heq ▸ hdvd, fun hsame ↦ (hcard (heq ▸ hsame)).trans ?_⟩
      have hidx : i + (d + 1) = i + d + 1 := by omega
      simp only [hidx, hmul]
      exact (card_divisors_lt_mul_prime hu_pos hq).le
    · have hidx : i + (d + 1) = i + d + 1 := by omega
      have hmul_div : γ[i + d] / Nat.gcd γ[i + d] n =
          (γ[i + (d + 1)] / Nat.gcd γ[i + (d + 1)] n) * q := by
        simp only [hidx] at hv_pos ⊢
        conv_lhs => rw [hdiv]
        exact div_gcd_step_deletion hv_pos hγ.pos_right hq (hdiv ▸ hlt)
      refine ⟨(dvd_mul_right _ q).trans (hmul_div ▸ hdvd), fun hsame ↦ ?_⟩
      exfalso
      have hpos_next : 0 < γ[i + (d + 1)] / Nat.gcd γ[i + (d + 1)] n := by
        have hz := hγ.pos_of_mem (List.getElem_mem hj)
        exact Nat.div_pos (Nat.le_of_dvd hz (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left n hz)
      have hpos_i : 0 < γ[i] / Nat.gcd γ[i] n := by
        have hz := hγ.pos_of_mem (List.getElem_mem (by omega : i < γ.length))
        exact Nat.div_pos (Nat.le_of_dvd hz (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left n hz)
      have hle_d : γ[i + d] / Nat.gcd γ[i + d] n ≤ γ[i] / Nat.gcd γ[i] n :=
        Nat.le_of_dvd hpos_i hdvd
      have hlt_q : γ[i + (d + 1)] / Nat.gcd γ[i + (d + 1)] n <
          (γ[i + (d + 1)] / Nat.gcd γ[i + (d + 1)] n) * q :=
        lt_mul_of_one_lt_right hpos_next hq.one_lt
      omega

private lemma div_gcd_step_of_div_prime {m n k r : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) (hk : k + 1 < γ.length) (hr : r.Prime)
    (hdiv : γ[k] = γ[k + 1] * r) :
    γ[k] / Nat.gcd γ[k] n = (γ[k + 1] / Nat.gcd γ[k + 1] n) * r := by
  have hmo := (List.isChain_iff_getElem.mp hγ.isChain_monotone) k (by omega)
  rw [isMonotoneStep_iff] at hmo
  rcases hmo with ⟨hu_pos, hv_pos, q, hq, ⟨hmul, _⟩ | ⟨hdiv_q, hlt⟩⟩
  · exfalso
    have h1 := lt_mul_of_one_lt_right hv_pos hr.one_lt
    have h2 := lt_mul_of_one_lt_right hu_pos hq.one_lt
    omega
  · have hqr : q = r := Nat.mul_left_cancel hv_pos (hdiv_q.symm.trans hdiv)
    subst hqr
    conv_lhs => rw [hdiv]
    exact div_gcd_step_deletion hv_pos hγ.pos_right hq (hdiv ▸ hlt)

private lemma chain_exists_one_deletion {n : ℕ} (hn : 0 < n) :
    ∀ {l : List ℕ} {u s : ℕ}, 0 < u → s.Prime → l.head? = some u → l.getLast? = some n →
      l.IsChain (IsMonotoneStep n) → u / Nat.gcd u n = s →
      ∃ (j : ℕ) (_ : j + 1 < l.length), l[j] = l[j + 1] * s := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hhd; simp at hhd
  | cons u rest ih =>
    intro u₀ s hu hs hhd hlast hmo hrem
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      rw [Nat.gcd_self, Nat.div_self hn] at hrem
      exact absurd hrem.symm hs.ne_one
    | cons v tl =>
      rw [List.isChain_cons_cons] at hmo
      rcases hmo.1 with ⟨_, hv_pos, q, hq, ⟨hmul, hlt⟩ | ⟨hdiv, hlt⟩⟩
      · have hrem_v : v / Nat.gcd v n = s := by
          rw [hmul, div_gcd_step_insertion hu hn hq hlt, hrem]
        obtain ⟨j, hj, hstep⟩ := ih hv_pos hs rfl (by simpa using hlast) hmo.2 hrem_v
        exact ⟨j + 1, Nat.succ_lt_succ hj, hstep⟩
      · have hrem_u : u / Nat.gcd u n = (v / Nat.gcd v n) * q := by
          conv_lhs => rw [hdiv]
          exact div_gcd_step_deletion hv_pos hn hq (hdiv ▸ hlt)
        rw [hrem] at hrem_u
        have hqs : q = s :=
          (Nat.prime_dvd_prime_iff_eq hq hs).mp ⟨v / Nat.gcd v n, by rw [hrem_u, mul_comm]⟩
        subst hqs
        exact ⟨0, by simp, hdiv⟩

private lemma chain_exists_two_deletions {n : ℕ} (hn : 0 < n) :
    ∀ {l : List ℕ} {u r s : ℕ}, 0 < u → r.Prime → s.Prime →
      l.head? = some u → l.getLast? = some n → l.IsChain (IsMonotoneStep n) →
      u / Nat.gcd u n = r * s →
      HasDeletionOrder r s l ∨ HasDeletionOrder s r l := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _ _ hhd; simp at hhd
  | cons u rest ih =>
    intro u₀ r s hu hr hs hhd hlast hmo hrem
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      rw [Nat.gcd_self, Nat.div_self hn] at hrem
      have hgt : 1 < r * s := by nlinarith [hr.one_lt, hs.one_lt]
      omega
    | cons v tl =>
      rw [List.isChain_cons_cons] at hmo
      rcases hmo.1 with ⟨_, hv_pos, q, hq, ⟨hmul, hlt⟩ | ⟨hdiv, hlt⟩⟩
      · have hrem_v : v / Nat.gcd v n = r * s := by
          rw [hmul, div_gcd_step_insertion hu hn hq hlt, hrem]
        rcases ih hv_pos hr hs rfl (by simpa using hlast) hmo.2 hrem_v with
          ⟨i₁, i₂, h12, hi₂, hs1, hs2⟩ | ⟨i₁, i₂, h12, hi₂, hs1, hs2⟩
        · exact Or.inl ⟨i₁ + 1, i₂ + 1, Nat.succ_lt_succ h12, Nat.succ_lt_succ hi₂, hs1, hs2⟩
        · exact Or.inr ⟨i₁ + 1, i₂ + 1, Nat.succ_lt_succ h12, Nat.succ_lt_succ hi₂, hs1, hs2⟩
      · have hrem_u : u / Nat.gcd u n = (v / Nat.gcd v n) * q := by
          conv_lhs => rw [hdiv]
          exact div_gcd_step_deletion hv_pos hn hq (hdiv ▸ hlt)
        rw [hrem] at hrem_u
        have hq_dvd : q ∣ r * s := ⟨v / Nat.gcd v n, by rw [hrem_u, mul_comm]⟩
        rcases hq.dvd_mul.mp hq_dvd with hqr | hqs
        · have hq_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
          subst hq_eq
          have hv_rem : v / Nat.gcd v n = s :=
            Nat.mul_right_cancel hq.pos (by rw [← hrem_u, mul_comm])
          obtain ⟨j, hj, hstep⟩ :=
            chain_exists_one_deletion hn hv_pos hs rfl (by simpa using hlast) hmo.2 hv_rem
          exact Or.inl ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, hdiv, hstep⟩
        · have hq_eq : q = s := (Nat.prime_dvd_prime_iff_eq hq hs).mp hqs
          subst hq_eq
          have hv_rem : v / Nat.gcd v n = r :=
            Nat.mul_right_cancel hq.pos hrem_u.symm
          obtain ⟨j, hj, hstep⟩ :=
            chain_exists_one_deletion hn hv_pos hr rfl (by simpa using hlast) hmo.2 hv_rem
          exact Or.inr ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, hdiv, hstep⟩

/-- Every directed geodesic in a two-deletion transition `m = Nat.gcd m n * r * s` realizes either
deletion order `r | s` or deletion order `s | r`. -/
theorem hasDeletionOrder_or_symm_of_eq_gcd_mul {m n r s : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) (hr : r.Prime) (hs : s.Prime)
    (hm : m = Nat.gcd m n * r * s) :
    HasDeletionOrder r s γ ∨ HasDeletionOrder s r γ := by
  have hg_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hγ.pos_left
  have hrem : m / Nat.gcd m n = r * s :=
    Nat.eq_of_mul_eq_mul_left hg_pos
      ((Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).trans (hm.trans (mul_assoc _ r s)))
  exact chain_exists_two_deletions hγ.pos_right hγ.pos_left hr hs
    hγ.head?_eq hγ.getLast?_eq hγ.isChain_monotone hrem

private lemma geodesicCap_upper_of_hasDeletionOrder {H H' r s : ℕ} {γ : List ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hγ : IsAdmissibleGeodesic H' H H' γ) (hord : HasDeletionOrder r s γ) :
    ∃ Q ∈ feasibleRepairDivisors s (H' / Nat.gcd H H'),
      geodesicCap γ ≤ min (H / r).divisors.card (Nat.gcd H H' * Q).divisors.card := by
  obtain ⟨hgeo, hadm⟩ := isAdmissibleGeodesic_iff.mp hγ
  obtain ⟨i₁, i₂, h12, hi₂, hdiv1, hdiv2⟩ := hord
  let g := Nat.gcd H H'
  let C := H' / g
  have hH'_pos : 0 < H' := h.pos_right
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hH'_eq : g * C = H' := Nat.mul_div_cancel' (Nat.gcd_dvd_right H H')
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hH'_eq; omega
  have hdel_pos : 0 < deletionDist H H' := by
    have hd2 : deletionDist H H' = 2 :=
      (deletionDist_eq_two_iff h.pos_left h.pos_right).mpr ⟨r, s, hr, hs, hH⟩
    omega
  have hrem0 : γ[0] / Nat.gcd γ[0] H' = r * s := by
    rw [hgeo.getElem_zero hgeo.length_pos]
    exact Nat.eq_of_mul_eq_mul_left hg_pos
      ((Nat.mul_div_cancel' (Nat.gcd_dvd_left H H')).trans (hH.trans (mul_assoc g r s)))
  have hstep1 := div_gcd_step_of_div_prime hgeo (by omega : i₁ + 1 < γ.length) hr hdiv1
  have hstep2 := div_gcd_step_of_div_prime hgeo hi₂ hs hdiv2
  have hdvd_0_i1 := (geodesic_div_gcd_dvd_and_card_le hgeo (Nat.zero_le i₁) (by omega)).1
  have hdvd_i1_i2 := (geodesic_div_gcd_dvd_and_card_le hgeo (by omega : i₁ + 1 ≤ i₂) (by omega)).1
  set remAfter := γ[i₂ + 1] / Nat.gcd γ[i₂ + 1] H'
  have hremAfter_pos : 0 < remAfter := by
    have hz := hgeo.pos_of_mem (List.getElem_mem hi₂)
    exact Nat.div_pos (Nat.le_of_dvd hz (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left H' hz)
  have hmul_dvd : remAfter * s * r ∣ r * s := by
    rw [← hrem0]
    refine dvd_trans ?_ hdvd_0_i1
    rw [hstep1]
    exact mul_dvd_mul_right (hstep2 ▸ hdvd_i1_i2) r
  have hremAfter_eq_one : remAfter = 1 := by
    have hle := Nat.le_of_dvd (mul_pos hr.pos hs.pos) hmul_dvd
    have hrs_pos : 0 < r * s := mul_pos hr.pos hs.pos
    have hmul_le : remAfter * (r * s) ≤ 1 * (r * s) := by linarith
    exact le_antisymm (Nat.le_of_mul_le_mul_right hmul_le hrs_pos) hremAfter_pos
  have hrem_i1_eq : γ[i₁] / Nat.gcd γ[i₁] H' = r * s := by
    apply Nat.dvd_antisymm (hrem0 ▸ hdvd_0_i1)
    rw [hstep1, mul_comm r s]
    refine mul_dvd_mul_right ?_ r
    have : s ∣ γ[i₂] / Nat.gcd γ[i₂] H' := by rw [hstep2, hremAfter_eq_one, one_mul]
    exact this.trans hdvd_i1_i2
  obtain ⟨hlen2, p₀, hp₀, _, hH_div0, _⟩ := h.tunnelling_first_step_deletion hγ hdel_pos
  have hstep0 := div_gcd_step_of_div_prime hgeo (by omega : 0 + 1 < γ.length) hp₀
    (by simpa [hgeo.getElem_zero hgeo.length_pos] using hH_div0)
  have hi₁_zero : i₁ = 0 := by
    by_contra hne0
    have h1_le : 1 ≤ i₁ := by omega
    have hdvd1 := (geodesic_div_gcd_dvd_and_card_le hgeo h1_le (by omega)).1
    rw [hrem_i1_eq] at hdvd1
    have h1_pos : 0 < γ[1] / Nat.gcd γ[1] H' := by
      have hz := hgeo.pos_of_mem (List.getElem_mem (by omega : 1 < γ.length))
      exact Nat.div_pos (Nat.le_of_dvd hz (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left H' hz)
    have hle1 := Nat.le_of_dvd h1_pos hdvd1
    change γ[0] / Nat.gcd γ[0] H' = (γ[1] / Nat.gcd γ[1] H') * p₀ at hstep0
    rw [hrem0] at hstep0
    have hlt1 := lt_mul_of_one_lt_right h1_pos hp₀.one_lt
    omega
  subst hi₁_zero
  have hγ1_eq : γ[1] = H / r := by
    have h0 : γ[0] = H := hgeo.getElem_zero hgeo.length_pos
    rw [h0] at hdiv1
    rw [hdiv1, Nat.mul_div_cancel _ hr.pos]
  let u₃ := γ[i₂ + 1]
  have hu₃_dvd_H' : u₃ ∣ H' := by
    have hgcd_eq : Nat.gcd u₃ H' = u₃ := by
      have hmul_gcd := Nat.div_mul_cancel (Nat.gcd_dvd_left u₃ H')
      change remAfter * Nat.gcd u₃ H' = u₃ at hmul_gcd
      rwa [hremAfter_eq_one, one_mul] at hmul_gcd
    exact hgcd_eq ▸ Nat.gcd_dvd_right u₃ H'
  have hg_dvd_u₃ : g ∣ u₃ := (hgeo.gcd_dvd_and_dvd_lcm_of_mem (List.getElem_mem hi₂)).1
  let Q := u₃ / g
  have hu₃_eq : g * Q = u₃ := Nat.mul_div_cancel' hg_dvd_u₃
  have hQ_dvd_C : Q ∣ C := by
    obtain ⟨K, hK⟩ := hu₃_dvd_H'
    refine ⟨K, Nat.mul_left_cancel hg_pos ?_⟩
    rw [hH'_eq, hK, ← hu₃_eq, mul_assoc]
  have hQs_le_C : Q * s ≤ C := by
    have hle_H' : γ[i₂] ≤ H' := hadm γ[i₂] (List.getElem_mem (by omega))
    have hdiv2_u₃ : γ[i₂] = u₃ * s := hdiv2
    rw [hdiv2_u₃, ← hu₃_eq, ← hH'_eq, mul_assoc] at hle_H'
    exact Nat.le_of_mul_le_mul_left hle_H' hg_pos
  have hQ_mem : Q ∈ feasibleRepairDivisors s C :=
    (mem_feasibleRepairDivisors_iff_mul_le hs.pos hC_pos).mpr ⟨hQ_dvd_C, hQs_le_C⟩
  refine ⟨Q, hQ_mem, le_min ?_ ?_⟩
  · rw [← hγ1_eq]
    exact geodesicCap_le_of_mem (List.getElem_mem (by omega))
  · rw [hu₃_eq]
    exact geodesicCap_le_of_mem (List.getElem_mem hi₂)

private lemma exists_admissible_hasDeletionOrder_of_mem_feasible {H H' r s Q : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hQ : Q ∈ feasibleRepairDivisors s (H' / Nat.gcd H H')) :
    ∃ γ ∈ admissibleGeodesicsOrder H H' r s,
      min (H / r).divisors.card (Nat.gcd H H' * Q).divisors.card ≤ geodesicCap γ := by
  let g := Nat.gcd H H'
  let C := H' / g
  have hH'_pos : 0 < H' := h.pos_right
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hH'_eq : g * C = H' := Nat.mul_div_cancel' (Nat.gcd_dvd_right H H')
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hH'_eq; omega
  obtain ⟨hQ_dvd_C, hQs_le_C⟩ := (mem_feasibleRepairDivisors_iff_mul_le hs.pos hC_pos).mp hQ
  have hQ_pos : 0 < Q := pos_of_mem_feasibleRepairDivisors hQ
  have hcop_rs : Nat.Coprime (r * s) C := coprime_mul_div_gcd_of_eq_gcd_mul h.pos_left hH
  have hcop_sC : Nat.Coprime s C :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left s r) hcop_rs
  let u₁ := g * s
  let u₂ := g * s * Q
  let u₃ := g * Q
  have hu₁_pos : 0 < u₁ := mul_pos hg_pos hs.pos
  have hu₂_pos : 0 < u₂ := mul_pos hu₁_pos hQ_pos
  have hu₃_pos : 0 < u₃ := mul_pos hg_pos hQ_pos
  have hH_u₁ : H = u₁ * r := hH.trans (mul_right_comm g r s)
  have hu₁_eq_div : u₁ = H / r := by rw [hH_u₁, Nat.mul_div_cancel _ hr.pos]
  have hu₂_u₃ : u₂ = u₃ * s := mul_right_comm g s Q
  have hu₁_dvd_u₂ : u₁ ∣ u₂ := ⟨Q, rfl⟩
  have hu₃_dvd_H' : u₃ ∣ H' := by
    rw [← hH'_eq]; exact mul_dvd_mul_left g hQ_dvd_C
  have hu₂_le_H' : u₂ ≤ H' := by
    rw [← hH'_eq]
    calc
      g * s * Q = g * (Q * s) := by ring
      _ ≤ g * C := Nat.mul_le_mul_left g hQs_le_C
  obtain ⟨hgeo₂, hmem₂, _⟩ := gcdRouteGeodesic_of_dvd hu₁_pos hu₂_pos hu₁_dvd_u₂
  obtain ⟨hgeo₄, hmem₄, _⟩ := gcdRouteGeodesic_of_dvd hu₃_pos h.pos_right hu₃_dvd_H'
  have hstep₁ : IsPrimeStep H u₁ := ⟨h.pos_left, hu₁_pos, r, hr, Or.inr hH_u₁⟩
  have hstep₃ : IsPrimeStep u₂ u₃ := ⟨hu₂_pos, hu₃_pos, s, hs, Or.inr hu₂_u₃⟩
  have hu₃_box : u₃ ∈ exponentBox u₂ H' := by
    rw [mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hu₂_pos h.pos_right]
    obtain ⟨K, hCK⟩ := hQ_dvd_C
    have hcop_sK : Nat.Coprime s K :=
      Nat.Coprime.coprime_dvd_right ⟨Q, by rw [hCK, mul_comm]⟩ hcop_sC
    have hgcd_u₂ : Nat.gcd u₂ H' = u₃ := by
      have hu₂_f : u₂ = u₃ * s := hu₂_u₃
      have hH'_f : H' = u₃ * K := by rw [← hH'_eq, hCK, mul_assoc]
      rw [hu₂_f, hH'_f, Nat.gcd_mul_left, hcop_sK.gcd_eq_one, mul_one]
    exact ⟨hgcd_u₂ ▸ dvd_rfl, hu₃_dvd_H'.trans (Nat.dvd_lcm_right u₂ H')⟩
  have hadd₃₄ : geodesicLength u₂ u₃ + geodesicLength u₃ H' = geodesicLength u₂ H' :=
    ((mem_exponentBox_iff_geodesicLength_add_eq hu₂_pos h.pos_right).mp hu₃_box).2
  have hgeo₃₄ : IsExponentGeodesic u₂ H' (u₂ :: gcdRouteGeodesic u₃ H') :=
    hstep₃.isExponentGeodesic_pair.glue hgeo₄ hadd₃₄
  have hu₂_box : u₂ ∈ exponentBox u₁ H' := by
    rw [mem_exponentBox_iff_gcd_dvd_and_dvd_lcm hu₁_pos h.pos_right]
    have hgcd_u₁ : Nat.gcd u₁ H' = g := by
      rw [← hH'_eq, Nat.gcd_mul_left, hcop_sC.gcd_eq_one, mul_one]
    have hlcm_u₁ : Nat.lcm u₁ H' = g * s * C := by
      apply Nat.mul_left_cancel hg_pos
      calc
        g * Nat.lcm u₁ H' = Nat.gcd u₁ H' * Nat.lcm u₁ H' := by rw [hgcd_u₁]
        _ = u₁ * H' := Nat.gcd_mul_lcm u₁ H'
        _ = g * (g * s * C) := by rw [← hH'_eq]; dsimp [u₁]; ring
    exact ⟨hgcd_u₁ ▸ ⟨s * Q, by dsimp [u₂]; ring⟩,
      hlcm_u₁ ▸ mul_dvd_mul_left (g * s) hQ_dvd_C⟩
  have hadd₂₃₄ : geodesicLength u₁ u₂ + geodesicLength u₂ H' = geodesicLength u₁ H' :=
    ((mem_exponentBox_iff_geodesicLength_add_eq hu₁_pos h.pos_right).mp hu₂_box).2
  let dl := (gcdRouteGeodesic u₁ u₂).dropLast
  let γ₂₃₄ := dl ++ (u₂ :: gcdRouteGeodesic u₃ H')
  have hgeo₂₃₄ : IsExponentGeodesic u₁ H' γ₂₃₄ := hgeo₂.glue hgeo₃₄ hadd₂₃₄
  have hu₁_box : u₁ ∈ exponentBox H H' := by
    rw [mem_exponentBox_iff_gcd_dvd_and_dvd_lcm h.pos_left h.pos_right]
    have hu₁_dvd_H : u₁ ∣ H := ⟨r, hH_u₁⟩
    exact ⟨⟨s, rfl⟩, hu₁_dvd_H.trans (Nat.dvd_lcm_left H H')⟩
  have hadd₁ : geodesicLength H u₁ + geodesicLength u₁ H' = geodesicLength H H' :=
    ((mem_exponentBox_iff_geodesicLength_add_eq h.pos_left h.pos_right).mp hu₁_box).2
  let γ := H :: γ₂₃₄
  have hgeo_γ : IsExponentGeodesic H H' γ := hstep₁.isExponentGeodesic_pair.glue hgeo₂₃₄ hadd₁
  have hadm_γ : IsAdmissibleGeodesic H' H H' γ := by
    refine ⟨hgeo_γ, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz_tail
    · exact h.lt.le
    · rcases List.mem_append.mp hz_tail with hz_dl | hz_r
      · exact (Nat.le_of_dvd hu₂_pos (hmem₂ z (List.dropLast_subset _ hz_dl)).2).trans hu₂_le_H'
      · rcases List.mem_cons.mp hz_r with rfl | hz₄
        · exact hu₂_le_H'
        · exact Nat.le_of_dvd h.pos_right (hmem₄ z hz₄).2
  have hord_γ : HasDeletionOrder r s γ := by
    let k := dl.length
    have hγ₄_pos : 0 < (gcdRouteGeodesic u₃ H').length := hgeo₄.length_pos
    have hγ₂₃₄_len : γ₂₃₄.length = k + ((gcdRouteGeodesic u₃ H').length + 1) := by
      simp [γ₂₃₄, k]
    have hγ_len : γ.length = γ₂₃₄.length + 1 := rfl
    have hi₂ : (k + 1) + 1 < γ.length := by omega
    refine ⟨0, k + 1, by omega, hi₂, ?_, ?_⟩
    · have h1_eq : γ[1]'(by omega) = u₁ := by
        change γ₂₃₄[0]'(by omega) = u₁
        exact hgeo₂₃₄.getElem_zero hgeo₂₃₄.length_pos
      rw [h1_eq]; exact hH_u₁
    · have hk_u₂ : γ[k + 1]'(by omega) = u₂ := by
        change γ₂₃₄[k]'(by omega) = u₂
        dsimp only [γ₂₃₄]
        rw [List.getElem_append_right (le_rfl : dl.length ≤ k)]
        simp
      have hk1_u₃ : γ[(k + 1) + 1]'hi₂ = u₃ := by
        have hidx1 : k + 1 - dl.length = 1 := Nat.add_sub_cancel_left dl.length 1
        have hopt : γ[(k + 1) + 1]? = some u₃ := by
          rw [List.getElem?_eq_getElem hi₂]
          change Option.map id (some (γ₂₃₄[k + 1]'(by omega))) = some u₃
          rw [← List.getElem?_eq_getElem (by omega : k + 1 < γ₂₃₄.length)]
          dsimp only [γ₂₃₄]
          rw [List.getElem?_append_right (Nat.le_succ dl.length : dl.length ≤ k + 1), hidx1,
            List.getElem?_cons_succ, List.getElem?_eq_getElem hγ₄_pos]
          simp [hgeo₄.getElem_zero hγ₄_pos]
        exact Option.some.inj ((List.getElem?_eq_getElem hi₂).symm.trans hopt)
      rw [hk_u₂, hk1_u₃]; exact hu₂_u₃
  refine ⟨γ, mem_admissibleGeodesicsOrder.mpr ⟨hadm_γ, hord_γ⟩, ?_⟩
  rw [← hu₁_eq_div, (le_geodesicCap_iff hgeo_γ.ne_nil)]
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz_tail
  · exact (min_le_left _ _).trans (Finset.card_le_card
      (Nat.divisors_subset_of_dvd h.ne_zero_left ⟨r, hH_u₁⟩))
  · rcases List.mem_append.mp hz_tail with hz_dl | hz_r
    · have hz₂ := List.dropLast_subset _ hz_dl
      exact (min_le_left _ _).trans (Finset.card_le_card
        (Nat.divisors_subset_of_dvd (hgeo₂.pos_of_mem hz₂).ne' (hmem₂ z hz₂).1))
    · rcases List.mem_cons.mp hz_r with rfl | hz₄
      · exact (min_le_right _ _).trans (Finset.card_le_card
          (Nat.divisors_subset_of_dvd hu₂_pos.ne' ⟨s, hu₂_u₃⟩))
      · exact (min_le_right _ _).trans (Finset.card_le_card
          (Nat.divisors_subset_of_dvd (hgeo₄.pos_of_mem hz₄).ne' (hmem₄ z hz₄).1))

/-- In any two-deletion transition `H = g * r * s` (`r, s` prime), the set
`admissibleGeodesicsOrder H H' r s` of `H'`-admissible geodesics realizing order `r | s` is
nonempty. -/
theorem admissibleGeodesicsOrder_nonempty {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s) :
    (admissibleGeodesicsOrder H H' r s).Nonempty := by
  have h1 := one_mem_feasibleRepairDivisors_of_lt h.pos_left h.lt hr hs hH
  obtain ⟨γ, hγ, _⟩ := exists_admissible_hasDeletionOrder_of_mem_feasible h hr hs hH h1
  exact ⟨γ, hγ⟩

private lemma min_div_of_nonneg {a b c : ℚ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases min_cases a b with ⟨heq, hle⟩ | ⟨heq, hlt⟩
  · rw [heq, min_eq_left (div_le_div_of_nonneg_right hle hc)]
  · rw [heq, min_eq_right (div_le_div_of_nonneg_right hlt.le hc)]

private lemma max_div_of_nonneg {a b c : ℚ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases max_cases a b with ⟨heq, hge⟩ | ⟨heq, hgt⟩
  · rw [heq, max_eq_left (div_le_div_of_nonneg_right hge hc)]
  · rw [heq, max_eq_right (div_le_div_of_nonneg_right hgt.le hc)]

/-- Exact order-capacity formula: for consecutive highly composite numbers `H < H'` with
`H = g * r * s` (`r, s` prime, `g = Nat.gcd H H'`, `C = H' / g`),
`betaOrder H H' r s = min (j_r / (j_r + 1)) (δ * targetRepair s C g)` where
`j_r = H.factorization r` and `δ = g.divisors.card / H.divisors.card`. -/
theorem betaOrder_eq {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s) :
    betaOrder H H' r s =
      min ((H.factorization r : ℚ) / (H.factorization r + 1 : ℚ))
        (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) *
          targetRepair s (H' / Nat.gcd H H') (Nat.gcd H H')) := by
  let g := Nat.gcd H H'
  let C := H' / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  have hdg_ne : (g.divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_pos.ne'⟩).ne'
  have hr_dvd_H : r ∣ H := ⟨g * s, by rw [hH]; ring⟩
  have hα_eq : ((H / r).divisors.card : ℚ) / (H.divisors.card : ℚ) =
      (H.factorization r : ℚ) / (H.factorization r + 1 : ℚ) := by
    rw [card_divisors_div_prime_rat h.ne_zero_left hr hr_dvd_H,
      mul_div_cancel_left₀ _ hdH_pos.ne']
  have hδ_gain : ∀ Q : ℕ, ((g * Q).divisors.card : ℚ) / (H.divisors.card : ℚ) =
      ((g.divisors.card : ℚ) / (H.divisors.card : ℚ)) * targetGain g Q := fun Q ↦ by
    rw [targetGain_def]
    field_simp
  have hfeas_ne := feasibleRepairDivisors_nonempty_of_lt h.pos_left h.lt hr hs hH
  apply le_antisymm
  · rw [betaOrder_def, div_le_iff₀ hdH_pos]
    have hsup_le : ∀ γ ∈ admissibleGeodesicsOrder H H' r s,
        (geodesicCap γ : ℚ) ≤
          min ((H.factorization r : ℚ) / (H.factorization r + 1 : ℚ))
            (((g.divisors.card : ℚ) / (H.divisors.card : ℚ)) * targetRepair s C g) *
            (H.divisors.card : ℚ) := by
      intro γ hγ_mem
      obtain ⟨hadm, hord⟩ := mem_admissibleGeodesicsOrder.mp hγ_mem
      obtain ⟨Q, hQ_mem, hcap_le⟩ :=
        geodesicCap_upper_of_hasDeletionOrder h hr hs hH hadm hord
      have hrat : (geodesicCap γ : ℚ) / (H.divisors.card : ℚ) ≤
          min ((H.factorization r : ℚ) / (H.factorization r + 1 : ℚ))
            (((g.divisors.card : ℚ) / (H.divisors.card : ℚ)) * targetRepair s C g) := by
        have h1 : (geodesicCap γ : ℚ) / (H.divisors.card : ℚ) ≤
            ((min (H / r).divisors.card (g * Q).divisors.card : ℕ) : ℚ) /
              (H.divisors.card : ℚ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcap_le) hdH_pos.le
        rw [Nat.cast_min, min_div_of_nonneg hdH_pos.le, hα_eq, hδ_gain Q] at h1
        exact h1.trans (min_le_min_left _
          (mul_le_mul_of_nonneg_left (le_targetRepair_of_mem hQ_mem) (by positivity)))
      rwa [div_le_iff₀ hdH_pos] at hrat
    have hne_ord := admissibleGeodesicsOrder_nonempty h hr hs hH
    obtain ⟨γ₀, hγ₀, hmax⟩ :=
      Finset.exists_max_image (admissibleGeodesicsOrder H H' r s) geodesicCap hne_ord
    have hsup_eq : (admissibleGeodesicsOrder H H' r s).sup geodesicCap = geodesicCap γ₀ :=
      le_antisymm (Finset.sup_le_iff.mpr hmax) (Finset.le_sup hγ₀)
    rw [hsup_eq]
    exact hsup_le γ₀ hγ₀
  · obtain ⟨Q, hQ_mem, hQ_eq⟩ := exists_mem_feasibleRepairDivisors_targetGain_eq hfeas_ne
    obtain ⟨γ, hγ_mem, hcap_ge⟩ :=
      exists_admissible_hasDeletionOrder_of_mem_feasible h hr hs hH hQ_mem
    have hcap_le_sup : geodesicCap γ ≤ (admissibleGeodesicsOrder H H' r s).sup geodesicCap :=
      Finset.le_sup (f := geodesicCap) hγ_mem
    rw [← hQ_eq, ← hδ_gain Q, ← hα_eq, ← min_div_of_nonneg hdH_pos.le, ← Nat.cast_min,
      betaOrder_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcap_ge.trans hcap_le_sup) hdH_pos.le

/-- Full two-deletion capacity formula: whenever `H = Nat.gcd H H' * r * s` (`r, s` prime, whether
distinct or equal), `betaGeo H H' = max (betaOrder H H' r s) (betaOrder H H' s r)`. -/
theorem betaGeo_eq_max_betaOrder {H H' r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hH : H = Nat.gcd H H' * r * s) :
    betaGeo H H' = max (betaOrder H H' r s) (betaOrder H H' s r) := by
  have hunion : admissibleGeodesics H' H H' =
      admissibleGeodesicsOrder H H' r s ∪ admissibleGeodesicsOrder H H' s r := by
    ext γ
    simp only [Finset.mem_union, mem_admissibleGeodesicsOrder, mem_admissibleGeodesics]
    exact ⟨fun hadm ↦
      (hasDeletionOrder_or_symm_of_eq_gcd_mul (isAdmissibleGeodesic_iff.mp hadm).1 hr hs hH).elim
        (fun h1 ↦ Or.inl ⟨hadm, h1⟩) (fun h2 ↦ Or.inr ⟨hadm, h2⟩),
      fun hmem ↦ hmem.elim And.left And.left⟩
  have hsup_eq : optimalGeodesicCap H' H H' =
      max ((admissibleGeodesicsOrder H H' r s).sup geodesicCap)
        ((admissibleGeodesicsOrder H H' s r).sup geodesicCap) := by
    rw [optimalGeodesicCap_def, hunion, Finset.sup_union]
  have hdH_nn : (0 : ℚ) ≤ (H.divisors.card : ℚ) := Nat.cast_nonneg _
  rw [betaGeo_def, betaOrder_def, betaOrder_def, hsup_eq, Nat.cast_max, max_div_of_nonneg hdH_nn]

/-- Single-coordinate specialization of the two-deletion capacity formula (`H = g * r * r`). -/
theorem betaGeo_eq_betaOrder_self {H H' r : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime)
    (hH : H = Nat.gcd H H' * r * r) :
    betaGeo H H' = betaOrder H H' r r ∧
      betaGeo H H' =
        min ((H.factorization r : ℚ) / (H.factorization r + 1 : ℚ))
          (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) *
            targetRepair r (H' / Nat.gcd H H') (Nat.gcd H H')) := by
  have heq : betaGeo H H' = betaOrder H H' r r := by
    rw [betaGeo_eq_max_betaOrder hr hr hH, max_self]
  exact ⟨heq, heq.trans (betaOrder_eq h hr hr hH)⟩

/-- Combined exact two-deletion reduction theorem: for `deletionDist H H' = 2`, there exist primes
`r, s` with `H = Nat.gcd H H' * r * s`, and for every such pair `(r, s)` the order capacity and
full capacity satisfy the exact repair formulas. -/
theorem exact_two_deletion_reduction {H H' : ℕ}
    (h : IsConsecutiveHCN H H') (hd : deletionDist H H' = 2) :
    (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ H = Nat.gcd H H' * r * s) ∧
      ∀ r s : ℕ, r.Prime → s.Prime → H = Nat.gcd H H' * r * s →
        betaOrder H H' r s =
            min ((H.factorization r : ℚ) / (H.factorization r + 1 : ℚ))
              (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ) *
                targetRepair s (H' / Nat.gcd H H') (Nat.gcd H H')) ∧
          betaGeo H H' = max (betaOrder H H' r s) (betaOrder H H' s r) :=
  ⟨(deletionDist_eq_two_iff h.pos_left h.pos_right).mp hd,
    fun _ _ hr hs hH ↦ ⟨betaOrder_eq h hr hs hH, betaGeo_eq_max_betaOrder hr hs hH⟩⟩

/-! ### Exact Half Criterion and Hard Two-Deletion Patterns -/

/-- Order-level half-capacity criterion: `1 / 2 ≤ betaOrder H H' r s` holds if and only if
`1 / (2 * δ) ≤ targetRepair s C g`. -/
theorem one_half_le_betaOrder_iff {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s) :
    (1 / 2 : ℚ) ≤ betaOrder H H' r s ↔
      1 / (2 * (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ))) ≤
        targetRepair s (H' / Nat.gcd H H') (Nat.gcd H H') := by
  let g := Nat.gcd H H'
  let δ : ℚ := (g.divisors.card : ℚ) / (H.divisors.card : ℚ)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hδ_pos : 0 < δ := by
    have h1 : 0 < g.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_pos.ne'⟩
    have h2 : 0 < H.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩
    exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hr_dvd : r ∣ H := ⟨g * s, by rw [hH]; ring⟩
  have hjr_ge : 1 ≤ H.factorization r :=
    (hr.dvd_iff_one_le_factorization h.ne_zero_left).mp hr_dvd
  have hα_ge : (1 / 2 : ℚ) ≤ (H.factorization r : ℚ) / (H.factorization r + 1 : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) (by positivity)]
    have : (1 : ℚ) ≤ (H.factorization r : ℚ) := by exact_mod_cast hjr_ge
    linarith
  rw [betaOrder_eq h hr hs hH, le_min_iff, and_iff_right hα_ge]
  change (1 / 2 : ℚ) ≤ δ * targetRepair s (H' / g) g ↔
    1 / (2 * δ) ≤ targetRepair s (H' / g) g
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℚ) < 2) hδ_pos)]
  constructor <;> intro hle <;> linarith

/-- Full two-deletion half-capacity criterion in terms of `targetRepair`. -/
theorem one_half_le_betaGeo_iff_targetRepair {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s) :
    (1 / 2 : ℚ) ≤ betaGeo H H' ↔
      1 / (2 * (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ))) ≤
          targetRepair s (H' / Nat.gcd H H') (Nat.gcd H H') ∨
        1 / (2 * (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ))) ≤
          targetRepair r (H' / Nat.gcd H H') (Nat.gcd H H') := by
  rw [betaGeo_eq_max_betaOrder hr hs hH, le_max_iff,
    one_half_le_betaOrder_iff h hr hs hH,
    one_half_le_betaOrder_iff h hs hr (hH.trans (mul_right_comm _ r s))]

/-- Equivalence between `1 / 2 ≤ betaGeo H H'` and existence of a half-safe `H'`-admissible
geodesic. -/
theorem exists_half_safe_geodesic_iff_one_half_le_betaGeo {H H' : ℕ}
    (h : IsConsecutiveHCN H H') :
    (∃ γ, IsAdmissibleGeodesic H' H H' γ ∧
        ∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ)) ↔
      (1 / 2 : ℚ) ≤ betaGeo H H' := by
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  refine ⟨fun ⟨γ, hadm, hsafe⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hgeo := (isAdmissibleGeodesic_iff.mp hadm).1
    have hcap2 : H.divisors.card ≤ 2 * geodesicCap γ :=
      (le_two_mul_geodesicCap_iff_half_safe hgeo.ne_nil).mpr hsafe
    have hopt2 : H.divisors.card ≤ 2 * optimalGeodesicCap H' H H' :=
      hcap2.trans (Nat.mul_le_mul_left 2 (geodesicCap_le_optimalGeodesicCap hadm))
    rw [betaGeo_def, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hdH_pos, one_mul, mul_comm]
    exact_mod_cast hopt2
  · have hne := admissibleGeodesics_nonempty h.pos_left h.pos_right (max_le h.lt.le le_rfl)
    obtain ⟨γ, hγ_mem, hcap_eq⟩ := exists_mem_admissibleGeodesics_geodesicCap_eq hne
    have hadm := mem_admissibleGeodesics.mp hγ_mem
    have hgeo := (isAdmissibleGeodesic_iff.mp hadm).1
    rw [betaGeo_def, ← hcap_eq, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hdH_pos,
      one_mul, mul_comm] at hle
    have hnat : H.divisors.card ≤ 2 * geodesicCap γ := by exact_mod_cast hle
    exact ⟨γ, hadm, (le_two_mul_geodesicCap_iff_half_safe hgeo.ne_nil).mp hnat⟩

/-- Path-existence form of the exact two-deletion half-capacity criterion. -/
theorem exists_half_safe_geodesic_iff_targetRepair {H H' r s : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s) :
    (∃ γ, IsAdmissibleGeodesic H' H H' γ ∧
        ∀ z ∈ γ, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ)) ↔
      1 / (2 * (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ))) ≤
          targetRepair s (H' / Nat.gcd H H') (Nat.gcd H H') ∨
        1 / (2 * (((Nat.gcd H H').divisors.card : ℚ) / (H.divisors.card : ℚ))) ≤
          targetRepair r (H' / Nat.gcd H H') (Nat.gcd H H') := by
  rw [exists_half_safe_geodesic_iff_one_half_le_betaGeo h,
    one_half_le_betaGeo_iff_targetRepair h hr hs hH]

/-- Exact overlap ratio $\delta = \frac{j_1}{j_1 + 1} \frac{j_2}{j_2 + 1}$ in terms of the two
deleted exponent levels `j₁ = m.factorization r` and `j₂ = (m / r).factorization s`. -/
theorem card_divisors_gcd_div_eq_mul_levels {m n r s : ℕ} (hm : 0 < m)
    (hr : r.Prime) (hs : s.Prime) (h : m = Nat.gcd m n * r * s) :
    ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) =
      ((m.factorization r : ℚ) / (m.factorization r + 1 : ℚ)) *
        (((m / r).factorization s : ℚ) / ((m / r).factorization s + 1 : ℚ)) := by
  let g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmr : m = (g * s) * r := h.trans (mul_right_comm g r s)
  have hm_div_r : m / r = g * s := by rw [hmr, Nat.mul_div_cancel _ hr.pos]
  have hr_dvd_m : r ∣ m := ⟨g * s, by rw [hmr]; ring⟩
  have hs_dvd_mr : s ∣ m / r := by rw [hm_div_r]; exact dvd_mul_left s g
  have hmr_ne : m / r ≠ 0 := by rw [hm_div_r]; exact (mul_pos hg_pos hs.pos).ne'
  have hg_eq : (m / r) / s = g := by rw [hm_div_r, Nat.mul_div_cancel _ hs.pos]
  have hd_m_ne : (m.divisors.card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩).ne'
  have h1 := card_divisors_div_prime_rat hm.ne' hr hr_dvd_m
  have h2 := card_divisors_div_prime_rat hmr_ne hs hs_dvd_mr
  rw [hg_eq] at h2
  rw [h2, h1, mul_assoc, mul_div_cancel_left₀ _ hd_m_ne]

/-- Arithmetic classification of level pairs `(j₁, j₂)` (`1 ≤ j₁`, `1 ≤ j₂`) whose two-deletion
overlap product falls strictly below `1 / 2`: either one level equals `1` or `(j₁, j₂) = (2, 2)`. -/
theorem hard_two_deletion_levels {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    (hδ : ((j₁ : ℚ) / (j₁ + 1 : ℚ)) * ((j₂ : ℚ) / (j₂ + 1 : ℚ)) < 1 / 2) :
    (j₁ = 1 ∨ j₂ = 1) ∨ (j₁ = 2 ∧ j₂ = 2) := by
  by_contra! hnot
  obtain ⟨⟨hne1, hne2⟩, hnot22⟩ := hnot
  have hj1_2 : 2 ≤ j₁ := by omega
  have hj2_2 : 2 ≤ j₂ := by omega
  have hsum5 : 5 ≤ j₁ + j₂ := by omega
  have hnat : (j₁ + 1) * (j₂ + 1) ≤ j₁ * j₂ * 2 := by
    rcases eq_or_lt_of_le hj1_2 with rfl | hj1_3
    · have hj2_3 : 3 ≤ j₂ := by omega
      nlinarith
    · nlinarith
  have hge : (1 / 2 : ℚ) ≤ ((j₁ : ℚ) / (j₁ + 1 : ℚ)) * ((j₂ : ℚ) / (j₂ + 1 : ℚ)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) (by positivity), one_mul]
    exact_mod_cast hnat
  exact hδ.not_ge hge

/-- Distinct-prime form of the hard two-deletion pattern lemma (`r ≠ s`, `m = g * r * s`). -/
theorem hard_two_deletion_patterns_distinct {m n r s : ℕ} (hm : 0 < m)
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (h : m = Nat.gcd m n * r * s) :
    ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) =
        ((m.factorization r : ℚ) / (m.factorization r + 1 : ℚ)) *
          ((m.factorization s : ℚ) / (m.factorization s + 1 : ℚ)) ∧
      (((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) < 1 / 2 →
        (m.factorization r = 1 ∨ m.factorization s = 1) ∨
          (m.factorization r = 2 ∧ m.factorization s = 2)) := by
  let g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmr : m = (g * s) * r := h.trans (mul_right_comm g r s)
  have hmr_eq : m / r = g * s := by rw [hmr, Nat.mul_div_cancel _ hr.pos]
  have hfs : (m / r).factorization s = m.factorization s := by
    have hm_f : m = (m / r) * r := by rw [hmr_eq]; exact hmr
    conv_rhs => rw [hm_f]
    rw [Nat.factorization_mul (by rw [hmr_eq]; exact (mul_pos hg_pos hs.pos).ne') hr.ne_zero,
      hr.factorization, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hrs.symm, add_zero]
  have hprod := card_divisors_gcd_div_eq_mul_levels hm hr hs h
  rw [hfs] at hprod
  have hj1 : 1 ≤ m.factorization r :=
    (hr.dvd_iff_one_le_factorization hm.ne').mp ⟨g * s, by rw [hmr]; ring⟩
  have hj2 : 1 ≤ m.factorization s :=
    (hs.dvd_iff_one_le_factorization hm.ne').mp ⟨g * r, by rw [h]; ring⟩
  exact ⟨hprod, fun hlt ↦ hard_two_deletion_levels hj1 hj2 (hprod ▸ hlt)⟩

/-- Single-prime form of the hard two-deletion pattern lemma (`m = g * r * r`): the two deleted
levels are `j₁ = m.factorization r` and `j₂ = m.factorization r - 1`, and `δ < 1 / 2` forces
`m.factorization r = 2` (so the second deleted layer is `1 → 0`). -/
theorem hard_two_deletion_patterns_same {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r.Prime) (h : m = Nat.gcd m n * r * r) :
    ((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) =
        ((m.factorization r : ℚ) / (m.factorization r + 1 : ℚ)) *
          (((m.factorization r - 1 : ℕ) : ℚ) / ((m.factorization r - 1 : ℕ) + 1 : ℚ)) ∧
      (((Nat.gcd m n).divisors.card : ℚ) / (m.divisors.card : ℚ) < 1 / 2 →
        m.factorization r = 2) := by
  let g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmr : m = (g * r) * r := h
  have hmr_eq : m / r = g * r := by rw [hmr, Nat.mul_div_cancel _ hr.pos]
  have hfr : (m / r).factorization r = m.factorization r - 1 := by
    have hm_f : m = (m / r) * r := by rw [hmr_eq]; exact hmr
    conv_rhs => rw [hm_f]
    rw [Nat.factorization_mul (by rw [hmr_eq]; exact (mul_pos hg_pos hr.pos).ne') hr.ne_zero,
      hr.factorization, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Nat.add_sub_cancel]
  have hprod := card_divisors_gcd_div_eq_mul_levels hm hr hr h
  rw [hfr] at hprod
  have hj_eq := (factorization_of_eq_gcd_mul_prime_mul_prime hm hn hr hr h).2.1 rfl
  have hj2 : 2 ≤ m.factorization r := by omega
  refine ⟨hprod, fun hlt ↦ ?_⟩
  rcases hard_two_deletion_levels (by omega : 1 ≤ m.factorization r)
    (by omega : 1 ≤ m.factorization r - 1) (hprod ▸ hlt) with (h1 | h1) | ⟨h2a, h2b⟩ <;> omega

/-! ### Universal Prime-Crossing Half Certificate -/

/-- A prime `q` satisfies `m.factorization q < n.factorization q` (for positive `m, n`) if and only
if `q ∣ n / Nat.gcd m n`. -/
theorem prime_dvd_div_gcd_iff_factorization_lt {m n q : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hq : q.Prime) :
    q ∣ n / Nat.gcd m n ↔ m.factorization q < n.factorization q := by
  have hC_pos : 0 < n / Nat.gcd m n :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) (Nat.gcd_pos_of_pos_left n hm)
  rw [hq.dvd_iff_one_le_factorization hC_pos.ne', Nat.gcd_comm, factorization_div_gcd hn.ne' hm.ne']
  omega

/-- Order-specific prime-crossing half certificate: if `H = g * r * s` (`r, s` prime) and at least
one required insertion prime `q` satisfies `s ≤ q`, then `1 / 2 ≤ betaOrder H H' r s`. -/
theorem prime_crossing_half_betaOrder {H H' r s q : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hq : q.Prime) (hsq : s ≤ q) (hq_ins : H.factorization q < H'.factorization q) :
    (1 / 2 : ℚ) ≤ betaOrder H H' r s := by
  let g := Nat.gcd H H'
  let C := H' / g
  let δ : ℚ := (g.divisors.card : ℚ) / (H.divisors.card : ℚ)
  have hH'_pos : 0 < H' := h.pos_right
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left H' h.pos_left
  have hH'_eq : g * C = H' := Nat.mul_div_cancel' (Nat.gcd_dvd_right H H')
  have hC_pos : 0 < C := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hH'_eq; omega
  have hq_dvd_C : q ∣ C :=
    (prime_dvd_div_gcd_iff_factorization_lt h.pos_left h.pos_right hq).mpr hq_ins
  set Q := C / q
  have hQq : Q * q = C := Nat.div_mul_cancel hq_dvd_C
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hQq; omega
  have hQ_mem : Q ∈ feasibleRepairDivisors s C := by
    rw [mem_feasibleRepairDivisors_iff_mul_le hs.pos hC_pos]
    exact ⟨⟨q, hQq.symm⟩, (Nat.mul_le_mul_left Q hsq).trans_eq hQq⟩
  have hgQq : (g * Q) * q = H' := by rw [mul_assoc, hQq, hH'_eq]
  have hmul_div := card_divisors_mul_prime (mul_pos hg_pos hQ_pos).ne' hq
  rw [hgQq] at hmul_div
  have hd_H'_le : H'.divisors.card ≤ 2 * (g * Q).divisors.card := by
    have hpos_f : 0 < (g * Q).factorization q + 1 := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_right _ hpos_f
    rw [hmul_div]
    nlinarith
  have hd_H_lt : H.divisors.card < 2 * (g * Q).divisors.card :=
    h.card_divisors_lt.trans_le hd_H'_le
  have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
  have hdg_pos : (0 : ℚ) < (g.divisors.card : ℚ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg_pos.ne'⟩)
  have hδ_pos : 0 < δ := div_pos hdg_pos hdH_pos
  rw [one_half_le_betaOrder_iff h hr hs hH]
  change 1 / (2 * δ) ≤ targetRepair s C g
  refine le_trans ?_ (le_targetRepair_of_mem hQ_mem)
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℚ) < 2) hδ_pos)]
  have hprod_eq : 2 * δ * targetGain g Q = 2 * ((g * Q).divisors.card : ℚ) / H.divisors.card := by
    dsimp only [δ]
    rw [targetGain_def]
    field_simp
  have hgt1 : (1 : ℚ) < 2 * ((g * Q).divisors.card : ℚ) / H.divisors.card := by
    rw [one_lt_div hdH_pos]
    exact_mod_cast hd_H_lt
  linarith

/-- Prime-crossing half certificate: if `H = Nat.gcd H H' * r * s` (`r, s` prime, i.e.,
`deletionDist H H' = 2`) and at least one required insertion prime `q` satisfies `s ≤ q`, then
`1 / 2 ≤ betaGeo H H'`. -/
theorem prime_crossing_half_certificate {H H' r s q : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hq : q.Prime) (hsq : s ≤ q) (hq_ins : H.factorization q < H'.factorization q) :
    (1 / 2 : ℚ) ≤ betaGeo H H' := by
  rw [betaGeo_eq_max_betaOrder hr hs hH]
  exact (prime_crossing_half_betaOrder h hr hs hH hq hsq hq_ins).trans (le_max_left _ _)

/-- Exact equality in the prime-crossing certificate when the first deletion is a support loss
`r^1 → r^0` (`H.factorization r = 1`, `H'.factorization r = 0`): `betaGeo H H' = 1 / 2`. -/
theorem prime_crossing_support_equality {H H' r s q : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime) (hs : s.Prime)
    (hH : H = Nat.gcd H H' * r * s)
    (hr_one : H.factorization r = 1) (hr_zero : H'.factorization r = 0)
    (hq : q.Prime) (hsq : s ≤ q) (hq_ins : H.factorization q < H'.factorization q) :
    betaGeo H H' = 1 / 2 :=
  le_antisymm
    (betaGeo_le_one_half_of_support_loss h (by omega) hr_zero)
    (prime_crossing_half_certificate h hr hs hH hq hsq hq_ins)

end Papers.arxiv_2608_17045
