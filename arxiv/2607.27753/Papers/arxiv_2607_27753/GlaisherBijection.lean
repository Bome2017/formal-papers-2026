module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine and Roberto Tauraso,
"Franklin's identity for n-color partitions and companion Beck-type identities",
arXiv:2607.27753 (v1), https://arxiv.org/abs/2607.27753. Original paper copyright (c) 2026
Cristina Ballantine and Roberto Tauraso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2607.27753/README.md.
-/

public import Papers.arxiv_2607_27753.Defs

/-!
# $n$-Color Glaisher Bijection and $r$-Adic Part Decomposition

$r$-adic valuation and primitive $r$-free cores on colored parts, base-$r$ digit-sum identities,
and the Glaisher-type bijection $\varphi_0 : \mathcal{O}_{0,r}(m) \simeq \mathcal{D}_{0,r}(m)$
under standard Lean axioms, formalizing the $j = 0$ combinatorial foundation and Remark 1 of
Cristina Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color partitions and
companion Beck-type identities* (`arXiv:2607.27753v1`).

## Main declarations

- **$r$-adic valuation and primitive core** (`Papers.«arxiv-2607.27753».ColoredPartition`):
  - `Papers.«arxiv-2607.27753».ColoredPartition.rPartValuation`: largest exponent $t$ with
    $r^t \mid \gcd(a, i)$ on $n$-color parts.
  - `Papers.«arxiv-2607.27753».ColoredPartition.rPartCore`: primitive $r$-free core obtained via
    `unscalePart (r ^ rPartValuation r p) p`, together with valuation/core scaling, uniqueness
    (`scalePart_pow_eq_iff`), and idempotence lemmas.
- **Base-$r$ digit sum and Glaisher bijection $\varphi_0$** (`Papers.«arxiv-2607.27753»`):
  - `Papers.«arxiv-2607.27753».baseDigitSum`: sum of base-$r$ digits $p_r(u)$, with finite-range
    expansion and Legendre-type quotient identity `sub_one_mul_sum_div_pow_eq_sub_baseDigitSum`.
  - `Papers.«arxiv-2607.27753».nColorFranklinZeroEquiv`: Glaisher-type equivalence
    $\varphi_0 : \mathcal{O}_{0,r}(m) \simeq \mathcal{D}_{0,r}(m)$ for $r \ge 2$, with forward
    and inverse multiplicity formulas, total part-count identity
    `card_parts_nColorFranklinZeroEquiv`, and distinct-core formula
    `numDistinctParts_nColorFranklinZeroEquiv_symm`.
  - `Papers.«arxiv-2607.27753».card_nColorDivisibleSet_zero_two`: the $j = 0, r = 2$ specialization
    $|\mathcal{O}_{0,2}(m)| = |\mathcal{D}_{0,2}(m)|$.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 2, Combinatorial proof, case $j = 0$ (lines 145--147):
  `Papers.«arxiv-2607.27753».ColoredPartition.rPartValuation`,
  `Papers.«arxiv-2607.27753».ColoredPartition.rPartCore`,
  `Papers.«arxiv-2607.27753».nColorFranklinZeroEquiv`,
  `Papers.«arxiv-2607.27753».count_nColorFranklinZeroEquiv_scalePart_pow`,
  `Papers.«arxiv-2607.27753».count_nColorFranklinZeroEquiv_symm`.
- Section 2, Remark 1 (lines 158--160):
  `Papers.«arxiv-2607.27753».card_nColorDivisibleSet_zero_two`.
- Section 3, Combinatorial proof primitives (lines 215--225):
  `Papers.«arxiv-2607.27753».baseDigitSum`,
  `Papers.«arxiv-2607.27753».sub_one_mul_sum_div_pow_eq_sub_baseDigitSum`,
  `Papers.«arxiv-2607.27753».card_parts_nColorFranklinZeroEquiv`.
- Section 4, Combinatorial proof primitives (lines 382--391):
  `Papers.«arxiv-2607.27753».mem_parts_nColorFranklinZeroEquiv_symm_iff`,
  `Papers.«arxiv-2607.27753».numDistinctParts_nColorFranklinZeroEquiv_symm`.

-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics ColoredPartition

namespace ColoredPartition

open Combinatorics.ColoredPartition

/-! ### $r$-adic valuation and primitive core on colored parts -/

/-- The largest exponent `t` such that `IsBothDivisibleBy (r ^ t) p` when `2 ≤ r` and `0 < p.1`,
and `0` otherwise. -/
def rPartValuation (r : ℕ) (p : ℕ × ℕ) : ℕ :=
  if 2 ≤ r ∧ 0 < p.1 then
    ((Finset.range (p.1 + 1)).filter fun t ↦ IsBothDivisibleBy (r ^ t) p).max.getD 0
  else 0

/-- Definitional unfolding of `rPartValuation`. -/
theorem rPartValuation_def (r : ℕ) (p : ℕ × ℕ) :
    rPartValuation r p =
      if 2 ≤ r ∧ 0 < p.1 then
        ((Finset.range (p.1 + 1)).filter fun t ↦ IsBothDivisibleBy (r ^ t) p).max.getD 0
      else 0 := by rfl

/-- The primitive $r$-free core of a colored part `p`, obtained by dividing both its size and
1-based subscript by `r ^ rPartValuation r p`. -/
def rPartCore (r : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  unscalePart (r ^ rPartValuation r p) p

/-- Definitional unfolding of `rPartCore`. -/
theorem rPartCore_def (r : ℕ) (p : ℕ × ℕ) :
    rPartCore r p = unscalePart (r ^ rPartValuation r p) p := by rfl

private lemma lt_add_one_of_isBothDivisibleBy_pow {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : 0 < p.1) {t : ℕ} (ht : IsBothDivisibleBy (r ^ t) p) : t < p.1 + 1 := by
  have h1 : t < 2 ^ t := Nat.lt_two_pow_self
  have h2 := Nat.pow_le_pow_left hr t
  have h3 := Nat.le_of_dvd hp ((isBothDivisibleBy_def _ _).mp ht).1
  omega

private lemma rPartValuation_filter_nonempty {r : ℕ} {p : ℕ × ℕ} :
    ((Finset.range (p.1 + 1)).filter fun t ↦ IsBothDivisibleBy (r ^ t) p).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos p.1), ?_⟩⟩
  rw [pow_zero, isBothDivisibleBy_def]; exact ⟨one_dvd p.1, one_dvd (partSubscript p)⟩

private lemma rPartValuation_eq_max' {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ} (hp : 0 < p.1) :
    rPartValuation r p =
      ((Finset.range (p.1 + 1)).filter fun t ↦ IsBothDivisibleBy (r ^ t) p).max'
        rPartValuation_filter_nonempty := by
  rw [rPartValuation_def, ite_eq_left ⟨hr, hp⟩,
    ← Finset.coe_max' (rPartValuation_filter_nonempty (r := r) (p := p))]; rfl

/-- Every $n$-color part `p` is jointly divisible by `r ^ rPartValuation r p` when `2 ≤ r`. -/
theorem isBothDivisibleBy_pow_rPartValuation {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : IsBothDivisibleBy (r ^ rPartValuation r p) p := by
  have hp1 : 0 < p.1 := ((isNColorPart_def p).mp hp).1
  rw [rPartValuation_eq_max' hr hp1]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ rPartValuation_filter_nonempty)).2

/-- An $n$-color part `p` is not jointly divisible by `r ^ (rPartValuation r p + 1)` when
`2 ≤ r`. -/
theorem not_isBothDivisibleBy_pow_succ_rPartValuation {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : ¬ IsBothDivisibleBy (r ^ (rPartValuation r p + 1)) p := by
  intro hdiv
  have hp1 : 0 < p.1 := ((isNColorPart_def p).mp hp).1
  have hmem : rPartValuation r p + 1 ∈
      (Finset.range (p.1 + 1)).filter fun t ↦ IsBothDivisibleBy (r ^ t) p :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_add_one_of_isBothDivisibleBy_pow hr hp1 hdiv), hdiv⟩
  have hmax := Finset.le_max' _ _ hmem
  rw [← rPartValuation_eq_max' hr hp1] at hmax; omega

/-- The primitive core `rPartCore r p` of an $n$-color part `p` satisfies `IsNColorPart` for
`2 ≤ r`. -/
theorem isNColorPart_rPartCore {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : IsNColorPart (rPartCore r p) := by
  rw [rPartCore_def]
  exact isNColorPart_unscalePart (pow_pos (by omega) _) hp
    (isBothDivisibleBy_pow_rPartValuation hr hp)

/-- Scaling `rPartCore r p` back by `r ^ rPartValuation r p` recovers `p`. -/
theorem scalePart_pow_rPartCore {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ} (hp : IsNColorPart p) :
    scalePart (r ^ rPartValuation r p) (rPartCore r p) = p := by
  rw [rPartCore_def]
  exact scalePart_unscalePart (pow_pos (by omega) _) (isBothDivisibleBy_pow_rPartValuation hr hp)

/-- The primitive core `rPartCore r p` of an $n$-color part `p` is not jointly divisible by `r`
when `2 ≤ r`. -/
theorem not_isBothDivisibleBy_rPartCore {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : ¬ IsBothDivisibleBy r (rPartCore r p) := by
  intro hdiv
  have hmul : IsBothDivisibleBy (r ^ rPartValuation r p * r)
      (scalePart (r ^ rPartValuation r p) (rPartCore r p)) :=
    (isBothDivisibleBy_mul_scalePart_iff (pow_pos (by omega) _)).mpr hdiv
  rw [← pow_succ, scalePart_pow_rPartCore hr hp] at hmul
  exact not_isBothDivisibleBy_pow_succ_rPartValuation hr hp hmul

/-- The $r$-adic valuation of `scalePart (r ^ t) q` for a primitive $r$-free $n$-color part `q`
is `t` when `2 ≤ r`. -/
theorem rPartValuation_scalePart_pow {r : ℕ} (hr : 2 ≤ r) {q : ℕ × ℕ}
    (hq : IsNColorPart q) (hnd : ¬ IsBothDivisibleBy r q) (t : ℕ) :
    rPartValuation r (scalePart (r ^ t) q) = t := by
  have hpos : 0 < r ^ t := pow_pos (by omega) t
  have hp : IsNColorPart (scalePart (r ^ t) q) := hq.scalePart hpos
  have hp1 : 0 < (scalePart (r ^ t) q).1 := ((isNColorPart_def _).mp hp).1
  apply le_antisymm
  · by_contra! hlt
    have hdiv : IsBothDivisibleBy (r ^ t * r) (scalePart (r ^ t) q) := by
      rw [← pow_succ]
      exact (isBothDivisibleBy_pow_rPartValuation hr hp).of_dvd (Nat.pow_dvd_pow r hlt)
    exact hnd ((isBothDivisibleBy_mul_scalePart_iff hpos).mp hdiv)
  · rw [rPartValuation_eq_max' hr hp1]
    have hdiv : IsBothDivisibleBy (r ^ t) (scalePart (r ^ t) q) :=
      isBothDivisibleBy_scalePart hpos dvd_rfl q
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_add_one_of_isBothDivisibleBy_pow hr hp1 hdiv), hdiv⟩)

/-- The primitive $r$-free core of `scalePart (r ^ t) q` is `q` when `2 ≤ r` and `q` is a
primitive $r$-free $n$-color part. -/
theorem rPartCore_scalePart_pow {r : ℕ} (hr : 2 ≤ r) {q : ℕ × ℕ}
    (hq : IsNColorPart q) (hnd : ¬ IsBothDivisibleBy r q) (t : ℕ) :
    rPartCore r (scalePart (r ^ t) q) = q := by
  rw [rPartCore_def, rPartValuation_scalePart_pow hr hq hnd t,
    unscalePart_scalePart (pow_pos (by omega) t) q]

/-- For `2 ≤ r` and an $n$-color part `p`, `rPartValuation r p = 0` if and only if `p` is not
jointly divisible by `r`. -/
theorem rPartValuation_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ} (hp : IsNColorPart p) :
    rPartValuation r p = 0 ↔ ¬ IsBothDivisibleBy r p := by
  constructor
  · intro h0; have h := not_isBothDivisibleBy_pow_succ_rPartValuation hr hp
    rwa [h0, zero_add, pow_one] at h
  · intro hnd; by_contra hne
    exact hnd ((isBothDivisibleBy_pow_rPartValuation hr hp).of_dvd (dvd_pow_self r hne))

/-- For `2 ≤ r` and an $n$-color part `p`, `0 < rPartValuation r p` if and only if `p` is jointly
divisible by `r`. -/
theorem rPartValuation_pos_iff {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ} (hp : IsNColorPart p) :
    0 < rPartValuation r p ↔ IsBothDivisibleBy r p := by
  rw [Nat.pos_iff_ne_zero, ne_eq, rPartValuation_eq_zero_iff hr hp, not_not]

/-- Two $r$-power scalings of primitive $r$-free $n$-color parts are equal if and only if both
their cores and exponents agree (`2 ≤ r`). -/
theorem scalePart_pow_eq_iff {r : ℕ} (hr : 2 ≤ r) {q₁ q₂ : ℕ × ℕ} (hq₁ : IsNColorPart q₁)
    (hnd₁ : ¬ IsBothDivisibleBy r q₁) (hq₂ : IsNColorPart q₂)
    (hnd₂ : ¬ IsBothDivisibleBy r q₂) {t₁ t₂ : ℕ} :
    scalePart (r ^ t₁) q₁ = scalePart (r ^ t₂) q₂ ↔ q₁ = q₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  · have hc := congrArg (rPartCore r) h
    rwa [rPartCore_scalePart_pow hr hq₁ hnd₁ t₁, rPartCore_scalePart_pow hr hq₂ hnd₂ t₂] at hc
  · have hv := congrArg (rPartValuation r) h
    rwa [rPartValuation_scalePart_pow hr hq₁ hnd₁ t₁,
      rPartValuation_scalePart_pow hr hq₂ hnd₂ t₂] at hv

/-- The valuation of a primitive $r$-free core `rPartCore r p` of an $n$-color part `p` is `0`
when `2 ≤ r`. -/
theorem rPartValuation_rPartCore {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : rPartValuation r (rPartCore r p) = 0 :=
  (rPartValuation_eq_zero_iff hr (isNColorPart_rPartCore hr hp)).mpr
    (not_isBothDivisibleBy_rPartCore hr hp)

/-- Taking the primitive core `rPartCore r` is idempotent on $n$-color parts for `2 ≤ r`. -/
theorem rPartCore_rPartCore {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ}
    (hp : IsNColorPart p) : rPartCore r (rPartCore r p) = rPartCore r p := by
  rw [rPartCore_def, rPartValuation_rPartCore hr hp, pow_zero, unscalePart_one]

/-- An $n$-color part not jointly divisible by `r` equals its own primitive core (`2 ≤ r`). -/
theorem rPartCore_eq_self {r : ℕ} (hr : 2 ≤ r) {p : ℕ × ℕ} (hp : IsNColorPart p)
    (hnd : ¬ IsBothDivisibleBy r p) : rPartCore r p = p := by
  rw [rPartCore_def, (rPartValuation_eq_zero_iff hr hp).mpr hnd, pow_zero, unscalePart_one]

end ColoredPartition

open ColoredPartition

/-! ### Base-$r$ digit sum and Glaisher bijection $\varphi_0$ -/

/-- The sum of the base-`r` digits of a natural number `u`. -/
def baseDigitSum (r u : ℕ) : ℕ := (Nat.digits r u).sum

/-- Definitional unfolding of `baseDigitSum`. -/
theorem baseDigitSum_def (r u : ℕ) : baseDigitSum r u = (Nat.digits r u).sum := by rfl

@[simp] theorem baseDigitSum_zero (r : ℕ) : baseDigitSum r 0 = 0 := by simp [baseDigitSum_def]

/-- For `2 ≤ r` and `u < r`, `baseDigitSum r u = u`. -/
theorem baseDigitSum_of_lt {r u : ℕ} (hr : 2 ≤ r) (hu : u < r) : baseDigitSum r u = u := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp
  · rw [baseDigitSum_def, Nat.digits_of_two_le_of_pos hr hu0, Nat.div_eq_of_lt hu,
      Nat.mod_eq_of_lt hu, Nat.digits_zero]; simp

/-- Base-`r` digit sum of `d + r * m` when `2 ≤ r` and `d < r`. -/
theorem baseDigitSum_add_mul {r : ℕ} (hr : 2 ≤ r) {d m : ℕ} (hd : d < r) :
    baseDigitSum r (d + r * m) = d + baseDigitSum r m := by
  by_cases hdm : d = 0 ∧ m = 0
  · rcases hdm with ⟨rfl, rfl⟩; simp
  · rw [baseDigitSum_def, baseDigitSum_def, Nat.digits_add r (by omega) d m hd (not_and_or.mp hdm),
      List.sum_cons]

/-- Base-`r` digit sum expressed as the finite sum of `(u / r ^ t) % r` for `2 ≤ r` and
`u < r ^ M`. -/
theorem baseDigitSum_eq_sum_range {r : ℕ} (hr : 2 ≤ r) :
    ∀ {M u : ℕ}, u < r ^ M → baseDigitSum r u = ∑ t ∈ Finset.range M, (u / r ^ t) % r
  | 0, u, hu => by have : u = 0 := Nat.lt_one_iff.mp (by simpa using hu); subst this; simp
  | M + 1, u, hu => by
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one]
    have hdiv : u / r < r ^ M := by rw [pow_succ'] at hu; exact Nat.div_lt_of_lt_mul hu
    have hsplit : baseDigitSum r u = u % r + baseDigitSum r (u / r) := by
      conv_lhs => rw [← Nat.mod_add_div u r]
      exact baseDigitSum_add_mul hr (Nat.mod_lt u (by omega))
    rw [hsplit, baseDigitSum_eq_sum_range hr hdiv, add_comm (u % r)]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ', Nat.div_div_eq_div_mul]

/-- Reconstruction of `u < r ^ M` from its base-`r` digits `(u / r ^ t) % r` for `0 < r`. -/
theorem sum_div_pow_mod_mul_pow_eq {r : ℕ} (hr : 0 < r) :
    ∀ {M u : ℕ}, u < r ^ M → (∑ t ∈ Finset.range M, ((u / r ^ t) % r) * r ^ t) = u
  | 0, u, hu => by have : u = 0 := Nat.lt_one_iff.mp (by simpa using hu); subst this; simp
  | M + 1, u, hu => by
    rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_one]
    have hdiv : u / r < r ^ M := by rw [pow_succ'] at hu; exact Nat.div_lt_of_lt_mul hu
    have hsum : (∑ t ∈ Finset.range M, ((u / r ^ (t + 1)) % r) * r ^ (t + 1)) =
        r * ∑ t ∈ Finset.range M, ((u / r / r ^ t) % r) * r ^ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [hsum, sum_div_pow_mod_mul_pow_eq hr hdiv, add_comm]; exact Nat.mod_add_div u r

private lemma lt_pow_self_of_two_le {r : ℕ} (hr : 2 ≤ r) {u m : ℕ} (hu : u ≤ m) : u < r ^ m :=
  hu.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr m))

/-- For `2 ≤ r`, the base-`r` digit sum of `u` is at most `u`. -/
theorem baseDigitSum_le {r : ℕ} (hr : 2 ≤ r) (u : ℕ) : baseDigitSum r u ≤ u := by
  have hlt := lt_pow_self_of_two_le hr (le_refl u)
  rw [baseDigitSum_eq_sum_range hr hlt]
  calc ∑ t ∈ Finset.range u, (u / r ^ t) % r
      ≤ ∑ t ∈ Finset.range u, ((u / r ^ t) % r) * r ^ t :=
        Finset.sum_le_sum fun t _ ↦ Nat.le_mul_of_pos_right _ (pow_pos (by omega) t)
    _ = u := sum_div_pow_mod_mul_pow_eq (by omega) hlt

/-- Exact quotient identity `(r - 1) * ∑ t ∈ Finset.range M, u / r ^ (t + 1) = u - baseDigitSum r u`
for `2 ≤ r` and `u < r ^ (M + 1)`. -/
theorem sub_one_mul_sum_div_pow_eq_sub_baseDigitSum {r : ℕ} (hr : 2 ≤ r) :
    ∀ {M u : ℕ}, u < r ^ (M + 1) →
      (r - 1) * ∑ t ∈ Finset.range M, u / r ^ (t + 1) = u - baseDigitSum r u
  | 0, u, hu => by
    rw [pow_one] at hu
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, baseDigitSum_of_lt hr hu, Nat.sub_self]
  | M + 1, u, hu => by
    have hdiv : u / r < r ^ (M + 1) := by rw [pow_succ'] at hu; exact Nat.div_lt_of_lt_mul hu
    have ih := sub_one_mul_sum_div_pow_eq_sub_baseDigitSum hr hdiv
    have hsplit : baseDigitSum r u = u % r + baseDigitSum r (u / r) := by
      conv_lhs => rw [← Nat.mod_add_div u r]
      exact baseDigitSum_add_mul hr (Nat.mod_lt u (by omega))
    have hsum : (∑ t ∈ Finset.range (M + 1), u / r ^ (t + 1)) =
        u / r + ∑ t ∈ Finset.range M, (u / r) / r ^ (t + 1) := by
      rw [Finset.sum_range_succ', pow_one, add_comm]
      refine congrArg (u / r + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hle := baseDigitSum_le hr (u / r)
    have hu_eq : u = u % r + r * (u / r) := (Nat.mod_add_div u r).symm
    have hmul : baseDigitSum r (u / r) ≤ r * (u / r) :=
      hle.trans (Nat.le_mul_of_pos_left (u / r) (by omega))
    have hbd : u % r + baseDigitSum r (u / r) ≤ u := by omega
    rw [hsum, mul_add, ih, hsplit]
    zify [hle, show 1 ≤ r by omega, hbd]
    nlinarith

/-- For `2 ≤ r`, `r - 1` divides `u - baseDigitSum r u`. -/
theorem dvd_sub_baseDigitSum {r : ℕ} (hr : 2 ≤ r) (u : ℕ) : (r - 1) ∣ u - baseDigitSum r u := by
  rw [← sub_one_mul_sum_div_pow_eq_sub_baseDigitSum hr (lt_pow_self_of_two_le hr (Nat.le_succ u))]
  exact dvd_mul_right _ _

private lemma div_pow_mod_sum_digits {r : ℕ} (hr : 2 ≤ r) :
    ∀ (v M : ℕ) (f : ℕ → ℕ), (∀ t, f t < r) →
      ((∑ t ∈ Finset.range M, f t * r ^ t) / r ^ v) % r = if v < M then f v else 0
  | 0, 0, _, _ => by simp
  | 0, M + 1, f, hf => by
    rw [pow_zero, Nat.div_one, Finset.sum_range_succ', pow_zero, mul_one]
    have hmul : (∑ t ∈ Finset.range M, f (t + 1) * r ^ (t + 1)) =
        r * ∑ t ∈ Finset.range M, f (t + 1) * r ^ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
    rw [hmul, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hf 0), ite_eq_left (Nat.succ_pos M)]
  | v + 1, 0, _, _ => by simp
  | v + 1, M + 1, f, hf => by
    rw [Finset.sum_range_succ', pow_zero, mul_one]
    have hmul : (∑ t ∈ Finset.range M, f (t + 1) * r ^ (t + 1)) =
        r * ∑ t ∈ Finset.range M, f (t + 1) * r ^ t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_succ']; ring
    rw [hmul, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by omega : 0 < r),
      Nat.div_eq_of_lt (hf 0), add_zero,
      div_pow_mod_sum_digits hr v M (fun t ↦ f (t + 1)) (fun t ↦ hf (t + 1))]; simp

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma card_finset_sum_multiset {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    (∑ i ∈ s, f i).card = ∑ i ∈ s, (f i).card := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.sum_insert ha]

private noncomputable def franklinZeroToMultiset {r m : ℕ} (Λ : nColorDivisibleSet 0 r m) :
    Multiset (ℕ × ℕ) :=
  ∑ q ∈ Λ.1.parts.toFinset, ∑ t ∈ Finset.range m,
    Multiset.replicate ((Λ.1.parts.count q / r ^ t) % r) (scalePart (r ^ t) q)

private lemma isNColorPart_of_mem_franklinZeroToMultiset {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : nColorDivisibleSet 0 r m) {p : ℕ × ℕ} (hp : p ∈ franklinZeroToMultiset Λ) :
    IsNColorPart p := by
  rw [franklinZeroToMultiset, Multiset.mem_sum] at hp; obtain ⟨q, hq, hp⟩ := hp
  rw [Multiset.mem_sum] at hp; obtain ⟨t, _, hp⟩ := hp
  rw [(Multiset.mem_replicate.mp hp).2]
  exact (isNColorPart_of_mem_parts (Multiset.mem_toFinset.mp hq)).scalePart (pow_pos (by omega) t)

private lemma count_franklinZeroToMultiset {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : nColorDivisibleSet 0 r m) {q : ℕ × ℕ} (hq : IsNColorPart q)
    (hnd : ¬ IsBothDivisibleBy r q) (t : ℕ) :
    (franklinZeroToMultiset Λ).count (scalePart (r ^ t) q) =
      (Λ.1.parts.count q / r ^ t) % r := by
  rw [franklinZeroToMultiset, Multiset.count_sum']
  simp_rw [Multiset.count_sum', Multiset.count_replicate]
  have hΛ0 := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp Λ.2)
  by_cases hq_mem : q ∈ Λ.1.parts
  · rw [Finset.sum_eq_single q]
    · by_cases ht : t < m
      · rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ hne; rw [ite_eq_right]; intro heq
          exact hne ((scalePart_pow_eq_iff hr
            (isNColorPart_of_mem_parts hq_mem) (hΛ0 q hq_mem) hq hnd).mp heq).2
        · intro hnt; exact absurd (Finset.mem_range.mpr ht) hnt
      · have hle : Λ.1.parts.count q ≤ m :=
          (Multiset.count_le_card q Λ.1.parts).trans (card_parts_le Λ.1)
        rw [Nat.div_eq_of_lt (lt_pow_self_of_two_le hr (hle.trans (not_lt.mp ht))), Nat.zero_mod]
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_; rw [ite_eq_right]; intro heq
        have hpair := (scalePart_pow_eq_iff hr
          (isNColorPart_of_mem_parts hq_mem) (hΛ0 q hq_mem) hq hnd).mp heq
        rw [Finset.mem_range] at ht'; omega
    · intro q' hq' hne; refine Finset.sum_eq_zero fun t' _ ↦ ?_; rw [ite_eq_right]; intro heq
      have hq'm := Multiset.mem_toFinset.mp hq'
      exact hne ((scalePart_pow_eq_iff hr
        (isNColorPart_of_mem_parts hq'm) (hΛ0 q' hq'm) hq hnd).mp heq).1
    · intro h; exact absurd (Multiset.mem_toFinset.mpr hq_mem) h
  · rw [Multiset.count_eq_zero.mpr hq_mem, Nat.zero_div, Nat.zero_mod]
    refine Finset.sum_eq_zero fun q' hq' ↦ Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [ite_eq_right]; intro heq; have hq'm := Multiset.mem_toFinset.mp hq'
    exact hq_mem (((scalePart_pow_eq_iff hr
      (isNColorPart_of_mem_parts hq'm) (hΛ0 q' hq'm) hq hnd).mp heq).1 ▸ hq'm)

private noncomputable def franklinZeroInvMultiset (r : ℕ) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) : Multiset (ℕ × ℕ) :=
  ∑ p ∈ μ.1.parts.toFinset,
    Multiset.replicate (r ^ rPartValuation r p * μ.1.parts.count p) (rPartCore r p)

private lemma isNColorPart_of_mem_franklinZeroInvMultiset {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) {q : ℕ × ℕ} (hq : q ∈ franklinZeroInvMultiset r μ) :
    IsNColorPart q ∧ ¬ IsBothDivisibleBy r q := by
  rw [franklinZeroInvMultiset, Multiset.mem_sum] at hq; obtain ⟨p, hp, hq⟩ := hq
  rw [(Multiset.mem_replicate.mp hq).2]
  have hpv := isNColorPart_of_mem_parts (Multiset.mem_toFinset.mp hp)
  exact ⟨isNColorPart_rPartCore hr hpv, not_isBothDivisibleBy_rPartCore hr hpv⟩

private lemma count_franklinZeroInvMultiset (r : ℕ) {m : ℕ} (μ : nColorRepeatedSet 0 r m)
    (q : ℕ × ℕ) :
    (franklinZeroInvMultiset r μ).count q =
      ∑ p ∈ μ.1.parts.toFinset.filter (fun p ↦ rPartCore r p = q),
        r ^ rPartValuation r p * μ.1.parts.count p := by
  rw [franklinZeroInvMultiset, Multiset.count_sum', Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Multiset.count_replicate]

private lemma sum_filter_rPartCore_eq_sum_range {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : ColoredPartition id m) {q : ℕ × ℕ} (hq : IsNColorPart q)
    (hnd : ¬ IsBothDivisibleBy r q) :
    (∑ p ∈ μ.parts.toFinset.filter (fun p ↦ rPartCore r p = q),
        r ^ rPartValuation r p * μ.parts.count p) =
      ∑ t ∈ Finset.range m, r ^ t * μ.parts.count (scalePart (r ^ t) q) := by
  let f : ℕ → ℕ × ℕ := fun t ↦ scalePart (r ^ t) q
  let F := μ.parts.toFinset.filter fun p ↦ rPartCore r p = q
  let I := (Finset.range m).image f
  have hsub : F ⊆ I := by
    intro p hp; rw [Finset.mem_filter, Multiset.mem_toFinset] at hp; rw [Finset.mem_image]
    have hpv := isNColorPart_of_mem_parts hp.1
    refine ⟨rPartValuation r p, Finset.mem_range.mpr ?_,
      by simpa [f, hp.2] using scalePart_pow_rPartCore hr hpv⟩
    have hq1 : 1 ≤ q.1 := ((isNColorPart_def q).mp hq).1
    have hp1 : p.1 = r ^ rPartValuation r p * q.1 := by
      have hc := congrArg Prod.fst (scalePart_pow_rPartCore hr hpv)
      simpa [hp.2, scalePart_fst] using hc.symm
    have hpm := μ.le_of_mem_parts hp.1
    have h1 : rPartValuation r p < 2 ^ rPartValuation r p := Nat.lt_two_pow_self
    have h2 := Nat.pow_le_pow_left hr (rPartValuation r p)
    nlinarith
  have hzero : ∀ p ∈ I, p ∉ F → r ^ rPartValuation r p * μ.parts.count p = 0 := by
    intro p hp hnF; rw [Finset.mem_image] at hp; obtain ⟨t, _, rfl⟩ := hp
    have hnmem : f t ∉ μ.parts := fun hm ↦ hnF (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hm, rPartCore_scalePart_pow hr hq hnd t⟩)
    rw [Multiset.count_eq_zero.mpr hnmem, mul_zero]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [rPartValuation_scalePart_pow hr hq hnd t]
  · intro t₁ _ t₂ _ h; exact ((scalePart_pow_eq_iff hr hq hnd hq hnd).mp h).2

private noncomputable def franklinZeroToFun {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : nColorDivisibleSet 0 r m) : nColorRepeatedSet 0 r m :=
  ⟨{ parts := franklinZeroToMultiset Λ
     parts_pos := fun hp ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_franklinZeroToMultiset hr Λ hp)).1
     parts_color := fun hp ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_franklinZeroToMultiset hr Λ hp)).2
     parts_sum := by
       rw [franklinZeroToMultiset, sum_map_fst_finset_sum]
       simp_rw [sum_map_fst_finset_sum, Multiset.map_replicate, Multiset.sum_replicate,
         smul_eq_mul, scalePart_fst]
       have h1 : ∀ q ∈ Λ.1.parts.toFinset,
           (∑ t ∈ Finset.range m, ((Λ.1.parts.count q / r ^ t) % r) * (r ^ t * q.1)) =
             Λ.1.parts.count q * q.1 := fun q _ ↦ by
         have hmul : (∑ t ∈ Finset.range m, ((Λ.1.parts.count q / r ^ t) % r) * (r ^ t * q.1)) =
             (∑ t ∈ Finset.range m, ((Λ.1.parts.count q / r ^ t) % r) * r ^ t) * q.1 := by
           rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
         rw [hmul, sum_div_pow_mod_mul_pow_eq (by omega) (lt_pow_self_of_two_le hr
           ((Multiset.count_le_card q Λ.1.parts).trans (card_parts_le Λ.1)))]
       rw [Finset.sum_congr rfl h1]; simp_rw [← smul_eq_mul]
       rw [← Finset.sum_multiset_map_count Λ.1.parts Prod.fst]; exact Λ.1.parts_sum },
   by
     rw [mem_nColorRepeatedSet, numRepeatedParts_eq_zero_iff (by omega)]
     intro p
     by_cases hp : IsNColorPart p
     · rw [← scalePart_pow_rPartCore hr hp]
       change (franklinZeroToMultiset Λ).count _ < r
       rw [count_franklinZeroToMultiset hr Λ (isNColorPart_rPartCore hr hp)
         (not_isBothDivisibleBy_rPartCore hr hp)]
       exact Nat.mod_lt _ (by omega)
     · change (franklinZeroToMultiset Λ).count p < r
       rw [Multiset.count_eq_zero.mpr
         (fun hm ↦ hp (isNColorPart_of_mem_franklinZeroToMultiset hr Λ hm))]
       omega⟩

private noncomputable def franklinZeroInvFun {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) : nColorDivisibleSet 0 r m :=
  ⟨{ parts := franklinZeroInvMultiset r μ
     parts_pos := fun hq ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_franklinZeroInvMultiset hr μ hq).1).1
     parts_color := fun hq ↦
       ((isNColorPart_def _).mp (isNColorPart_of_mem_franklinZeroInvMultiset hr μ hq).1).2
     parts_sum := by
       rw [franklinZeroInvMultiset, sum_map_fst_finset_sum]
       simp_rw [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
       have h1 : ∀ p ∈ μ.1.parts.toFinset,
           r ^ rPartValuation r p * μ.1.parts.count p * (rPartCore r p).1 =
             μ.1.parts.count p * p.1 := fun p hp ↦ by
         have hpv := isNColorPart_of_mem_parts (Multiset.mem_toFinset.mp hp)
         have hsc : r ^ rPartValuation r p * (rPartCore r p).1 = p.1 := by
           simpa [scalePart_fst] using congrArg Prod.fst (scalePart_pow_rPartCore hr hpv)
         rw [← hsc]; ring
       rw [Finset.sum_congr rfl h1]; simp_rw [← smul_eq_mul]
       rw [← Finset.sum_multiset_map_count μ.1.parts Prod.fst]; exact μ.1.parts_sum },
   by
     rw [mem_nColorDivisibleSet, numDivisibleParts_eq_zero_iff]
     exact fun q hq ↦ (isNColorPart_of_mem_franklinZeroInvMultiset hr μ hq).2⟩

/-- **Glaisher-type bijection $\varphi_0 : \mathcal{O}_{0,r}(m) \simeq \mathcal{D}_{0,r}(m)$**
for `2 ≤ r`, expanding part multiplicities in base `r`. -/
noncomputable def nColorFranklinZeroEquiv {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    nColorDivisibleSet 0 r m ≃ nColorRepeatedSet 0 r m where
  toFun := franklinZeroToFun hr
  invFun := franklinZeroInvFun hr
  left_inv Λ := by
    ext1; ext1; rw [Multiset.ext]; intro q
    change (franklinZeroInvMultiset r (franklinZeroToFun hr Λ)).count q = Λ.1.parts.count q
    rw [count_franklinZeroInvMultiset]
    have hΛ0 := numDivisibleParts_eq_zero_iff.mp (mem_nColorDivisibleSet.mp Λ.2)
    by_cases hq : IsNColorPart q ∧ ¬ IsBothDivisibleBy r q
    · rw [sum_filter_rPartCore_eq_sum_range hr _ hq.1 hq.2]
      have hcnt : ∀ t ∈ Finset.range m,
          r ^ t * (franklinZeroToFun hr Λ).1.parts.count (scalePart (r ^ t) q) =
            ((Λ.1.parts.count q / r ^ t) % r) * r ^ t := fun t _ ↦ by
        change r ^ t * (franklinZeroToMultiset Λ).count _ = _
        rw [count_franklinZeroToMultiset hr Λ hq.1 hq.2 t, mul_comm]
      rw [Finset.sum_congr rfl hcnt]
      exact sum_div_pow_mod_mul_pow_eq (by omega)
        (lt_pow_self_of_two_le hr
          ((Multiset.count_le_card q Λ.1.parts).trans (card_parts_le Λ.1)))
    · rw [Multiset.count_eq_zero.mpr fun hm ↦ hq ⟨isNColorPart_of_mem_parts hm, hΛ0 q hm⟩]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hp
      have hpv := isNColorPart_of_mem_parts hp.1
      exact absurd ⟨hp.2 ▸ isNColorPart_rPartCore hr hpv,
        hp.2 ▸ not_isBothDivisibleBy_rPartCore hr hpv⟩ hq
  right_inv μ := by
    ext1; ext1; rw [Multiset.ext]; intro p
    change (franklinZeroToMultiset (franklinZeroInvFun hr μ)).count p = μ.1.parts.count p
    by_cases hp : IsNColorPart p
    · set q := rPartCore r p
      set v := rPartValuation r p
      have hq := isNColorPart_rPartCore hr hp
      have hnd := not_isBothDivisibleBy_rPartCore hr hp
      have hsc := scalePart_pow_rPartCore hr hp
      conv_lhs => rw [← hsc]
      rw [count_franklinZeroToMultiset hr _ hq hnd v]
      conv_rhs => rw [← hsc]
      change (franklinZeroInvMultiset r μ).count q / r ^ v % r =
        μ.1.parts.count (scalePart (r ^ v) q)
      rw [count_franklinZeroInvMultiset, sum_filter_rPartCore_eq_sum_range hr μ.1 hq hnd]
      have hmul : (∑ t ∈ Finset.range m, r ^ t * μ.1.parts.count (scalePart (r ^ t) q)) =
          ∑ t ∈ Finset.range m, μ.1.parts.count (scalePart (r ^ t) q) * r ^ t :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hlt_r : ∀ t, μ.1.parts.count (scalePart (r ^ t) q) < r := fun t ↦
        (numRepeatedParts_eq_zero_iff (by omega)).mp (mem_nColorRepeatedSet.mp μ.2) _
      rw [hmul, div_pow_mod_sum_digits hr v m _ hlt_r]
      split_ifs with hv
      · rfl
      · symm; rw [Multiset.count_eq_zero]; intro hmem
        have hp1 : p.1 ≤ m := by rw [← hsc]; exact μ.1.le_of_mem_parts hmem
        have hq1 : 1 ≤ q.1 := ((isNColorPart_def q).mp hq).1
        have hp_eq : p.1 = r ^ v * q.1 := by
          simpa [scalePart_fst] using congrArg Prod.fst hsc.symm
        have h1 : v < 2 ^ v := Nat.lt_two_pow_self
        have h2 := Nat.pow_le_pow_left hr v; nlinarith
    · rw [Multiset.count_eq_zero.mpr
          (fun hm ↦ hp (isNColorPart_of_mem_franklinZeroToMultiset hr _ hm)),
        Multiset.count_eq_zero.mpr fun hm ↦ hp (isNColorPart_of_mem_parts hm)]

/-- Multiplicity of `scalePart (r ^ t) q` under `nColorFranklinZeroEquiv` for `2 ≤ r` and a
primitive $r$-free $n$-color part `q`. -/
theorem count_nColorFranklinZeroEquiv_scalePart_pow {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : nColorDivisibleSet 0 r m) {q : ℕ × ℕ} (hq : IsNColorPart q)
    (hnd : ¬ IsBothDivisibleBy r q) (t : ℕ) :
    ((nColorFranklinZeroEquiv hr m Λ).1).parts.count (scalePart (r ^ t) q) =
      (Λ.1.parts.count q / r ^ t) % r :=
  count_franklinZeroToMultiset hr Λ hq hnd t

/-- Multiplicity of a colored part `q` under `(nColorFranklinZeroEquiv hr m).symm` (`2 ≤ r`),
expressed as the valuation-weighted multiplicity sum over parts of `μ` with core `q`. -/
theorem count_nColorFranklinZeroEquiv_symm {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) (q : ℕ × ℕ) :
    (((nColorFranklinZeroEquiv hr m).symm μ).1).parts.count q =
      ∑ p ∈ μ.1.parts.toFinset.filter (fun p ↦ rPartCore r p = q),
        r ^ rPartValuation r p * μ.1.parts.count p :=
  count_franklinZeroInvMultiset r μ q

/-- Total part count of `nColorFranklinZeroEquiv hr m Λ` (`2 ≤ r`) equals the sum of base-`r`
digit sums of part multiplicities of `Λ`. -/
theorem card_parts_nColorFranklinZeroEquiv {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (Λ : nColorDivisibleSet 0 r m) :
    ((nColorFranklinZeroEquiv hr m Λ).1).parts.card =
      ∑ q ∈ Λ.1.parts.toFinset, baseDigitSum r (Λ.1.parts.count q) := by
  change (franklinZeroToMultiset Λ).card = _
  rw [franklinZeroToMultiset, card_finset_sum_multiset]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [card_finset_sum_multiset]; simp_rw [Multiset.card_replicate]
  exact (baseDigitSum_eq_sum_range hr (lt_pow_self_of_two_le hr
    ((Multiset.count_le_card q Λ.1.parts).trans (card_parts_le Λ.1)))).symm

/-- Membership in `((nColorFranklinZeroEquiv hr m).symm μ).1.parts` for `2 ≤ r`. -/
theorem mem_parts_nColorFranklinZeroEquiv_symm_iff {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) {q : ℕ × ℕ} :
    q ∈ (((nColorFranklinZeroEquiv hr m).symm μ).1).parts ↔
      ∃ p ∈ μ.1.parts, rPartCore r p = q := by
  change q ∈ franklinZeroInvMultiset r μ ↔ _
  rw [franklinZeroInvMultiset, Multiset.mem_sum]
  constructor
  · rintro ⟨p, hp, hq⟩
    exact ⟨p, Multiset.mem_toFinset.mp hp, (Multiset.mem_replicate.mp hq).2.symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Multiset.mem_toFinset.mpr hp, Multiset.mem_replicate.mpr
      ⟨Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Multiset.count_pos.mpr hp).ne', rfl⟩⟩

/-- Distinct part count of `(nColorFranklinZeroEquiv hr m).symm μ` (`2 ≤ r`) equals the number of
distinct primitive $r$-free cores occurring in `μ`. -/
theorem numDistinctParts_nColorFranklinZeroEquiv_symm {r : ℕ} (hr : 2 ≤ r) {m : ℕ}
    (μ : nColorRepeatedSet 0 r m) :
    numDistinctParts ((nColorFranklinZeroEquiv hr m).symm μ).1 =
      (μ.1.parts.toFinset.image (rPartCore r)).card := by
  rw [numDistinctParts_def]
  congr 1; ext q; simp only [Multiset.mem_toFinset, Finset.mem_image]
  exact mem_parts_nColorFranklinZeroEquiv_symm_iff hr μ

/-- Equinumerosity $|\mathcal{O}_{0,2}(m)| = |\mathcal{D}_{0,2}(m)|$ at $j = 0$ and $r = 2$: the
number of $n$-color partitions of `m` with no part having both even size and even 1-based subscript
equals the number of $n$-color partitions of `m` into distinct colored parts. -/
theorem card_nColorDivisibleSet_zero_two (m : ℕ) :
    (nColorDivisibleSet 0 2 m).card = (nColorRepeatedSet 0 2 m).card := by
  rw [← Fintype.card_coe (nColorDivisibleSet 0 2 m),
    ← Fintype.card_coe (nColorRepeatedSet 0 2 m)]
  exact Fintype.card_congr (nColorFranklinZeroEquiv (by decide : 2 ≤ 2) m)

end Papers.arxiv_2607_27753
