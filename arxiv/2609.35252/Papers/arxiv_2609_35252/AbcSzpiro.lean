module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Laniewski, K. Müller, "Weak Hall's
   conjecture, approximation gains, and continued fractions", arXiv:2609.35252,
   https://arxiv.org/abs/2609.35252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_35252/README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.FreyTwoIsogeny
public import Papers.arxiv_2609_35252.ContinuedFractions
public import Papers.arxiv_2609_35252.HallGain

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Consequences of the $abc$ Conjecture and of Szpiro's Conjecture

Formalizes §4 of arXiv:2609.35252 (*Weak Hall's conjecture, approximation
gains, and continued fractions* by R. Laniewski and K. Müller) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_35252.IsCoprimeTriple`, `tripleQuality`, `AbcInequalityOn`: positive
  coprime triples $a + b = c$, their quality $\log c / \log \mathrm{rad}(a b c)$, and the
  set-wise $abc$ inequality with exponent $\kappa$, together with the equivalence
  `abcInequalityOn_univ_iff_abcConjectureWithExponent` with `TauCeti.AbcConjectureWithExponent`
  (§4).
* `Papers.arxiv_2609_35252.primitiveMordellTriples`, `sortedMordellTriple`,
  `sortedPrimitiveMordellTriples`, `Solution.sol_one_three_eight`: the set of Mordell triples of
  primitive solutions, finite-fiber theorems, equivalence between ordered and unordered sets, and
  the collision witness $(2, 3, 1)$ vs. $(1, 3, 8)$.
* `Papers.arxiv_2609_35252.cor_abcexponent`, `weakHall_primitive_of_abc`: Corollary 4.1 deducing
  Hall exponent $\gamma(\kappa) = 3/\kappa - 5/2$ for primitive solutions from the set-wise $abc$
  inequality with exponent $\kappa \in [1, 6/5)$, and its $\kappa = 1$ specialization.
* `Papers.arxiv_2609_35252.Solution.gcdCubeSq`, `Solution.reducedMordellTriple`,
  `Solution.N_dvd_P_div_gcdCubeSq`, `all_solutions_of_abcConjectureWithExponent`,
  `weakHallConjecture_of_abcConjecture`, `Solution.sol_elkies`: Remark 4.2 extending Corollary 4.1
  to all solutions via prime factorizations of $P / \gcd(x^3, y^2)$, recovering the full
  implication `TauCeti.AbcConjecture → Int.WeakHallConjecture`, and verifying Elkies's
  non-primitive witness.
* `Papers.arxiv_2609_35252.gamma_pos_iff_of_pos`, `gamma_nonpos_iff_of_pos`,
  `gamma_three_halves`, `abcInequalityOn_univ_three_halves_of_semistableSzpiro`,
  `abcInequalityOn_univ_six_fifths_of_semistableSzpiro`, `rem_szpiro_boundary_and_exponents`:
  Remark 4.3 critical-exponent boundary characterizations and Oesterlé's implications from the
  semistable Szpiro conjecture to the $abc$ inequality with exponent $3/2$ (via the Frey curve)
  and exponent $6/5$ (via its order-$2$ quotients).
* `Papers.arxiv_2609_35252.Solution.normalizedP`, `Solution.normalizedApproxGain`,
  `Solution.normalizedPowerGain`, `Solution.normalizedPowerGain_eq`,
  `Solution.log_N_div_log_x_tendsto_three_of_abc`,
  `Solution.normalizedPowerGain_tendsto_four_thirds_of_abc`: Remark 4.4 comparing $P = x y |k|$
  with the quadratic-approximation product $P' = x^2 y |k|$.

## Source correspondence

* `arXiv:2609.35252` (`Laniewski_Muller_hall_approximation_gain_Sep28_2026`):
  * §4 opening (lines 166–167): `IsCoprimeTriple`, `tripleQuality`, `AbcInequalityOn`,
    `abcInequalityOn_univ_iff_abcConjectureWithExponent`,
    `abcInequalityOn_univ_one_iff_abcConjecture`.
  * `\label{cor:abcexponent}` (§4, lines 168–174): `primitiveMordellTriples`,
    `sortedMordellTriple`, `sortedPrimitiveMordellTriples`, `Solution.sol_one_three_eight`,
    `sortedMordellTriple_sol_two_three_one_eq_sol_one_three_eight`, `finite_fiber_mordellTriple`,
    `finite_fiber_sortedMordellTriple`, `abcInequalityOn_primitiveMordellTriples_iff_sorted`,
    `cor_abcexponent`, `cor_abcexponent_of_sorted`, `cor_abcexponent_of_abcConjectureWithExponent`,
    `weakHall_primitive_of_abc`.
  * `\label{rem:nonprimitive}` (§4, lines 176–182): `Solution.gcdCubeSq`,
    `Solution.gcdCubeSq_dvd_k`, `Solution.reducedMordellTriple`,
    `Solution.reducedMordellTriple_spec`, `Solution.factorization_P_sub_gcdCubeSq`,
    `Solution.two_le_factorization_P_sub_gcdCubeSq`, `Solution.N_dvd_P_div_gcdCubeSq`,
    `Solution.N_le_P_div_gcdCubeSq`, `M_le_mul_P_rpow_of_abcConjectureWithExponent`,
    `finite_approxGain_gt_of_abcConjectureWithExponent`,
    `all_solutions_of_abcConjectureWithExponent`, `weakHallConjecture_of_abcConjecture`,
    `Solution.sol_elkies`, `Solution.sol_elkies_spec`.
  * `\label{rem:szpiro}` (§4, lines 184–186): `gamma_pos_iff_of_pos`, `gamma_nonpos_iff_of_pos`,
    `gamma_three_halves`, `abcInequalityOn_univ_three_halves_of_semistableSzpiro`,
    `abcInequalityOn_univ_six_fifths_of_semistableSzpiro`, `rem_szpiro_boundary_and_exponents`.
  * `\label{rem:normalized}`, `\label{eq:normalized-power}` (§4, lines 188–194):
    `Solution.normalizedP`, `Solution.normalizedP_dvd_cube_sq_abs_k`,
    `Solution.radical_normalizedP_eq_N`, `Solution.normalizedApproxGain`,
    `Solution.normalizedPowerGain`, `Solution.normalized_product_formula`,
    `Solution.normalizedPowerGain_eq`, `Solution.log_P_div_log_x_tendsto_three_of_abc`,
    `Solution.log_N_div_log_x_tendsto_three_of_abc`,
    `Solution.normalizedPowerGain_tendsto_four_thirds_of_abc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35252

open UniqueFactorizationMonoid

/-! ### Coprime triples, quality, and the set-wise $abc$ inequality -/

/-- A triple $t = (a, b, c) \in \mathbb{N}^3$ is a positive coprime $abc$-triple when
$a, b, c > 0$, $\gcd(a, b) = 1$, and $a + b = c$. -/
def IsCoprimeTriple (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2

/-- Definitional unfolding of `IsCoprimeTriple`. -/
theorem isCoprimeTriple_def (t : ℕ × ℕ × ℕ) :
    IsCoprimeTriple t =
      (0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2) :=
  (rfl)

/-- Characterization of `IsCoprimeTriple`. -/
@[simp, grind =]
theorem isCoprimeTriple_iff {t : ℕ × ℕ × ℕ} :
    IsCoprimeTriple t ↔
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 + t.2.1 = t.2.2 :=
  (Iff.rfl)

/-- Every positive coprime triple has largest entry $c \ge 2$. -/
theorem IsCoprimeTriple.two_le_c {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) : 2 ≤ t.2.2 := by
  obtain ⟨ha, hb, -, -, habc⟩ := ht
  omega

/-- Every positive coprime triple has product $a b c \ge 2$. -/
theorem IsCoprimeTriple.two_le_prod {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) :
    2 ≤ t.1 * t.2.1 * t.2.2 := by
  have hc : 2 ≤ t.2.2 := ht.two_le_c
  obtain ⟨ha, hb, -, -, -⟩ := ht
  have hab : 1 ≤ t.1 * t.2.1 := Nat.mul_pos ha hb
  nlinarith

/-- Every positive coprime triple has radical $\mathrm{rad}(a b c) \ge 2$, guarding division by
$\log \mathrm{rad}(a b c)$ in `tripleQuality`. -/
theorem IsCoprimeTriple.two_le_radical {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) :
    2 ≤ radical (t.1 * t.2.1 * t.2.2) :=
  Nat.two_le_radical_iff.2 ht.two_le_prod

/-- Strict positivity $0 < \log \mathrm{rad}(a b c)$ for every positive coprime triple. -/
theorem IsCoprimeTriple.log_radical_pos {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) :
    0 < Real.log ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := ht.two_le_radical; omega : 1 < radical _))

/-- The quality $\log c / \log \mathrm{rad}(a b c)$ of a triple $t = (a, b, c) \in \mathbb{N}^3$. -/
noncomputable def tripleQuality (t : ℕ × ℕ × ℕ) : ℝ :=
  Real.log (t.2.2 : ℝ) / Real.log ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ)

/-- Definitional unfolding of `tripleQuality`. -/
theorem tripleQuality_def (t : ℕ × ℕ × ℕ) :
    tripleQuality t =
      Real.log (t.2.2 : ℝ) / Real.log ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) :=
  (rfl)

/-- Strict positivity $0 < \mathrm{tripleQuality}(t)$ for every positive coprime triple. -/
theorem IsCoprimeTriple.tripleQuality_pos {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) :
    0 < tripleQuality t := by
  rw [tripleQuality_def]
  exact div_pos (Real.log_pos (by exact_mod_cast (by have := ht.two_le_c; omega : 1 < t.2.2)))
    ht.log_radical_pos

/-- Characterization of quality thresholds on a positive coprime triple:
$r < \mathrm{tripleQuality}(t) \iff \mathrm{rad}(a b c)^r < c$. -/
theorem IsCoprimeTriple.lt_tripleQuality_iff {t : ℕ × ℕ × ℕ} (ht : IsCoprimeTriple t) {r : ℝ} :
    r < tripleQuality t ↔ ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) ^ r < (t.2.2 : ℝ) := by
  have hrad_pos : (0 : ℝ) < ((radical (t.1 * t.2.1 * t.2.2) : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.radical_pos _)
  have hc_pos : (0 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast ht.2.2.1
  rw [tripleQuality_def, lt_div_iff₀ ht.log_radical_pos, ← Real.log_rpow hrad_pos,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos hrad_pos r) hc_pos]

namespace Solution

/-- For a primitive solution, `s.mordellTriple` is a positive coprime triple. -/
theorem mordellTriple_isCoprimeTriple {s : Solution} (hs : s.IsPrimitive) :
    IsCoprimeTriple s.mordellTriple := by
  obtain ⟨h1, h2, h3, hcop, hsum, -, -⟩ := s.mordellTriple_spec hs
  exact ⟨h1, h2, h3, hcop, hsum⟩

/-- For a primitive solution, the quality of `s.mordellTriple` equals `s.quality`. -/
theorem tripleQuality_mordellTriple {s : Solution} (hs : s.IsPrimitive) :
    tripleQuality s.mordellTriple = s.quality := by
  obtain ⟨-, -, -, -, -, hM, hrad⟩ := s.mordellTriple_spec hs
  rw [tripleQuality_def, quality_def, hrad, hM]

/-- For every solution (primitive or not), the third entry of `s.mordellTriple` is `s.M`. -/
theorem mordellTriple_snd_snd (s : Solution) : s.mordellTriple.2.2 = s.M := by
  by_cases hkp : 0 < s.k
  · rw [mordellTriple_of_pos hkp, M_def]
    refine (max_eq_right ?_).symm
    zify
    rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]
    linarith [s.eq]
  · have hkn : s.k < 0 := lt_of_le_of_ne (le_of_not_gt hkp) s.hk
    rw [mordellTriple_of_neg hkn, M_def]
    refine (max_eq_left ?_).symm
    zify
    rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]
    linarith [s.eq]

end Solution

/-- The set-wise $abc$ inequality with exponent $\kappa$ on $T \subseteq \mathbb{N}^3$: for every
$\varepsilon > 0$, only finitely many positive coprime triples in $T$ have quality above
$\kappa + \varepsilon$ (§4). -/
def AbcInequalityOn (T : Set (ℕ × ℕ × ℕ)) (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {t ∈ T | IsCoprimeTriple t ∧ κ + ε < tripleQuality t}.Finite

/-- Definitional unfolding of `AbcInequalityOn`. -/
theorem abcInequalityOn_def (T : Set (ℕ × ℕ × ℕ)) (κ : ℝ) :
    AbcInequalityOn T κ =
      (∀ ε : ℝ, 0 < ε → {t ∈ T | IsCoprimeTriple t ∧ κ + ε < tripleQuality t}.Finite) :=
  (rfl)

/-- Characterization of `AbcInequalityOn`. -/
@[simp, grind =]
theorem abcInequalityOn_iff {T : Set (ℕ × ℕ × ℕ)} {κ : ℝ} :
    AbcInequalityOn T κ ↔
      ∀ ε : ℝ, 0 < ε → {t ∈ T | IsCoprimeTriple t ∧ κ + ε < tripleQuality t}.Finite :=
  (Iff.rfl)

/-- Subset monotonicity of `AbcInequalityOn`. -/
theorem AbcInequalityOn.mono_set {S T : Set (ℕ × ℕ × ℕ)} {κ : ℝ}
    (h : AbcInequalityOn T κ) (hST : S ⊆ T) : AbcInequalityOn S κ :=
  fun ε hε ↦ (h ε hε).subset fun _ ht ↦ ⟨hST ht.1, ht.2⟩

private lemma abcConjecture_iff_withExponent_one :
    TauCeti.AbcConjecture ↔ TauCeti.AbcConjectureWithExponent 1 :=
  TauCeti.abcConjecture_iff_nat.trans (TauCeti.abcConjectureWithExponent_iff_nat 1).symm

/-- Equivalence between `AbcInequalityOn Set.univ κ` and `TauCeti.AbcConjectureWithExponent κ` for
every $\kappa > 0$ (in particular $\kappa \ge 1$). -/
theorem abcInequalityOn_univ_iff_abcConjectureWithExponent {κ : ℝ} (hκ : 0 < κ) :
    AbcInequalityOn Set.univ κ ↔ TauCeti.AbcConjectureWithExponent κ := by
  rw [abcInequalityOn_iff, TauCeti.abcConjectureWithExponent_iff_nat]
  refine ⟨fun H ε hε ↦ ?_, fun H ε hε ↦ ?_⟩
  · obtain ⟨M, hM⟩ := ((H ε hε).image fun t : ℕ × ℕ × ℕ ↦ (t.2.2 : ℝ)).bddAbove
    refine ⟨max M 1, fun a b c ha hb hab habc ↦ ?_⟩
    have ht : IsCoprimeTriple (a, b, c) := ⟨ha, hb, by dsimp; omega, hab, habc⟩
    have hrad1 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (κ + ε) :=
      Real.one_le_rpow (by exact_mod_cast Nat.radical_pos _) (by positivity)
    by_cases hlt : ((radical (a * b * c) : ℕ) : ℝ) ^ (κ + ε) < (c : ℝ)
    · have hq : κ + ε < tripleQuality (a, b, c) := ht.lt_tripleQuality_iff.2 hlt
      have hcM : (c : ℝ) ≤ M := hM ⟨(a, b, c), ⟨trivial, ht, hq⟩, rfl⟩
      exact (hcM.trans (le_max_left M 1)).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_right M 1)) hrad1)
    · exact (not_lt.mp hlt).trans
        (le_mul_of_one_le_left (zero_le_one.trans hrad1) (le_max_right M 1))
  · obtain ⟨C, hC⟩ := H (ε / 2) (half_pos hε)
    set C₁ : ℝ := max C 1
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set B : ℝ := C₁ * (C₁ ^ (ε / 2)⁻¹) ^ (κ + ε / 2)
    refine ((Set.finite_Iic ⌈B⌉₊).prod
      ((Set.finite_Iic ⌈B⌉₊).prod (Set.finite_Iic ⌈B⌉₊))).subset ?_
    rintro ⟨a, b, c⟩ ⟨-, ht, hq⟩
    have hlt : ((radical (a * b * c) : ℕ) : ℝ) ^ (κ + ε) < (c : ℝ) :=
      ht.lt_tripleQuality_iff.1 hq
    obtain ⟨ha, hb, -, hab, habc⟩ := ht
    dsimp only at ha hb hab habc
    set r : ℝ := ((radical (a * b * c) : ℕ) : ℝ)
    have hr : 0 < r := Nat.cast_pos.2 (Nat.radical_pos (a * b * c))
    have hle1 : (c : ℝ) ≤ C₁ * r ^ (κ + ε / 2) :=
      (hC a b c ha hb hab habc).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hr.le _))
    rw [show κ + ε = (κ + ε / 2) + ε / 2 by ring, Real.rpow_add hr] at hlt
    have hrC : r ^ (ε / 2) < C₁ :=
      lt_of_mul_lt_mul_left (by linarith) (Real.rpow_nonneg hr.le (κ + ε / 2))
    have hrB : r < C₁ ^ (ε / 2)⁻¹ := by
      simpa only [Real.rpow_rpow_inv hr.le (by positivity : ε / 2 ≠ 0)] using
        Real.rpow_lt_rpow (z := (ε / 2)⁻¹) (Real.rpow_nonneg hr.le _) hrC (by positivity)
    have hcB : (c : ℝ) ≤ B := hle1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hrB.le (by positivity)) hC₁_pos.le)
    have hc_nat : c ≤ ⌈B⌉₊ := by exact_mod_cast hcB.trans (Nat.le_ceil B)
    simp only [Set.mem_prod, Set.mem_Iic]
    omega

/-- Specialization at $\kappa = 1$: the set-wise $abc$ inequality on all positive coprime triples
is equivalent to `TauCeti.AbcConjecture` (§4). -/
theorem abcInequalityOn_univ_one_iff_abcConjecture :
    AbcInequalityOn Set.univ 1 ↔ TauCeti.AbcConjecture :=
  (abcInequalityOn_univ_iff_abcConjectureWithExponent zero_lt_one).trans
    abcConjecture_iff_withExponent_one.symm

/-! ### Corollary 4.1: primitive solutions under an $abc$ inequality -/

/-- The set of ordered Mordell triples `s.mordellTriple` arising from primitive solutions. -/
def primitiveMordellTriples : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ s : Solution, s.IsPrimitive ∧ s.mordellTriple = t}

/-- Definitional unfolding of `primitiveMordellTriples`. -/
theorem primitiveMordellTriples_def :
    primitiveMordellTriples = {t | ∃ s : Solution, s.IsPrimitive ∧ s.mordellTriple = t} :=
  (rfl)

/-- Membership in `primitiveMordellTriples`. -/
@[simp]
theorem mem_primitiveMordellTriples {t : ℕ × ℕ × ℕ} :
    t ∈ primitiveMordellTriples ↔ ∃ s : Solution, s.IsPrimitive ∧ s.mordellTriple = t :=
  (Iff.rfl)

private def sortTriple (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (min t.1 t.2.1, max t.1 t.2.1, t.2.2)

/-- The sorted (unordered) Mordell triple $(\min(a, b), \max(a, b), c)$ of a solution, identifying
permutations of the two summands. -/
def sortedMordellTriple (s : Solution) : ℕ × ℕ × ℕ :=
  (min s.mordellTriple.1 s.mordellTriple.2.1, max s.mordellTriple.1 s.mordellTriple.2.1,
    s.mordellTriple.2.2)

/-- Definitional unfolding of `sortedMordellTriple`. -/
theorem sortedMordellTriple_def (s : Solution) :
    sortedMordellTriple s =
      (min s.mordellTriple.1 s.mordellTriple.2.1, max s.mordellTriple.1 s.mordellTriple.2.1,
        s.mordellTriple.2.2) :=
  (rfl)

/-- The set of sorted Mordell triples arising from primitive solutions. -/
def sortedPrimitiveMordellTriples : Set (ℕ × ℕ × ℕ) :=
  {t | ∃ s : Solution, s.IsPrimitive ∧ sortedMordellTriple s = t}

/-- Definitional unfolding of `sortedPrimitiveMordellTriples`. -/
theorem sortedPrimitiveMordellTriples_def :
    sortedPrimitiveMordellTriples =
      {t | ∃ s : Solution, s.IsPrimitive ∧ sortedMordellTriple s = t} :=
  (rfl)

/-- Membership in `sortedPrimitiveMordellTriples`. -/
@[simp]
theorem mem_sortedPrimitiveMordellTriples {t : ℕ × ℕ × ℕ} :
    t ∈ sortedPrimitiveMordellTriples ↔
      ∃ s : Solution, s.IsPrimitive ∧ sortedMordellTriple s = t :=
  (Iff.rfl)

namespace Solution

/-- Explicit primitive solution $(1, 3, 8)$ ($3^2 = 1^3 + 8$), which yields the same unordered
coprime triple $\{1, 8, 9\}$ as $(2, 3, 1)$. -/
def sol_one_three_eight : Solution where
  x := 1
  y := 3
  k := 8
  hx := by decide
  hy := by decide
  hk := by decide
  eq := by decide

/-- First coordinate of `sol_one_three_eight`. -/
@[simp]
theorem sol_one_three_eight_x : sol_one_three_eight.x = 1 :=
  (rfl)

/-- Second coordinate of `sol_one_three_eight`. -/
@[simp]
theorem sol_one_three_eight_y : sol_one_three_eight.y = 3 :=
  (rfl)

/-- Constant term of `sol_one_three_eight`. -/
@[simp]
theorem sol_one_three_eight_k : sol_one_three_eight.k = 8 :=
  (rfl)

/-- Primitivity of $(1, 3, 8)$. -/
theorem sol_one_three_eight_isPrimitive : sol_one_three_eight.IsPrimitive := by
  rw [isPrimitive_iff]
  decide

end Solution

private lemma sol_two_three_one_coords' :
    Solution.sol_two_three_one.x = 2 ∧
      Solution.sol_two_three_one.y = 3 ∧ Solution.sol_two_three_one.k = 1 := by
  let s := Solution.sol_two_three_one
  obtain ⟨-, hM, -, -⟩ := Solution.sol_two_three_one_spec
  have hx2 : 2 ≤ s.x := two_le_sol_two_three_one_x
  have hx3 : s.x ^ 3 ≤ 9 := by
    have h := s.x_pow_three_le_M
    rw [hM] at h
    exact_mod_cast h
  have hx_eq : s.x = 2 := by
    by_contra hne
    have hge3 : 3 ≤ s.x := by omega
    have : (3 : ℤ) ^ 3 ≤ s.x ^ 3 := pow_le_pow_left₀ (by norm_num) hge3 3
    linarith
  have hM_eq : max (s.x ^ 3) (s.y ^ 2) = 9 := by
    have h := s.M_coe_int
    rw [hM] at h
    exact_mod_cast h.symm
  rw [hx_eq] at hM_eq
  have hy2_eq : s.y ^ 2 = 9 := by
    rcases le_total (8 : ℤ) (s.y ^ 2) with h | h
    · simpa [max_eq_right h] using hM_eq
    · exfalso
      have : max ((2 : ℤ) ^ 3) (s.y ^ 2) = 8 := max_eq_left h
      linarith
  have hy_eq : s.y = 3 := by
    have hy1 := s.hy
    have hy_le3 : s.y ≤ 3 := by
      by_contra hgt
      have : (4 : ℤ) ^ 2 ≤ s.y ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
      linarith
    rcases (by omega : s.y = 1 ∨ s.y = 2 ∨ s.y = 3) with h1 | h2 | h3 <;> nlinarith
  have hk_eq : s.k = 1 := by
    have heq := s.eq
    rw [hx_eq, hy_eq] at heq
    linarith
  exact ⟨hx_eq, hy_eq, hk_eq⟩

/-- Both primitive solutions $(2, 3, 1)$ and $(1, 3, 8)$ map to the same sorted triple
$(1, 8, 9)$ (proof of Corollary 4.1). -/
theorem sortedMordellTriple_sol_two_three_one_eq_sol_one_three_eight :
    sortedMordellTriple Solution.sol_two_three_one =
      sortedMordellTriple Solution.sol_one_three_eight ∧
      sortedMordellTriple Solution.sol_one_three_eight = (1, 8, 9) := by
  obtain ⟨hx, hy, hk⟩ := sol_two_three_one_coords'
  have hm1 : Solution.sol_two_three_one.mordellTriple = (8, 1, 9) := by
    rw [Solution.mordellTriple_of_pos (by omega), hx, hy, hk]
    decide
  have hm2 : Solution.sol_one_three_eight.mordellTriple = (1, 8, 9) := by
    rw [Solution.mordellTriple_of_pos (by decide)]
    decide
  rw [sortedMordellTriple_def, sortedMordellTriple_def, hm1, hm2]
  decide

private lemma finite_solutions_M_le_nat (B : ℕ) :
    {s : Solution | s.M ≤ B}.Finite := by
  let f : Solution → ℤ × ℤ × ℤ := fun s ↦ (s.x, s.y, s.k)
  have hinj : Function.Injective f := fun _ _ hab ↦
    Solution.ext (congrArg Prod.fst hab) (congrArg (Prod.fst ∘ Prod.snd) hab)
      (congrArg (Prod.snd ∘ Prod.snd) hab)
  let Bz : ℤ := B
  have hbox : (Set.Icc (1 : ℤ) Bz ×ˢ (Set.Icc (1 : ℤ) Bz ×ˢ Set.Icc (-Bz) Bz)).Finite :=
    (Set.finite_Icc (1 : ℤ) Bz).prod ((Set.finite_Icc (1 : ℤ) Bz).prod (Set.finite_Icc (-Bz) Bz))
  refine (hbox.preimage hinj.injOn).subset ?_
  intro s hs
  change s.M ≤ B at hs
  have hMz : (s.M : ℤ) ≤ Bz := Int.ofNat_le.2 hs
  have hx_le : s.x ≤ s.x ^ 3 := le_self_pow₀ s.hx (by decide)
  have hy_le : s.y ≤ s.y ^ 2 := le_self_pow₀ s.hy (by decide)
  have hk_bounds : -Bz ≤ s.k ∧ s.k ≤ Bz := abs_le.1 (s.abs_k_lt_M.le.trans hMz)
  exact ⟨⟨s.hx, hx_le.trans (s.x_pow_three_le_M.trans hMz)⟩,
    ⟨s.hy, hy_le.trans (s.y_sq_le_M.trans hMz)⟩, hk_bounds⟩

/-- Every ordered triple $t \in \mathbb{N}^3$ arises as `s.mordellTriple` for at most finitely many
solutions $s$. -/
theorem finite_fiber_mordellTriple (t : ℕ × ℕ × ℕ) :
    {s : Solution | s.mordellTriple = t}.Finite := by
  refine (finite_solutions_M_le_nat t.2.2).subset ?_
  intro s hs
  change s.M ≤ t.2.2
  rw [← s.mordellTriple_snd_snd, hs]

/-- Every unordered triple $t \in \mathbb{N}^3$ arises as `sortedMordellTriple s` for at most
finitely many solutions $s$. -/
theorem finite_fiber_sortedMordellTriple (t : ℕ × ℕ × ℕ) :
    {s : Solution | sortedMordellTriple s = t}.Finite := by
  refine (finite_solutions_M_le_nat t.2.2).subset ?_
  intro s hs
  change s.M ≤ t.2.2
  have hc : (sortedMordellTriple s).2.2 = t.2.2 := congrArg (Prod.snd ∘ Prod.snd) hs
  rw [sortedMordellTriple_def, s.mordellTriple_snd_snd] at hc
  exact hc.le

private lemma isCoprimeTriple_sortTriple_iff {t : ℕ × ℕ × ℕ} :
    IsCoprimeTriple (sortTriple t) ↔ IsCoprimeTriple t := by
  simp only [sortTriple, isCoprimeTriple_iff]
  rcases le_total t.1 t.2.1 with hab | hba
  · simp [min_eq_left hab, max_eq_right hab]
  · simp only [min_eq_right hba, max_eq_left hba, Nat.coprime_comm, add_comm t.2.1 t.1]
    tauto

private lemma tripleQuality_sortTriple (t : ℕ × ℕ × ℕ) :
    tripleQuality (sortTriple t) = tripleQuality t := by
  simp only [sortTriple, tripleQuality_def]
  have hmul : min t.1 t.2.1 * max t.1 t.2.1 = t.1 * t.2.1 := min_mul_max t.1 t.2.1
  rw [hmul]

private lemma finite_fiber_sortTriple (u : ℕ × ℕ × ℕ) :
    {t : ℕ × ℕ × ℕ | sortTriple t = u}.Finite := by
  refine (({(u.1, u.2.1, u.2.2), (u.2.1, u.1, u.2.2)} : Set (ℕ × ℕ × ℕ)).toFinite).subset ?_
  intro t ht
  simp only [sortTriple, Prod.ext_iff] at ht
  obtain ⟨hmin, hmax, hc⟩ := ht
  rcases le_total t.1 t.2.1 with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    left
    ext <;> simp [hmin, hmax, hc]
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    right
    ext <;> simp [hmin, hmax, hc]

/-- Equivalence between `AbcInequalityOn` on `primitiveMordellTriples` and on
`sortedPrimitiveMordellTriples`. -/
theorem abcInequalityOn_primitiveMordellTriples_iff_sorted (κ : ℝ) :
    AbcInequalityOn primitiveMordellTriples κ ↔
      AbcInequalityOn sortedPrimitiveMordellTriples κ := by
  rw [abcInequalityOn_iff, abcInequalityOn_iff]
  refine forall₂_congr fun ε _ ↦ ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · refine (hfin.image sortTriple).subset ?_
    rintro u ⟨⟨s, hs, rfl⟩, hu_cop, hu_q⟩
    have hsort : sortedMordellTriple s = sortTriple s.mordellTriple := rfl
    rw [hsort] at hu_cop hu_q ⊢
    exact ⟨s.mordellTriple, ⟨⟨s, hs, rfl⟩, isCoprimeTriple_sortTriple_iff.1 hu_cop,
      by rwa [tripleQuality_sortTriple] at hu_q⟩, rfl⟩
  · refine (hfin.biUnion fun u _ ↦ finite_fiber_sortTriple u).subset ?_
    rintro t ⟨⟨s, hs, rfl⟩, ht_cop, ht_q⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨sortTriple s.mordellTriple, ⟨⟨s, hs, rfl⟩,
      isCoprimeTriple_sortTriple_iff.2 ht_cop, by rwa [tripleQuality_sortTriple]⟩, rfl⟩

/-- Under `AbcInequalityOn primitiveMordellTriples κ`, for every $\varepsilon > 0$ only finitely
many primitive solutions have quality $X > \kappa + \varepsilon$. -/
theorem finite_primitive_quality_gt_of_abcInequalityOn {κ : ℝ}
    (habc : AbcInequalityOn primitiveMordellTriples κ) :
    ∀ ε : ℝ, 0 < ε → {s : Solution | s.IsPrimitive ∧ κ + ε < s.quality}.Finite := by
  intro ε hε
  refine ((habc ε hε).biUnion fun t _ ↦ finite_fiber_mordellTriple t).subset ?_
  rintro s ⟨hs, hq⟩
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨s.mordellTriple, ⟨⟨s, hs, rfl⟩, s.mordellTriple_isCoprimeTriple hs, ?_⟩, rfl⟩
  rwa [s.tripleQuality_mordellTriple hs]

/-- Under `AbcInequalityOn primitiveMordellTriples κ`, for every $\varepsilon > 0$ only finitely
many primitive solutions have approximation gain $G_a > \kappa + \varepsilon$. -/
theorem finite_primitive_approxGain_gt_of_abcInequalityOn {κ : ℝ}
    (habc : AbcInequalityOn primitiveMordellTriples κ) :
    ∀ ε : ℝ, 0 < ε → {s : Solution | s.IsPrimitive ∧ κ + ε < s.approxGain}.Finite := by
  intro ε hε
  refine (finite_primitive_quality_gt_of_abcInequalityOn habc ε hε).subset ?_
  rintro s ⟨hs, hga⟩
  exact ⟨hs, hga.trans_le s.approxGain_le_quality⟩

/-- **Corollary 4.1**: for $1 \le \kappa < 6/5$, assuming the $abc$
inequality with exponent $\kappa$ for the triples of Lemma 2.2 (`primitiveMordellTriples`), for
every $\delta \in (0, \gamma(\kappa))$ only finitely many primitive solutions satisfy
$|k| < x^{\gamma(\kappa) - \delta}$. -/
theorem cor_abcexponent {κ : ℝ} (hκ_lo : 1 ≤ κ) (hκ_hi : κ < 6 / 5)
    (habc : AbcInequalityOn primitiveMordellTriples κ) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite :=
  prop_kappa_a {s : Solution | s.IsPrimitive} (by linarith) hκ_hi
    (finite_primitive_approxGain_gt_of_abcInequalityOn habc)

/-- Companion to Corollary 4.1 phrased on unordered Mordell triples
(`sortedPrimitiveMordellTriples`). -/
theorem cor_abcexponent_of_sorted {κ : ℝ} (hκ_lo : 1 ≤ κ) (hκ_hi : κ < 6 / 5)
    (habc : AbcInequalityOn sortedPrimitiveMordellTriples κ) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite :=
  cor_abcexponent hκ_lo hκ_hi ((abcInequalityOn_primitiveMordellTriples_iff_sorted κ).2 habc)

/-- Companion to Corollary 4.1 under `TauCeti.AbcConjectureWithExponent κ`. -/
theorem cor_abcexponent_of_abcConjectureWithExponent {κ : ℝ} (hκ_lo : 1 ≤ κ) (hκ_hi : κ < 6 / 5)
    (habc : TauCeti.AbcConjectureWithExponent κ) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite := by
  have huniv : AbcInequalityOn Set.univ κ :=
    (abcInequalityOn_univ_iff_abcConjectureWithExponent (by linarith)).2 habc
  exact cor_abcexponent hκ_lo hκ_hi (huniv.mono_set (Set.subset_univ _))

/-- Special case $\kappa = 1$ of Corollary 4.1: `TauCeti.AbcConjecture`
implies Weak Hall's conjecture restricted to primitive solutions for every $\delta > 0$. -/
theorem weakHall_primitive_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ δ : ℝ, 0 < δ →
      {s : Solution | s.IsPrimitive ∧
        ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ)}.Finite := by
  intro δ hδ
  rcases lt_or_ge δ (1 / 2) with hlt | hge
  · have hcor := cor_abcexponent_of_abcConjectureWithExponent (κ := 1) le_rfl (by norm_num)
      (abcConjecture_iff_withExponent_one.1 habc) δ (by rw [gamma_one]; exact ⟨hδ, hlt⟩)
    simpa [gamma_one] using hcor
  · refine Set.finite_empty.subset ?_
    rintro s ⟨-, hk⟩
    have hx1 : (1 : ℝ) ≤ (s.x : ℝ) := by exact_mod_cast s.hx
    have hpow : (s.x : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have hk1 : (1 : ℝ) ≤ ((|s.k| : ℤ) : ℝ) := by exact_mod_cast s.one_le_abs_k
    linarith

/-! ### Remark 4.2: extension to all solutions and Elkies's witness -/

namespace Solution

/-- The common divisor $g = \gcd(x^3, y^2) \in \mathbb{N}$ of a solution. -/
def gcdCubeSq (s : Solution) : ℕ :=
  Nat.gcd (s.x.natAbs ^ 3) (s.y.natAbs ^ 2)

/-- Definitional unfolding of `Solution.gcdCubeSq`. -/
theorem gcdCubeSq_def (s : Solution) :
    s.gcdCubeSq = Nat.gcd (s.x.natAbs ^ 3) (s.y.natAbs ^ 2) :=
  (rfl)

/-- Strict positivity $0 < \gcd(x^3, y^2)$. -/
theorem gcdCubeSq_pos (s : Solution) : 0 < s.gcdCubeSq :=
  Nat.gcd_pos_of_pos_left _ (pow_pos (Int.natAbs_pos.2 s.x_pos.ne') 3)

/-- Divisibility $g \mid |x|^3$. -/
theorem gcdCubeSq_dvd_x_cube (s : Solution) : s.gcdCubeSq ∣ s.x.natAbs ^ 3 :=
  Nat.gcd_dvd_left _ _

/-- Divisibility $g \mid |y|^2$. -/
theorem gcdCubeSq_dvd_y_sq (s : Solution) : s.gcdCubeSq ∣ s.y.natAbs ^ 2 :=
  Nat.gcd_dvd_right _ _

/-- Divisibility $g \mid |k|$ since $k = y^2 - x^3$. -/
theorem gcdCubeSq_dvd_k (s : Solution) : s.gcdCubeSq ∣ s.k.natAbs := by
  have hxZ : (s.gcdCubeSq : ℤ) ∣ s.x ^ 3 := by
    have h : (s.gcdCubeSq : ℤ) ∣ ((s.x.natAbs ^ 3 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 s.gcdCubeSq_dvd_x_cube
    simpa [abs_of_nonneg s.x_pos.le] using h
  have hyZ : (s.gcdCubeSq : ℤ) ∣ s.y ^ 2 := by
    have h : (s.gcdCubeSq : ℤ) ∣ ((s.y.natAbs ^ 2 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 s.gcdCubeSq_dvd_y_sq
    simpa [abs_of_nonneg s.y_pos.le] using h
  have hk_eq : s.k = s.y ^ 2 - s.x ^ 3 := by linarith [s.eq]
  have hkZ : (s.gcdCubeSq : ℤ) ∣ s.k := hk_eq ▸ dvd_sub hyZ hxZ
  exact Int.natCast_dvd.1 hkZ

/-- Divisibility $g \mid M$. -/
theorem gcdCubeSq_dvd_M (s : Solution) : s.gcdCubeSq ∣ s.M := by
  rw [M_def]
  rcases le_total (s.x.natAbs ^ 3) (s.y.natAbs ^ 2) with h | h
  · rw [max_eq_right h]
    exact s.gcdCubeSq_dvd_y_sq
  · rw [max_eq_left h]
    exact s.gcdCubeSq_dvd_x_cube

/-- Divisibility $g \mid P = x y |k|$. -/
theorem gcdCubeSq_dvd_P (s : Solution) : s.gcdCubeSq ∣ s.P := by
  rw [P_def]
  exact dvd_mul_of_dvd_right s.gcdCubeSq_dvd_k (s.x.natAbs * s.y.natAbs)

/-- The reduced coprime triple $(x^3/g, |k|/g, y^2/g)$ (ordered so $a + b = c$) associated to an
arbitrary solution $s$. -/
def reducedMordellTriple (s : Solution) : ℕ × ℕ × ℕ :=
  if 0 < s.k then
    (s.x.natAbs ^ 3 / s.gcdCubeSq, s.k.natAbs / s.gcdCubeSq, s.y.natAbs ^ 2 / s.gcdCubeSq)
  else
    (s.y.natAbs ^ 2 / s.gcdCubeSq, s.k.natAbs / s.gcdCubeSq, s.x.natAbs ^ 3 / s.gcdCubeSq)

/-- Definitional unfolding of `Solution.reducedMordellTriple`. -/
theorem reducedMordellTriple_def (s : Solution) :
    s.reducedMordellTriple =
      if 0 < s.k then
        (s.x.natAbs ^ 3 / s.gcdCubeSq, s.k.natAbs / s.gcdCubeSq, s.y.natAbs ^ 2 / s.gcdCubeSq)
      else
        (s.y.natAbs ^ 2 / s.gcdCubeSq, s.k.natAbs / s.gcdCubeSq, s.x.natAbs ^ 3 / s.gcdCubeSq) :=
  (rfl)

/-- For any solution $s$, `s.reducedMordellTriple` is a positive coprime triple with largest entry
$M / g$ and radical dividing $N = \mathrm{rad}(x y |k|)$. -/
theorem reducedMordellTriple_spec (s : Solution) :
    IsCoprimeTriple s.reducedMordellTriple ∧
      s.reducedMordellTriple.2.2 = s.M / s.gcdCubeSq ∧
      radical (s.reducedMordellTriple.1 * s.reducedMordellTriple.2.1 *
        s.reducedMordellTriple.2.2) ∣ s.N := by
  have hg_pos : 0 < s.gcdCubeSq := s.gcdCubeSq_pos
  have hx3_pos : 0 < s.x.natAbs ^ 3 := pow_pos (Int.natAbs_pos.2 s.x_pos.ne') 3
  have hy2_pos : 0 < s.y.natAbs ^ 2 := pow_pos (Int.natAbs_pos.2 s.y_pos.ne') 2
  have hk_pos : 0 < s.k.natAbs := Int.natAbs_pos.2 s.hk
  have hqx_pos : 0 < s.x.natAbs ^ 3 / s.gcdCubeSq :=
    Nat.div_pos (Nat.le_of_dvd hx3_pos s.gcdCubeSq_dvd_x_cube) hg_pos
  have hqy_pos : 0 < s.y.natAbs ^ 2 / s.gcdCubeSq :=
    Nat.div_pos (Nat.le_of_dvd hy2_pos s.gcdCubeSq_dvd_y_sq) hg_pos
  have hqk_pos : 0 < s.k.natAbs / s.gcdCubeSq :=
    Nat.div_pos (Nat.le_of_dvd hk_pos s.gcdCubeSq_dvd_k) hg_pos
  have hcop_xy : Nat.Coprime (s.x.natAbs ^ 3 / s.gcdCubeSq) (s.y.natAbs ^ 2 / s.gcdCubeSq) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_x : s.x.natAbs ^ 3 / s.gcdCubeSq ∣ s.x.natAbs ^ 3 :=
    Nat.div_dvd_of_dvd s.gcdCubeSq_dvd_x_cube
  have hdvd_y : s.y.natAbs ^ 2 / s.gcdCubeSq ∣ s.y.natAbs ^ 2 :=
    Nat.div_dvd_of_dvd s.gcdCubeSq_dvd_y_sq
  have hdvd_k : s.k.natAbs / s.gcdCubeSq ∣ s.k.natAbs :=
    Nat.div_dvd_of_dvd s.gcdCubeSq_dvd_k
  have hrad_base :
      radical ((s.x.natAbs ^ 3 / s.gcdCubeSq) * (s.k.natAbs / s.gcdCubeSq) *
          (s.y.natAbs ^ 2 / s.gcdCubeSq)) ∣ s.N := by
    rw [N_def]
    have hdvd1 : (s.x.natAbs ^ 3 / s.gcdCubeSq) * (s.k.natAbs / s.gcdCubeSq) *
        (s.y.natAbs ^ 2 / s.gcdCubeSq) ∣ s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 :=
      mul_dvd_mul (mul_dvd_mul hdvd_x hdvd_k) hdvd_y
    have hdvd2 : s.x.natAbs ^ 3 * s.k.natAbs * s.y.natAbs ^ 2 ∣ s.P ^ 3 := by
      rw [P_def]
      refine ⟨s.y.natAbs * s.k.natAbs ^ 2, ?_⟩
      ring
    have hP3_ne : s.P ^ 3 ≠ 0 := by
      have := s.two_le_P
      positivity
    simpa [radical_pow _ (by norm_num : 3 ≠ 0)] using
      radical_dvd_radical (hdvd1.trans hdvd2) hP3_ne
  rw [reducedMordellTriple_def]
  split_ifs with hkp
  · have hsum_raw : s.x.natAbs ^ 3 + s.k.natAbs = s.y.natAbs ^ 2 := by
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le, abs_of_pos hkp]
      linarith [s.eq]
    have hsum : s.x.natAbs ^ 3 / s.gcdCubeSq + s.k.natAbs / s.gcdCubeSq =
        s.y.natAbs ^ 2 / s.gcdCubeSq := by
      refine Nat.eq_of_mul_eq_mul_right hg_pos ?_
      rw [add_mul, Nat.div_mul_cancel s.gcdCubeSq_dvd_x_cube,
        Nat.div_mul_cancel s.gcdCubeSq_dvd_k, Nat.div_mul_cancel s.gcdCubeSq_dvd_y_sq]
      exact hsum_raw
    have hcop_xk : Nat.Coprime (s.x.natAbs ^ 3 / s.gcdCubeSq) (s.k.natAbs / s.gcdCubeSq) := by
      have hc := hcop_xy
      rwa [← hsum, Nat.coprime_self_add_right] at hc
    have hM_eq : s.M = s.y.natAbs ^ 2 := by
      rw [M_def]
      exact max_eq_right (by omega)
    exact ⟨⟨hqx_pos, hqk_pos, hqy_pos, hcop_xk, hsum⟩, by rw [hM_eq], hrad_base⟩
  · have hkn : s.k < 0 := lt_of_le_of_ne (le_of_not_gt hkp) s.hk
    have hsum_raw : s.y.natAbs ^ 2 + s.k.natAbs = s.x.natAbs ^ 3 := by
      zify
      rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le, abs_of_neg hkn]
      linarith [s.eq]
    have hsum : s.y.natAbs ^ 2 / s.gcdCubeSq + s.k.natAbs / s.gcdCubeSq =
        s.x.natAbs ^ 3 / s.gcdCubeSq := by
      refine Nat.eq_of_mul_eq_mul_right hg_pos ?_
      rw [add_mul, Nat.div_mul_cancel s.gcdCubeSq_dvd_y_sq,
        Nat.div_mul_cancel s.gcdCubeSq_dvd_k, Nat.div_mul_cancel s.gcdCubeSq_dvd_x_cube]
      exact hsum_raw
    have hcop_yk : Nat.Coprime (s.y.natAbs ^ 2 / s.gcdCubeSq) (s.k.natAbs / s.gcdCubeSq) := by
      have hc := hcop_xy.symm
      rwa [← hsum, Nat.coprime_self_add_right] at hc
    have hM_eq : s.M = s.x.natAbs ^ 3 := by
      rw [M_def]
      exact max_eq_left (by omega)
    have hmul_comm :
        (s.y.natAbs ^ 2 / s.gcdCubeSq) * (s.k.natAbs / s.gcdCubeSq) *
            (s.x.natAbs ^ 3 / s.gcdCubeSq) =
          (s.x.natAbs ^ 3 / s.gcdCubeSq) * (s.k.natAbs / s.gcdCubeSq) *
            (s.y.natAbs ^ 2 / s.gcdCubeSq) := by
      ring
    exact ⟨⟨hqy_pos, hqk_pos, hqx_pos, hcop_yk, hsum⟩, by rw [hM_eq], hmul_comm ▸ hrad_base⟩

/-- Prime-factorization identity for $P / g$ (`\label{rem:nonprimitive}`, displayed equation):
$v_p(P) - v_p(g) = v_p(x) + v_p(y) + (v_p(k) - \min\{3 v_p(x), 2 v_p(y)\})$. -/
theorem factorization_P_sub_gcdCubeSq (s : Solution) (p : ℕ) :
    s.P.factorization p - s.gcdCubeSq.factorization p =
      s.x.natAbs.factorization p + s.y.natAbs.factorization p +
        (s.k.natAbs.factorization p -
          min (3 * s.x.natAbs.factorization p) (2 * s.y.natAbs.factorization p)) := by
  have hx_ne : s.x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.x_pos.ne'
  have hy_ne : s.y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.y_pos.ne'
  have hk_ne : s.k.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.hk
  have hxy_ne : s.x.natAbs * s.y.natAbs ≠ 0 := mul_ne_zero hx_ne hy_ne
  have hg_ne : s.gcdCubeSq ≠ 0 := s.gcdCubeSq_pos.ne'
  have hP_fac : s.P.factorization p =
      s.x.natAbs.factorization p + s.y.natAbs.factorization p + s.k.natAbs.factorization p := by
    rw [P_def, Nat.factorization_mul hxy_ne hk_ne, Nat.factorization_mul hx_ne hy_ne]
    simp
  have hg_fac : s.gcdCubeSq.factorization p =
      min (3 * s.x.natAbs.factorization p) (2 * s.y.natAbs.factorization p) := by
    rw [gcdCubeSq_def, Nat.factorization_gcd (pow_ne_zero 3 hx_ne) (pow_ne_zero 2 hy_ne)]
    simp [Nat.factorization_pow]
  have hgk_le : s.gcdCubeSq.factorization p ≤ s.k.natAbs.factorization p :=
    (Nat.factorization_le_iff_dvd hg_ne hk_ne).2 s.gcdCubeSq_dvd_k p
  rw [hP_fac, hg_fac]
  rw [hg_fac] at hgk_le
  omega

/-- For any prime $p \mid g = \gcd(x^3, y^2)$, both $v_p(x) \ge 1$ and $v_p(y) \ge 1$, giving
$v_p(P) - v_p(g) \ge 2$. -/
theorem two_le_factorization_P_sub_gcdCubeSq {s : Solution} {p : ℕ} (hp : p.Prime)
    (hpg : p ∣ s.gcdCubeSq) :
    2 ≤ s.P.factorization p - s.gcdCubeSq.factorization p := by
  have hx_ne : s.x.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.x_pos.ne'
  have hy_ne : s.y.natAbs ≠ 0 := Int.natAbs_ne_zero.2 s.y_pos.ne'
  have hpx : p ∣ s.x.natAbs := hp.dvd_of_dvd_pow (hpg.trans s.gcdCubeSq_dvd_x_cube)
  have hpy : p ∣ s.y.natAbs := hp.dvd_of_dvd_pow (hpg.trans s.gcdCubeSq_dvd_y_sq)
  have hα : 1 ≤ s.x.natAbs.factorization p := (hp.dvd_iff_one_le_factorization hx_ne).1 hpx
  have hβ : 1 ≤ s.y.natAbs.factorization p := (hp.dvd_iff_one_le_factorization hy_ne).1 hpy
  rw [s.factorization_P_sub_gcdCubeSq p]
  omega

/-- Key divisibility $\mathrm{rad}(x y |k|) \mid P / \gcd(x^3, y^2)$. -/
theorem N_dvd_P_div_gcdCubeSq (s : Solution) : s.N ∣ s.P / s.gcdCubeSq := by
  have hP_pos : 0 < s.P := by have := s.two_le_P; omega
  have hg_pos : 0 < s.gcdCubeSq := s.gcdCubeSq_pos
  have hdiv_pos : 0 < s.P / s.gcdCubeSq :=
    Nat.div_pos (Nat.le_of_dvd hP_pos s.gcdCubeSq_dvd_P) hg_pos
  rw [N_def, Nat.radical_dvd_iff hdiv_pos.ne']
  intro p hp_mem
  obtain ⟨hp, hpP, -⟩ := Nat.mem_primeFactors.1 hp_mem
  rw [Nat.mem_primeFactors]
  refine ⟨hp, (hp.dvd_iff_one_le_factorization hdiv_pos.ne').2 ?_, hdiv_pos.ne'⟩
  rw [Nat.factorization_div s.gcdCubeSq_dvd_P, Finsupp.tsub_apply]
  by_cases hpg : p ∣ s.gcdCubeSq
  · have h2 := two_le_factorization_P_sub_gcdCubeSq hp hpg
    omega
  · have hg0 : s.gcdCubeSq.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg
    have hP1 : 1 ≤ s.P.factorization p := (hp.dvd_iff_one_le_factorization hP_pos.ne').1 hpP
    omega

/-- Combined divisibility $\gcd(x^3, y^2) \cdot N \mid P$. -/
theorem gcdCubeSq_mul_N_dvd_P (s : Solution) : s.gcdCubeSq * s.N ∣ s.P := by
  obtain ⟨q, hq⟩ := s.N_dvd_P_div_gcdCubeSq
  refine ⟨q, ?_⟩
  calc
    s.P = s.gcdCubeSq * (s.P / s.gcdCubeSq) := (Nat.mul_div_cancel' s.gcdCubeSq_dvd_P).symm
    _ = s.gcdCubeSq * (s.N * q) := by rw [hq]
    _ = s.gcdCubeSq * s.N * q := (mul_assoc _ _ _).symm

/-- Inequality $N \le P / \gcd(x^3, y^2)$. -/
theorem N_le_P_div_gcdCubeSq (s : Solution) : s.N ≤ s.P / s.gcdCubeSq := by
  have hP_pos : 0 < s.P := by have := s.two_le_P; omega
  have hdiv_pos : 0 < s.P / s.gcdCubeSq :=
    Nat.div_pos (Nat.le_of_dvd hP_pos s.gcdCubeSq_dvd_P) s.gcdCubeSq_pos
  exact Nat.le_of_dvd hdiv_pos s.N_dvd_P_div_gcdCubeSq

end Solution

private lemma finite_solutions_bounded_P (B : ℝ) :
    {s : Solution | (s.P : ℝ) ≤ B}.Finite := by
  let f : Solution → ℤ × ℤ × ℤ := fun s ↦ (s.x, s.y, s.k)
  have hinj : Function.Injective f := fun _ _ hab ↦
    Solution.ext (congrArg Prod.fst hab) (congrArg (Prod.fst ∘ Prod.snd) hab)
      (congrArg (Prod.snd ∘ Prod.snd) hab)
  let Bz : ℤ := ⌈B⌉
  have hbox : (Set.Icc (1 : ℤ) Bz ×ˢ (Set.Icc (1 : ℤ) Bz ×ˢ Set.Icc (-Bz) Bz)).Finite :=
    (Set.finite_Icc (1 : ℤ) Bz).prod ((Set.finite_Icc (1 : ℤ) Bz).prod (Set.finite_Icc (-Bz) Bz))
  refine (hbox.preimage hinj.injOn).subset ?_
  intro s hs
  have hPz : (s.P : ℤ) ≤ Bz := by
    exact_mod_cast (hs.trans (Int.le_ceil B))
  rw [Solution.P_coe_int] at hPz
  have hx1 : 1 ≤ s.x := s.hx
  have hy1 : 1 ≤ s.y := s.hy
  have hk1 : 1 ≤ |s.k| := s.one_le_abs_k
  have hxy_ge1 : 1 ≤ s.x * s.y := by nlinarith
  have hyk_ge1 : 1 ≤ s.y * |s.k| := by nlinarith
  have hxk_ge1 : 1 ≤ s.x * |s.k| := by nlinarith
  have hx_le : s.x ≤ s.x * s.y * |s.k| := by
    calc s.x = s.x * 1 := (mul_one _).symm
      _ ≤ s.x * (s.y * |s.k|) := mul_le_mul_of_nonneg_left hyk_ge1 s.x_pos.le
      _ = s.x * s.y * |s.k| := by ring
  have hy_le : s.y ≤ s.x * s.y * |s.k| := by
    calc s.y = s.y * 1 := (mul_one _).symm
      _ ≤ s.y * (s.x * |s.k|) := mul_le_mul_of_nonneg_left hxk_ge1 s.y_pos.le
      _ = s.x * s.y * |s.k| := by ring
  have hk_le : |s.k| ≤ s.x * s.y * |s.k| :=
    le_mul_of_one_le_left (abs_nonneg _) hxy_ge1
  exact ⟨⟨hx1, hx_le.trans hPz⟩, ⟨hy1, hy_le.trans hPz⟩, abs_le.1 (hk_le.trans hPz)⟩

/-- Under `TauCeti.AbcConjectureWithExponent κ` with $\kappa \ge 1$, for every $\varepsilon > 0$
there exists $C > 0$ such that every solution satisfies $M \le C P^{\kappa + \varepsilon}$. -/
theorem M_le_mul_P_rpow_of_abcConjectureWithExponent {κ : ℝ} (hκ : 1 ≤ κ)
    (habc : TauCeti.AbcConjectureWithExponent κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Solution, (s.M : ℝ) ≤ C * (s.P : ℝ) ^ (κ + ε) := by
  obtain ⟨C₀, hC₀⟩ := (TauCeti.abcConjectureWithExponent_iff_nat κ).1 habc ε hε
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1), fun s ↦ ?_⟩
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  obtain ⟨ht, hM_div, hrad_dvd⟩ := s.reducedMordellTriple_spec
  obtain ⟨ha, hb, -, hcop, hsum⟩ := ht
  have habc_t := hC₀ _ _ _ ha hb hcop hsum
  have hrad_le_N :
      radical (s.reducedMordellTriple.1 * s.reducedMordellTriple.2.1 *
        s.reducedMordellTriple.2.2) ≤ s.N :=
    Nat.le_of_dvd (by have := s.two_le_N; omega) hrad_dvd
  have hN_le_div : (s.N : ℝ) ≤ (s.P : ℝ) / (s.gcdCubeSq : ℝ) := by
    have hnat : (s.N : ℝ) ≤ ((s.P / s.gcdCubeSq : ℕ) : ℝ) :=
      by exact_mod_cast s.N_le_P_div_gcdCubeSq
    have hcast : ((s.P / s.gcdCubeSq : ℕ) : ℝ) = (s.P : ℝ) / (s.gcdCubeSq : ℝ) :=
      Nat.cast_div s.gcdCubeSq_dvd_P (by exact_mod_cast s.gcdCubeSq_pos.ne')
    exact hnat.trans_eq hcast
  have hg_pos : (0 : ℝ) < (s.gcdCubeSq : ℝ) := by exact_mod_cast s.gcdCubeSq_pos
  have hg1 : (1 : ℝ) ≤ (s.gcdCubeSq : ℝ) := by exact_mod_cast s.gcdCubeSq_pos
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hrad_le_div :
      ((radical (s.reducedMordellTriple.1 * s.reducedMordellTriple.2.1 *
        s.reducedMordellTriple.2.2) : ℕ) : ℝ) ≤ (s.P : ℝ) / (s.gcdCubeSq : ℝ) :=
    (by exact_mod_cast hrad_le_N : _ ≤ (s.N : ℝ)).trans hN_le_div
  have hdiv_bound :
      (s.M : ℝ) / (s.gcdCubeSq : ℝ) ≤ C * ((s.P : ℝ) / (s.gcdCubeSq : ℝ)) ^ (κ + ε) := by
    have hM_cast : (s.reducedMordellTriple.2.2 : ℝ) = (s.M : ℝ) / (s.gcdCubeSq : ℝ) := by
      rw [hM_div, Nat.cast_div s.gcdCubeSq_dvd_M hg_pos.ne']
    rw [← hM_cast]
    refine habc_t.trans ?_
    exact mul_le_mul (le_max_left C₀ 1)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_div (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC_pos.le
  have hM_le1 : (s.M : ℝ) ≤
      C * ((s.P : ℝ) ^ (κ + ε) / (s.gcdCubeSq : ℝ) ^ (κ + ε)) * (s.gcdCubeSq : ℝ) := by
    have hmul := (div_le_iff₀ hg_pos).1 hdiv_bound
    rwa [Real.div_rpow hP_pos.le hg_pos.le] at hmul
  have hg_rpow : (s.gcdCubeSq : ℝ) ≤ (s.gcdCubeSq : ℝ) ^ (κ + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hg1 (by linarith : (1 : ℝ) ≤ κ + ε)
  have hg_pos_rpow : 0 < (s.gcdCubeSq : ℝ) ^ (κ + ε) := Real.rpow_pos_of_pos hg_pos _
  have hdiv_le1 : (s.gcdCubeSq : ℝ) / (s.gcdCubeSq : ℝ) ^ (κ + ε) ≤ 1 :=
    (div_le_one hg_pos_rpow).2 hg_rpow
  calc
    (s.M : ℝ) ≤ C * (s.P : ℝ) ^ (κ + ε) * ((s.gcdCubeSq : ℝ) / (s.gcdCubeSq : ℝ) ^ (κ + ε)) := by
      linarith [show C * ((s.P : ℝ) ^ (κ + ε) / (s.gcdCubeSq : ℝ) ^ (κ + ε)) * (s.gcdCubeSq : ℝ) =
        C * (s.P : ℝ) ^ (κ + ε) * ((s.gcdCubeSq : ℝ) / (s.gcdCubeSq : ℝ) ^ (κ + ε)) by ring]
    _ ≤ C * (s.P : ℝ) ^ (κ + ε) * 1 :=
      mul_le_mul_of_nonneg_left hdiv_le1 (mul_nonneg hC_pos.le (Real.rpow_nonneg hP_pos.le _))
    _ = C * (s.P : ℝ) ^ (κ + ε) := mul_one _

/-- Under `TauCeti.AbcConjectureWithExponent κ` with $\kappa \ge 1$, for every $\tau > 0$ only
finitely many solutions (primitive or non-primitive) satisfy $G_a > \kappa + \tau$. -/
theorem finite_approxGain_gt_of_abcConjectureWithExponent {κ : ℝ} (hκ : 1 ≤ κ)
    (habc : TauCeti.AbcConjectureWithExponent κ) :
    ∀ τ : ℝ, 0 < τ → {s : Solution | κ + τ < s.approxGain}.Finite := by
  intro τ hτ
  obtain ⟨C, hC_pos, hC⟩ :=
    M_le_mul_P_rpow_of_abcConjectureWithExponent hκ habc (half_pos hτ)
  set P₀ : ℝ := Real.exp (Real.log C / (τ / 2))
  refine (finite_solutions_bounded_P P₀).subset ?_
  intro s hs
  change (s.P : ℝ) ≤ P₀
  by_contra hP_gt
  push Not at hP_gt
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hM_pos : (0 : ℝ) < (s.M : ℝ) := by exact_mod_cast (by have := s.two_le_M; omega : 0 < s.M)
  have hlog_P : Real.log C / (τ / 2) < Real.log (s.P : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hP_gt
    rwa [Real.log_exp] at h
  have hlogC_lt : Real.log C < (τ / 2) * Real.log (s.P : ℝ) := by
    linarith [(div_lt_iff₀ (half_pos hτ)).1 hlog_P]
  have hlogM_le : Real.log (s.M : ℝ) ≤ Real.log C + (κ + τ / 2) * Real.log (s.P : ℝ) := by
    have h := Real.log_le_log hM_pos (hC s)
    rwa [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hP_pos _).ne', Real.log_rpow hP_pos] at h
  have hGa_le : s.approxGain ≤ κ + τ := by
    rw [Solution.approxGain_def, div_le_iff₀ s.log_P_pos]
    linarith
  have hGa_gt : κ + τ < s.approxGain := hs
  linarith

/-- **Extension of Corollary 4.1 to all solutions**: for
$1 \le \kappa < 6/5$, `TauCeti.AbcConjectureWithExponent κ` implies that for every
$\delta \in (0, \gamma(\kappa))$ only finitely many solutions (primitive or non-primitive) satisfy
$|k| < x^{\gamma(\kappa) - \delta}$. -/
theorem all_solutions_of_abcConjectureWithExponent {κ : ℝ} (hκ_lo : 1 ≤ κ) (hκ_hi : κ < 6 / 5)
    (habc : TauCeti.AbcConjectureWithExponent κ) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s : Solution | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite := by
  intro δ hδ
  have hGa : ∀ ε : ℝ, 0 < ε → {s ∈ (Set.univ : Set Solution) | κ + ε < s.approxGain}.Finite := by
    intro ε hε
    simpa using finite_approxGain_gt_of_abcConjectureWithExponent hκ_lo habc ε hε
  simpa using prop_kappa_a Set.univ (by linarith) hκ_hi hGa δ hδ

/-- Companion to `all_solutions_of_abcConjectureWithExponent` phrased directly in terms of
`AbcInequalityOn Set.univ κ`. -/
theorem all_solutions_of_abcInequalityOn_univ {κ : ℝ} (hκ_lo : 1 ≤ κ) (hκ_hi : κ < 6 / 5)
    (habc : AbcInequalityOn Set.univ κ) :
    ∀ δ ∈ Set.Ioo (0 : ℝ) (gamma κ),
      {s : Solution | ((|s.k| : ℤ) : ℝ) < (s.x : ℝ) ^ (gamma κ - δ)}.Finite :=
  all_solutions_of_abcConjectureWithExponent hκ_lo hκ_hi
    ((abcInequalityOn_univ_iff_abcConjectureWithExponent (by linarith)).1 habc)

/-- **Classical implication from the $abc$ conjecture to Weak Hall's conjecture**:
`TauCeti.AbcConjecture` implies `PaperLib.Int.WeakHallConjecture` across all
solutions of $y^2 = x^3 + k$. -/
theorem weakHallConjecture_of_abcConjecture (habc : TauCeti.AbcConjecture) :
    PaperLib.Int.WeakHallConjecture :=
  weakHallConjecture_iff_approxGain.2
    (finite_approxGain_gt_of_abcConjectureWithExponent le_rfl
      (abcConjecture_iff_withExponent_one.1 habc))

namespace Solution

/-- Elkies's extremal non-primitive solution (`\cite{Elkies2000}`):
$x = 5853886516781223$, $y = 447884928428402042307918$, $k = -1641843$. -/
def sol_elkies : Solution where
  x := 5853886516781223
  y := 447884928428402042307918
  k := -1641843
  hx := by norm_num
  hy := by norm_num
  hk := by norm_num
  eq := by norm_num

/-- First coordinate of `sol_elkies`. -/
@[simp]
theorem sol_elkies_x : sol_elkies.x = 5853886516781223 :=
  (rfl)

/-- Second coordinate of `sol_elkies`. -/
@[simp]
theorem sol_elkies_y : sol_elkies.y = 447884928428402042307918 :=
  (rfl)

/-- Constant term of `sol_elkies`. -/
@[simp]
theorem sol_elkies_k : sol_elkies.k = -1641843 :=
  (rfl)

/-- Verification of Elkies's witness: $\gcd(x, y) = 3$, so `sol_elkies`
is non-primitive, and $46.6 < \sqrt{x} / |k| < 46.7$. -/
theorem sol_elkies_spec :
    Int.gcd sol_elkies.x sol_elkies.y = 3 ∧
      ¬ sol_elkies.IsPrimitive ∧
      (466 : ℝ) / 10 < Real.sqrt (sol_elkies.x : ℝ) / ((|sol_elkies.k| : ℤ) : ℝ) ∧
      Real.sqrt (sol_elkies.x : ℝ) / ((|sol_elkies.k| : ℤ) : ℝ) < (467 : ℝ) / 10 := by
  have hgcd : Int.gcd sol_elkies.x sol_elkies.y = 3 := by
    rw [sol_elkies_x, sol_elkies_y]
    decide
  have hnprim : ¬ sol_elkies.IsPrimitive := by
    rw [isPrimitive_iff, hgcd]
    decide
  have hk_abs : ((|sol_elkies.k| : ℤ) : ℝ) = 1641843 := by
    rw [sol_elkies_k]
    norm_num
  have hx_cast : (sol_elkies.x : ℝ) = 5853886516781223 := by
    rw [sol_elkies_x]
    norm_num
  refine ⟨hgcd, hnprim, ?_, ?_⟩
  · rw [hx_cast, hk_abs, lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [hx_cast, hk_abs, div_lt_iff₀ (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

end Solution

/-! ### Remark 4.3: critical boundary $\kappa = 6/5$ and $\kappa = 3/2$ -/

/-- For $\kappa > 0$, the Hall exponent $\gamma(\kappa) = 3/\kappa - 5/2$ is strictly positive if
and only if $\kappa < 6/5$. -/
theorem gamma_pos_iff_of_pos {κ : ℝ} (hκ : 0 < κ) : 0 < gamma κ ↔ κ < 6 / 5 := by
  rw [gamma_def, sub_pos, lt_div_iff₀ hκ]
  constructor <;> intro h <;> linarith

/-- For $\kappa > 0$, $\gamma(\kappa) \le 0$ if and only if $6/5 \le \kappa$. -/
theorem gamma_nonpos_iff_of_pos {κ : ℝ} (hκ : 0 < κ) : gamma κ ≤ 0 ↔ 6 / 5 ≤ κ := by
  rw [← not_lt, gamma_pos_iff_of_pos hκ, not_lt]

/-- Value $\gamma(3/2) = -1/2 < 0$, placing the Frey-curve Szpiro exponent $3/2$ strictly beyond
the positive-exponent threshold $6/5$. -/
@[simp]
theorem gamma_three_halves : gamma (3 / 2) = -(1 / 2) := by
  rw [gamma_def]
  norm_num

/-- Assuming Szpiro's conjecture for semistable elliptic curves over $\mathbb{Q}$
(`WeierstrassCurve.SemistableSzpiroConjecture`), Oesterlé's Frey-curve argument gives the $abc$
inequality with exponent $3/2$ for all coprime triples. -/
theorem abcInequalityOn_univ_three_halves_of_semistableSzpiro
    (h : WeierstrassCurve.SemistableSzpiroConjecture) :
    AbcInequalityOn Set.univ (3 / 2) :=
  (abcInequalityOn_univ_iff_abcConjectureWithExponent (by norm_num)).2
    h.abcConjectureWithExponent_three_halves

/-- Assuming Szpiro's conjecture for semistable elliptic curves over $\mathbb{Q}$
(`WeierstrassCurve.SemistableSzpiroConjecture`), Oesterlé's argument via quotients of the Frey
curve by subgroups of order $2$ gives the $abc$ inequality with exponent $6/5$ for all coprime
triples. -/
theorem abcInequalityOn_univ_six_fifths_of_semistableSzpiro
    (h : WeierstrassCurve.SemistableSzpiroConjecture) :
    AbcInequalityOn Set.univ (6 / 5) :=
  (abcInequalityOn_univ_iff_abcConjectureWithExponent (by norm_num)).2
    h.abcConjectureWithExponent_six_fifths

/-- Combined summary of Remark 4.3: the semistable Szpiro conjecture over
$\mathbb{Q}$ implies the $abc$ inequality with exponent $3/2$ (where $\gamma(3/2) < 0$, beyond the
positive-exponent range) via the Frey curve and with exponent $6/5$ (at the boundary
$\gamma(6/5) = 0$) via its quotients by subgroups of order $2$. -/
theorem rem_szpiro_boundary_and_exponents
    (h : WeierstrassCurve.SemistableSzpiroConjecture) :
    AbcInequalityOn Set.univ (3 / 2) ∧
      AbcInequalityOn Set.univ (6 / 5) ∧
      gamma (3 / 2) < 0 ∧
      gamma (6 / 5) = 0 :=
  ⟨abcInequalityOn_univ_three_halves_of_semistableSzpiro h,
    abcInequalityOn_univ_six_fifths_of_semistableSzpiro h,
    by rw [gamma_three_halves]; norm_num,
    gamma_six_div_five⟩

/-! ### Remark 4.4: normalized denominator product $P' = x^2 y |k|$ -/

namespace Solution

/-- The quadratic-approximation denominator product $P' = x^2 y |k| \in \mathbb{N}$ of Müller and
Taktikos. -/
def normalizedP (s : Solution) : ℕ :=
  s.x.natAbs ^ 2 * s.y.natAbs * s.k.natAbs

/-- Definitional unfolding of `Solution.normalizedP`. -/
theorem normalizedP_def (s : Solution) :
    s.normalizedP = s.x.natAbs ^ 2 * s.y.natAbs * s.k.natAbs :=
  (rfl)

/-- Integer cast formula `(s.normalizedP : ℤ) = s.x ^ 2 * s.y * |s.k|`. -/
@[simp, grind =]
theorem normalizedP_coe_int (s : Solution) : (s.normalizedP : ℤ) = s.x ^ 2 * s.y * |s.k| := by
  rw [normalizedP_def]
  push_cast
  rw [abs_of_nonneg s.x_pos.le, abs_of_nonneg s.y_pos.le]

/-- Relation $P' = x P$. -/
theorem normalizedP_eq_x_mul_P (s : Solution) : s.normalizedP = s.x.natAbs * s.P := by
  rw [normalizedP_def, P_def]
  ring

/-- Lower bound $2 \le P'$, guarding division by $\log P'$. -/
theorem two_le_normalizedP (s : Solution) : 2 ≤ s.normalizedP := by
  rw [normalizedP_eq_x_mul_P]
  have hx1 : 1 ≤ s.x.natAbs := Int.natAbs_pos.2 s.x_pos.ne'
  have hP2 : 2 ≤ s.P := s.two_le_P
  nlinarith

/-- Strict positivity $0 < \log P'$. -/
theorem log_normalizedP_pos (s : Solution) : 0 < Real.log (s.normalizedP : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := s.two_le_normalizedP; omega : 1 < s.normalizedP))

/-- Divisibility $P' \mid x^3 y^2 |k|$. -/
theorem normalizedP_dvd_cube_sq_abs_k (s : Solution) :
    s.normalizedP ∣ s.x.natAbs ^ 3 * s.y.natAbs ^ 2 * s.k.natAbs := by
  rw [normalizedP_def]
  refine ⟨s.x.natAbs * s.y.natAbs, ?_⟩
  ring

/-- Radical equality $\mathrm{rad}(P') = N$. -/
theorem radical_normalizedP_eq_N (s : Solution) : radical s.normalizedP = s.N := by
  rw [N_def]
  refine Nat.dvd_antisymm ?_ ?_
  · have hdvd : s.normalizedP ∣ s.P ^ 2 := by
      rw [normalizedP_def, P_def]
      refine ⟨s.y.natAbs * s.k.natAbs, ?_⟩
      ring
    have hP2_ne : s.P ^ 2 ≠ 0 := by
      have := s.two_le_P
      positivity
    simpa [radical_pow _ (by norm_num : 2 ≠ 0)] using radical_dvd_radical hdvd hP2_ne
  · have hdvd : s.P ∣ s.normalizedP := by
      rw [normalizedP_eq_x_mul_P]
      exact dvd_mul_left s.P s.x.natAbs
    have hP'_ne : s.normalizedP ≠ 0 := by
      have := s.two_le_normalizedP
      omega
    exact radical_dvd_radical hdvd hP'_ne

/-- Normalized approximation gain $G_a' = \log M / \log P'$. -/
noncomputable def normalizedApproxGain (s : Solution) : ℝ :=
  Real.log (s.M : ℝ) / Real.log (s.normalizedP : ℝ)

/-- Definitional unfolding of `Solution.normalizedApproxGain`. -/
theorem normalizedApproxGain_def (s : Solution) :
    s.normalizedApproxGain = Real.log (s.M : ℝ) / Real.log (s.normalizedP : ℝ) :=
  (rfl)

/-- Normalized power gain $G_p' = \log P' / \log N$. -/
noncomputable def normalizedPowerGain (s : Solution) : ℝ :=
  Real.log (s.normalizedP : ℝ) / Real.log (s.N : ℝ)

/-- Definitional unfolding of `Solution.normalizedPowerGain`. -/
theorem normalizedPowerGain_def (s : Solution) :
    s.normalizedPowerGain = Real.log (s.normalizedP : ℝ) / Real.log (s.N : ℝ) :=
  (rfl)

/-- Factorization $X = G_a' G_p'$ for the normalized product $P' = x^2 y |k|$. -/
theorem normalized_product_formula (s : Solution) :
    s.quality = s.normalizedApproxGain * s.normalizedPowerGain := by
  rw [quality_def, normalizedApproxGain_def, normalizedPowerGain_def]
  have hP' : Real.log (s.normalizedP : ℝ) ≠ 0 := s.log_normalizedP_pos.ne'
  field_simp

/-- **Equation (4.1)**:
$$G_p' = \frac{\log(x^2 y |k|)}{\log N} = G_p + \frac{\log x}{\log N}.$$ -/
theorem normalizedPowerGain_eq (s : Solution) :
    s.normalizedPowerGain = s.powerGain + Real.log (s.x : ℝ) / Real.log (s.N : ℝ) := by
  have hx_pos : (0 : ℝ) < (s.x : ℝ) := by exact_mod_cast s.x_pos
  have hP_pos : (0 : ℝ) < (s.P : ℝ) := by exact_mod_cast (by have := s.two_le_P; omega : 0 < s.P)
  have hcast : (s.normalizedP : ℝ) = (s.x : ℝ) * (s.P : ℝ) := by
    rw [normalizedP_eq_x_mul_P, Nat.cast_mul, ← Int.cast_natCast (R := ℝ) s.x.natAbs,
      Int.natAbs_of_nonneg s.x_pos.le]
  rw [normalizedPowerGain_def, powerGain_def, hcast, Real.log_mul hx_pos.ne' hP_pos.ne', add_div,
    add_comm]

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions one has
$\log P / \log x \to 3$ as $x \to \infty$. -/
theorem log_P_div_log_x_tendsto_three_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := log_partialQuotient_div_log_x_tendsto_zero_of_abc habc (ε / 2) (half_pos hε)
  let X₂ : ℝ := Real.exp (2 * Real.log 3 / ε) + 1
  refine ⟨max X₁ X₂, fun s hs ⟨n, hn⟩ hxX ↦ ?_⟩
  have hlogx_pos : 0 < Real.log (s.x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := two_le_x_of_convergent s hn; omega : 1 < s.x))
  have ha_lt : |Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ)| <
      ε / 2 :=
    hX₁ s n hs hn ((le_max_left _ _).trans hxX)
  have hlogx_gt : 2 * Real.log 3 / ε < Real.log (s.x : ℝ) := by
    have hgt : Real.exp (2 * Real.log 3 / ε) < (s.x : ℝ) := by
      linarith [(le_max_right X₁ X₂).trans hxX]
    have h := Real.log_lt_log (Real.exp_pos _) hgt
    rwa [Real.log_exp] at h
  have hrem_lt : Real.log 3 / Real.log (s.x : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hlogx_pos]
    linarith [(div_lt_iff₀ hε).1 hlogx_gt]
  have hP_bd := log_P_sub_three_log_x_add_log_partialQuotient_lt hs hn
  set d : ℝ := Real.log (s.P : ℝ) -
    (3 * Real.log (s.x : ℝ) - Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ))
  have hd_div : |d / Real.log (s.x : ℝ)| < Real.log 3 / Real.log (s.x : ℝ) := by
    rw [abs_div, abs_of_pos hlogx_pos]
    exact div_lt_div_of_pos_right hP_bd hlogx_pos
  have hdecomp : Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3 =
      d / Real.log (s.x : ℝ) -
        Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ) := by
    dsimp only [d]
    field_simp
    ring
  rw [hdecomp]
  calc
    |d / Real.log (s.x : ℝ) -
        Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ)|
        ≤ |d / Real.log (s.x : ℝ)| +
            |Real.log ((Real.sqrt (s.x : ℝ)).partialQuotient n : ℝ) / Real.log (s.x : ℝ)| :=
      abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hd_div.trans hrem_lt) ha_lt
    _ = ε := add_halves ε

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions one has
$\log N / \log x \to 3$ ($\log N \sim 3 \log x$) as $x \to \infty$. -/
theorem log_N_div_log_x_tendsto_three_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |Real.log (s.N : ℝ) / Real.log (s.x : ℝ) - 3| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := log_P_div_log_x_tendsto_three_of_abc habc (ε / 2) (half_pos hε)
  obtain ⟨X₂, hX₂⟩ := powerGain_tendsto_one_of_abc habc (ε / 6) (by positivity)
  refine ⟨max X₁ X₂, fun s hs hc hxX ↦ ?_⟩
  have hP3 : |Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3| < ε / 2 :=
    hX₁ s hs hc ((le_max_left _ _).trans hxX)
  have hgp : |s.powerGain - 1| < ε / 6 :=
    hX₂ s hs hc ((le_max_right _ _).trans hxX)
  have hgp_ge1 : 1 ≤ s.powerGain := s.one_le_powerGain
  have hgp_pos : 0 < s.powerGain := lt_of_lt_of_le zero_lt_one hgp_ge1
  have hlogN_ne : Real.log (s.N : ℝ) ≠ 0 := s.log_N_pos.ne'
  have hratio : Real.log (s.N : ℝ) / Real.log (s.x : ℝ) =
      (Real.log (s.P : ℝ) / Real.log (s.x : ℝ)) / s.powerGain := by
    rw [powerGain_def]
    have hP_ne : Real.log (s.P : ℝ) ≠ 0 := s.log_P_pos.ne'
    field_simp
  have hdiff : Real.log (s.N : ℝ) / Real.log (s.x : ℝ) - 3 =
      ((Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3) - 3 * (s.powerGain - 1)) / s.powerGain := by
    rw [hratio]
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos hgp_pos]
  calc
    |(Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3) - 3 * (s.powerGain - 1)| / s.powerGain
        ≤ |(Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3) - 3 * (s.powerGain - 1)| :=
      div_le_self (abs_nonneg _) hgp_ge1
    _ ≤ |Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3| + |3 * (s.powerGain - 1)| := abs_sub _ _
    _ = |Real.log (s.P : ℝ) / Real.log (s.x : ℝ) - 3| + 3 * |s.powerGain - 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ < ε / 2 + 3 * (ε / 6) := by linarith
    _ = ε := by ring

/-- Under `TauCeti.AbcConjecture`, along convergent primitive solutions the normalized power gain
satisfies $G_p' \to 4/3$ as $x \to \infty$. -/
theorem normalizedPowerGain_tendsto_four_thirds_of_abc (habc : TauCeti.AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ s : Solution, s.IsPrimitive →
      (∃ n : ℕ, (s.y : ℚ) / (s.x : ℚ) = Real.convergent (Real.sqrt (s.x : ℝ)) n) →
      X₀ ≤ (s.x : ℝ) → |s.normalizedPowerGain - 4 / 3| < ε := by
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := powerGain_tendsto_one_of_abc habc (ε / 2) (half_pos hε)
  set η : ℝ := min 1 (3 * ε)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨X₂, hX₂⟩ := log_N_div_log_x_tendsto_three_of_abc habc η hη_pos
  refine ⟨max X₁ X₂, fun s hs hc hxX ↦ ?_⟩
  obtain ⟨n, hn⟩ := hc
  have hlogx_pos : 0 < Real.log (s.x : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := two_le_x_of_convergent s hn; omega : 1 < s.x))
  have hgp : |s.powerGain - 1| < ε / 2 :=
    hX₁ s hs ⟨n, hn⟩ ((le_max_left _ _).trans hxX)
  have hw_bd : |Real.log (s.N : ℝ) / Real.log (s.x : ℝ) - 3| < η :=
    hX₂ s hs ⟨n, hn⟩ ((le_max_right _ _).trans hxX)
  set w : ℝ := Real.log (s.N : ℝ) / Real.log (s.x : ℝ)
  have hw_gt2 : 2 < w := by
    have hη1 : η ≤ 1 := min_le_left 1 (3 * ε)
    have hlo := (abs_lt.1 hw_bd).1
    linarith
  have hw_pos : 0 < w := by linarith
  have hinv_eq : Real.log (s.x : ℝ) / Real.log (s.N : ℝ) = 1 / w := by
    dsimp only [w]
    have hlogN_ne : Real.log (s.N : ℝ) ≠ 0 := s.log_N_pos.ne'
    field_simp
  have hinv_bd : |Real.log (s.x : ℝ) / Real.log (s.N : ℝ) - 1 / 3| < ε / 2 := by
    rw [hinv_eq, show 1 / w - 1 / 3 = (3 - w) / (3 * w) by field_simp,
      abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < 3 * w)]
    have hη3 : η ≤ 3 * ε := min_le_right 1 (3 * ε)
    calc
      |w - 3| / (3 * w) ≤ |w - 3| / 6 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      _ < (3 * ε) / 6 := div_lt_div_of_pos_right (hw_bd.trans_le hη3) (by norm_num)
      _ = ε / 2 := by ring
  have hdecomp : s.normalizedPowerGain - 4 / 3 =
      (s.powerGain - 1) + (Real.log (s.x : ℝ) / Real.log (s.N : ℝ) - 1 / 3) := by
    rw [s.normalizedPowerGain_eq]
    ring
  rw [hdecomp]
  calc
    |(s.powerGain - 1) + (Real.log (s.x : ℝ) / Real.log (s.N : ℝ) - 1 / 3)|
        ≤ |s.powerGain - 1| + |Real.log (s.x : ℝ) / Real.log (s.N : ℝ) - 1 / 3| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hgp hinv_bd
    _ = ε := add_halves ε

end Solution

end Papers.arxiv_2609_35252

end
