module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Zhong Zhuang, "Coprime pairs
   with equal sum of divisors, assuming smooth shifted primes", arXiv:2610.15674,
   https://arxiv.org/abs/2610.15674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sign-Change Algebra for Smooth Successors of Primes

Algebraic, modular, and Diophantine identities formalized under standard Lean axioms for Section 2
of Shisheng Li and Zhong Zhuang, *Coprime pairs with equal sum of divisors, assuming smooth shifted
primes* (`arXiv:2610.15674v1`).

Replacing primes of the form $2u + 1$ with $x^\delta$-smooth $u$ by primes of the form $p = 2u - 1$
turns $p + 1 = 2u$ into an $x^\delta$-smooth successor while leaving all local sieve residue counts
and the Type II shifted-correlation structure invariant.

## Main declarations

* Smooth successor parametrization (`p = 2 * u - 1` giving `p + 1 = 2 * u`):
  `Papers.arxiv_2610_15674.add_one_eq_two_mul_of_eq_two_mul_sub_one`,
  `Papers.arxiv_2610_15674.primeFactors_two_mul_le_iff`,
  `Papers.arxiv_2610_15674.primeFactors_add_one_le_iff_of_eq_two_mul_sub_one`,
  `Papers.arxiv_2610_15674.primeFactors_add_one_le_of_eq_two_mul_sub_one`,
  `Papers.arxiv_2610_15674.maxPrimeFac_add_one_le_iff_of_eq_two_mul_sub_one`,
  `Papers.arxiv_2610_15674.maxPrimeFac_add_one_le_of_eq_two_mul_sub_one`,
  `Papers.arxiv_2610_15674.two_mul_sub_one_bounds_of_lt`,
  `Papers.arxiv_2610_15674.two_mul_sub_one_bounds_of_two_mul_add_one`.
* Local sieve density and residue-count sign invariance on `ZMod d`:
  `sieveResidueSignEquiv`, `natCard_sieveResidue_sub_eq_add`,
  `sieveZeroCongruenceSignEquiv`, `natCard_sieveZeroCongruence_sub_eq_add`,
  `sieveUnitResidueSignEquiv`, `natCard_sieveUnitResidue_sub_eq_add`,
  `Papers.arxiv_2610_15674.isUnit_two_mul_sub_one_natCast_iff_coprime`,
  `Papers.arxiv_2610_15674.isUnit_two_mul_add_one_natCast_iff_coprime`,
  `Papers.arxiv_2610_15674.isUnit_two_mul_sub_one_iff_val_coprime`,
  `Papers.arxiv_2610_15674.isUnit_two_mul_add_one_iff_val_coprime`,
  `Papers.arxiv_2610_15674.card_Icc_coprime_two_mul_sub_one_eq_add_one`.
* Type II determinant parametrization, shifted endpoints, converse reconstruction, and sign flip:
  `typeIIShift`, `typeIILeftEndpoint`, `typeIIRightEndpoint`,
  `typeIILeftEndpoint_add_typeIIShift`, `typeIIShift_neg_right`,
  `Papers.arxiv_2610_15674.typeII_det_parametrization_sub_one`,
  `Papers.arxiv_2610_15674.typeII_det_reconstruction_sub_one`,
  `Papers.arxiv_2610_15674.typeII_factorizations_sub_one_iff`,
  `Papers.arxiv_2610_15674.existsUnique_typeII_shift_sub_one`,
  `Papers.arxiv_2610_15674.typeIISignFlipEquiv`,
  `Papers.arxiv_2610_15674.natAbs_typeIIShift_signFlip`,
  `Papers.arxiv_2610_15674.typeII_benchmark_witness`,
  `Papers.arxiv_2610_15674.exists_typeII_reconstruction_counterexample_at_zero_scale`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:sign}`) of `arXiv:2610.15674v1`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15674

/-! ### Smooth successor parametrization (`p = 2u - 1` implies `p + 1 = 2u`) -/

/-- For a positive natural number $u \ge 1$, setting $p = 2u - 1$ gives $p + 1 = 2u$ without
natural-number subtraction truncation. -/
theorem add_one_eq_two_mul_of_eq_two_mul_sub_one {p u : ℕ} (hu : 1 ≤ u) (hp : p = 2 * u - 1) :
    p + 1 = 2 * u := by
  lia

/-- For $u \ge 1$ and $z \ge 2$, every prime factor of $2u$ is at most $z$ if and only if every
prime factor of $u$ is at most $z$. -/
theorem primeFactors_two_mul_le_iff {u : ℕ} (hu : 1 ≤ u) {z : ℝ} (hz : 2 ≤ z) :
    (∀ q ∈ (2 * u).primeFactors, (q : ℝ) ≤ z) ↔ ∀ q ∈ u.primeFactors, (q : ℝ) ≤ z := by
  have hu0 : u ≠ 0 := by lia
  rw [Nat.primeFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hu0, Nat.Prime.primeFactors Nat.prime_two]
  constructor
  · intro h q hq
    exact h q (Finset.mem_union_right _ hq)
  · intro h q hq
    rcases Finset.mem_union.mp hq with hq2 | hqu
    · rw [Finset.mem_singleton.mp hq2]
      exact_mod_cast hz
    · exact h q hqu

/-- For $u \ge 1$, $p = 2u - 1$, and $z \ge 2$, every prime factor of $p + 1$ is at most $z$ if
and only if every prime factor of $u$ is at most $z$. -/
theorem primeFactors_add_one_le_iff_of_eq_two_mul_sub_one {p u : ℕ} (hu : 1 ≤ u)
    (hp : p = 2 * u - 1) {z : ℝ} (hz : 2 ≤ z) :
    (∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z) ↔ ∀ q ∈ u.primeFactors, (q : ℝ) ≤ z := by
  rw [add_one_eq_two_mul_of_eq_two_mul_sub_one hu hp]
  exact primeFactors_two_mul_le_iff hu hz

/-- If $u \ge 1$, $p = 2u - 1$, $z \ge 2$, and every prime factor of $u$ is at most $z$, then
every prime factor of $p + 1$ is at most $z$. -/
theorem primeFactors_add_one_le_of_eq_two_mul_sub_one {p u : ℕ} (hu : 1 ≤ u)
    (hp : p = 2 * u - 1) {z : ℝ} (hz : 2 ≤ z)
    (hsmooth : ∀ q ∈ u.primeFactors, (q : ℝ) ≤ z) :
    ∀ q ∈ (p + 1).primeFactors, (q : ℝ) ≤ z :=
  (primeFactors_add_one_le_iff_of_eq_two_mul_sub_one hu hp hz).mpr hsmooth

/-- For $u \ge 1$, $p = 2u - 1$, and $z \ge 2$, the greatest prime factor of $p + 1$ is at most
$z$ if and only if every prime factor of $u$ is at most $z$. -/
theorem maxPrimeFac_add_one_le_iff_of_eq_two_mul_sub_one {p u : ℕ} (hu : 1 ≤ u)
    (hp : p = 2 * u - 1) {z : ℝ} (hz : 2 ≤ z) :
    (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z ↔ ∀ q ∈ u.primeFactors, (q : ℝ) ≤ z := by
  rw [← primeFactors_add_one_le_iff_of_eq_two_mul_sub_one hu hp hz]
  have hp1 : 1 < p + 1 := by lia
  have hp0 : p + 1 ≠ 0 := by lia
  constructor
  · intro hmax q hq
    have hq_le : q ≤ (p + 1).maxPrimeFac :=
      Nat.le_maxPrimeFac hp0 (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    exact (Nat.cast_le.mpr hq_le).trans hmax
  · intro hpf
    refine hpf (p + 1).maxPrimeFac ?_
    exact (Nat.prime_maxPrimeFac_of_one_lt hp1).mem_primeFactors Nat.maxPrimeFac_dvd hp0

/-- If $u \ge 1$, $p = 2u - 1$, $z \ge 2$, and every prime factor of $u$ is at most $z$, then the
greatest prime factor of $p + 1$ is at most $z$. -/
theorem maxPrimeFac_add_one_le_of_eq_two_mul_sub_one {p u : ℕ} (hu : 1 ≤ u)
    (hp : p = 2 * u - 1) {z : ℝ} (hz : 2 ≤ z)
    (hsmooth : ∀ q ∈ u.primeFactors, (q : ℝ) ≤ z) :
    (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z :=
  (maxPrimeFac_add_one_le_iff_of_eq_two_mul_sub_one hu hp hz).mpr hsmooth

/-- Interval transfer for $2u - 1$: if $u \ge 1$, $x < u$, and $2u - 1 \le 5x$, then
$2x - 2 < 2u - 1 \le 5x$. -/
theorem two_mul_sub_one_bounds_of_lt {u : ℕ} (hu : 1 ≤ u) {x : ℝ} (hx : x < (u : ℝ))
    (hup : ((2 * u - 1 : ℕ) : ℝ) ≤ 5 * x) :
    2 * x - 2 < ((2 * u - 1 : ℕ) : ℝ) ∧ ((2 * u - 1 : ℕ) : ℝ) ≤ 5 * x := by
  have hcast : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * u := by lia
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  exact ⟨by linarith, hup⟩

/-- Interval transfer from $2u + 1$ to $2u - 1$: if $u \ge 1$ and $2x < 2u + 1 \le 5x$, then
$2x - 2 < 2u - 1 \le 5x$. -/
theorem two_mul_sub_one_bounds_of_two_mul_add_one {u : ℕ} (hu : 1 ≤ u) {x : ℝ}
    (hlo : 2 * x < ((2 * u + 1 : ℕ) : ℝ)) (hup : ((2 * u + 1 : ℕ) : ℝ) ≤ 5 * x) :
    2 * x - 2 < ((2 * u - 1 : ℕ) : ℝ) ∧ ((2 * u - 1 : ℕ) : ℝ) ≤ 5 * x := by
  have hsub : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * u := by lia
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  have hadd : ((2 * u + 1 : ℕ) : ℝ) = 2 * (u : ℝ) + 1 := by push_cast; rfl
  exact ⟨by linarith, by linarith⟩

/-! ### Local sieve density and residue-count sign invariance on `ZMod d` -/

/-- Sign-reversal equivalence $u \mapsto -u$ between modular solutions to $2u - 1 = r$ and
modular solutions to $2u + 1 = -r$ in $\mathbb{Z}/d\mathbb{Z}$. -/
def sieveResidueSignEquiv (d : ℕ) (r : ZMod d) :
    {u : ZMod d // 2 * u - 1 = r} ≃ {u : ZMod d // 2 * u + 1 = -r} where
  toFun u := ⟨-u.1, by linear_combination -u.2⟩
  invFun u := ⟨-u.1, by linear_combination -u.2⟩
  left_inv u := Subtype.ext (neg_neg u.1)
  right_inv u := Subtype.ext (neg_neg u.1)

/-- Definitional characterization of `sieveResidueSignEquiv` on underlying residues. -/
theorem sieveResidueSignEquiv_def (d : ℕ) (r : ZMod d)
    (u : {u : ZMod d // 2 * u - 1 = r}) :
    (sieveResidueSignEquiv d r u).1 = -u.1 :=
  rfl

@[simp, grind =]
theorem sieveResidueSignEquiv_apply (d : ℕ) (r : ZMod d)
    (u : {u : ZMod d // 2 * u - 1 = r}) :
    (sieveResidueSignEquiv d r u : ZMod d) = -(u : ZMod d) :=
  rfl

@[simp, grind =]
theorem sieveResidueSignEquiv_symm_apply (d : ℕ) (r : ZMod d)
    (u : {u : ZMod d // 2 * u + 1 = -r}) :
    ((sieveResidueSignEquiv d r).symm u : ZMod d) = -(u : ZMod d) :=
  rfl

/-- Residue-count invariance: the fiber of $2u - 1 = r$ in $\mathbb{Z}/d\mathbb{Z}$ has the same
cardinality as the fiber of $2u + 1 = -r$. -/
theorem natCard_sieveResidue_sub_eq_add (d : ℕ) (r : ZMod d) :
    Nat.card {u : ZMod d // 2 * u - 1 = r} = Nat.card {u : ZMod d // 2 * u + 1 = -r} :=
  Nat.card_congr (sieveResidueSignEquiv d r)

/-- Sign-reversal equivalence $u \mapsto -u$ between modular solutions to $2u - 1 = 0$ and
modular solutions to $2u + 1 = 0$ in $\mathbb{Z}/d\mathbb{Z}$. -/
def sieveZeroCongruenceSignEquiv (d : ℕ) :
    {u : ZMod d // 2 * u - 1 = 0} ≃ {u : ZMod d // 2 * u + 1 = 0} where
  toFun u := ⟨-u.1, by linear_combination -u.2⟩
  invFun u := ⟨-u.1, by linear_combination -u.2⟩
  left_inv u := Subtype.ext (neg_neg u.1)
  right_inv u := Subtype.ext (neg_neg u.1)

/-- Definitional characterization of `sieveZeroCongruenceSignEquiv` on underlying
residues. -/
theorem sieveZeroCongruenceSignEquiv_def (d : ℕ)
    (u : {u : ZMod d // 2 * u - 1 = 0}) :
    (sieveZeroCongruenceSignEquiv d u).1 = -u.1 :=
  rfl

@[simp, grind =]
theorem sieveZeroCongruenceSignEquiv_apply (d : ℕ)
    (u : {u : ZMod d // 2 * u - 1 = 0}) :
    (sieveZeroCongruenceSignEquiv d u : ZMod d) = -(u : ZMod d) :=
  rfl

@[simp, grind =]
theorem sieveZeroCongruenceSignEquiv_symm_apply (d : ℕ)
    (u : {u : ZMod d // 2 * u + 1 = 0}) :
    ((sieveZeroCongruenceSignEquiv d).symm u : ZMod d) = -(u : ZMod d) :=
  rfl

/-- Local sieve congruence-count invariance: $2u - 1 \equiv 0 \pmod{d}$ and
$2u + 1 \equiv 0 \pmod{d}$ have the same number of residue solutions in $\mathbb{Z}/d\mathbb{Z}$. -/
theorem natCard_sieveZeroCongruence_sub_eq_add (d : ℕ) :
    Nat.card {u : ZMod d // 2 * u - 1 = 0} = Nat.card {u : ZMod d // 2 * u + 1 = 0} :=
  Nat.card_congr (sieveZeroCongruenceSignEquiv d)

/-- Sign-reversal equivalence $u \mapsto -u$ between residue classes in $\mathbb{Z}/d\mathbb{Z}$
for which $2u - 1$ is a unit and those for which $2u + 1$ is a unit. -/
def sieveUnitResidueSignEquiv (d : ℕ) :
    {u : ZMod d // IsUnit (2 * u - 1)} ≃ {u : ZMod d // IsUnit (2 * u + 1)} where
  toFun u := ⟨-u.1, by
    have hneg : 2 * (-u.1) + 1 = -(2 * u.1 - 1) := by ring
    exact hneg ▸ u.2.neg⟩
  invFun u := ⟨-u.1, by
    have hneg : 2 * (-u.1) - 1 = -(2 * u.1 + 1) := by ring
    exact hneg ▸ u.2.neg⟩
  left_inv u := Subtype.ext (neg_neg u.1)
  right_inv u := Subtype.ext (neg_neg u.1)

/-- Definitional characterization of `sieveUnitResidueSignEquiv` on underlying residues. -/
theorem sieveUnitResidueSignEquiv_def (d : ℕ)
    (u : {u : ZMod d // IsUnit (2 * u - 1)}) :
    (sieveUnitResidueSignEquiv d u).1 = -u.1 :=
  rfl

@[simp, grind =]
theorem sieveUnitResidueSignEquiv_apply (d : ℕ)
    (u : {u : ZMod d // IsUnit (2 * u - 1)}) :
    (sieveUnitResidueSignEquiv d u : ZMod d) = -(u : ZMod d) :=
  rfl

@[simp, grind =]
theorem sieveUnitResidueSignEquiv_symm_apply (d : ℕ)
    (u : {u : ZMod d // IsUnit (2 * u + 1)}) :
    ((sieveUnitResidueSignEquiv d).symm u : ZMod d) = -(u : ZMod d) :=
  rfl

/-- Unit-residue count invariance: $2u - 1$ and $2u + 1$ are units for the same number of residue
classes $u \in \mathbb{Z}/d\mathbb{Z}$. -/
theorem natCard_sieveUnitResidue_sub_eq_add (d : ℕ) :
    Nat.card {u : ZMod d // IsUnit (2 * u - 1)} = Nat.card {u : ZMod d // IsUnit (2 * u + 1)} :=
  Nat.card_congr (sieveUnitResidueSignEquiv d)

/-- For $u \ge 1$ and any modulus $d$, $2u - 1$ is a unit modulo $d$ if and only if $2u - 1$ is
coprime to $d$. -/
theorem isUnit_two_mul_sub_one_natCast_iff_coprime {u d : ℕ} (hu : 1 ≤ u) :
    IsUnit (2 * (u : ZMod d) - 1) ↔ (2 * u - 1).Coprime d := by
  have h1 : 1 ≤ 2 * u := by lia
  have hcast : ((2 * u - 1 : ℕ) : ZMod d) = 2 * (u : ZMod d) - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    rfl
  rw [← hcast, ZMod.isUnit_iff_coprime]

/-- For any natural number $u$ and modulus $d$, $2u + 1$ is a unit modulo $d$ if and only if
$2u + 1$ is coprime to $d$. -/
theorem isUnit_two_mul_add_one_natCast_iff_coprime (u d : ℕ) :
    IsUnit (2 * (u : ZMod d) + 1) ↔ (2 * u + 1).Coprime d := by
  have hcast : ((2 * u + 1 : ℕ) : ZMod d) = 2 * (u : ZMod d) + 1 := by
    push_cast
    rfl
  rw [← hcast, ZMod.isUnit_iff_coprime]

/-- For a positive modulus $d > 0$ and $u \in \mathbb{Z}/d\mathbb{Z}$, $2u - 1$ is a unit if and
only if its canonical representative $(2u - 1).\mathrm{val}$ is coprime to $d$. -/
theorem isUnit_two_mul_sub_one_iff_val_coprime {d : ℕ} (hd : 0 < d) (u : ZMod d) :
    IsUnit (2 * u - 1) ↔ (2 * u - 1).val.Coprime d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- For a positive modulus $d > 0$ and $u \in \mathbb{Z}/d\mathbb{Z}$, $2u + 1$ is a unit if and
only if its canonical representative $(2u + 1).\mathrm{val}$ is coprime to $d$. -/
theorem isUnit_two_mul_add_one_iff_val_coprime {d : ℕ} (hd : 0 < d) (u : ZMod d) :
    IsUnit (2 * u + 1) ↔ (2 * u + 1).val.Coprime d := by
  have : NeZero d := ⟨hd.ne'⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

/-- Over a complete positive residue system $\{1, \dots, d\}$ for $d > 0$, the number of $u$ with
$\gcd(2u - 1, d) = 1$ equals the number of $u$ with $\gcd(2u + 1, d) = 1$. -/
theorem card_Icc_coprime_two_mul_sub_one_eq_add_one {d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 d).filter (fun u ↦ (2 * u - 1).Coprime d)).card =
      ((Finset.Icc 1 d).filter (fun u ↦ (2 * u + 1).Coprime d)).card := by
  refine Finset.card_bij (fun u _ ↦ if u = d then d else d - u) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    rcases hu with ⟨⟨hu1, hud⟩, hcop⟩
    have hunit : IsUnit (2 * (u : ZMod d) - 1) :=
      (isUnit_two_mul_sub_one_natCast_iff_coprime hu1).mpr hcop
    by_cases heq : u = d
    · subst heq
      simp only [ite_true]
      refine ⟨⟨hu1, le_rfl⟩, (isUnit_two_mul_add_one_natCast_iff_coprime u u).mp ?_⟩
      simp only [ZMod.natCast_self, mul_zero, zero_add, isUnit_one]
    · simp only [heq, ite_false]
      refine ⟨⟨by lia, by lia⟩, (isUnit_two_mul_add_one_natCast_iff_coprime (d - u) d).mp ?_⟩
      have hcast : ((d - u : ℕ) : ZMod d) = -(u : ZMod d) := by
        rw [Nat.cast_sub hud, ZMod.natCast_self, zero_sub]
      have hneg : 2 * ((d - u : ℕ) : ZMod d) + 1 = -(2 * (u : ZMod d) - 1) := by
        rw [hcast]
        ring
      exact hneg ▸ hunit.neg
  · intro u₁ hu₁ u₂ hu₂ hfeq
    rw [Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
    by_cases h1 : u₁ = d <;> by_cases h2 : u₂ = d <;>
      simp only [h1, h2, ite_true, ite_false] at hfeq
    · lia
    · lia
    · lia
    · lia
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_Icc] at hv
    rcases hv with ⟨⟨hv1, hvd⟩, hcop⟩
    have hunit : IsUnit (2 * (v : ZMod d) + 1) :=
      (isUnit_two_mul_add_one_natCast_iff_coprime v d).mpr hcop
    refine ⟨if v = d then d else d - v, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      by_cases heq : v = d
      · subst heq
        simp only [ite_true]
        refine ⟨⟨hv1, le_rfl⟩, (isUnit_two_mul_sub_one_natCast_iff_coprime hv1).mp ?_⟩
        simp only [ZMod.natCast_self, mul_zero, zero_sub]
        exact isUnit_one.neg
      · simp only [heq, ite_false]
        have hdv1 : 1 ≤ d - v := by lia
        refine ⟨⟨hdv1, by lia⟩, (isUnit_two_mul_sub_one_natCast_iff_coprime hdv1).mp ?_⟩
        have hcast : ((d - v : ℕ) : ZMod d) = -(v : ZMod d) := by
          rw [Nat.cast_sub hvd, ZMod.natCast_self, zero_sub]
        have hneg : 2 * ((d - v : ℕ) : ZMod d) - 1 = -(2 * (v : ZMod d) + 1) := by
          rw [hcast]
          ring
        exact hneg ▸ hunit.neg
    · by_cases heq : v = d
      · simp [heq]
      · have hne : d - v ≠ d := by lia
        simp only [heq, hne, ite_false]
        lia

/-! ### Type II determinant parametrization, shifted endpoints, and converse reconstruction -/

/-- Determinant shift parameter $k = m h' - m' h$ in the Type II estimate. -/
def typeIIShift (m m' h h' : ℤ) : ℤ :=
  m * h' - m' * h

/-- Left endpoint $z = m' h$ in the Type II shifted-correlation parametrization. -/
def typeIILeftEndpoint (m' h : ℤ) : ℤ :=
  m' * h

/-- Right endpoint $m h'$ in the Type II shifted-correlation parametrization. -/
def typeIIRightEndpoint (m h' : ℤ) : ℤ :=
  m * h'

/-- Definitional formula for `Papers.arxiv_2610_15674.typeIIShift`. -/
theorem typeIIShift_def (m m' h h' : ℤ) :
    typeIIShift m m' h h' = m * h' - m' * h :=
  rfl

/-- Definitional formula for `Papers.arxiv_2610_15674.typeIILeftEndpoint`. -/
theorem typeIILeftEndpoint_def (m' h : ℤ) :
    typeIILeftEndpoint m' h = m' * h :=
  rfl

/-- Definitional formula for `Papers.arxiv_2610_15674.typeIIRightEndpoint`. -/
theorem typeIIRightEndpoint_def (m h' : ℤ) :
    typeIIRightEndpoint m h' = m * h' :=
  rfl

@[simp, grind =]
theorem typeIIShift_apply (m m' h h' : ℤ) :
    typeIIShift m m' h h' = m * h' - m' * h :=
  rfl

@[simp, grind =]
theorem typeIILeftEndpoint_apply (m' h : ℤ) :
    typeIILeftEndpoint m' h = m' * h :=
  rfl

@[simp, grind =]
theorem typeIIRightEndpoint_apply (m h' : ℤ) :
    typeIIRightEndpoint m h' = m * h' :=
  rfl

/-- Adding the determinant shift $k = m h' - m' h$ to the left endpoint $z = m' h$ yields the
right endpoint $z + k = m h'$. -/
theorem typeIILeftEndpoint_add_typeIIShift (m m' h h' : ℤ) :
    typeIILeftEndpoint m' h + typeIIShift m m' h h' = typeIIRightEndpoint m h' := by
  simp only [typeIILeftEndpoint_apply, typeIIShift_apply, typeIIRightEndpoint_apply]
  ring

/-- Negating both $(h, h')$ negates the Type II determinant shift $k = m h' - m' h$. -/
theorem typeIIShift_neg_right (m m' h h' : ℤ) :
    typeIIShift m m' (-h) (-h') = -typeIIShift m m' h h' := by
  simp only [typeIIShift_apply]
  ring

/-- Forward Type II determinant parametrization for $2eh - 1$: any two factorizations
$m n = 2 e h - 1$ and $m' n = 2 e h' - 1$ with $m \ne m'$ satisfy $k \ne 0$, $e \ne 0$,
$m' - m = -2 e k$, $h' - h = -k n$, $-k (m n - 2 e h) = k$, and $z + k = m h'$ for
$k = m h' - m' h$ and $z = m' h$. -/
theorem typeII_det_parametrization_sub_one {m m' n e h h' : ℤ}
    (hm : m * n = 2 * e * h - 1) (hm' : m' * n = 2 * e * h' - 1) (hne : m ≠ m') :
    let k := typeIIShift m m' h h'
    k ≠ 0 ∧ e ≠ 0 ∧ m' - m = -2 * e * k ∧ h' - h = -k * n ∧
      -k * (m * n - 2 * e * h) = k ∧
      typeIILeftEndpoint m' h + k = typeIIRightEndpoint m h' := by
  dsimp only
  have hm_diff : m' - m = -2 * e * typeIIShift m m' h h' := by
    rw [typeIIShift_def]
    linear_combination m' * hm - m * hm'
  have hh_diff : h' - h = -typeIIShift m m' h h' * n := by
    rw [typeIIShift_def]
    linear_combination h' * hm - h * hm'
  have hsub_ne : m' - m ≠ 0 := sub_ne_zero.mpr hne.symm
  have hk : typeIIShift m m' h h' ≠ 0 := by
    intro hk0
    apply hsub_ne
    rw [hm_diff, hk0, mul_zero]
  have he : e ≠ 0 := by
    intro he0
    apply hsub_ne
    rw [hm_diff, he0]
    ring
  have hdet_id : -typeIIShift m m' h h' * (m * n - 2 * e * h) = typeIIShift m m' h h' := by
    linear_combination -typeIIShift m m' h h' * hm
  exact ⟨hk, he, hm_diff, hh_diff, hdet_id, typeIILeftEndpoint_add_typeIIShift m m' h h'⟩

/-- Converse Type II reconstruction for $2eh - 1$: if $e \ne 0$, $k \ne 0$, $m' - m = -2 e k$,
$h' - h = -k n$, and $m h' - m' h = k$, then $m n = 2 e h - 1$, $m' n = 2 e h' - 1$, and
$m \ne m'$. -/
theorem typeII_det_reconstruction_sub_one {e k m m' n h h' : ℤ}
    (he : e ≠ 0) (hk : k ≠ 0) (hm_diff : m' - m = -2 * e * k) (hh_diff : h' - h = -k * n)
    (hdet : typeIIShift m m' h h' = k) :
    m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m' := by
  rw [typeIIShift_def] at hdet
  have hprod : k * (m * n - (2 * e * h - 1)) = 0 := by
    linear_combination m * hh_diff - h * hm_diff - hdet
  have hm_eq : m * n = 2 * e * h - 1 := by
    rcases mul_eq_zero.mp hprod with hk0 | hzero
    · exact False.elim (hk hk0)
    · linear_combination hzero
  have hm'_eq : m' * n = 2 * e * h' - 1 := by
    linear_combination hm_eq + n * hm_diff - 2 * e * hh_diff
  have hne : m ≠ m' := by
    intro heq
    have hmul : -2 * e * k = 0 := by linear_combination -hm_diff - heq
    have h2e : -2 * e ≠ 0 := mul_ne_zero (by norm_num) he
    exact mul_ne_zero h2e hk hmul
  exact ⟨hm_eq, hm'_eq, hne⟩

/-- Complete equivalence between pairs of distinct Type II factorizations $m n = 2 e h - 1$,
$m' n = 2 e h' - 1$ ($m \ne m'$) and nonzero determinant shifts $k$ at nonzero scale $e \ne 0$. -/
theorem typeII_factorizations_sub_one_iff {e m m' n h h' : ℤ} (he : e ≠ 0) :
    (m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m') ↔
      ∃ k : ℤ, k ≠ 0 ∧ m' - m = -2 * e * k ∧ h' - h = -k * n ∧
        typeIIShift m m' h h' = k := by
  constructor
  · rintro ⟨hm, hm', hne⟩
    obtain ⟨hk, _, hm_diff, hh_diff, _, _⟩ := typeII_det_parametrization_sub_one hm hm' hne
    exact ⟨typeIIShift m m' h h', hk, hm_diff, hh_diff, rfl⟩
  · rintro ⟨k, hk, hm_diff, hh_diff, hdet⟩
    exact typeII_det_reconstruction_sub_one he hk hm_diff hh_diff hdet

/-- Unique-shift characterization: for any pair of distinct Type II factorizations
$m n = 2 e h - 1$ and $m' n = 2 e h' - 1$ with $m \ne m'$, there exists a unique shift
$k \in \mathbb{Z}$ satisfying $k \ne 0$, $m' - m = -2 e k$, $h' - h = -k n$, and
$m h' - m' h = k$. -/
theorem existsUnique_typeII_shift_sub_one {e m m' n h h' : ℤ}
    (hm : m * n = 2 * e * h - 1) (hm' : m' * n = 2 * e * h' - 1) (hne : m ≠ m') :
    ∃! k : ℤ, k ≠ 0 ∧ m' - m = -2 * e * k ∧ h' - h = -k * n ∧
      typeIIShift m m' h h' = k := by
  obtain ⟨hk, _, hm_diff, hh_diff, _, _⟩ := typeII_det_parametrization_sub_one hm hm' hne
  refine ⟨typeIIShift m m' h h', ⟨hk, hm_diff, hh_diff, rfl⟩, ?_⟩
  rintro k' ⟨_, _, _, hdet⟩
  exact hdet.symm

/-- Sign-reversal equivalence $(m, m', n, h, h') \mapsto (m, m', -n, -h, -h')$ between Type II
factorization tuples for $2 e h - 1$ and Type II factorization tuples for $2 e h + 1$. -/
def typeIISignFlipEquiv (e : ℤ) :
    {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m'} ≃
    {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h + 1 ∧ m' * n = 2 * e * h' + 1 ∧ m ≠ m'} where
  toFun x :=
    ⟨(x.1.1, x.1.2.1, -x.1.2.2.1, -x.1.2.2.2.1, -x.1.2.2.2.2),
      ⟨by linear_combination -x.2.1, by linear_combination -x.2.2.1, x.2.2.2⟩⟩
  invFun x :=
    ⟨(x.1.1, x.1.2.1, -x.1.2.2.1, -x.1.2.2.2.1, -x.1.2.2.2.2),
      ⟨by linear_combination -x.2.1, by linear_combination -x.2.2.1, x.2.2.2⟩⟩
  left_inv x := by
    rcases x with ⟨⟨m, m', n, h, h'⟩, hx⟩
    simp
  right_inv x := by
    rcases x with ⟨⟨m, m', n, h, h'⟩, hx⟩
    simp

/-- Definitional formula for `typeIISignFlipEquiv` on underlying 5-tuples. -/
theorem typeIISignFlipEquiv_def (e : ℤ)
    (x : {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m'}) :
    (typeIISignFlipEquiv e x).1 =
      (x.1.1, x.1.2.1, -x.1.2.2.1, -x.1.2.2.2.1, -x.1.2.2.2.2) :=
  rfl

@[simp, grind =]
theorem typeIISignFlipEquiv_apply (e : ℤ)
    (x : {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m'}) :
    (typeIISignFlipEquiv e x : ℤ × ℤ × ℤ × ℤ × ℤ) =
      (x.1.1, x.1.2.1, -x.1.2.2.1, -x.1.2.2.2.1, -x.1.2.2.2.2) :=
  rfl

@[simp, grind =]
theorem typeIISignFlipEquiv_symm_apply (e : ℤ)
    (x : {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h + 1 ∧ m' * n = 2 * e * h' + 1 ∧ m ≠ m'}) :
    ((typeIISignFlipEquiv e).symm x : ℤ × ℤ × ℤ × ℤ × ℤ) =
      (x.1.1, x.1.2.1, -x.1.2.2.1, -x.1.2.2.2.1, -x.1.2.2.2.2) :=
  rfl

/-- Under `typeIISignFlipEquiv`, the absolute value $|k|$ of the determinant shift
$k = m h' - m' h$ is preserved, so shift-cancellation bounds in $0 < |k| \le B$ transfer
unchanged between $2 e h - 1$ and $2 e h + 1$. -/
theorem natAbs_typeIIShift_signFlip (e : ℤ)
    (x : {x : ℤ × ℤ × ℤ × ℤ × ℤ //
      let (m, m', n, h, h') := x
      m * n = 2 * e * h - 1 ∧ m' * n = 2 * e * h' - 1 ∧ m ≠ m'}) :
    (let y := (typeIISignFlipEquiv e x : ℤ × ℤ × ℤ × ℤ × ℤ)
     typeIIShift y.1 y.2.1 y.2.2.2.1 y.2.2.2.2).natAbs =
      (typeIIShift x.1.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2).natAbs := by
  simp only [typeIISignFlipEquiv_apply, typeIIShift_neg_right, Int.natAbs_neg]

/-! ### Benchmark and hypothesis-sharpness witnesses -/

/-- Non-degenerate benchmark witness $(e, n, m, m', h, h') = (1, 3, 1, 3, 2, 5)$ for the Type II
determinant parametrization, giving shift $k = -1$, left endpoint $z = 6$, and shifted right
endpoint $z + k = 5$. -/
theorem typeII_benchmark_witness :
    let e : ℤ := 1
    let n : ℤ := 3
    let m : ℤ := 1
    let m' : ℤ := 3
    let h : ℤ := 2
    let h' : ℤ := 5
    m * n = 2 * e * h - 1 ∧
      m' * n = 2 * e * h' - 1 ∧
      m ≠ m' ∧
      typeIIShift m m' h h' = -1 ∧
      typeIILeftEndpoint m' h = 6 ∧
      typeIIRightEndpoint m h' = 5 ∧
      typeIILeftEndpoint m' h + typeIIShift m m' h h' = 5 := by
  decide

/-- Sharpness witness for `typeII_det_reconstruction_sub_one`: at degenerate scale
$e = 0$, the tuple $(k, m, m', n, h, h') = (1, 1, 1, -1, 0, 1)$ satisfies $k \ne 0$,
$m' - m = -2 e k$, $h' - h = -k n$, and $m h' - m' h = k$, yet $m = m'$. -/
theorem exists_typeII_reconstruction_counterexample_at_zero_scale :
    ∃ k m m' n h h' : ℤ,
      k ≠ 0 ∧
      m' - m = -2 * (0 : ℤ) * k ∧
      h' - h = -k * n ∧
      typeIIShift m m' h h' = k ∧
      ¬(m * n = 2 * (0 : ℤ) * h - 1 ∧ m' * n = 2 * (0 : ℤ) * h' - 1 ∧ m ≠ m') := by
  refine ⟨1, 1, 1, -1, 0, 1, ?_⟩
  decide

end Papers.arxiv_2610_15674
