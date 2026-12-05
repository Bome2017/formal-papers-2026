module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Cryptanalysis of the
   Legendre Pseudorandom Function over Extension Fields", arXiv:2604.04833 (v3),
   https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2604_04833.Encoding

/-!
# Structural Analysis and Passive Cryptanalysis via Differential Signatures

Formalizes Section 3 (Subsections 3.1–3.2) of Daksh Pandey's *Cryptanalysis of the Legendre
Pseudorandom Function over Extension Fields* (`arXiv:2604.04833v3`,
`main.tex`) under standard Lean axioms.

## Main declarations & source correspondence

- **Subsection 3.1 (`\label{lemma:carry}`, Asynchronous Polynomial Carry & Fracture)**:
  `carryPoly`, `extCoeff_carryPoly`, `polyDifferential`, `polyDifferential_periodic`,
  `erratum_lemma_carry_add_counterexample`, `basePDigit_succ_carry`,
  `polyDifferential_eq_carryPoly`, `polyDifferential_eq_carryPoly_of_lt`,
  `polyDifferential_mem_carrySet`, `card_carryFinset_eq`, `polyDifferential_eq_one_iff`,
  `polyDifferential_fracture`.
- **Subsection 3.2 (`\label{def:signature}`, Passive Key Recovery)**:
  `diffSignature`, `diffSignature_periodic`, `diffSignature_injective_of_le`,
  `passiveTargetWindow`, `passiveRefWindow`, `passiveTargetWindow_eq_passiveRefWindow`,
  `irreducible_X_pow_four_add_X_sq_add_two_zmod3`, `erratum_diffSignature_count_counterexample`,
  `card_diffSignatures_le`, `diffSignature_mod_pow_of_no_carry`, `passiveBucket`,
  `exists_max_passiveBucket`, `passiveKeyRecover`, `passiveKeyRecovery_collision`,
  `passiveHitSet`, `passiveHitSet_sound`, `card_passiveHitSet_eq`,
  `passiveKeyRecovery_expected_operations`, `passiveKeyRecovery_collision_F9_witness`,
  `passiveAttack_F9_witness`.

## Formalization notes

1. **Lemma 2 (`\label{lemma:carry}`, `main.tex:136`, `arXiv:2604.04833v3`)**: Writes
   $\Delta_n = X_{n+1} \oplus X_n \pmod p$ instead of $X_{n+1} \ominus X_n$ (`main.tex:133,146`).
   Over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ at $n = 1$, $X_2 + X_1 = 0 \notin \{1, 1 + x\}$
   (`erratum_lemma_carry_add_counterexample`). Repaired using subtraction (`polyDifferential`).
2. **Proof of Theorem 2 (`\label{thm:passive}`, `main.tex:176`, `arXiv:2604.04833v3`)**: Claims
   unique differential signatures of length $U$ are bounded by $p^{\lceil \log_p U \rceil}$. Over
   $\mathbb{F}_{81} = \mathbb{F}_3[x]/(x^4 + x^2 + 2)$ with $U = 9$ ($2^9 = 512 > 81 = 3^4$,
   $3^{\lceil \log_3 9 \rceil} = 9$) and $M = 36 < 81$, $17 > 9$ distinct signatures arise
   (`erratum_diffSignature_count_counterexample`). Repaired via `card_diffSignatures_le` and
   unconditional carry-free sub-block bucketing (`exists_max_passiveBucket`).
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Carry Polynomials, Additive Differential, and Sequence Fracture -/

/-- The degree-$k$ carry polynomial $\sum_{i=0}^{k} x^i \in \mathbb{F}_{p^r}$. -/
noncomputable def carryPoly (p : ℕ) (I : (ZMod p)[X]) (k : ℕ) : ExtField p I :=
  ∑ i ∈ Finset.range (k + 1), (extGen p : ExtField p I) ^ i

theorem carryPoly_def (p : ℕ) (I : (ZMod p)[X]) (k : ℕ) :
    carryPoly p I k = ∑ i ∈ Finset.range (k + 1), (extGen p : ExtField p I) ^ i := by rfl

@[simp] theorem carryPoly_zero (p : ℕ) (I : (ZMod p)[X]) : carryPoly p I 0 = 1 := by
  simp [carryPoly_def]

theorem carryPoly_succ (p : ℕ) (I : (ZMod p)[X]) (k : ℕ) :
    carryPoly p I (k + 1) = carryPoly p I k + (extGen p : ExtField p I) ^ (k + 1) := by
  rw [carryPoly_def, carryPoly_def, Finset.sum_range_succ]

private theorem sum_fin_ite_le_eq_carryPoly (p : ℕ) (I : (ZMod p)[X]) {r k : ℕ} (hk : k < r) :
    (∑ i : Fin r, algebraMap (ZMod p) (ExtField p I) (if (i : ℕ) ≤ k then 1 else 0) *
        (extGen p : ExtField p I) ^ (i : ℕ)) = carryPoly p I k := by
  have hterm : ∀ i : Fin r, algebraMap (ZMod p) (ExtField p I) (if (i : ℕ) ≤ k then 1 else 0) *
      (extGen p : ExtField p I) ^ (i : ℕ) =
      if (i : ℕ) ≤ k then (extGen p : ExtField p I) ^ (i : ℕ) else 0 := fun _ ↦ by
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ if m ≤ k then (extGen p : ExtField p I) ^ m else 0) r,
    ← Finset.sum_filter, carryPoly_def]
  congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- For $k < r$, the $i$-th coefficient of `carryPoly p I k` is $1$ if $i \leq k$ and $0$ else. -/
@[simp] theorem extCoeff_carryPoly {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) {k : ℕ} (hk : k < r) (i : Fin r) :
    extCoeff hI hr (carryPoly p I k) i = if (i : ℕ) ≤ k then 1 else 0 := by
  rw [← sum_fin_ite_le_eq_carryPoly p I hk, extCoeff_sum]

/-- Sequential additive input differential $\Delta_n = X_{n+1} - X_n \in \mathbb{F}_{p^r}$. -/
noncomputable def polyDifferential (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) : ExtField p I :=
  polyEncode p I r (n + 1) - polyEncode p I r n

theorem polyDifferential_def (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) :
    polyDifferential p I r n = polyEncode p I r (n + 1) - polyEncode p I r n := by rfl

@[simp] theorem polyDifferential_add_pow (p : ℕ) (I : (ZMod p)[X]) (r n : ℕ) :
    polyDifferential p I r (n + p ^ r) = polyDifferential p I r n := by
  rw [polyDifferential_def, polyDifferential_def,
    show n + p ^ r + 1 = n + 1 + p ^ r by omega, polyEncode_add_pow, polyEncode_add_pow]

/-- The polynomial differential $(\Delta_n)_{n \in \mathbb{N}}$ is periodic with period $p^r$. -/
theorem polyDifferential_periodic (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) :
    Function.Periodic (polyDifferential p I r) (p ^ r) := fun n ↦ polyDifferential_add_pow p I r n

/-- Counterexample to the literal $\oplus$ sign in Asynchronous Polynomial Carry: over
$\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ at $n = 1$, $X_2 + X_1 = 0 \notin \{1, 1 + x\}$. -/
theorem erratum_lemma_carry_add_counterexample :
    polyEncode 3 (X ^ 2 + 1) 2 2 + polyEncode 3 (X ^ 2 + 1) 2 1 = 0 ∧
      (0 : ExtField 3 (X ^ 2 + 1)) ∉
        ({carryPoly 3 (X ^ 2 + 1) k | k < 2} : Set (ExtField 3 (X ^ 2 + 1))) := by
  refine ⟨?_, fun ⟨k, hk, hk0⟩ ↦ ?_⟩
  · apply extField_ext_coeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
    intro i; rw [extCoeff_add, extCoeff_zero, extCoeff_polyEncode, extCoeff_polyEncode,
      basePDigit_def, basePDigit_def]; fin_cases i <;> decide
  · have hc := congrArg (fun A ↦ extCoeff irreducible_X_sq_add_one_zmod3
      natDegree_X_sq_add_one_zmod3 A ⟨0, by omega⟩) hk0
    rw [extCoeff_carryPoly irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 hk,
      extCoeff_zero] at hc; simp at hc

private theorem pow_padicValNat_succ_dvd {p : ℕ} (n : ℕ) : p ^ padicValNat p (n + 1) ∣ n + 1 :=
  ⟨(n + 1).divMaxPow p, (Nat.divMaxPow_mul_pow_padicValNat p (n + 1)).symm.trans (mul_comm _ _)⟩

private theorem pow_succ_padicValNat_succ_not_dvd {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ¬ p ^ (padicValNat p (n + 1) + 1) ∣ n + 1 := by
  rw [Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd (Nat.succ_ne_zero n)

private theorem succ_div_eq_of_dvd {a n : ℕ} (ha : 0 < a) :
    (a ∣ n + 1 → (n + 1) / a = n / a + 1) ∧ (¬ a ∣ n + 1 → (n + 1) / a = n / a) := by
  have := Nat.div_add_mod n a; have := Nat.mod_lt n ha
  have hn1 : n + 1 = a * (n / a) + (n % a + 1) := by omega
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hndvd ↦ ?_⟩
  · have hmod : (n + 1) % a = 0 := by rw [hq, Nat.mul_mod_right]
    rw [hn1, Nat.mul_add_mod] at hmod
    have hrem : n % a + 1 = a := by
      by_contra; have := Nat.mod_eq_of_lt (by omega : n % a + 1 < a); omega
    rw [hn1, hrem, show a * (n / a) + a = a * (n / a + 1) by ring, Nat.mul_div_cancel_left _ ha]
  · have : n % a + 1 ≠ a := fun heq ↦ hndvd ⟨n / a + 1, by rw [hn1, heq]; ring⟩
    rw [hn1, Nat.mul_add_div ha, Nat.div_eq_of_lt (by omega : n % a + 1 < a), add_zero]

/-- Base-$p$ carry cascade at $k = v_p(n + 1)$: digits $i < k$ reset from $p - 1$ to $0$, digit
$k$ increments by $1$ without wraparound, and digits $i > k$ remain unchanged. -/
theorem basePDigit_succ_carry {p : ℕ} [Fact p.Prime] (n : ℕ) :
    let k := padicValNat p (n + 1)
    (∀ i < k, basePDigit p i n = p - 1 ∧ basePDigit p i (n + 1) = 0) ∧
      (basePDigit p k n < p - 1 ∧ basePDigit p k (n + 1) = basePDigit p k n + 1) ∧
      (∀ i, k < i → basePDigit p i (n + 1) = basePDigit p i n) := by
  have hp : p.Prime := Fact.out; set k := padicValNat p (n + 1)
  have hdvd_k : p ^ k ∣ n + 1 := pow_padicValNat_succ_dvd n
  refine ⟨fun i hik ↦ ?_, ?_, fun i hik ↦ ?_⟩
  · rcases succ_div_eq_of_dvd (n := n) (pow_pos hp.pos i) with ⟨hd, _⟩
    rcases dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hik)) hdvd_k with ⟨c, hc⟩
    have hdiv : (n + 1) / p ^ i = p * c := by
      rw [hc, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos i)]
    have hmod0 : (basePDigit p i n + 1) % p = 0 := by
      rw [basePDigit_def, Nat.mod_add_mod, ← hd (dvd_trans (pow_dvd_pow p (le_of_lt hik)) hdvd_k),
        hdiv, Nat.mul_mod_right]
    have := basePDigit_lt hp.pos i n
    refine ⟨by by_contra; rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega, ?_⟩
    rw [basePDigit_def, hdiv, Nat.mul_mod_right]
  · rcases succ_div_eq_of_dvd (n := n) (pow_pos hp.pos k) with ⟨hd, _⟩
    rcases hdvd_k with ⟨q, hq⟩
    have hdiv : n / p ^ k + 1 = q := by
      rw [← hd ⟨q, hq⟩, hq, Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
    have := basePDigit_lt hp.pos k n
    have hne : basePDigit p k n ≠ p - 1 := fun heq ↦
      pow_succ_padicValNat_succ_not_dvd (p := p) n ⟨q / p, by
        have hqm0 : q % p = 0 := by
          rw [← hdiv, ← Nat.mod_add_mod, ← basePDigit_def, heq,
            Nat.sub_add_cancel hp.one_le, Nat.mod_self]
        have hqp := Nat.div_add_mod q p; rw [hqm0, add_zero] at hqp
        rw [pow_succ, mul_assoc]; exact hq.trans (congrArg (p ^ k * ·) hqp.symm)⟩
    refine ⟨by omega, ?_⟩
    rw [basePDigit_def, hd ⟨q, hq⟩, ← Nat.mod_add_mod, ← basePDigit_def,
      Nat.mod_eq_of_lt (by omega : basePDigit p k n + 1 < p)]
  · rcases succ_div_eq_of_dvd (n := n) (pow_pos hp.pos i) with ⟨_, hnd⟩
    rw [basePDigit_def, basePDigit_def, hnd fun h ↦ pow_succ_padicValNat_succ_not_dvd (p := p) n
      (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hik)) h)]

private theorem basePDigit_succ_sub_zmod {p : ℕ} [Fact p.Prime] (n i : ℕ) :
    ((basePDigit p i (n + 1) : ℕ) : ZMod p) - ((basePDigit p i n : ℕ) : ZMod p) =
      if i ≤ padicValNat p (n + 1) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  rcases basePDigit_succ_carry (p := p) n with ⟨hlt, ⟨_, heq_k⟩, hgt⟩
  rcases lt_trichotomy i (padicValNat p (n + 1)) with hik | rfl | hik
  · rw [(hlt i hik).1, (hlt i hik).2, ite_eq_left_iff.mpr (by omega),
      Nat.cast_zero, Nat.cast_sub hp.one_le, ZMod.natCast_self]; ring
  · rw [heq_k, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; push_cast; ring
  · rw [hgt i hik, sub_self, ite_eq_right_iff.mpr (by omega)]

/-- **Asynchronous Polynomial Carry**: for prime $p$, $0 < r$, and $n \in \mathbb{N}$,
$\Delta_n = X_{n+1} - X_n = \sum_{i=0}^{\min(v_p(n+1),\, r - 1)} x^i$. -/
theorem polyDifferential_eq_carryPoly {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    {r : ℕ} (hr_pos : 0 < r) (n : ℕ) :
    polyDifferential p I r n = carryPoly p I (min (padicValNat p (n + 1)) (r - 1)) := by
  rw [polyDifferential_def, polyEncode_def, polyEncode_def, ← Finset.sum_sub_distrib,
    ← sum_fin_ite_le_eq_carryPoly p I (by omega : min (padicValNat p (n + 1)) (r - 1) < r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_mul, ← map_sub, basePDigit_succ_sub_zmod]
  congr 2; have := i.isLt; split_ifs <;> first | rfl | omega

/-- When $v_p(n + 1) < r$, $\Delta_n = \sum_{i=0}^{v_p(n+1)} x^i$. -/
theorem polyDifferential_eq_carryPoly_of_lt {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    {r n : ℕ} (hk : padicValNat p (n + 1) < r) :
    polyDifferential p I r n = carryPoly p I (padicValNat p (n + 1)) := by
  rw [polyDifferential_eq_carryPoly I (by omega) n, min_eq_left (by omega)]

/-- Every differential $\Delta_n$ belongs to $\{\sum_{i=0}^k x^i \mid 0 \leq k < r\}$. -/
theorem polyDifferential_mem_carrySet {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    {r : ℕ} (hr_pos : 0 < r) (n : ℕ) :
    polyDifferential p I r n ∈
      @Finset.image _ _ (Classical.decEq _) (carryPoly p I) (Finset.range r) := by
  classical
  exact Finset.mem_image.mpr ⟨min (padicValNat p (n + 1)) (r - 1),
    Finset.mem_range.mpr (by omega), (polyDifferential_eq_carryPoly I hr_pos n).symm⟩

private theorem carryPoly_attained {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) {r k : ℕ}
    (hk : k < r) : polyDifferential p I r (p ^ k - 1) = carryPoly p I k := by
  have hp : p.Prime := Fact.out
  rw [polyDifferential_eq_carryPoly I (by omega) _,
    Nat.sub_add_cancel (Nat.one_le_pow k p hp.pos), Nat.padicValNat_def,
    multiplicity_base_pow hp.one_lt k, min_eq_left (by omega)]

/-- When $I$ is irreducible of degree $r$, all $r$ carry polynomials are pairwise distinct. -/
theorem card_carryFinset_eq {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) :
    (@Finset.image _ _ (Classical.decEq _) (carryPoly p I) (Finset.range r)).card = r := by
  classical
  have hne : ∀ {a b}, a < b → b < r → carryPoly p I a ≠ carryPoly p I b :=
      fun {a b} hab hbr h ↦ by
    have hc := congrArg (fun A ↦ extCoeff hI hr A ⟨b, hbr⟩) h
    rw [extCoeff_carryPoly hI hr (lt_trans hab hbr), extCoeff_carryPoly hI hr hbr] at hc
    simp [not_le_of_gt hab] at hc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact absurd heq (hne h hk₂)
  · rfl
  · exact absurd heq.symm (hne h hk₁)

/-- For $r \geq 2$, the differential $\Delta_n$ equals $1$ if and only if $p \nmid (n + 1)$. -/
theorem polyDifferential_eq_one_iff {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    (hI : Irreducible I) {r : ℕ} (hr : I.natDegree = r) (hr2 : 2 ≤ r) (n : ℕ) :
    polyDifferential p I r n = 1 ↔ ¬ p ∣ n + 1 := by
  have hp : p.Prime := Fact.out; rw [polyDifferential_eq_carryPoly I (by omega) n]
  refine ⟨fun h hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have hk1 : 1 ≤ padicValNat p (n + 1) := by
      rwa [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.succ_ne_zero n),
        pow_one]
    set m := min (padicValNat p (n + 1)) (r - 1)
    have hc := congrArg (fun A ↦ extCoeff hI hr A ⟨1, by omega⟩) h
    rw [extCoeff_carryPoly hI hr (by omega : m < r), extCoeff_one hI hr] at hc
    simp [show 1 ≤ m by omega] at hc
  · have hk0 : padicValNat p (n + 1) = 0 := by
      by_contra hne; apply hndvd
      have hk1 : 1 ≤ multiplicity p (n + 1) := by rw [← Nat.padicValNat_def]; omega
      simpa only [pow_one] using
        (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.succ_ne_zero n)).mpr hk1
    simp [hk0]

/-- **Sequence Fracture**: for $r \geq 2$, $\Delta_0 = 1$ while $\Delta_{p-1} = 1 + x \neq 1$. -/
theorem polyDifferential_fracture {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (hr2 : 2 ≤ r) :
    polyDifferential p I r 0 = 1 ∧ polyDifferential p I r (p - 1) = 1 + extGen p ∧
      polyDifferential p I r 0 ≠ polyDifferential p I r (p - 1) := by
  have h0 : polyDifferential p I r 0 = 1 := by
    simpa using carryPoly_attained (p := p) I (r := r) (k := 0) (by omega)
  have hp1 : polyDifferential p I r (p - 1) = 1 + extGen p := by
    have hatt := carryPoly_attained (p := p) I (r := r) (k := 1) (by omega)
    rwa [pow_one, carryPoly_succ, carryPoly_zero, pow_one] at hatt
  refine ⟨h0, hp1, fun heq ↦ ?_⟩
  have hdvd := (polyDifferential_eq_one_iff hI hr hr2 (p - 1)).mp (heq.symm.trans h0)
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at hdvd; exact hdvd dvd_rfl

/-! ### 2. Differential Signatures and Reference Windows -/

/-- **Differential Signature**: cumulative differences $\vec{\delta}_n(t) = X_{n+t} - X_n$ for
$t \in \mathrm{Fin}\,U$. -/
noncomputable def diffSignature (p : ℕ) (I : (ZMod p)[X]) (r U n : ℕ) : Fin U → ExtField p I :=
  fun t ↦ polyEncode p I r (n + (t : ℕ)) - polyEncode p I r n
theorem diffSignature_def (p : ℕ) (I : (ZMod p)[X]) (r U n : ℕ) : diffSignature p I r U n =
    fun (t : Fin U) ↦ polyEncode p I r (n + (t : ℕ)) - polyEncode p I r n := by rfl
@[simp] theorem diffSignature_apply (p : ℕ) (I : (ZMod p)[X]) (r U n : ℕ) (t : Fin U) :
    diffSignature p I r U n t = polyEncode p I r (n + (t : ℕ)) - polyEncode p I r n := by rfl

/-- The initial entry ($t = 0$) of any differential signature is $0$. -/
theorem diffSignature_zero (p : ℕ) (I : (ZMod p)[X]) (r U n : ℕ) {t : Fin U}
    (ht : (t : ℕ) = 0) : diffSignature p I r U n t = 0 := by simp [ht]

@[simp] theorem diffSignature_add_pow (p : ℕ) (I : (ZMod p)[X]) (r U n : ℕ) :
    diffSignature p I r U (n + p ^ r) = diffSignature p I r U n := by
  funext t; rw [diffSignature_apply, diffSignature_apply,
    show n + p ^ r + (t : ℕ) = n + (t : ℕ) + p ^ r by omega,
    polyEncode_add_pow, polyEncode_add_pow]

/-- The differential signature map $n \mapsto \vec{\delta}_n$ is periodic with period $p^r$. -/
theorem diffSignature_periodic (p : ℕ) (I : (ZMod p)[X]) (r U : ℕ) :
    Function.Periodic (diffSignature p I r U) (p ^ r) := fun n ↦ diffSignature_add_pow p I r U n

/-- Whenever $U \leq p^r$, all $U$ entries of `diffSignature p I r U n` are pairwise distinct. -/
theorem diffSignature_injective_of_le {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    (hI : Irreducible I) {r U : ℕ} (hr : I.natDegree = r) (hU : U ≤ p ^ r) (n : ℕ) :
    Function.Injective (diffSignature p I r U n) := by
  intro t₁ t₂ h; simp only [diffSignature_apply, sub_left_inj] at h
  have hcancel := Nat.ModEq.add_left_cancel' n ((polyEncode_eq_iff_mod_eq hI hr _ _).mp h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le t₁.isLt hU),
    Nat.mod_eq_of_lt (lt_of_lt_of_le t₂.isLt hU)] at hcancel
  exact Fin.ext hcancel

/-- Target keystream window $W_n(t) = \mathrm{PRF}_K(X_{n+t})$ of length $U$ at counter $n$. -/
noncomputable def passiveTargetWindow (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (U n : ℕ) : Fin U → Fin 2 :=
  fun t ↦ counterKeystream p I r K (n + (t : ℕ))
@[simp] theorem passiveTargetWindow_apply (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (U n : ℕ) (t : Fin U) :
    passiveTargetWindow p I r K U n t = counterKeystream p I r K (n + (t : ℕ)) := by rfl

/-- Reference PRF window $t \mapsto \mathrm{PRF}(Z + \delta_t)$ for $\delta$ and $Z \in F$. -/
noncomputable def passiveRefWindow (F : Type*) [Field F] [Fintype F] {U : ℕ}
    (δ : Fin U → F) (Z : F) : Fin U → Fin 2 := fun t ↦ prfBit F (Z + δ t)
@[simp] theorem passiveRefWindow_apply (F : Type*) [Field F] [Fintype F] {U : ℕ}
    (δ : Fin U → F) (Z : F) (t : Fin U) : passiveRefWindow F δ Z t = prfBit F (Z + δ t) := by rfl

/-- Every target window $W_n$ coincides with the reference window for $\vec{\delta}_n$ at
$Z = X_n + K$. -/
theorem passiveTargetWindow_eq_passiveRefWindow (p : ℕ) [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (K : ExtField p I) (U n : ℕ) :
    passiveTargetWindow p I r K U n =
      passiveRefWindow (ExtField p I) (diffSignature p I r U n) (polyEncode p I r n + K) := by
  funext t; rw [passiveTargetWindow_apply, passiveRefWindow_apply, counterKeystream_def,
    legendrePRF_def, diffSignature_apply]; congr 1; ring

/-! ### 3. Signature Count Counterexample and Repaired Upper Bound -/

private theorem no_quad_factor_X4_add_X2_add_two :
    ∀ a₁ a₀ b₁ b₀ : ZMod 3,
      ¬ (a₀ * b₀ = 2 ∧ a₁ * b₀ + a₀ * b₁ = 0 ∧ a₀ + a₁ * b₁ + b₀ = 1 ∧ a₁ + b₁ = 0) := by decide

/-- The polynomial $x^4 + x^2 + 2 \in \mathbb{F}_3[x]$ has degree $4$. -/
theorem natDegree_X_pow_four_add_X_sq_add_two_zmod3 :
    (X ^ 4 + X ^ 2 + 2 : (ZMod 3)[X]).natDegree = 4 := by compute_degree!

/-- The degree-$4$ polynomial $x^4 + x^2 + 2$ is irreducible over $\mathbb{F}_3$. -/
theorem irreducible_X_pow_four_add_X_sq_add_two_zmod3 :
    Irreducible (X ^ 4 + X ^ 2 + 2 : (ZMod 3)[X]) := by
  set f : (ZMod 3)[X] := X ^ 4 + X ^ 2 + 2
  have hf_deg : f.natDegree = 4 := natDegree_X_pow_four_add_X_sq_add_two_zmod3
  have hf_mon : f.Monic := by rw [Monic, leadingCoeff, hf_deg]; dsimp [f]; simp
  rw [hf_mon.irreducible_iff_natDegree']
  refine ⟨fun h1 ↦ by rw [h1, natDegree_one] at hf_deg; omega, fun g h hg hh hmul hmem ↦ ?_⟩
  rw [hf_deg, Finset.mem_Ioc] at hmem
  have := natDegree_mul hg.ne_zero hh.ne_zero; rw [hmul, hf_deg] at this
  rcases (show h.natDegree = 1 ∨ (g.natDegree = 2 ∧ h.natDegree = 2) by omega) with
    hh1 | ⟨hg2, hh2⟩
  · have hh_eq : h = X + C (h.coeff 0) := by
      ext n; rcases n with _ | _ | n <;>
        simp [coeff_eq_zero_of_natDegree_lt, hh1, ← hh1 ▸ hh.coeff_natDegree]
    have hr : eval (-h.coeff 0) f = 0 := by
      rw [← hmul, eval_mul]; nth_rw 3 [hh_eq]; rw [eval_add, eval_X, eval_C, neg_add_cancel,
        mul_zero]
    dsimp [f] at hr; simp only [eval_add, eval_pow, eval_X, eval_ofNat] at hr
    generalize -h.coeff 0 = r0 at hr; fin_cases r0 <;> revert hr <;> decide
  · have hq : ∀ {q : (ZMod 3)[X]}, q.Monic → q.natDegree = 2 →
        q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := fun {q} hqm hq2 ↦ by
      ext n; rcases n with _ | _ | _ | n <;>
        simp [coeff_eq_zero_of_natDegree_lt, hq2, ← hq2 ▸ hqm.coeff_natDegree]
    have hprod : X ^ 4 + C (g.coeff 1 + h.coeff 1) * X ^ 3 +
        C (g.coeff 0 + g.coeff 1 * h.coeff 1 + h.coeff 0) * X ^ 2 +
        C (g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1) * X +
        C (g.coeff 0 * h.coeff 0) = f := by
      calc _ = (X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0)) *
              (X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0)) := by simp only [C_add, C_mul]; ring
        _ = f := by rw [← hq hg hg2, ← hq hh hh2, hmul]
    have hc0 := congrArg (·.coeff 0) hprod; have hc1 := congrArg (·.coeff 1) hprod
    have hc2 := congrArg (·.coeff 2) hprod; have hc3 := congrArg (·.coeff 3) hprod
    dsimp [f] at hc0 hc1 hc2 hc3
    simp only [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, mul_ite, mul_one,
      mul_zero] at hc0 hc1 hc2 hc3; norm_num at hc0 hc1 hc2 hc3
    exact no_quad_factor_X4_add_X2_add_two _ _ _ _ ⟨hc0, hc1, hc2, hc3⟩

/-- Scoped `Fact` witness that $x^4 + x^2 + 2$ is irreducible over $\mathbb{F}_3$. -/
scoped instance instFactIrreducibleX4AddX2AddTwoZMod3 :
    Fact (Irreducible (X ^ 4 + X ^ 2 + 2 : (ZMod 3)[X])) :=
  ⟨irreducible_X_pow_four_add_X_sq_add_two_zmod3⟩

private def sigCoordF81 (n : ℕ) : Fin 9 → Fin 4 → ZMod 3 :=
  fun t i ↦ ((((n + (t : ℕ)) / 3 ^ (i : ℕ)) % 3 : ℕ) : ZMod 3) -
    (((n / 3 ^ (i : ℕ)) % 3 : ℕ) : ZMod 3)
private theorem card_sigCoordF81_Icc :
    ((Finset.Icc 1 (36 - 9 + 1)).image sigCoordF81).card = 17 := by decide

/-- Counterexample to the $p^{\lceil \log_p U \rceil}$ differential-signature bound: over
$\mathbb{F}_{81} = \mathbb{F}_3[x]/(x^4 + x^2 + 2)$ with $U = 9$ ($3^4 = 81 < 512 = 2^9$,
$3^{\lceil \log_3 9 \rceil} = 9$) and $M = 36 < 81$, $17 > 9$ distinct signatures occur. -/
theorem erratum_diffSignature_count_counterexample :
    3 ^ 4 < 2 ^ 9 ∧ 3 * 9 ≤ 36 ∧ 36 < 3 ^ 4 ∧ 3 ^ Nat.clog 3 9 = 9 ∧
      (@Finset.image _ _ (Classical.decEq _)
        (diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9) (Finset.Icc 1 (36 - 9 + 1))).card = 17 ∧
      3 ^ Nat.clog 3 9 < (@Finset.image _ _ (Classical.decEq _)
        (diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9) (Finset.Icc 1 (36 - 9 + 1))).card := by
  classical
  have hclog : 3 ^ Nat.clog 3 9 = 9 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.clog_pow 3 2 (by decide)]
  let proj : (Fin 9 → ExtField 3 (X ^ 4 + X ^ 2 + 2)) → (Fin 9 → Fin 4 → ZMod 3) :=
    fun δ t i ↦ extCoeff irreducible_X_pow_four_add_X_sq_add_two_zmod3
      natDegree_X_pow_four_add_X_sq_add_two_zmod3 (δ t) i
  have hcomp : proj ∘ diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9 = sigCoordF81 := by
    funext n t i; simp only [Function.comp_apply, proj, diffSignature_apply, extCoeff_sub,
      extCoeff_polyEncode, basePDigit_def, sigCoordF81]
  have hinj : Function.Injective proj := fun δ₁ δ₂ h ↦ funext fun t ↦
    extField_ext_coeff irreducible_X_pow_four_add_X_sq_add_two_zmod3
      natDegree_X_pow_four_add_X_sq_add_two_zmod3 fun i ↦ congrFun (congrFun h t) i
  have hcard : (@Finset.image _ _ (Classical.decEq _)
      (diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9) (Finset.Icc 1 (36 - 9 + 1))).card = 17 := by
    rw [← Finset.card_image_of_injective _ hinj]
    have himg : ((@Finset.image _ _ (Classical.decEq _)
        (diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9) (Finset.Icc 1 (36 - 9 + 1))).image proj) =
        (Finset.Icc 1 (36 - 9 + 1)).image (proj ∘ diffSignature 3 (X ^ 4 + X ^ 2 + 2) 4 9) := by
      convert Finset.image_image
    rw [himg, hcomp, card_sigCoordF81_Icc]
  exact ⟨by decide, by decide, by decide, hclog, hcard, by omega⟩

private theorem diffSignature_eq_of_digit_sub_eq {p : ℕ} (I : (ZMod p)[X]) {r U n₁ n₂ : ℕ}
    (h : ∀ (t : Fin U) (i : Fin r),
      (((basePDigit p (i : ℕ) (n₁ + (t : ℕ)) : ℕ) : ZMod p) -
        ((basePDigit p (i : ℕ) n₁ : ℕ) : ZMod p)) =
      (((basePDigit p (i : ℕ) (n₂ + (t : ℕ)) : ℕ) : ZMod p) -
        ((basePDigit p (i : ℕ) n₂ : ℕ) : ZMod p))) :
    diffSignature p I r U n₁ = diffSignature p I r U n₂ := by
  funext t; rw [diffSignature_apply, diffSignature_apply, polyEncode_def, polyEncode_def,
    polyEncode_def, polyEncode_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, ← sub_mul, ← map_sub, ← map_sub, h t i]

private def diffSigKey (p r U k n : ℕ) : ℕ × ℕ :=
  (n % p ^ k,
    if p ^ k - U < n % p ^ k then min (padicValNat p (n / p ^ k + 1)) (r - (k + 1)) else 0)

private theorem basePDigit_add_eq (p k j m : ℕ) :
    basePDigit p (k + j) m = basePDigit p j (m / p ^ k) := by
  rw [basePDigit_def, basePDigit_def, pow_add, Nat.div_div_eq_div_mul]

private theorem diffSignature_eq_of_diffSigKey_eq {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    {r U k : ℕ} (hk_lt : k < r) (hU : U ≤ p ^ k) {n₁ n₂ : ℕ}
    (hkey : diffSigKey p r U k n₁ = diffSigKey p r U k n₂) :
    diffSignature p I r U n₁ = diffSignature p I r U n₂ := by
  have hp : p.Prime := Fact.out; have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hr₀ : n₁ % p ^ k = n₂ % p ^ k := congrArg Prod.fst hkey
  have hv := congrArg Prod.snd hkey; dsimp [diffSigKey] at hv
  refine diffSignature_eq_of_digit_sub_eq I fun t i ↦ ?_
  by_cases hi : (i : ℕ) < k
  · rw [← basePDigit_mod_pow hi (n₁ + (t : ℕ)), ← basePDigit_mod_pow hi n₁,
      ← basePDigit_mod_pow hi (n₂ + (t : ℕ)), ← basePDigit_mod_pow hi n₂,
      ← Nat.mod_add_mod n₁, hr₀, Nat.mod_add_mod]
  · push Not at hi; set j := (i : ℕ) - k
    rw [show (i : ℕ) = k + j by omega,
      basePDigit_add_eq, basePDigit_add_eq, basePDigit_add_eq, basePDigit_add_eq]
    have hsplit : ∀ n : ℕ, (n + (t : ℕ)) / p ^ k =
        if n % p ^ k + (t : ℕ) < p ^ k then n / p ^ k else n / p ^ k + 1 := fun n ↦ by
      rw [show n + (t : ℕ) = p ^ k * (n / p ^ k) + (n % p ^ k + (t : ℕ)) by
        have := Nat.div_add_mod n (p ^ k); omega, Nat.mul_add_div hpk_pos]
      split_ifs with hlt
      · rw [Nat.div_eq_of_lt hlt, add_zero]
      · have hlt2 : n % p ^ k + (t : ℕ) - p ^ k < p ^ k := by
          have := Nat.mod_lt n hpk_pos; have := t.isLt; omega
        rw [show n % p ^ k + (t : ℕ) = p ^ k * 1 + (n % p ^ k + (t : ℕ) - p ^ k) by omega,
          Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt hlt2, add_zero]
    rw [hsplit n₁, hsplit n₂, hr₀]; split_ifs with hlt
    · simp
    · have hcond : p ^ k - U < n₂ % p ^ k := by have := t.isLt; omega
      rw [hr₀, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hv
      rw [basePDigit_succ_sub_zmod, basePDigit_succ_sub_zmod]
      have : j ≤ r - (k + 1) := by have := i.isLt; omega
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- **Repaired Differential-Signature Upper Bound**: for $1 \leq U \leq p^k$, the number of
distinct differential signatures over $\{0, \dots, p^r - 1\}$ is at most
$p^k + (U - 1)(r - (k + 1)) \leq p^k + (U - 1)(r - k)$. -/
theorem card_diffSignatures_le {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) {r U k : ℕ}
    (hU1 : 1 ≤ U) (hUk : U ≤ p ^ k) :
    (@Finset.image _ _ (Classical.decEq _)
        (diffSignature p I r U) (Finset.range (p ^ r))).card ≤
        p ^ k + (U - 1) * (r - (k + 1)) ∧
      (@Finset.image _ _ (Classical.decEq _)
          (diffSignature p I r U) (Finset.range (p ^ r))).card ≤
        p ^ k + (U - 1) * (r - k) := by
  classical
  have hp : p.Prime := Fact.out; set S := Finset.range (p ^ r)
  suffices hsharp : (@Finset.image _ _ (Classical.decEq _)
      (diffSignature p I r U) S).card ≤ p ^ k + (U - 1) * (r - (k + 1)) by
    exact ⟨hsharp, hsharp.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)⟩
  by_cases hkr : k < r
  · have hfib : (@Finset.image _ _ (Classical.decEq _)
        (diffSignature p I r U) S).card ≤ (S.image (diffSigKey p r U k)).card := by
      refine Finset.card_le_card_of_surjOn
        (fun kv ↦ if h : ∃ n ∈ S, diffSigKey p r U k n = kv then
            diffSignature p I r U h.choose else fun _ ↦ 0) fun δ hδ ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_image] at hδ; rcases hδ with ⟨n, hnS, rfl⟩
      have hex : ∃ m ∈ S, diffSigKey p r U k m = diffSigKey p r U k n := ⟨n, hnS, rfl⟩
      exact ⟨diffSigKey p r U k n, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hnS),
        (dite_eq_left_iff.mpr fun h ↦ absurd hex h).trans
          (diffSignature_eq_of_diffSigKey_eq I hkr hUk hex.choose_spec.2)⟩
    let K₁ : Finset (ℕ × ℕ) := (Finset.range (p ^ k + 1 - U)).image (fun a ↦ (a, 0))
    let K₂ : Finset (ℕ × ℕ) := Finset.Ico (p ^ k + 1 - U) (p ^ k) ×ˢ Finset.range (r - k)
    have hsub : S.image (diffSigKey p r U k) ⊆ K₁ ∪ K₂ := fun kv hkv ↦ by
      rcases Finset.mem_image.mp hkv with ⟨n, _, rfl⟩
      have hmod_lt : n % p ^ k < p ^ k := Nat.mod_lt n (pow_pos hp.pos k)
      by_cases hcond : p ^ k - U < n % p ^ k
      · rw [diffSigKey, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, hmod_lt⟩, Finset.mem_range.mpr (by omega)⟩)
      · rw [diffSigKey, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨n % p ^ k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hK₁ : K₁.card ≤ p ^ k + 1 - U := Finset.card_image_le.trans (by simp)
    have hK₂ : K₂.card = (U - 1) * (r - k) := by
      rw [Finset.card_product, Nat.card_Ico, Finset.card_range]; congr 1; omega
    have hsum : (p ^ k + 1 - U) + (U - 1) * (r - k) = p ^ k + (U - 1) * (r - (k + 1)) := by
      rw [show r - k = (r - (k + 1)) + 1 by omega, mul_add, mul_one]; omega
    exact hfib.trans ((Finset.card_le_card hsub).trans ((Finset.card_union_le K₁ K₂).trans
      ((Nat.add_le_add hK₁ (le_of_eq hK₂)).trans (le_of_eq hsum))))
  · have hle : (@Finset.image _ _ (Classical.decEq _) (diffSignature p I r U) S).card ≤
        S.card := by convert Finset.card_image_le (s := S) (f := diffSignature p I r U)
    exact hle.trans ((Finset.card_range _).le.trans
      ((Nat.pow_le_pow_right hp.pos (by omega)).trans (Nat.le_add_right _ _)))

/-! ### 4. Passive Key Recovery in Expected $\mathcal{O}(U \cdot p^r / M)$ Operations -/

/-- **Carry-Free Sub-Block Invariance**: whenever $n \bmod p^{m+1} + U \leq p^{m+1}$, no carry
crosses $p^{m+1}$ in the $U$-step window, so $\vec{\delta}_n$ depends only on $n \bmod p^m$. -/
theorem diffSignature_mod_pow_of_no_carry {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    {r U m n : ℕ} (hnc : n % p ^ (m + 1) + U ≤ p ^ (m + 1)) :
    diffSignature p I r U n = diffSignature p I r U (n % p ^ m) := by
  have hp : p.Prime := Fact.out
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hpm1_pos : 0 < p ^ (m + 1) := pow_pos hp.pos (m + 1)
  set s := n % p ^ (m + 1); set r₀ := n % p ^ m
  have hs_mod : s % p ^ m = r₀ := Nat.mod_mod_of_dvd n ⟨p, pow_succ p m⟩
  have hr₀_le_s : r₀ ≤ s := hs_mod ▸ Nat.mod_le s (p ^ m)
  refine diffSignature_eq_of_digit_sub_eq I fun t i ↦ ?_
  have hst_lt : s + (t : ℕ) < p ^ (m + 1) := by have := t.isLt; omega
  rcases lt_trichotomy (i : ℕ) m with hlt | heq | hgt
  · rw [← basePDigit_mod_pow hlt (n + (t : ℕ)), ← basePDigit_mod_pow hlt n,
      ← basePDigit_mod_pow hlt (r₀ + (t : ℕ)), ← basePDigit_mod_pow hlt r₀,
      ← Nat.mod_add_mod n (p ^ m) (t : ℕ), Nat.mod_eq_of_lt (Nat.mod_lt n hpm_pos)]
  · rw [heq, ← basePDigit_mod_pow (Nat.lt_succ_self m) (n + (t : ℕ)),
      ← basePDigit_mod_pow (Nat.lt_succ_self m) n, ← Nat.mod_add_mod n (p ^ (m + 1)),
      Nat.mod_eq_of_lt hst_lt, basePDigit_def, basePDigit_def, basePDigit_def, basePDigit_def,
      Nat.div_eq_of_lt (Nat.mod_lt n hpm_pos), ZMod.natCast_mod, ZMod.natCast_mod,
      ZMod.natCast_mod, ZMod.natCast_mod]
    have hs := Nat.div_add_mod s (p ^ m); rw [hs_mod] at hs
    rw [show s + (t : ℕ) = p ^ m * (s / p ^ m) + (r₀ + (t : ℕ)) by omega,
      Nat.mul_add_div hpm_pos]; push_cast; ring
  · have := Nat.div_add_mod n (p ^ (m + 1))
    rw [show (i : ℕ) = (m + 1) + ((i : ℕ) - (m + 1)) by omega,
      basePDigit_add_eq, basePDigit_add_eq, basePDigit_add_eq, basePDigit_add_eq,
      show n + (t : ℕ) = p ^ (m + 1) * (n / p ^ (m + 1)) + (s + (t : ℕ)) by omega,
      Nat.mul_add_div hpm1_pos, Nat.div_eq_of_lt hst_lt, add_zero,
      Nat.div_eq_of_lt (by omega : r₀ + (t : ℕ) < p ^ (m + 1)),
      Nat.div_eq_of_lt (by omega : r₀ < p ^ (m + 1)), sub_self, sub_self]

private theorem card_good_windows_ge {U P W : ℕ} (hU : 0 < U) (hP : 2 * U ≤ P) :
    W ≤ 2 * ((Finset.Icc 1 W).filter (fun n ↦ n % P + U ≤ P)).card := by
  set good := (Finset.Icc 1 W).filter (fun n ↦ n % P + U ≤ P)
  set bad := Finset.Icc 1 W \ good
  have hpart : bad.card + good.card = W :=
    (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.Icc 1 W))).trans (by simp)
  have hsub : bad.image (· - U) ⊆ good := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rcases Finset.mem_sdiff.mp hn with ⟨hb, hng⟩
    have : ¬ (n % P + U ≤ P) := fun h ↦ hng (Finset.mem_filter.mpr ⟨hb, h⟩)
    rcases Finset.mem_Icc.mp hb with ⟨_, _⟩
    have := Nat.mod_lt n (by omega : 0 < P); have := Nat.mod_le n P; have := Nat.div_add_mod n P
    have hmod : (n - U) % P = n % P - U := by
      rw [show n - U = P * (n / P) + (n % P - U) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : n % P - U < P)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn (· - U) (bad : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rcases Finset.mem_sdiff.mp hn₁ with ⟨hb₁, hng₁⟩
    rcases Finset.mem_sdiff.mp hn₂ with ⟨hb₂, hng₂⟩
    have : ¬ (n₁ % P + U ≤ P) := fun h ↦ hng₁ (Finset.mem_filter.mpr ⟨hb₁, h⟩)
    have : ¬ (n₂ % P + U ≤ P) := fun h ↦ hng₂ (Finset.mem_filter.mpr ⟨hb₂, h⟩)
    have := Nat.mod_le n₁ P; have := Nat.mod_le n₂ P; dsimp only at heq; omega
  have : bad.card ≤ good.card := (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub
  omega

/-- Equivalence class (bucket) of valid $U$-step window start indices $n \in \{1, \dots, M\}$
with $0 < U$, $n + U - 1 \leq M$, and differential signature $\delta$. -/
noncomputable def passiveBucket (p : ℕ) (I : (ZMod p)[X]) (r U M : ℕ)
    (δ : Fin U → ExtField p I) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 M).filter (fun n ↦ 0 < U ∧ n + U ≤ M + 1 ∧ diffSignature p I r U n = δ)

@[simp] theorem mem_passiveBucket (p : ℕ) (I : (ZMod p)[X]) (r U M : ℕ)
    (δ : Fin U → ExtField p I) (n : ℕ) :
    n ∈ passiveBucket p I r U M δ ↔
      n ∈ Finset.Icc 1 M ∧ 0 < U ∧ n + U ≤ M + 1 ∧ diffSignature p I r U n = δ := by
  classical
  unfold passiveBucket
  rw [Finset.mem_filter]

/-- **Maximal Differential-Signature Bucket Bound**: for $0 < U$ and $3U \leq M$, there exists an
observed differential signature $\vec{\delta}_{\max}$ whose equivalence class in
$\{1, \dots, M - U + 1\}$ has cardinality at least $M / (6U)$. -/
theorem exists_max_passiveBucket {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) (r : ℕ)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) :
    ∃ δ_max ∈ @Finset.image _ _ (Classical.decEq _)
        (diffSignature p I r U) (Finset.Icc 1 (M - U + 1)),
      M ≤ 6 * U * (passiveBucket p I r U M δ_max).card := by
  classical
  have hp : p.Prime := Fact.out
  have ⟨m, hB_lt, hP_ge⟩ : ∃ m : ℕ, p ^ m < 2 * U ∧ 2 * U ≤ p ^ (m + 1) := by
    set k := Nat.log p U
    have hpk : p ^ k ≤ U := Nat.pow_log_le_self p (by omega : U ≠ 0)
    have hUk : U < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp.one_lt U
    by_cases h2U : 2 * U ≤ p ^ (k + 1)
    · exact ⟨k, by omega, h2U⟩
    · exact ⟨k + 1, by omega, by rw [pow_succ p (k + 1)]; have := hp.two_le; nlinarith⟩
  set B := p ^ m; set P := p ^ (m + 1); set W := M - U + 1
  set good := (Finset.Icc 1 W).filter (fun n ↦ n % P + U ≤ P)
  have hW_le : W ≤ 2 * good.card := card_good_windows_ge hU hP_ge
  set Imgs := @Finset.image _ _ (Classical.decEq _) (diffSignature p I r U) good
  obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  obtain ⟨δ_max, hδ_mem, hδ_max⟩ :=
    Imgs.exists_max_image (fun δ ↦ (good.filter (fun n ↦ diffSignature p I r U n = δ)).card)
      ⟨diffSignature p I r U n₀, by convert Finset.mem_image_of_mem (diffSignature p I r U) hn₀⟩
  have hsubB : Imgs ⊆ @Finset.image _ _ (Classical.decEq _)
      (diffSignature p I r U) (Finset.range B) := fun δ hδ ↦ by
    have hδ' : δ ∈ good.image (diffSignature p I r U) := by convert hδ
    rcases Finset.mem_image.mp hδ' with ⟨n, hn, rfl⟩
    convert Finset.mem_image.mpr ⟨n % B, Finset.mem_range.mpr (Nat.mod_lt n (pow_pos hp.pos m)),
      (diffSignature_mod_pow_of_no_carry I (Finset.mem_filter.mp hn).2).symm⟩
  have hcardB : (@Finset.image _ _ (Classical.decEq _)
      (diffSignature p I r U) (Finset.range B)).card ≤ B := by
    convert (Finset.card_image_le (s := Finset.range B) (f := diffSignature p I r U)).trans
      (Finset.card_range B).le
  have hImgs_card : Imgs.card ≤ B := (Finset.card_le_card hsubB).trans hcardB
  have hsum_good : good.card ≤
      Imgs.card * (good.filter (fun n ↦ diffSignature p I r U n = δ_max)).card := by
    have hsum : good.card =
        ∑ δ ∈ Imgs, (good.filter (fun n ↦ diffSignature p I r U n = δ)).card := by
      convert Finset.card_eq_sum_card_image (diffSignature p I r U) good
    rw [hsum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun δ hδ ↦ hδ_max δ hδ
  have hbucket_le : (good.filter (fun n ↦ diffSignature p I r U n = δ_max)).card ≤
      (passiveBucket p I r U M δ_max).card := by
    refine Finset.card_le_card fun n hn ↦ (mem_passiveBucket p I r U M δ_max n).mpr ?_
    have hn1 := Finset.mem_filter.mp hn
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn1.1).1
    exact ⟨Finset.mem_Icc.mpr ⟨hIcc.1, by omega⟩, hU, by omega, hn1.2⟩
  have hgood_le : good.card ≤ 2 * U * (passiveBucket p I r U M δ_max).card :=
    hsum_good.trans ((Nat.mul_le_mul hImgs_card hbucket_le).trans
      (Nat.mul_le_mul_right _ (le_of_lt hB_lt)))
  have hδ_mem' : δ_max ∈ good.image (diffSignature p I r U) := by convert hδ_mem
  refine ⟨δ_max, ?_, ?_⟩
  · convert Finset.image_subset_image (Finset.filter_subset _ _) hδ_mem'
  have : 6 * U * (passiveBucket p I r U M δ_max).card =
      3 * (2 * U * (passiveBucket p I r U M δ_max).card) := by ring
  omega

/-- Key recovery map $K = Z - X_n \in \mathbb{F}_{p^r}$ upon collision at counter $n$. -/
noncomputable def passiveKeyRecover (p : ℕ) (I : (ZMod p)[X]) (r : ℕ)
    (Z : ExtField p I) (n : ℕ) : ExtField p I := Z - polyEncode p I r n
theorem passiveKeyRecover_def (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) (Z : ExtField p I) (n : ℕ) :
    passiveKeyRecover p I r Z n = Z - polyEncode p I r n := by rfl
@[simp] theorem passiveKeyRecover_add_key (p : ℕ) (I : (ZMod p)[X]) (r : ℕ)
    (K : ExtField p I) (n : ℕ) : passiveKeyRecover p I r (polyEncode p I r n + K) n = K := by
  rw [passiveKeyRecover_def, add_sub_cancel_left]

/-- **Deterministic Unicity Collision Recovery**: when the $U$-bit reference window at
$(\vec{\delta}_n, Z)$ matches $W_n$ and `passiveRefWindow` at $\vec{\delta}_n$ uniquely identifies
$Z$ among all $Z' \in \mathbb{F}_{p^r}$, `passiveKeyRecover p I r Z n = K`. -/
theorem passiveKeyRecovery_collision {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r U n : ℕ} {K Z : ExtField p I}
    (hcoll : passiveRefWindow (ExtField p I) (diffSignature p I r U n) Z =
      passiveTargetWindow p I r K U n)
    (hunicity : ∀ Z' : ExtField p I,
      passiveRefWindow (ExtField p I) (diffSignature p I r U n) Z' =
        passiveRefWindow (ExtField p I) (diffSignature p I r U n) Z → Z' = Z) :
    passiveKeyRecover p I r Z n = K := by
  have hZ : polyEncode p I r n + K = Z :=
    hunicity (polyEncode p I r n + K)
      ((passiveTargetWindow_eq_passiveRefWindow p I r K U n).symm.trans hcoll.symm)
  rw [← hZ, passiveKeyRecover_add_key]

/-- Hitting set of reference scalars $\{X_n + K \mid n \in \mathrm{passiveBucket}(\delta)\}
\subseteq \mathbb{F}_{p^r}$ producing a true collision in the bucket for signature $\delta$. -/
noncomputable def passiveHitSet (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) (K : ExtField p I)
    (U M : ℕ) (δ : Fin U → ExtField p I) : Finset (ExtField p I) := by
  classical
  exact (passiveBucket p I r U M δ).image (fun n ↦ polyEncode p I r n + K)

@[simp] theorem mem_passiveHitSet (p : ℕ) (I : (ZMod p)[X]) (r : ℕ) (K : ExtField p I)
    (U M : ℕ) (δ : Fin U → ExtField p I) (Z : ExtField p I) :
    Z ∈ passiveHitSet p I r K U M δ ↔
      ∃ n ∈ passiveBucket p I r U M δ, polyEncode p I r n + K = Z := by
  classical
  unfold passiveHitSet
  rw [Finset.mem_image]

/-- Every scalar $Z \in \mathrm{passiveHitSet}(\delta)$ collides with an observed target window
in `passiveBucket`, satisfies valid window bounds $1 \le n$ and $n + U - 1 \le M$, and recovers
the exact key $K$. -/
theorem passiveHitSet_sound {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X]) [Fact (Irreducible I)]
    {r U M : ℕ} (hU : 0 < U) (hUM : U ≤ M) {K Z : ExtField p I} {δ : Fin U → ExtField p I}
    (hZ : Z ∈ passiveHitSet p I r K U M δ) :
    ∃ n ∈ passiveBucket p I r U M δ,
      1 ≤ n ∧ n + U - 1 ≤ M ∧
      passiveRefWindow (ExtField p I) δ Z = passiveTargetWindow p I r K U n ∧
      passiveKeyRecover p I r Z n = K := by
  rcases (mem_passiveHitSet p I r K U M δ Z).mp hZ with ⟨n, hn, rfl⟩
  have hmem := (mem_passiveBucket p I r U M δ n).mp hn
  have hle : n ≤ M - U + 1 := by
    have hle' : n ≤ M + 1 - U := Nat.le_sub_of_add_le hmem.2.2.1
    rwa [Nat.sub_add_comm hUM] at hle'
  have hbound : n + U - 1 ≤ M := by
    calc n + U - 1 = n + (U - 1) := Nat.add_sub_assoc hU n
      _ ≤ (M - U + 1) + (U - 1) := Nat.add_le_add_right hle _
      _ = M - U + (1 + (U - 1)) := Nat.add_assoc _ _ _
      _ = M - U + U := by rw [Nat.add_sub_cancel' hU]
      _ = M := Nat.sub_add_cancel hUM
  refine ⟨n, hn, (Finset.mem_Icc.mp hmem.1).1, hbound, ?_, passiveKeyRecover_add_key p I r K n⟩
  rw [← hmem.2.2.2, passiveTargetWindow_eq_passiveRefWindow]

/-- When $0 < U$ and $M \leq p^r$, `passiveHitSet` has the same cardinality as `passiveBucket`. -/
theorem card_passiveHitSet_eq {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]} (hI : Irreducible I)
    {r : ℕ} (hr : I.natDegree = r) (K : ExtField p I) {U M : ℕ} (hU : 0 < U) (hM : M ≤ p ^ r)
    (δ : Fin U → ExtField p I) :
    (passiveHitSet p I r K U M δ).card = (passiveBucket p I r U M δ).card := by
  classical
  have hpr1 : 1 ≤ p ^ r := Nat.one_le_pow r p (Fact.out : p.Prime).pos
  unfold passiveHitSet
  rw [Finset.card_image_of_injOn]
  intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_coe, mem_passiveBucket] at hn₁ hn₂
  rw [add_left_inj, polyEncode_eq_iff_mod_eq hI hr] at heq
  have hle₁ : n₁ ≤ M := Nat.le_of_add_le_add_right ((Nat.add_le_add_left hU n₁).trans hn₁.2.2.1)
  have hle₂ : n₂ ≤ M := Nat.le_of_add_le_add_right ((Nat.add_le_add_left hU n₂).trans hn₂.2.2.1)
  have hn1_pos : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁.1).1
  have hn2_pos : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂.1).1
  rcases eq_or_lt_of_le (hle₁.trans hM) with rfl | hlt₁ <;>
    rcases eq_or_lt_of_le (hle₂.trans hM) with rfl | hlt₂
  · rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at heq; omega
  · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_self] at heq; omega
  · rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at heq

/-- **Passive Key Recovery**: for $0 < U$, $3U \leq M$, and $M \leq p^r$, there exists an observed
differential signature $\vec{\delta}_{\max}$ whose true-collision scalar set
$S = \mathrm{passiveHitSet}(\vec{\delta}_{\max}) \subseteq \mathbb{F}_{p^r}$ satisfies
$|S| \geq M / (6U)$, so uniform random reference queries hit $S$ in expected
$\sum_{k=0}^\infty (1 - |S|/p^r)^k = p^r / |S| \leq 6 U p^r / M$ trials. -/
theorem passiveKeyRecovery_expected_operations {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) (K : ExtField p I)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r) :
    ∃ δ_max ∈ @Finset.image _ _ (Classical.decEq _)
        (diffSignature p I r U) (Finset.Icc 1 (M - U + 1)),
      let S := passiveHitSet p I r K U M δ_max
      (S.card : ℝ) ≥ (M : ℝ) / (6 * (U : ℝ)) ∧
        Summable (fun k : ℕ ↦ (1 - (S.card : ℝ) / (p ^ r : ℝ)) ^ k) ∧
        (∑' k : ℕ, (1 - (S.card : ℝ) / (p ^ r : ℝ)) ^ k = (p ^ r : ℝ) / (S.card : ℝ)) ∧
        (∑' k : ℕ, (1 - (S.card : ℝ) / (p ^ r : ℝ)) ^ k ≤
          6 * (U : ℝ) * (p ^ r : ℝ) / (M : ℝ)) := by
  obtain ⟨δ_max, hδ_mem, hbucket⟩ := exists_max_passiveBucket I r hU hUM
  refine ⟨δ_max, hδ_mem, ?_⟩
  set S := passiveHitSet p I r K U M δ_max
  rw [← card_passiveHitSet_eq Fact.out hr K hU hM δ_max] at hbucket
  have hM_pos : 0 < M := by omega
  have hS_pos_nat : 0 < S.card := by
    by_contra h0; rw [show S.card = 0 by omega, mul_zero] at hbucket; omega
  have hS_le_nat : S.card ≤ p ^ r := by
    simpa [card_extField Fact.out hr] using Finset.card_le_univ S
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hpr_pos : (0 : ℝ) < (p ^ r : ℝ) := by exact_mod_cast (lt_of_lt_of_le hM_pos hM)
  have hbucket_r : (M : ℝ) ≤ 6 * (U : ℝ) * (S.card : ℝ) := by exact_mod_cast hbucket
  have hlb : (S.card : ℝ) ≥ (M : ℝ) / (6 * (U : ℝ)) := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 ≤ 1 - (S.card : ℝ) / (p ^ r : ℝ) :=
    sub_nonneg.mpr ((div_le_one hpr_pos).mpr (by exact_mod_cast hS_le_nat))
  have hq1 : 1 - (S.card : ℝ) / (p ^ r : ℝ) < 1 := sub_lt_self 1 (div_pos hS_pos hpr_pos)
  have htsum : ∑' k : ℕ, (1 - (S.card : ℝ) / (p ^ r : ℝ)) ^ k = (p ^ r : ℝ) / (S.card : ℝ) := by
    rw [tsum_geometric_of_lt_one hq0 hq1, sub_sub_cancel, inv_div]
  have hub : (p ^ r : ℝ) / (S.card : ℝ) ≤ 6 * (U : ℝ) * (p ^ r : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ hS_pos hM_pos_r]; nlinarith
  exact ⟨hlb, summable_geometric_of_lt_one hq0 hq1, htsum, htsum ▸ hub⟩

/-! ### 5. Non-Degenerate Witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ -/

private lemma zmod3_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma zmod3_eq_one {a : ZMod 3} (h0 : a ≠ 0) (h1 : a + 1 ≠ 0) : a = 1 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · contradiction
  · rfl
  · exfalso; exact h1 (by decide)

private lemma genLegendre_F9_linear (c₀ c₁ : ZMod 3) :
    genLegendre (ExtField 3 (X ^ 2 + 1))
      (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) c₀ +
        algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) c₁ * extGen 3) = -1 ↔
      c₀ ≠ 0 ∧ c₁ ≠ 0 := by
  have hx2 : (extGen 3 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -1 := by
    have h := extGen_aeval_eq_zero 3 (X ^ 2 + 1 : (ZMod 3)[X])
    simp only [map_add, map_pow, aeval_X, map_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hLx := genLegendre_F9_extGen
  have hLx1 := genLegendre_F9_extGen_add_one
  have hLm1 : genLegendre (ExtField 3 (X ^ 2 + 1)) (-1) = 1 := by
    have h := congrArg (genLegendre (ExtField 3 (X ^ 2 + 1))) hx2
    rwa [pow_two (extGen 3 : ExtField 3 (X ^ 2 + 1)), genLegendre_mul, hLx, mul_one, eq_comm] at h
  have hc2 : algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) 2 = -1 := by
    rw [show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
  have hnegx : genLegendre (ExtField 3 (X ^ 2 + 1)) (-(extGen 3)) = 1 := by
    rw [neg_eq_neg_one_mul, genLegendre_mul, hLm1, hLx, mul_one]
  rcases zmod3_cases c₀ with rfl | rfl | rfl <;> rcases zmod3_cases c₁ with rfl | rfl | rfl
  · simp [genLegendre_zero]
  · simp [hLx]
  · simp [hc2, hnegx]
  · simp [genLegendre_one]
  · simp [add_comm (1 : ExtField 3 (X ^ 2 + 1)) (extGen 3), hLx1]
  · have hfac : (1 : ExtField 3 (X ^ 2 + 1)) + (-1) * extGen 3 =
        (-1) * (extGen 3 * (extGen 3 + 1)) := by linear_combination hx2
    simp only [map_one, hc2, hfac, genLegendre_mul, hLm1, hLx, hLx1, mul_neg, mul_one, ne_eq,
      one_ne_zero, not_false_eq_true, true_and]
    decide
  · simp [hc2, hLm1]
  · have hfac : (-1 : ExtField 3 (X ^ 2 + 1)) + 1 * extGen 3 =
        extGen 3 * (extGen 3 + 1) := by linear_combination -hx2
    simp only [hc2, map_one, one_mul, show (-1 : ExtField 3 (X ^ 2 + 1)) + extGen 3 =
        extGen 3 * (extGen 3 + 1) by simpa only [one_mul] using hfac,
      genLegendre_mul, hLx, hLx1, mul_neg, mul_one, ne_eq]
    decide
  · have hfac : (-1 : ExtField 3 (X ^ 2 + 1)) + (-1) * extGen 3 =
        (-1) * (extGen 3 + 1) := by ring
    simp only [hc2, hfac, genLegendre_mul, hLm1, hLx1, mul_neg, mul_one, ne_eq]
    decide

private lemma prfBit_F9_eq_one_iff (A : ExtField 3 (X ^ 2 + 1)) :
    prfBit (ExtField 3 (X ^ 2 + 1)) A = 1 ↔
      extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 A ⟨0, by decide⟩ ≠ 0 ∧
        extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 A ⟨1, by decide⟩ ≠ 0 :=
  by
  have hrepr := extField_sum_repr irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 A
  rw [Fin.sum_univ_two] at hrepr
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hrepr
  conv_lhs => rw [hrepr]
  rw [prfBit_eq_one_iff]
  exact genLegendre_F9_linear _ _

/-- Keyless deterministic collision witness in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ at
counter $n = 1$, window length $U = 4 < 9$, non-prime-subfield secret key $K = x$, and distinct
reference scalar $Z = x + 1 \neq K$: `passiveRefWindow` at $\vec{\delta}_1$ matches $W_1$,
satisfies keyless unicity across all $Z' \in \mathbb{F}_9$, and recovers $K$ via
`passiveKeyRecovery_collision`. -/
theorem passiveKeyRecovery_collision_F9_witness :
    let K : ExtField 3 (X ^ 2 + 1) := extGen 3
    let Z : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    K ∉ Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) ∧
      Z ≠ K ∧
      passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z =
        passiveTargetWindow 3 (X ^ 2 + 1) 2 K 4 1 ∧
      (∀ Z' : ExtField 3 (X ^ 2 + 1),
        passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z' =
          passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z →
          Z' = Z) ∧
      passiveKeyRecover 3 (X ^ 2 + 1) 2 Z 1 = K := by
  intro K Z
  have hI := irreducible_X_sq_add_one_zmod3
  have hr := natDegree_X_sq_add_one_zmod3
  have hX := polyEncode_F9_witness
  have hX2 : polyEncode 3 (X ^ 2 + 1) 2 2 = 1 + 1 := by
    rw [polyEncode_def, Fin.sum_univ_two]
    have h2 : algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) 2 = 1 + 1 := by
      rw [show (2 : ZMod 3) = 1 + 1 by decide, map_add, map_one]
    simp [basePDigit_def, h2]
  have hZK : polyEncode 3 (X ^ 2 + 1) 2 1 + K = Z := by
    rw [hX.2.1]; dsimp [K, Z]; ring
  have hcoll : passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z =
      passiveTargetWindow 3 (X ^ 2 + 1) 2 K 4 1 := by
    rw [passiveTargetWindow_eq_passiveRefWindow, hZK]
  have hδ1 : diffSignature 3 (X ^ 2 + 1) 2 4 1 ⟨1, by decide⟩ = 1 := by
    rw [diffSignature_apply, show 1 + (⟨1, by decide⟩ : Fin 4).val = 2 by decide, hX2, hX.2.1]
    ring
  have hδ3 : diffSignature 3 (X ^ 2 + 1) 2 4 1 ⟨3, by decide⟩ = extGen 3 := by
    rw [diffSignature_apply, show 1 + (⟨3, by decide⟩ : Fin 4).val = 4 by decide,
      hX.2.2.2.1, hX.2.1]
    ring
  have hZc0 : extCoeff hI hr Z ⟨0, by decide⟩ = 1 := by
    dsimp [Z]; rw [extCoeff_add, extCoeff_extGen hI hr (by decide), extCoeff_one]
    decide
  have hZc1 : extCoeff hI hr Z ⟨1, by decide⟩ = 1 := by
    dsimp [Z]; rw [extCoeff_add, extCoeff_extGen hI hr (by decide), extCoeff_one]
    decide
  have hunicity : ∀ Z' : ExtField 3 (X ^ 2 + 1),
      passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z' =
        passiveRefWindow (ExtField 3 (X ^ 2 + 1)) (diffSignature 3 (X ^ 2 + 1) 2 4 1) Z →
        Z' = Z := by
    intro Z' hwin
    have hw0 := congrFun hwin ⟨0, by decide⟩
    have hw1 := congrFun hwin ⟨1, by decide⟩
    have hw3 := congrFun hwin ⟨3, by decide⟩
    simp only [passiveRefWindow_apply, diffSignature_zero, add_zero, hδ1, hδ3] at hw0 hw1 hw3
    have hZ0 : prfBit (ExtField 3 (X ^ 2 + 1)) Z = 1 :=
      (prfBit_F9_eq_one_iff Z).mpr ⟨by rw [hZc0]; decide, by rw [hZc1]; decide⟩
    have hZ1 : prfBit (ExtField 3 (X ^ 2 + 1)) (Z + 1) = 1 :=
      (prfBit_F9_eq_one_iff (Z + 1)).mpr
        ⟨by rw [extCoeff_add, extCoeff_one, hZc0]; decide,
         by rw [extCoeff_add, extCoeff_one, hZc1]; decide⟩
    have hZ3 : prfBit (ExtField 3 (X ^ 2 + 1)) (Z + extGen 3) = 1 :=
      (prfBit_F9_eq_one_iff (Z + extGen 3)).mpr
        ⟨by rw [extCoeff_add, extCoeff_extGen hI hr (by decide), hZc0]; decide,
         by rw [extCoeff_add, extCoeff_extGen hI hr (by decide), hZc1]; decide⟩
    rw [hZ0] at hw0; rw [hZ1] at hw1; rw [hZ3] at hw3
    obtain ⟨hc0_ne0, hc1_ne0⟩ := (prfBit_F9_eq_one_iff Z').mp hw0
    obtain ⟨hc0_add1, _⟩ := (prfBit_F9_eq_one_iff (Z' + 1)).mp hw1
    obtain ⟨_, hc1_add1⟩ := (prfBit_F9_eq_one_iff (Z' + extGen 3)).mp hw3
    have hc0_add1' : extCoeff hI hr Z' ⟨0, by decide⟩ + 1 ≠ 0 := by
      simpa [extCoeff_add, extCoeff_one] using hc0_add1
    have hc1_add1' : extCoeff hI hr Z' ⟨1, by decide⟩ + 1 ≠ 0 := by
      simpa [extCoeff_add, extCoeff_extGen hI hr (by decide)] using hc1_add1
    have ha₀ : extCoeff hI hr Z' ⟨0, by decide⟩ = 1 := zmod3_eq_one hc0_ne0 hc0_add1'
    have ha₁ : extCoeff hI hr Z' ⟨1, by decide⟩ = 1 := zmod3_eq_one hc1_ne0 hc1_add1'
    refine extField_ext_coeff hI hr fun i ↦ ?_
    fin_cases i
    · exact ha₀.trans hZc0.symm
    · exact ha₁.trans hZc1.symm
  have hZK_ne : Z ≠ K := fun h ↦
    one_ne_zero (α := ExtField 3 (X ^ 2 + 1)) (by dsimp [Z, K] at h; linear_combination h)
  exact ⟨extGen_F9_not_mem_primeSubfield, hZK_ne, hcoll, hunicity,
    passiveKeyRecovery_collision (X ^ 2 + 1) hcoll hunicity⟩

/-- Non-degenerate passive-attack witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ with
non-prime-subfield secret key $K = x + 1$, window length $U = 2$, and $M = 6 < 9$ bits. -/
theorem passiveAttack_F9_witness :
    let K : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    K ∉ Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) ∧
      polyDifferential 3 (X ^ 2 + 1) 2 0 = 1 ∧
      polyDifferential 3 (X ^ 2 + 1) 2 2 = 1 + extGen 3 ∧
      polyDifferential 3 (X ^ 2 + 1) 2 0 ≠ polyDifferential 3 (X ^ 2 + 1) 2 2 ∧
      ∃ δ_max ∈ @Finset.image _ _ (Classical.decEq _)
          (diffSignature 3 (X ^ 2 + 1) 2 2) (Finset.Icc 1 5),
        let S := passiveHitSet 3 (X ^ 2 + 1) 2 K 2 6 δ_max
        (1 : ℝ) / 2 ≤ (S.card : ℝ) ∧ (∑' k : ℕ, (1 - (S.card : ℝ) / 9) ^ k ≤ 18) ∧
          ∀ Z ∈ S, ∃ n ∈ passiveBucket 3 (X ^ 2 + 1) 2 2 6 δ_max,
            passiveRefWindow (ExtField 3 (X ^ 2 + 1)) δ_max Z =
              passiveTargetWindow 3 (X ^ 2 + 1) 2 K 2 n ∧
            passiveKeyRecover 3 (X ^ 2 + 1) 2 Z n = K := by
  intro K
  have hfrac := polyDifferential_fracture irreducible_X_sq_add_one_zmod3
    natDegree_X_sq_add_one_zmod3 (by decide : 2 ≤ 2)
  obtain ⟨δ_max, hδ_mem, hlb, _, _, hub⟩ := passiveKeyRecovery_expected_operations
    (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3 K (U := 2) (M := 6)
    (by decide) (by decide) (by decide)
  refine ⟨extGen_add_one_F9_not_mem_primeSubfield, hfrac.1, hfrac.2.1, hfrac.2.2,
    δ_max, hδ_mem, by norm_num at hlb; exact hlb, by norm_num at hub; exact hub,
    fun Z hZ ↦ ?_⟩
  obtain ⟨n, hn, _, _, hw, hk⟩ := passiveHitSet_sound (X ^ 2 + 1) (by decide) (by decide) hZ
  exact ⟨n, hn, hw, hk⟩

end Papers.arxiv_2604_04833
