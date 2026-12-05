module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Misra, Bidisha Roy, B. Sury, "On
   existence of generalised Lehmer numbers modulo primes", arXiv:2609.24082,
   https://arxiv.org/abs/2609.24082. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_24082/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Generalised Lehmer Tuples Modulo Primes: Definitions and Fourier Orthogonality

Foundational definitions, character-sum carriers, concrete small-prime evaluations, and finite
Fourier orthogonality identities for Bikram Misra, Bidisha Roy, and B. Sury, *On existence of
generalised Lehmer numbers modulo primes* (`arXiv:2609.24082`).

## Main declarations

- Classical Lehmer numbers modulo `p`:
  `Papers.arxiv_2609_24082.IsLehmerNumber`, `Papers.arxiv_2609_24082.isLehmerNumber_def`,
  `Papers.arxiv_2609_24082.isLehmerNumber_iff`,
  `Papers.arxiv_2609_24082.isLehmerNumber_iff_odd_xor`,
  `Papers.arxiv_2609_24082.lehmerNumberCount`,
  `Papers.arxiv_2609_24082.lehmerNumberCount_def`,
  `Papers.arxiv_2609_24082.lehmerNumberCharacteristic_eq_ite`,
  `Papers.arxiv_2609_24082.not_isLehmerNumber_three`,
  `Papers.arxiv_2609_24082.lehmerNumberCount_three`,
  `Papers.arxiv_2609_24082.not_isLehmerNumber_seven`,
  `Papers.arxiv_2609_24082.lehmerNumberCount_seven`,
  `Papers.arxiv_2609_24082.lehmerNumberCount_five`.
- Generalised Lehmer `q`-tuples modulo `p`:
  `Papers.arxiv_2609_24082.lehmerTupleSum`, `Papers.arxiv_2609_24082.lehmerTupleSum_def`,
  `Papers.arxiv_2609_24082.IsGeneralisedLehmerTuple`,
  `Papers.arxiv_2609_24082.isGeneralisedLehmerTuple_def`,
  `Papers.arxiv_2609_24082.isGeneralisedLehmerTuple_iff_mod_ne_zero`,
  `Papers.arxiv_2609_24082.isGeneralisedLehmerTuple_iff_natCast_ne_zero`,
  `Papers.arxiv_2609_24082.isGeneralisedLehmerTuple_two_iff`,
  `Papers.arxiv_2609_24082.lehmerTupleCount`,
  `Papers.arxiv_2609_24082.lehmerTupleCount_def`,
  `Papers.arxiv_2609_24082.lehmerTupleCount_eq_sum_ite`,
  `Papers.arxiv_2609_24082.lehmerTupleCount_five_three`.
- Roots of unity and auxiliary character sums:
  `Papers.arxiv_2609_24082.primRootUnity`, `Papers.arxiv_2609_24082.primRootUnity_def`,
  `Papers.arxiv_2609_24082.isPrimitiveRoot_primRootUnity`,
  `Papers.arxiv_2609_24082.norm_primRootUnity`,
  `Papers.arxiv_2609_24082.primRootUnity_pow_self`,
  `Papers.arxiv_2609_24082.primRootUnity_pow_eq_exp`,
  `Papers.arxiv_2609_24082.lehmerPartialRootSum`,
  `Papers.arxiv_2609_24082.lehmerPartialRootSum_eq_sum_Icc`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum`,
  `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_sum_Icc`,
  `Papers.arxiv_2609_24082.lehmerMixedGaussSum`,
  `Papers.arxiv_2609_24082.lehmerMixedGaussSum_eq_sum_Ico`,
  `Papers.arxiv_2609_24082.lehmerMixedTotalSum`,
  `Papers.arxiv_2609_24082.lehmerMixedTotalSum_eq_sum_units`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_eq_sum_units`,
  `Papers.arxiv_2609_24082.lehmerMixedAbsSum_nonneg`,
  `Papers.arxiv_2609_24082.lehmerHyperKloosterman`,
  `Papers.arxiv_2609_24082.lehmerHyperKloosterman_eq_sum`,
  `Papers.arxiv_2609_24082.lehmerExpSum`, `Papers.arxiv_2609_24082.lehmerFreqTerm`,
  `Papers.arxiv_2609_24082.tupleSupport`, `Papers.arxiv_2609_24082.mem_tupleSupport`.
- Foundational characteristic-function and orthogonality identities:
  `Papers.arxiv_2609_24082.lehmerTupleCharacteristic_eq_ite`,
  `Papers.arxiv_2609_24082.sum_stdAddChar_mul_sub_eq_ite`,
  `Papers.arxiv_2609_24082.primRootUnity_pow_val_eq_fourier`,
  `Papers.arxiv_2609_24082.sum_Ico_stdAddChar_neg_mul`,
  `Papers.arxiv_2609_24082.lehmerMixedGaussSum_zero`,
  `Papers.arxiv_2609_24082.lehmerMixedTotalSum_eq_neg_lehmerPartialRootSum`.

## Source correspondence

`main.tex`:
- Section 1 (lines 98–103 & 322–326): `IsLehmerNumber`, `lehmerNumberCount`,
  `lehmerNumberCharacteristic_eq_ite`, `not_isLehmerNumber_three`,
  `lehmerNumberCount_three`, `not_isLehmerNumber_seven`, `lehmerNumberCount_seven`.
- Section 1, Definition 1.1 & Section 1.1 (lines 145–191): `lehmerTupleSum`,
  `IsGeneralisedLehmerTuple`, `lehmerTupleCount`, `primRootUnity`, `lehmerPartialRootSum`,
  `lehmerRootPowerSum`, `lehmerMixedGaussSum`, `lehmerMixedTotalSum`, `lehmerMixedAbsSum`.
- Section 2, `\label{q-characteristic}`: `lehmerTupleCharacteristic_eq_ite`.
- Section 2, `\label{q-delta-symbol}`: `sum_stdAddChar_mul_sub_eq_ite`.
- Section 2, `\label{zeta-ma}`: `primRootUnity_pow_val_eq_fourier`.
- Section 2, `\label{orthogonality-nonzero-q}`: `sum_Ico_stdAddChar_neg_mul`.
- Section 2, `\label{Tqm-exact}`: `lehmerMixedTotalSum_eq_neg_lehmerPartialRootSum`.
- Section 2 & Section 3 (lines 617–664, 699–703): `lehmerHyperKloosterman`,
  `lehmerExpSum`, `lehmerFreqTerm`, `tupleSupport`.
- Section 3.1, `\label{S-zero-q}`: `lehmerMixedGaussSum_zero`.

## Formalization Notes

None for the definitions and identities in this module.
-/

public section

namespace Papers.arxiv_2609_24082

open Finset

/-! ### Classical Lehmer numbers modulo `p` -/

/-- A unit $a \in (\mathbb{Z}/p\mathbb{Z})^\times$ is a Lehmer number modulo $p$ if the
representatives `ZMod.val` of $a$ and $a^{-1}$ (lying in $\{1, \dots, p - 1\}$ when $p \ge 2$) have
opposite parity, i.e. $2 \nmid (a + \bar{a})$. -/
def IsLehmerNumber {p : ℕ} (a : (ZMod p)ˣ) : Prop :=
  ¬ 2 ∣ ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val)

/-- Definitional unfolding of `IsLehmerNumber`. -/
theorem isLehmerNumber_def {p : ℕ} (a : (ZMod p)ˣ) :
    IsLehmerNumber a ↔ ¬ 2 ∣ ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) := by
  rfl

/-- Decidability of `IsLehmerNumber`. -/
instance instDecidablePredIsLehmerNumber {p : ℕ} :
    DecidablePred (IsLehmerNumber (p := p)) :=
  fun a ↦ decidable_of_iff' _ (isLehmerNumber_def a)

/-- Modulo-$2$ remainder characterization of `IsLehmerNumber`. -/
@[simp, grind =]
theorem isLehmerNumber_iff {p : ℕ} {a : (ZMod p)ˣ} :
    IsLehmerNumber a ↔ ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) % 2 = 1 := by
  rw [isLehmerNumber_def, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Opposite-parity characterization of `IsLehmerNumber`. -/
theorem isLehmerNumber_iff_odd_xor {p : ℕ} {a : (ZMod p)ˣ} :
    IsLehmerNumber a ↔ (Odd (a : ZMod p).val ↔ ¬ Odd ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) := by
  rw [isLehmerNumber_iff, Nat.odd_iff, Nat.odd_iff]
  omega

/-- The number $M_p$ of classical Lehmer numbers in $(\mathbb{Z}/p\mathbb{Z})^\times$ for a
nonzero modulus $p$. -/
noncomputable def lehmerNumberCount (p : ℕ) [NeZero p] : ℕ := by
  classical exact #(Finset.univ.filter (IsLehmerNumber (p := p)))

/-- Definitional unfolding of `lehmerNumberCount`. -/
theorem lehmerNumberCount_def (p : ℕ) [NeZero p] :
    lehmerNumberCount p = (by classical exact #(Finset.univ.filter (IsLehmerNumber (p := p)))) := by
  rfl

/-- Real-valued parity indicator $\frac{1}{2}(1 - (-1)^{a + \bar{a}})$ for classical Lehmer
numbers modulo $p$. -/
theorem lehmerNumberCharacteristic_eq_ite {p : ℕ}
    [DecidablePred (IsLehmerNumber (p := p))] (a : (ZMod p)ˣ) :
    ((1 : ℝ) - (-1 : ℝ) ^ ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val)) / 2 =
      if IsLehmerNumber a then 1 else 0 := by
  by_cases ha : IsLehmerNumber a
  · rw [ite_eq_left ha]
    have hodd : Odd ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) :=
      Nat.odd_iff.mpr (isLehmerNumber_iff.mp ha)
    rw [hodd.neg_one_pow]
    norm_num
  · rw [ite_eq_right ha]
    have heven : Even ((a : ZMod p).val + ((a⁻¹ : (ZMod p)ˣ) : ZMod p).val) := by
      rw [Nat.even_iff]
      have hmod := mt isLehmerNumber_iff.mpr ha
      omega
    rw [heven.neg_one_pow]
    norm_num

/-- No unit modulo $3$ is a classical Lehmer number. -/
theorem not_isLehmerNumber_three (a : (ZMod 3)ˣ) : ¬ IsLehmerNumber a := by
  rw [isLehmerNumber_iff]
  revert a
  decide

/-- There are $0$ classical Lehmer numbers modulo $3$. -/
theorem lehmerNumberCount_three : lehmerNumberCount 3 = 0 := by
  classical
  rw [lehmerNumberCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  exact not_isLehmerNumber_three a

/-- No unit modulo $7$ is a classical Lehmer number. -/
theorem not_isLehmerNumber_seven (a : (ZMod 7)ˣ) : ¬ IsLehmerNumber a := by
  rw [isLehmerNumber_iff]
  revert a
  decide

/-- There are $0$ classical Lehmer numbers modulo $7$. -/
theorem lehmerNumberCount_seven : lehmerNumberCount 7 = 0 := by
  classical
  rw [lehmerNumberCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  exact not_isLehmerNumber_seven a

/-- There are $2$ classical Lehmer numbers modulo $5$ (namely $2$ and $3$). -/
theorem lehmerNumberCount_five : lehmerNumberCount 5 = 2 := by
  rw [lehmerNumberCount_def]
  have h : (by classical exact Finset.univ.filter (IsLehmerNumber (p := 5))) =
      Finset.univ.filter (fun a : (ZMod 5)ˣ ↦
        ((a : ZMod 5).val + ((a⁻¹ : (ZMod 5)ˣ) : ZMod 5).val) % 2 = 1) := by
    ext a
    simp [isLehmerNumber_iff]
  rw [h]
  decide

/-! ### Generalised Lehmer `q`-tuples modulo `p` -/

/-- The representative sum $F_q(\mathbf{a}) = \sum_{i=1}^{q-1} a_i + \overline{a_1 \cdots a_{q-1}}$
in $\mathbb{N}$ associated to a $(q - 1)$-tuple
$\mathbf{a} \in ((\mathbb{Z}/p\mathbb{Z})^\times)^{q - 1}$ via `ZMod.val`. -/
def lehmerTupleSum {p q : ℕ} (a : Fin (q - 1) → (ZMod p)ˣ) : ℕ :=
  (∑ i : Fin (q - 1), (a i : ZMod p).val) + (((∏ i : Fin (q - 1), a i)⁻¹ : (ZMod p)ˣ) : ZMod p).val

/-- Definitional unfolding of `lehmerTupleSum`. -/
theorem lehmerTupleSum_def {p q : ℕ} (a : Fin (q - 1) → (ZMod p)ˣ) :
    lehmerTupleSum a =
      (∑ i : Fin (q - 1), (a i : ZMod p).val) +
        (((∏ i : Fin (q - 1), a i)⁻¹ : (ZMod p)ˣ) : ZMod p).val := by
  rfl

/-- A tuple $\mathbf{a} \in ((\mathbb{Z}/p\mathbb{Z})^\times)^{q - 1}$ is a generalised Lehmer
$q$-tuple modulo $p$ if $F_q(\mathbf{a}) \not\equiv 0 \pmod{q}$, i.e. $q \nmid F_q(\mathbf{a})$. -/
def IsGeneralisedLehmerTuple {p : ℕ} (q : ℕ) (a : Fin (q - 1) → (ZMod p)ˣ) : Prop :=
  ¬ q ∣ lehmerTupleSum a

/-- Definitional unfolding of `IsGeneralisedLehmerTuple`. -/
theorem isGeneralisedLehmerTuple_def {p : ℕ} (q : ℕ) (a : Fin (q - 1) → (ZMod p)ˣ) :
    IsGeneralisedLehmerTuple q a ↔ ¬ q ∣ lehmerTupleSum a := by
  rfl

/-- Decidability of `IsGeneralisedLehmerTuple`. -/
instance instDecidablePredIsGeneralisedLehmerTuple {p q : ℕ} :
    DecidablePred (IsGeneralisedLehmerTuple (p := p) q) :=
  fun a ↦ decidable_of_iff' _ (isGeneralisedLehmerTuple_def q a)

/-- Modulo-$q$ remainder characterization of `IsGeneralisedLehmerTuple`. -/
@[simp, grind =]
theorem isGeneralisedLehmerTuple_iff_mod_ne_zero {p q : ℕ}
    {a : Fin (q - 1) → (ZMod p)ˣ} :
    IsGeneralisedLehmerTuple q a ↔ lehmerTupleSum a % q ≠ 0 := by
  rw [isGeneralisedLehmerTuple_def, Nat.dvd_iff_mod_eq_zero]

/-- Characterization of `IsGeneralisedLehmerTuple` via non-vanishing in `ZMod q`. -/
theorem isGeneralisedLehmerTuple_iff_natCast_ne_zero {p q : ℕ}
    {a : Fin (q - 1) → (ZMod p)ˣ} :
    IsGeneralisedLehmerTuple q a ↔ (lehmerTupleSum a : ZMod q) ≠ 0 := by
  rw [isGeneralisedLehmerTuple_def, not_iff_not, ZMod.natCast_eq_zero_iff]

/-- At $q = 2$, a generalised Lehmer $2$-tuple is equivalently a classical Lehmer number. -/
theorem isGeneralisedLehmerTuple_two_iff {p : ℕ} (a : Fin 1 → (ZMod p)ˣ) :
    IsGeneralisedLehmerTuple 2 a ↔ IsLehmerNumber (a 0) := by
  rw [isGeneralisedLehmerTuple_def, isLehmerNumber_def, lehmerTupleSum_def, Fin.sum_univ_one,
    Fin.prod_univ_one]

/-- The count $\mathcal{M}_{p,q}$ of generalised Lehmer $q$-tuples modulo a nonzero modulus $p$. -/
noncomputable def lehmerTupleCount (p q : ℕ) [NeZero p] : ℕ := by
  classical exact #(Finset.univ.filter (IsGeneralisedLehmerTuple (p := p) q))

/-- Definitional unfolding of `lehmerTupleCount`. -/
theorem lehmerTupleCount_def (p q : ℕ) [NeZero p] :
    lehmerTupleCount p q =
      (by classical exact #(Finset.univ.filter (IsGeneralisedLehmerTuple (p := p) q))) := by
  rfl

/-- Indicator-sum representation of `(lehmerTupleCount p q : ℂ)`. -/
theorem lehmerTupleCount_eq_sum_ite (p q : ℕ) [NeZero p]
    [DecidablePred (IsGeneralisedLehmerTuple (p := p) q)] :
    (lehmerTupleCount p q : ℂ) =
      ∑ a : Fin (q - 1) → (ZMod p)ˣ, if IsGeneralisedLehmerTuple q a then (1 : ℂ) else 0 := by
  rw [lehmerTupleCount_def, Finset.sum_boole]
  congr 2
  ext a
  simp

/-- There are $6$ generalised Lehmer $3$-tuples modulo $5$. -/
theorem lehmerTupleCount_five_three : lehmerTupleCount 5 3 = 6 := by
  rw [lehmerTupleCount_def]
  have h : (by classical exact Finset.univ.filter (IsGeneralisedLehmerTuple (p := 5) 3)) =
      Finset.univ.filter (fun a : Fin 2 → (ZMod 5)ˣ ↦ lehmerTupleSum (q := 3) a % 3 ≠ 0) := by
    ext a
    simp
  rw [h]
  decide

/-! ### Roots of unity and auxiliary sums -/

/-- The canonical complex $q$-th root of unity $\zeta_q = e^{2\pi i / q}$. -/
noncomputable def primRootUnity (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Definitional unfolding of `primRootUnity`. -/
theorem primRootUnity_def (q : ℕ) :
    primRootUnity q = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) := by
  rfl

/-- For every nonzero $q \in \mathbb{N}$, `primRootUnity q` is a primitive $q$-th root of unity. -/
theorem isPrimitiveRoot_primRootUnity {q : ℕ} (hq : q ≠ 0) :
    IsPrimitiveRoot (primRootUnity q) q :=
  Complex.isPrimitiveRoot_exp q hq

/-- `primRootUnity q` lies on the complex unit circle for every $q \in \mathbb{N}$. -/
@[simp, grind =]
theorem norm_primRootUnity (q : ℕ) : ‖primRootUnity q‖ = 1 := by
  rw [primRootUnity_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) =
      (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Raising `primRootUnity q` to the $q$-th power yields $1$. -/
@[simp, grind =]
theorem primRootUnity_pow_self (q : ℕ) : primRootUnity q ^ q = 1 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · exact (isPrimitiveRoot_primRootUnity hq).pow_eq_one

/-- Power formula $\zeta_q^k = e^{2\pi i k / q}$ for `primRootUnity`. -/
theorem primRootUnity_pow_eq_exp (q k : ℕ) :
    primRootUnity q ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) := by
  rw [primRootUnity_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Partial root-of-unity sum $c_{q,m}(h) = \sum_{r=1}^{h-1} \zeta_q^{m r}$. -/
noncomputable def lehmerPartialRootSum (q m h : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico 1 h, primRootUnity q ^ (m * r)

/-- Definitional unfolding of `lehmerPartialRootSum`. -/
theorem lehmerPartialRootSum_def (q m h : ℕ) :
    lehmerPartialRootSum q m h = ∑ r ∈ Finset.Ico 1 h, primRootUnity q ^ (m * r) := by
  rfl

/-- Closed-interval summation form $c_{q,m}(h) = \sum_{r=1}^{h-1} \zeta_q^{m r}$ for $h \ge 1$. -/
theorem lehmerPartialRootSum_eq_sum_Icc {q m h : ℕ} (hh : 1 ≤ h) :
    lehmerPartialRootSum q m h = ∑ r ∈ Finset.Icc 1 (h - 1), primRootUnity q ^ (m * r) := by
  have hIco : Finset.Ico 1 h = Finset.Icc 1 (h - 1) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_iff_le_pred hh]
  rw [lehmerPartialRootSum_def, hIco]

@[simp, grind =]
theorem lehmerPartialRootSum_zero (q m : ℕ) : lehmerPartialRootSum q m 0 = 0 := by
  simp [lehmerPartialRootSum_def]

@[simp, grind =]
theorem lehmerPartialRootSum_one (q m : ℕ) : lehmerPartialRootSum q m 1 = 0 := by
  simp [lehmerPartialRootSum_def]

/-- Power sum $\mathcal{C}_q(h) = \sum_{m=1}^{q-1} c_{q,m}(h)^q$ of partial root sums. -/
noncomputable def lehmerRootPowerSum (q h : ℕ) : ℂ :=
  ∑ m ∈ Finset.Ico 1 q, lehmerPartialRootSum q m h ^ q

/-- Definitional unfolding of `lehmerRootPowerSum`. -/
theorem lehmerRootPowerSum_def (q h : ℕ) :
    lehmerRootPowerSum q h = ∑ m ∈ Finset.Ico 1 q, lehmerPartialRootSum q m h ^ q := by
  rfl

/-- Closed-interval summation form $\mathcal{C}_q(h) = \sum_{m=1}^{q-1} c_{q,m}(h)^q$ for
$q \ge 1$. -/
theorem lehmerRootPowerSum_eq_sum_Icc {q h : ℕ} (hq : 1 ≤ q) :
    lehmerRootPowerSum q h = ∑ m ∈ Finset.Icc 1 (q - 1), lehmerPartialRootSum q m h ^ q := by
  have hIco : Finset.Ico 1 q = Finset.Icc 1 (q - 1) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_iff_le_pred hq]
  rw [lehmerRootPowerSum_def, hIco]

/-- At $h = 1$, $\mathcal{C}_q(1) = 0$ since every inner partial sum $c_{q,m}(1)$ is empty. -/
@[simp, grind =]
theorem lehmerRootPowerSum_one (q : ℕ) : lehmerRootPowerSum q 1 = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [lehmerRootPowerSum_def]
  · simp [lehmerRootPowerSum_def, zero_pow hq]

private lemma sum_units_eq_sum_Ico {M : Type*} [AddCommMonoid M] {p : ℕ} [Fact p.Prime]
    (f : ℕ → ZMod p → M) :
    (∑ u : (ZMod p)ˣ, f (u : ZMod p).val (u : ZMod p)) =
      ∑ r ∈ Finset.Ico 1 p, f r (r : ZMod p) := by
  have hp : p.Prime := Fact.out
  refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ ↦ (u : ZMod p).val) ?_ ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_Ico]
    exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero _).mpr u.ne_zero), ZMod.val_lt _⟩
  · intro u₁ _ u₂ _ hval
    exact Units.ext (ZMod.val_injective p hval)
  · intro r hr
    rw [Finset.mem_Ico] at hr
    have hcop : r.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.1 hr.2)).symm
    refine ⟨ZMod.unitOfCoprime r hcop, Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt hr.2]
  · intro u _
    rw [ZMod.natCast_zmod_val]

/-- Mixed exponential sum $S_{q,m}(j) = \sum_{r \in (\mathbb{Z}/p\mathbb{Z})^\times} \zeta_q^{m r}
\psi(-j r)$. -/
noncomputable def lehmerMixedGaussSum (p q m : ℕ) [NeZero p] (j : ZMod p) : ℂ :=
  ∑ r : (ZMod p)ˣ, primRootUnity q ^ (m * (r : ZMod p).val) * ZMod.stdAddChar (-(j * (r : ZMod p)))

/-- Definitional unfolding of `lehmerMixedGaussSum`. -/
theorem lehmerMixedGaussSum_def (p q m : ℕ) [NeZero p] (j : ZMod p) :
    lehmerMixedGaussSum p q m j =
      ∑ r : (ZMod p)ˣ,
        primRootUnity q ^ (m * (r : ZMod p).val) * ZMod.stdAddChar (-(j * (r : ZMod p))) := by
  rfl

/-- For prime $p$, $S_{q,m}(j) = \sum_{r=1}^{p-1} \zeta_q^{m r} \psi(-j r)$. -/
theorem lehmerMixedGaussSum_eq_sum_Ico {p q m : ℕ} [Fact p.Prime] (j : ZMod p) :
    lehmerMixedGaussSum p q m j =
      ∑ r ∈ Finset.Ico 1 p,
        primRootUnity q ^ (m * r) * ZMod.stdAddChar (-(j * (r : ZMod p))) :=
  sum_units_eq_sum_Ico (fun r x ↦ primRootUnity q ^ (m * r) * ZMod.stdAddChar (-(j * x)))

/-- Total nonzero-frequency sum $T_{q,m} = \sum_{j=1}^{p-1} S_{q,m}(j)$. -/
noncomputable def lehmerMixedTotalSum (p q m : ℕ) [NeZero p] : ℂ :=
  ∑ j ∈ Finset.Ico 1 p, lehmerMixedGaussSum p q m (j : ZMod p)

/-- Definitional unfolding of `lehmerMixedTotalSum`. -/
theorem lehmerMixedTotalSum_def (p q m : ℕ) [NeZero p] :
    lehmerMixedTotalSum p q m = ∑ j ∈ Finset.Ico 1 p, lehmerMixedGaussSum p q m (j : ZMod p) := by
  rfl

/-- For prime $p$, $T_{q,m}$ equals the sum of $S_{q,m}(j)$ over
$j \in (\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem lehmerMixedTotalSum_eq_sum_units {p q m : ℕ} [Fact p.Prime] :
    lehmerMixedTotalSum p q m = ∑ j : (ZMod p)ˣ, lehmerMixedGaussSum p q m (j : ZMod p) :=
  (sum_units_eq_sum_Ico (fun _ x ↦ lehmerMixedGaussSum p q m x)).symm

/-- Absolute-value sum $A_{q,m} = \sum_{j=1}^{p-1} |S_{q,m}(j)|$. -/
noncomputable def lehmerMixedAbsSum (p q m : ℕ) [NeZero p] : ℝ :=
  ∑ j ∈ Finset.Ico 1 p, ‖lehmerMixedGaussSum p q m (j : ZMod p)‖

/-- Definitional unfolding of `lehmerMixedAbsSum`. -/
theorem lehmerMixedAbsSum_def (p q m : ℕ) [NeZero p] :
    lehmerMixedAbsSum p q m = ∑ j ∈ Finset.Ico 1 p, ‖lehmerMixedGaussSum p q m (j : ZMod p)‖ := by
  rfl

/-- For prime $p$, $A_{q,m}$ equals $\sum_{j \in (\mathbb{Z}/p\mathbb{Z})^\times} |S_{q,m}(j)|$. -/
theorem lehmerMixedAbsSum_eq_sum_units {p q m : ℕ} [Fact p.Prime] :
    lehmerMixedAbsSum p q m = ∑ j : (ZMod p)ˣ, ‖lehmerMixedGaussSum p q m (j : ZMod p)‖ :=
  (sum_units_eq_sum_Ico (fun _ x ↦ ‖lehmerMixedGaussSum p q m x‖)).symm

/-- Nonnegativity $0 \le A_{q,m}$ of `lehmerMixedAbsSum`. -/
theorem lehmerMixedAbsSum_nonneg (p q m : ℕ) [NeZero p] : 0 ≤ lehmerMixedAbsSum p q m :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Hyper-Kloosterman sum $K_q(j_1, \dots, j_q; p) = \sum_{a_1, \dots, a_{q-1} \in
(\mathbb{Z}/p\mathbb{Z})^\times} \psi(\sum_{r=1}^{q-1} j_r a_r + j_q \overline{a_1 \cdots
a_{q-1}})$. -/
noncomputable def lehmerHyperKloosterman (p q : ℕ) [NeZero p] (j : Fin q → ZMod p) : ℂ :=
  ∑ a : Fin (q - 1) → (ZMod p)ˣ,
    ZMod.stdAddChar
      ((∑ r : Fin (q - 1), j ⟨r.1, by omega⟩ * (a r : ZMod p)) +
        if hq : 1 ≤ q then
          j ⟨q - 1, by omega⟩ * (((∏ r : Fin (q - 1), a r)⁻¹ : (ZMod p)ˣ) : ZMod p)
        else 0)

/-- Definitional unfolding of `lehmerHyperKloosterman`. -/
theorem lehmerHyperKloosterman_def (p q : ℕ) [NeZero p] (j : Fin q → ZMod p) :
    lehmerHyperKloosterman p q j =
      ∑ a : Fin (q - 1) → (ZMod p)ˣ,
        ZMod.stdAddChar
          ((∑ r : Fin (q - 1), j ⟨r.1, by omega⟩ * (a r : ZMod p)) +
            if hq : 1 ≤ q then
              j ⟨q - 1, by omega⟩ * (((∏ r : Fin (q - 1), a r)⁻¹ : (ZMod p)ˣ) : ZMod p)
            else 0) := by
  rfl

/-- Explicit summation formula for `lehmerHyperKloosterman` when $q \ge 1$. -/
theorem lehmerHyperKloosterman_eq_sum {p q : ℕ} [NeZero p] (hq : 1 ≤ q) (j : Fin q → ZMod p) :
    lehmerHyperKloosterman p q j =
      ∑ a : Fin (q - 1) → (ZMod p)ˣ,
        ZMod.stdAddChar
          ((∑ r : Fin (q - 1), j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (a r : ZMod p)) +
            j ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ *
              (((∏ r : Fin (q - 1), a r)⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
  rw [lehmerHyperKloosterman_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dite_eq_left hq]

/-- Exponential sum $E_{p,q}^{(m)} = \sum_{\mathbf{a} \in ((\mathbb{Z}/p\mathbb{Z})^\times)^{q-1}}
\zeta_q^{m F_q(\mathbf{a})}$. -/
noncomputable def lehmerExpSum (p q m : ℕ) [NeZero p] : ℂ :=
  ∑ a : Fin (q - 1) → (ZMod p)ˣ, primRootUnity q ^ (m * lehmerTupleSum a)

/-- Definitional unfolding of `lehmerExpSum`. -/
theorem lehmerExpSum_def (p q m : ℕ) [NeZero p] :
    lehmerExpSum p q m =
      ∑ a : Fin (q - 1) → (ZMod p)ˣ, primRootUnity q ^ (m * lehmerTupleSum a) := by
  rfl

/-- Fourier frequency term $E_{p,q}^{(m)}(j_1, \dots, j_q) =
K_q(j_1, \dots, j_q; p) \prod_{\nu=1}^q S_{q,m}(j_\nu)$. -/
noncomputable def lehmerFreqTerm (p q m : ℕ) [NeZero p] (j : Fin q → ZMod p) : ℂ :=
  lehmerHyperKloosterman p q j * ∏ ν : Fin q, lehmerMixedGaussSum p q m (j ν)

/-- Definitional unfolding of `lehmerFreqTerm`. -/
theorem lehmerFreqTerm_def (p q m : ℕ) [NeZero p] (j : Fin q → ZMod p) :
    lehmerFreqTerm p q m j =
      lehmerHyperKloosterman p q j * ∏ ν : Fin q, lehmerMixedGaussSum p q m (j ν) := by
  rfl

/-- Support $\mathrm{supp}(\mathbf{j}) = \{\nu \in \mathrm{Fin}\,q : j_\nu \ne 0\}$ of a frequency
tuple $\mathbf{j} \in (\mathbb{Z}/p\mathbb{Z})^q$. -/
def tupleSupport {p q : ℕ} (j : Fin q → ZMod p) : Finset (Fin q) :=
  Finset.univ.filter fun ν : Fin q ↦ j ν ≠ 0

/-- Definitional unfolding of `tupleSupport`. -/
theorem tupleSupport_def {p q : ℕ} (j : Fin q → ZMod p) :
    tupleSupport j = Finset.univ.filter fun ν : Fin q ↦ j ν ≠ 0 := by
  rfl

@[simp, grind =]
theorem mem_tupleSupport {p q : ℕ} {j : Fin q → ZMod p} {ν : Fin q} :
    ν ∈ tupleSupport j ↔ j ν ≠ 0 := by
  simp [tupleSupport_def]

/-! ### Characteristic-function and Fourier orthogonality identities -/

/-- Root-of-unity indicator $\frac{1}{q}((q - 1) - \sum_{m=1}^{q-1} \zeta_q^{m F_q(\mathbf{a})})$
for generalised Lehmer $q$-tuples modulo $p$ when $q \ge 1$. -/
theorem lehmerTupleCharacteristic_eq_ite {p q : ℕ} (hq : 1 ≤ q)
    [DecidablePred (IsGeneralisedLehmerTuple (p := p) q)]
    (a : Fin (q - 1) → (ZMod p)ˣ) :
    (((q - 1 : ℕ) : ℂ) -
        ∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * lehmerTupleSum a)) / (q : ℂ) =
      if IsGeneralisedLehmerTuple q a then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  by_cases ha : IsGeneralisedLehmerTuple q a
  · rw [ite_eq_left ha]
    set ζ : ℂ := primRootUnity q ^ lehmerTupleSum a
    have hζ_ne : ζ ≠ 1 := by
      rw [isGeneralisedLehmerTuple_def] at ha
      exact fun h1 ↦ ha (((isPrimitiveRoot_primRootUnity hq0).pow_eq_one_iff_dvd _).mp h1)
    have hζ_pow : ζ ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, primRootUnity_pow_self, one_pow]
    have hrewrite : (∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * lehmerTupleSum a)) =
        ∑ m ∈ Finset.Ico 1 q, ζ ^ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, pow_mul]
    have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hrange : ∑ m ∈ Finset.range q, ζ ^ m = 0 := by
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]
    rw [hsplit, Finset.sum_insert (by simp), pow_zero] at hrange
    have hsum : ∑ m ∈ Finset.Ico 1 q, ζ ^ m = -1 := eq_neg_of_add_eq_zero_right hrange
    rw [hrewrite, hsum, Nat.cast_sub hq, Nat.cast_one]
    field_simp
    ring
  · rw [ite_eq_right ha]
    have hdvd : q ∣ lehmerTupleSum a := not_not.mp ((isGeneralisedLehmerTuple_def q a).not.mp ha)
    obtain ⟨k, hk⟩ := hdvd
    have hsum : (∑ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * lehmerTupleSum a)) =
        ((q - 1 : ℕ) : ℂ) := by
      have hterm : ∀ m ∈ Finset.Ico 1 q, primRootUnity q ^ (m * lehmerTupleSum a) = 1 := by
        intro m _
        rw [hk, show m * (q * k) = q * (m * k) by ring, pow_mul, primRootUnity_pow_self, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [hsum, sub_self, zero_div]

/-- Additive-character orthogonality
$\frac{1}{p} \sum_{j \in \mathbb{Z}/p\mathbb{Z}} \psi(j(a - r)) = \delta_{a, r}$ over `ZMod p` for
every nonzero modulus $p$. -/
theorem sum_stdAddChar_mul_sub_eq_ite {p : ℕ} [NeZero p] (a r : ZMod p) :
    (1 / (p : ℂ)) * (∑ j : ZMod p, ZMod.stdAddChar (j * (a - r))) =
      if a = r then 1 else 0 := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  by_cases har : a = r
  · subst har
    simp [hpC]
  · rw [ite_eq_right har]
    have hd : a - r ≠ 0 := sub_ne_zero.mpr har
    have hchar : ZMod.stdAddChar (a - r) ≠ 1 := fun h1 ↦
      hd (ZMod.injective_stdAddChar (h1.trans (ZMod.stdAddChar (N := p)).map_zero_eq_one.symm))
    set S : ℂ := ∑ j : ZMod p, ZMod.stdAddChar (j * (a - r))
    have hshift : S * ZMod.stdAddChar (a - r) = S := by
      calc
        S * ZMod.stdAddChar (a - r)
            = ∑ j : ZMod p, ZMod.stdAddChar (j * (a - r)) * ZMod.stdAddChar (a - r) :=
          Finset.sum_mul _ _ _
        _ = ∑ j : ZMod p, ZMod.stdAddChar ((j + 1) * (a - r)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← AddChar.map_add_eq_mul, add_one_mul]
        _ = S := Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
            (fun j : ZMod p ↦ ZMod.stdAddChar (j * (a - r)))
    have hmul0 : S * (ZMod.stdAddChar (a - r) - 1) = 0 := by linear_combination hshift
    have hS0 : S = 0 := (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hchar)
    rw [hS0, mul_zero]

/-- Finite Fourier expansion $\zeta_q^{m a} =
\frac{1}{p} \sum_{r \in (\mathbb{Z}/p\mathbb{Z})^\times} \sum_{j \in \mathbb{Z}/p\mathbb{Z}}
\zeta_q^{m r} \psi(j(a - r))$ on $(\mathbb{Z}/p\mathbb{Z})^\times$. -/
theorem primRootUnity_pow_val_eq_fourier {p q : ℕ} [NeZero p] (m : ℕ) (a : (ZMod p)ˣ) :
    primRootUnity q ^ (m * (a : ZMod p).val) =
      (1 / (p : ℂ)) *
        ∑ r : (ZMod p)ˣ, ∑ j : ZMod p,
          primRootUnity q ^ (m * (r : ZMod p).val) *
            ZMod.stdAddChar (j * ((a : ZMod p) - (r : ZMod p))) := by
  rw [Finset.mul_sum]
  have hterm : ∀ r : (ZMod p)ˣ,
      (1 / (p : ℂ)) * (∑ j : ZMod p,
          primRootUnity q ^ (m * (r : ZMod p).val) *
            ZMod.stdAddChar (j * ((a : ZMod p) - (r : ZMod p)))) =
        if r = a then primRootUnity q ^ (m * (r : ZMod p).val) else 0 := by
    intro r
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (p : ℂ)), mul_assoc,
      sum_stdAddChar_mul_sub_eq_ite]
    by_cases hra : r = a
    · subst hra
      simp
    · have hval : (a : ZMod p) ≠ (r : ZMod p) := fun h ↦ hra (Units.ext h.symm)
      rw [ite_eq_right hra, ite_eq_right hval, mul_zero]
  simp_rw [hterm]
  simp

/-- Nonzero-residue additive-character sum $\sum_{j=1}^{p-1} \psi(-j r) = -1$ for prime $p$ and
$r \ne 0$ in `ZMod p`. -/
theorem sum_Ico_stdAddChar_neg_mul {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r ≠ 0) :
    ∑ j ∈ Finset.Ico 1 p, ZMod.stdAddChar (-(j : ZMod p) * r) = -1 := by
  have hp : p.Prime := Fact.out
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hfull := sum_stdAddChar_mul_sub_eq_ite (0 : ZMod p) r
  rw [ite_eq_right hr.symm] at hfull
  have hfull0 : ∑ j : ZMod p, ZMod.stdAddChar (j * (0 - r)) = 0 :=
    (mul_eq_zero.mp hfull).resolve_left (one_div_ne_zero hpC)
  have hrange : (∑ j ∈ Finset.range p, ZMod.stdAddChar (-(j : ZMod p) * r)) =
      ∑ j : ZMod p, ZMod.stdAddChar (j * (0 - r)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ZMod.stdAddChar (-(j : ZMod p) * r)) p]
    refine Fintype.sum_equiv (ZMod.finEquiv p)
      (fun j : Fin p ↦ ZMod.stdAddChar (-((j.1 : ℕ) : ZMod p) * r))
      (fun j : ZMod p ↦ ZMod.stdAddChar (j * (0 - r))) fun j ↦ ?_
    have hj : ((j.1 : ℕ) : ZMod p) = ZMod.finEquiv p j := by
      cases p with
      | zero => exact (hp.ne_zero rfl).elim
      | succ n => exact Fin.cast_val_eq_self j
    exact congrArg ZMod.stdAddChar (by dsimp; rw [hj]; ring)
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.pos
    omega
  rw [hfull0] at hrange
  rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, neg_zero, zero_mul,
    AddChar.map_zero_eq_one] at hrange
  exact eq_neg_of_add_eq_zero_right hrange

/-- Zero-frequency evaluation $S_{q,m}(0) = c_{q,m}(h)$ for primes $p, q$ with $1 \le m, h \le q -
1$ and $p \equiv h \pmod{q}$. -/
theorem lehmerMixedGaussSum_zero {p q m h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    lehmerMixedGaussSum p q m 0 = lehmerPartialRootSum q m h := by
  have hq : q.Prime := Fact.out
  have hq_ge : 2 ≤ q := hq.two_le
  have hmod : p % q = h := by
    have hh_lt : h < q := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hh_lt] at hph
    exact hph
  have hp_decomp : p = h + q * (p / q) := by
    have := Nat.mod_add_div p q
    omega
  have hζm_ne : primRootUnity q ^ m ≠ 1 := by
    have hm_ndvd : ¬ q ∣ m := Nat.not_dvd_of_pos_of_lt hm1 (by omega)
    exact fun h1 ↦
      hm_ndvd (((isPrimitiveRoot_primRootUnity hq.ne_zero).pow_eq_one_iff_dvd m).mp h1)
  have hζm_pow : (primRootUnity q ^ m) ^ q = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, primRootUnity_pow_self, one_pow]
  have hblock : ∀ k : ℕ,
      ∑ r ∈ Finset.Ico 1 (h + q * k), primRootUnity q ^ (m * r) =
        ∑ r ∈ Finset.Ico 1 h, primRootUnity q ^ (m * r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hle1 : 1 ≤ h + q * k := by omega
      have hle2 : h + q * k ≤ h + q * (k + 1) := by nlinarith
      rw [← Finset.sum_Ico_consecutive _ hle1 hle2, ih]
      have htail :
          ∑ r ∈ Finset.Ico (h + q * k) (h + q * (k + 1)), primRootUnity q ^ (m * r) = 0 := by
        have hshift := Finset.sum_Ico_add (fun r ↦ primRootUnity q ^ (m * r)) 0 q (h + q * k)
        rw [zero_add, add_comm q (h + q * k)] at hshift
        rw [show h + q * (k + 1) = h + q * k + q by ring, ← hshift]
        have hgeom : (∑ x ∈ Finset.Ico 0 q, primRootUnity q ^ (m * (h + q * k + x))) =
            primRootUnity q ^ (m * (h + q * k)) *
              ∑ x ∈ Finset.range q, (primRootUnity q ^ m) ^ x := by
          rw [Finset.mul_sum, Nat.Ico_zero_eq_range]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [hgeom, geom_sum_eq hζm_ne, hζm_pow, sub_self, zero_div, mul_zero]
      rw [htail, add_zero]
  rw [lehmerMixedGaussSum_eq_sum_Ico, lehmerPartialRootSum_def]
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  rw [hp_decomp]
  exact hblock (p / q)

/-- Exact evaluation $T_{q,m} = -c_{q,m}(h)$ of `lehmerMixedTotalSum` for primes $p, q$ with
$1 \le m, h \le q - 1$ and $p \equiv h \pmod{q}$. -/
theorem lehmerMixedTotalSum_eq_neg_lehmerPartialRootSum {p q m h : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    lehmerMixedTotalSum p q m = -lehmerPartialRootSum q m h := by
  have hsum : lehmerMixedTotalSum p q m = -lehmerMixedGaussSum p q m 0 := by
    rw [lehmerMixedTotalSum_def]
    simp_rw [lehmerMixedGaussSum_def]
    rw [Finset.sum_comm]
    have hinner : ∀ r : (ZMod p)ˣ,
        (∑ j ∈ Finset.Ico 1 p,
            primRootUnity q ^ (m * (r : ZMod p).val) *
              ZMod.stdAddChar (-((j : ZMod p) * (r : ZMod p)))) =
          -(primRootUnity q ^ (m * (r : ZMod p).val) *
              ZMod.stdAddChar (-(0 * (r : ZMod p)))) := by
      intro r
      rw [← Finset.mul_sum]
      have hneg :
          (∑ j ∈ Finset.Ico 1 p, ZMod.stdAddChar (-((j : ZMod p) * (r : ZMod p)))) = -1 := by
        simpa only [neg_mul] using sum_Ico_stdAddChar_neg_mul r.ne_zero
      rw [hneg]
      simp
    simp_rw [hinner, Finset.sum_neg_distrib]
  rw [hsum, lehmerMixedGaussSum_zero hm1 hmq hh1 hhq hph]

end Papers.arxiv_2609_24082
