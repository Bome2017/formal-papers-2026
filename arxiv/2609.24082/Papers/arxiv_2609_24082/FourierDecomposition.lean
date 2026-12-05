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

public import Papers.arxiv_2609_24082.Defs
public import PaperLib.NumberTheory.Kloosterman.HyperKloosterman
import PaperLib.NumberTheory.LanglandsTrace.DeligneHyperKloosterman
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-!
# Fourier Decomposition and Hyper-Kloosterman Estimates for Generalised Lehmer Tuples

Deligne's bound for the hyper-Kloosterman sums $K_q(j_1, \dots, j_q; p)$, the finite Fourier
decomposition of the generalised Lehmer tuple count $\mathcal{M}_{p,q}$, the exact evaluation of
all zero-frequency contributions, and the nonzero-frequency master estimate for Bikram Misra,
Bidisha Roy, and B. Sury, *On existence of generalised Lehmer numbers modulo primes*
(`arXiv:2609.24082`), proved strictly under standard Lean axioms.

## Main declarations

- Hyper-Kloosterman bridge and Deligne bound:
  `Papers.arxiv_2609_24082.lehmerHyperKloosterman_eq_hyperKloostermanSum`,
  `Papers.arxiv_2609_24082.norm_lehmerHyperKloosterman_le_deligne`.
- Fourier decomposition of `lehmerTupleCount`:
  `Papers.arxiv_2609_24082.lehmerTupleCount_eq_main_sub_expSum`,
  `Papers.arxiv_2609_24082.lehmerExpSum_eq_sum_lehmerFreqTerm`,
  `Papers.arxiv_2609_24082.lehmerTupleCount_sub_main_eq_split`.
- Zero-frequency evaluation:
  `Papers.arxiv_2609_24082.lehmerFreqTerm_eq_zero_of_modEq_one`,
  `Papers.arxiv_2609_24082.sum_units_stdAddChar_mul_eq_ite`,
  `Papers.arxiv_2609_24082.lehmerHyperKloosterman_eq_of_card_tupleSupport_lt`,
  `Papers.arxiv_2609_24082.sum_lehmerFreqTerm_fixed_support`,
  `Papers.arxiv_2609_24082.zero_frequency_sum_eq`,
  `Papers.arxiv_2609_24082.lehmerTupleCount_shifted_eq_nonzero_sum`.
- Nonzero-frequency estimate:
  `Papers.arxiv_2609_24082.nonzero_frequency_norm_sum_le`,
  `Papers.arxiv_2609_24082.norm_lehmerTupleCount_shifted_le_sum_absSum_pow`.

## Source correspondence

`main.tex`:
- Section 2, Lemma 2.4 (`\label{Deligne-q}`, lines 625–632):
  `lehmerHyperKloosterman_eq_hyperKloostermanSum`, `norm_lehmerHyperKloosterman_le_deligne`.
- Section 3 (`\label{Mpq-decomposition}`,
  lines 636–674): `lehmerTupleCount_eq_main_sub_expSum`, `lehmerExpSum_eq_sum_lehmerFreqTerm`,
  `lehmerTupleCount_sub_main_eq_split`.
- Section 3.1, Remark 3.1 (`\label{zero-terms-h1}`, lines 687–695):
  `lehmerFreqTerm_eq_zero_of_modEq_one`.
- Section 3.1, Proposition 3.1 (`\label{fixed-support-proposition}`,
  lines 705–771): `sum_units_stdAddChar_mul_eq_ite`,
  `lehmerHyperKloosterman_eq_of_card_tupleSupport_lt`, `sum_lehmerFreqTerm_fixed_support`.
- Section 3.1, Corollary 3.1 (`\label{zero-frequency-corollary}`, lines 778–806):
  `zero_frequency_sum_eq`, `lehmerTupleCount_shifted_eq_nonzero_sum`.
- Section 3.2 (`\label{nonzero-before-A}`, lines 807–822):
  `nonzero_frequency_norm_sum_le`, `norm_lehmerTupleCount_shifted_le_sum_absSum_pow`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2609_24082

open Finset

/-! ### Private `Fin` and algebraic helpers -/

private lemma prod_fin_eq_prod_init_mul_last {M : Type*} [CommMonoid M] {q : ℕ} (hq : 1 ≤ q)
    (g : Fin q → M) :
    (∏ ν : Fin q, g ν) =
      (∏ r : Fin (q - 1), g ⟨r.1, Nat.lt_of_lt_pred r.2⟩) *
        g ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact Fin.prod_univ_castSucc g

private lemma sum_fin_eq_sum_init_add_last {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : 1 ≤ q)
    (g : Fin q → M) :
    (∑ ν : Fin q, g ν) =
      (∑ r : Fin (q - 1), g ⟨r.1, Nat.lt_of_lt_pred r.2⟩) +
        g ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact Fin.sum_univ_castSucc g

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma card_zmod_units_prime (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

private lemma prod_eq_zero_iff_card_tupleSupport_le {p q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (j : Fin q → ZMod p) :
    (∏ ν : Fin q, j ν = 0) ↔ #(tupleSupport j) ≤ q - 1 := by
  constructor
  · intro h0
    obtain ⟨ν₀, -, hν₀⟩ := Finset.prod_eq_zero_iff.mp h0
    have hlt : #(tupleSupport j) < #(Finset.univ : Finset (Fin q)) :=
      Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun hEq ↦ by
            have hmem : ν₀ ∈ tupleSupport j := hEq.symm ▸ Finset.mem_univ ν₀
            exact (mem_tupleSupport.mp hmem) hν₀⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  · intro hle
    have hne : tupleSupport j ≠ Finset.univ := by
      intro hEq
      have hcard : #(tupleSupport j) = q := by
        rw [hEq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨ν₀, hν₀⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      hne (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    rw [Finset.mem_sdiff] at hν₀
    have hj0 : j ν₀ = 0 := not_not.mp (mt mem_tupleSupport.mpr hν₀.2)
    exact Finset.prod_eq_zero (Finset.mem_univ ν₀) hj0

private lemma sum_choose_mul_sub_one_pow (p q : ℕ) (hp : 2 ≤ p) :
    (∑ s ∈ Finset.range q, (q.choose s : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - s)) =
      ∑ i ∈ Finset.range q, (p : ℂ) ^ i := by
  have hp1_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (by omega)
  refine mul_right_cancel₀ hp1_ne ?_
  have hRHS : (∑ i ∈ Finset.range q, (p : ℂ) ^ i) * ((p - 1 : ℕ) : ℂ) = (p : ℂ) ^ q - 1 := by
    rw [hp1_cast, geom_sum_mul]
  have hLHS :
      (∑ s ∈ Finset.range q, (q.choose s : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - s)) *
          ((p - 1 : ℕ) : ℂ) =
        (p : ℂ) ^ q - 1 := by
    rw [Finset.sum_mul]
    have hterm :
        ∀ s ∈ Finset.range q,
          (q.choose s : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - s) * ((p - 1 : ℕ) : ℂ) =
            ((p - 1 : ℕ) : ℂ) ^ (q - s) * (q.choose s : ℂ) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hexp : q - 1 - s + 1 = q - s := by omega
      rw [mul_assoc, ← pow_succ, hexp, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    have hbin := add_pow (1 : ℂ) ((p - 1 : ℕ) : ℂ) q
    rw [hp1_cast] at hbin
    have h1p : (1 : ℂ) + ((p : ℂ) - 1) = (p : ℂ) := by ring
    rw [h1p, ← hp1_cast, Finset.sum_range_succ] at hbin
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one] at hbin
    linear_combination -hbin
  rw [hLHS, hRHS]

/-! ### Hyper-Kloosterman bridge and Deligne bound -/

/-- Identification of the twisted hyper-Kloosterman sum
$K_q(j_1, \dots, j_q; p)$ for units $j_1, \dots, j_q \in (\mathbb{Z}/p\mathbb{Z})^\times$ with
the canonical hyper-Kloosterman sum `AddChar.hyperKloostermanSum` at $a = \prod_{\nu} j_\nu$. -/
theorem lehmerHyperKloosterman_eq_hyperKloostermanSum {p q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (j : Fin q → (ZMod p)ˣ) :
    lehmerHyperKloosterman p q (fun ν ↦ (j ν : ZMod p)) =
      AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) q (∏ ν : Fin q, j ν) := by
  rw [lehmerHyperKloosterman_eq_sum hq, AddChar.hyperKloostermanSum_def]
  let f : (Fin (q - 1) → (ZMod p)ˣ) → (Fin q → (ZMod p)ˣ) := fun a ν ↦
    if hν : ν.1 < q - 1 then j ν * a ⟨ν.1, hν⟩ else j ν * (∏ r : Fin (q - 1), a r)⁻¹
  refine Finset.sum_bij (fun a _ ↦ f a) ?_ ?_ ?_ ?_
  · intro a _
    rw [Units.mem_hyperbolaFinset, prod_fin_eq_prod_init_mul_last hq,
      prod_fin_eq_prod_init_mul_last hq]
    have hinit :
        (∏ r : Fin (q - 1), f a ⟨r.1, Nat.lt_of_lt_pred r.2⟩) =
          (∏ r : Fin (q - 1), j ⟨r.1, Nat.lt_of_lt_pred r.2⟩) * ∏ r : Fin (q - 1), a r := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp [f, r.2]
    have hlast :
        f a ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ =
          j ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ * (∏ r : Fin (q - 1), a r)⁻¹ := by
      simp [f]
    rw [hinit, hlast, mul_assoc, mul_left_comm (∏ r : Fin (q - 1), a r), mul_inv_cancel, mul_one]
  · intro a₁ _ a₂ _ hEq
    funext r
    have hr := congrFun hEq ⟨r.1, Nat.lt_of_lt_pred r.2⟩
    simp only [f, r.2, ↓reduceDIte] at hr
    exact mul_left_cancel hr
  · intro u hu
    rw [Units.mem_hyperbolaFinset] at hu
    let a : Fin (q - 1) → (ZMod p)ˣ := fun r ↦
      (j ⟨r.1, Nat.lt_of_lt_pred r.2⟩)⁻¹ * u ⟨r.1, Nat.lt_of_lt_pred r.2⟩
    refine ⟨a, Finset.mem_univ _, ?_⟩
    funext ν
    by_cases hν : ν.1 < q - 1
    · simp [f, a, hν]
    · have hν_eq : ν = ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := by
        ext
        dsimp
        have := ν.2
        omega
      subst hν_eq
      simp only [f, lt_self_iff_false, ↓reduceDIte]
      have hprod_u := prod_fin_eq_prod_init_mul_last hq u
      have hprod_j := prod_fin_eq_prod_init_mul_last hq j
      rw [hprod_u, hprod_j] at hu
      have hprod_a :
          (∏ r : Fin (q - 1), a r) =
            (∏ r : Fin (q - 1), j ⟨r.1, Nat.lt_of_lt_pred r.2⟩)⁻¹ *
              ∏ r : Fin (q - 1), u ⟨r.1, Nat.lt_of_lt_pred r.2⟩ := by
        simp only [a, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hprod_a, mul_inv, inv_inv]
      have hcancel :
          (∏ r : Fin (q - 1), u ⟨r.1, Nat.lt_of_lt_pred r.2⟩)⁻¹ *
              ((∏ r : Fin (q - 1), u ⟨r.1, Nat.lt_of_lt_pred r.2⟩) *
                u ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) =
            (∏ r : Fin (q - 1), u ⟨r.1, Nat.lt_of_lt_pred r.2⟩)⁻¹ *
              ((∏ r : Fin (q - 1), j ⟨r.1, Nat.lt_of_lt_pred r.2⟩) *
                j ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩) :=
        congrArg ((∏ r : Fin (q - 1), u ⟨r.1, Nat.lt_of_lt_pred r.2⟩)⁻¹ * ·) hu
      rw [inv_mul_cancel_left] at hcancel
      rw [hcancel]
      ac_rfl
  · intro a _
    congr 1
    rw [sum_fin_eq_sum_init_add_last hq]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [f, r.2]
    · simp [f]

/-- Deligne's bound $|K_q(j_1, \dots, j_q; p)| \le q p^{(q - 1)/2}$ for prime $p$, $q \ge 1$,
and any tuple $(j_1, \dots, j_q) \in (\mathbb{Z}/p\mathbb{Z})^q$ with $\prod_\nu j_\nu \ne 0$. -/
theorem norm_lehmerHyperKloosterman_le_deligne {p q : ℕ} [Fact p.Prime] (hq : 1 ≤ q)
    (j : Fin q → ZMod p) (hj : ∏ ν : Fin q, j ν ≠ 0) :
    ‖lehmerHyperKloosterman p q j‖ ≤ (q : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2) := by
  have hj_ne : ∀ ν : Fin q, j ν ≠ 0 := fun ν h0 ↦
    hj (Finset.prod_eq_zero (Finset.mem_univ ν) h0)
  let ju : Fin q → (ZMod p)ˣ := fun ν ↦ Units.mk0 (j ν) (hj_ne ν)
  have hj_eq : (fun ν : Fin q ↦ (ju ν : ZMod p)) = j := by
    funext ν
    simp [ju]
  rw [← hj_eq, lehmerHyperKloosterman_eq_hyperKloostermanSum hq ju]
  exact AddChar.norm_hyperKloostermanSum_zmod_prime_le_deligne p hq (∏ ν : Fin q, ju ν)

/-! ### Fourier decomposition of `lehmerTupleCount` -/

/-- Character-sum decomposition
$\mathcal{M}_{p,q} = \frac{q - 1}{q}(p - 1)^{q - 1} - \frac{1}{q} \sum_{m=1}^{q-1} E_{p,q}^{(m)}$
for prime $p$ and $q \ge 1$. -/
theorem lehmerTupleCount_eq_main_sub_expSum {p q : ℕ} [Fact p.Prime] (hq : 1 ≤ q) :
    (lehmerTupleCount p q : ℂ) =
      ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) -
        (1 / (q : ℂ)) * ∑ m ∈ Finset.Ico 1 q, lehmerExpSum p q m := by
  classical
  rw [lehmerTupleCount_eq_sum_ite]
  simp_rw [← lehmerTupleCharacteristic_eq_ite hq, sub_div, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      card_zmod_units_prime p, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  · simp_rw [lehmerExpSum_def, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm, one_mul, mul_comm]

private lemma primRootUnity_pow_val_eq_sum_mixedGaussSum {p q : ℕ} [NeZero p] (m : ℕ)
    (a : (ZMod p)ˣ) :
    primRootUnity q ^ (m * (a : ZMod p).val) =
      (1 / (p : ℂ)) *
        ∑ j : ZMod p,
          ZMod.stdAddChar (j * (a : ZMod p)) * lehmerMixedGaussSum p q m j := by
  rw [primRootUnity_pow_val_eq_fourier, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lehmerMixedGaussSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsub : j * ((a : ZMod p) - (r : ZMod p)) = j * (a : ZMod p) + -(j * (r : ZMod p)) := by
    ring
  rw [hsub, AddChar.map_add_eq_mul]
  ring

/-- Finite Fourier expansion
$E_{p,q}^{(m)} = \frac{1}{p^q} \sum_{\mathbf{j} \in (\mathbb{Z}/p\mathbb{Z})^q}
E_{p,q}^{(m)}(\mathbf{j})$ for prime $p$ and $q \ge 1$. -/
theorem lehmerExpSum_eq_sum_lehmerFreqTerm {p q m : ℕ} [Fact p.Prime] (hq : 1 ≤ q) :
    lehmerExpSum p q m =
      (1 / ((p : ℂ) ^ q)) * ∑ j : Fin q → ZMod p, lehmerFreqTerm p q m j := by
  rw [lehmerExpSum_def]
  let u : (Fin (q - 1) → (ZMod p)ˣ) → (Fin q → (ZMod p)ˣ) := fun a ν ↦
    if hν : ν.1 < q - 1 then a ⟨ν.1, hν⟩ else (∏ r : Fin (q - 1), a r)⁻¹
  have hterm :
      ∀ a : Fin (q - 1) → (ZMod p)ˣ,
        primRootUnity q ^ (m * lehmerTupleSum a) =
          (1 / ((p : ℂ) ^ q)) *
            ∑ j : Fin q → ZMod p,
              ZMod.stdAddChar (∑ ν : Fin q, j ν * (u a ν : ZMod p)) *
                ∏ ν : Fin q, lehmerMixedGaussSum p q m (j ν) := by
    intro a
    have hpow :
        primRootUnity q ^ (m * lehmerTupleSum a) =
          ∏ ν : Fin q, primRootUnity q ^ (m * (u a ν : ZMod p).val) := by
      rw [prod_fin_eq_prod_init_mul_last hq, lehmerTupleSum_def, mul_add, pow_add,
        Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [u, r.2]
      · simp [u]
    rw [hpow]
    simp_rw [primRootUnity_pow_val_eq_sum_mixedGaussSum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      one_div_pow, Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib, addChar_map_sum]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, lehmerFreqTerm_def, lehmerHyperKloosterman_eq_sum hq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [sum_fin_eq_sum_init_add_last hq]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [u, r.2]
  · simp [u]

/-- Decomposition of $\mathcal{M}_{p,q} - \frac{q - 1}{q}(p - 1)^{q - 1}$ into zero-product
($\prod_\nu j_\nu = 0$) and nonzero-product ($\prod_\nu j_\nu \ne 0$) frequency sums. -/
theorem lehmerTupleCount_sub_main_eq_split {p q : ℕ} [Fact p.Prime] (hq : 1 ≤ q) :
    (lehmerTupleCount p q : ℂ) -
        ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) =
      -(1 / ((q : ℂ) * (p : ℂ) ^ q)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν = 0),
          ∑ m ∈ Finset.Ico 1 q, lehmerFreqTerm p q m j) -
      (1 / ((q : ℂ) * (p : ℂ) ^ q)) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ∑ m ∈ Finset.Ico 1 q, lehmerFreqTerm p q m j) := by
  rw [lehmerTupleCount_eq_main_sub_expSum hq]
  simp_rw [lehmerExpSum_eq_sum_lehmerFreqTerm hq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q → ZMod p))
      (fun j ↦ ∏ ν : Fin q, j ν = 0)
      (fun j ↦ ∑ m ∈ Finset.Ico 1 q, lehmerFreqTerm p q m j)
  rw [← hsplit]
  ring

/-! ### Zero-frequency contribution -/

/-- When $p \equiv 1 \pmod{q}$ for primes $p, q$ and $1 \le m \le q - 1$, every frequency tuple
with $\prod_\nu j_\nu = 0$ satisfies $E_{p,q}^{(m)}(\mathbf{j}) = 0$. -/
theorem lehmerFreqTerm_eq_zero_of_modEq_one {p q m : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hp1 : p ≡ 1 [MOD q])
    {j : Fin q → ZMod p} (hj : ∏ ν : Fin q, j ν = 0) :
    lehmerFreqTerm p q m j = 0 := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  obtain ⟨ν₀, -, hν₀⟩ := Finset.prod_eq_zero_iff.mp hj
  rw [lehmerFreqTerm_def]
  have hS0 : lehmerMixedGaussSum p q m (j ν₀) = 0 := by
    rw [hν₀, lehmerMixedGaussSum_zero hm1 hmq le_rfl (by omega : 1 ≤ q - 1) hp1,
      lehmerPartialRootSum_one]
  rw [Finset.prod_eq_zero (Finset.mem_univ ν₀) hS0, mul_zero]

/-- Evaluation $\sum_{a \in (\mathbb{Z}/p\mathbb{Z})^\times} \psi(j a) = -1$ if $j \ne 0$ and
$p - 1$ if $j = 0$, for prime $p$. -/
theorem sum_units_stdAddChar_mul_eq_ite {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    ∑ a : (ZMod p)ˣ, ZMod.stdAddChar (j * (a : ZMod p)) =
      if j ≠ 0 then (-1 : ℂ) else ((p - 1 : ℕ) : ℂ) := by
  have hp : p.Prime := Fact.out
  by_cases hj : j = 0
  · subst hj
    simp [card_zmod_units_prime p]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have hfull := sum_stdAddChar_mul_sub_eq_ite j (0 : ZMod p)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj] at hfull
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hsum0 : ∑ a : ZMod p, ZMod.stdAddChar (a * (j - 0)) = 0 :=
      (mul_eq_zero.mp hfull).resolve_left (one_div_ne_zero hpC)
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun a : ZMod p ↦ ZMod.stdAddChar (j * a)) (Finset.mem_univ (0 : ZMod p))
    have htot : ∑ a : ZMod p, ZMod.stdAddChar (j * a) = 0 := by
      rw [← hsum0]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg ZMod.stdAddChar (by ring)
    rw [htot, mul_zero, AddChar.map_zero_eq_one] at hsplit
    have hbij :
        (∑ a : (ZMod p)ˣ, ZMod.stdAddChar (j * (a : ZMod p))) =
          ∑ a ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (j * a) := by
      refine Finset.sum_bij (fun (a : (ZMod p)ˣ) _ ↦ (a : ZMod p)) ?_ ?_ ?_ ?_
      · intro a _
        exact Finset.mem_erase.mpr ⟨a.ne_zero, Finset.mem_univ _⟩
      · intro a₁ _ a₂ _ hEq
        exact Units.ext hEq
      · intro a ha
        exact ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    rw [hbij]
    exact eq_neg_of_add_eq_zero_right hsplit

/-- Closed-form evaluation of degenerate hyper-Kloosterman sums: whenever
$|\mathrm{supp}(\mathbf{j})| \le q - 1$,
$K_q(\mathbf{j}; p) = (-1)^{|\mathrm{supp}(\mathbf{j})|}
(p - 1)^{q - 1 - |\mathrm{supp}(\mathbf{j})|}$. -/
theorem lehmerHyperKloosterman_eq_of_card_tupleSupport_lt {p q : ℕ} [Fact p.Prime]
    (hq : 1 ≤ q) {j : Fin q → ZMod p} (hs : #(tupleSupport j) ≤ q - 1) :
    lehmerHyperKloosterman p q j =
      (-1 : ℂ) ^ #(tupleSupport j) * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #(tupleSupport j)) := by
  let lastIdx : Fin q := ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  rw [lehmerHyperKloosterman_eq_sum hq]
  by_cases hlast : j lastIdx = 0
  · have hsum_eq :
        (∑ a : Fin (q - 1) → (ZMod p)ˣ,
            ZMod.stdAddChar
              ((∑ r : Fin (q - 1), j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (a r : ZMod p)) +
                j lastIdx * (((∏ r : Fin (q - 1), a r)⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          ∏ r : Fin (q - 1),
            if j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ ≠ 0 then (-1 : ℂ) else ((p - 1 : ℕ) : ℂ) := by
      simp_rw [hlast, zero_mul, add_zero, addChar_map_sum]
      rw [← Fintype.prod_sum (fun (r : Fin (q - 1)) (u : (ZMod p)ˣ) ↦
        ZMod.stdAddChar (j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (u : ZMod p)))]
      refine Finset.prod_congr rfl fun r _ ↦ sum_units_stdAddChar_mul_eq_ite _
    rw [hsum_eq]
    let S : Finset (Fin (q - 1)) :=
      Finset.univ.filter fun r : Fin (q - 1) ↦ j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ ≠ 0
    have hprod_ite :
        (∏ r : Fin (q - 1),
            if j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ ≠ 0 then (-1 : ℂ) else ((p - 1 : ℕ) : ℂ)) =
          (-1 : ℂ) ^ #S * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #S) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcomp :
          #(Finset.univ.filter fun r : Fin (q - 1) ↦ ¬ j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ ≠ 0) =
            q - 1 - #S := by
        have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun r : Fin (q - 1) ↦ j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ ≠ 0)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        change #S + _ = q - 1 at hadd
        omega
      rw [hcomp]
    have hcardS : #S = #(tupleSupport j) := by
      refine Finset.card_bij (fun r _ ↦ (⟨r.1, Nat.lt_of_lt_pred r.2⟩ : Fin q)) ?_ ?_ ?_
      · intro r hr
        rw [mem_tupleSupport]
        exact (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ hEq
        exact Fin.ext (Fin.mk.inj hEq)
      · intro ν hν
        have hν_ne : ν ≠ lastIdx := fun hEq ↦ (mem_tupleSupport.mp hν) (hEq ▸ hlast)
        have hν_lt : ν.1 < q - 1 := by
          have : ν.1 ≠ q - 1 := fun hval ↦ hν_ne (Fin.ext hval)
          have := ν.2
          omega
        exact ⟨⟨ν.1, hν_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_tupleSupport.mp hν⟩,
          rfl⟩
    rw [hprod_ite, hcardS]
  · have hlast_mem : lastIdx ∈ tupleSupport j := mem_tupleSupport.mpr hlast
    have hs_pos : 1 ≤ #(tupleSupport j) := Finset.card_pos.mpr ⟨lastIdx, hlast_mem⟩
    have hne_univ : tupleSupport j ≠ Finset.univ := by
      intro hEq
      have : #(tupleSupport j) = q := by rw [hEq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨ν₀, hν₀_mem⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      hne_univ (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    rw [Finset.mem_sdiff] at hν₀_mem
    have hν₀_zero : j ν₀ = 0 := not_not.mp (mt mem_tupleSupport.mpr hν₀_mem.2)
    have hν₀_ne : ν₀ ≠ lastIdx := fun hEq ↦ hlast (hEq ▸ hν₀_zero)
    have hν₀_lt : ν₀.1 < q - 1 := by
      have : ν₀.1 ≠ q - 1 := fun hval ↦ hν₀_ne (Fin.ext hval)
      have := ν₀.2
      omega
    let t : Fin (q - 1) := ⟨ν₀.1, hν₀_lt⟩
    have hjt : j ⟨t.1, Nat.lt_of_lt_pred t.2⟩ = 0 := hν₀_zero
    let e := Equiv.piSplitAt t (fun _ : Fin (q - 1) ↦ (ZMod p)ˣ)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    have hinner :
        ∀ a' : ({r : Fin (q - 1) // r ≠ t} → (ZMod p)ˣ),
          (∑ u : (ZMod p)ˣ,
              ZMod.stdAddChar
                ((∑ r : Fin (q - 1),
                    j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (e.symm (u, a') r : ZMod p)) +
                  j lastIdx *
                    (((∏ r : Fin (q - 1), e.symm (u, a') r)⁻¹ : (ZMod p)ˣ) : ZMod p))) =
            (-1 : ℂ) *
              ∏ r : {r : Fin (q - 1) // r ≠ t},
                ZMod.stdAddChar (j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ * (a' r : ZMod p)) := by
      intro a'
      let b : (ZMod p)ˣ := (∏ r : {r : Fin (q - 1) // r ≠ t}, a' r)⁻¹
      have hterm :
          ∀ u : (ZMod p)ˣ,
            ZMod.stdAddChar
                ((∑ r : Fin (q - 1),
                    j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (e.symm (u, a') r : ZMod p)) +
                  j lastIdx *
                    (((∏ r : Fin (q - 1), e.symm (u, a') r)⁻¹ : (ZMod p)ˣ) : ZMod p)) =
              ZMod.stdAddChar ((j lastIdx * (b : ZMod p)) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ∏ r : {r : Fin (q - 1) // r ≠ t},
                  ZMod.stdAddChar (j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ * (a' r : ZMod p)) := by
        intro u
        have hsum_split :
            (∑ r : Fin (q - 1),
                j ⟨r.1, Nat.lt_of_lt_pred r.2⟩ * (e.symm (u, a') r : ZMod p)) =
              ∑ r : {r : Fin (q - 1) // r ≠ t},
                j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ * (a' r : ZMod p) := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ t, hjt, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [e, Equiv.piSplitAt_symm_apply, r.2]
        have hprod_split :
            (∏ r : Fin (q - 1), e.symm (u, a') r)⁻¹ = b * u⁻¹ := by
          rw [Fintype.prod_eq_mul_prod_subtype_ne _ t]
          have ht_val : e.symm (u, a') t = u := by simp [e]
          have hrest :
              (∏ r : {r : Fin (q - 1) // r ≠ t}, e.symm (u, a') r.1) =
                ∏ r : {r : Fin (q - 1) // r ≠ t}, a' r := by
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            simp [e, Equiv.piSplitAt_symm_apply, r.2]
          rw [ht_val, hrest, mul_inv, mul_comm]
        rw [hsum_split, hprod_split, Units.val_mul, ← mul_assoc, AddChar.map_add_eq_mul,
          addChar_map_sum, mul_comm]
      simp_rw [hterm]
      rw [← Finset.sum_mul]
      congr 1
      have hinv :
          (∑ u : (ZMod p)ˣ,
              ZMod.stdAddChar ((j lastIdx * (b : ZMod p)) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) =
            ∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((j lastIdx * (b : ZMod p)) * (u : ZMod p)) :=
        Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
          (fun u : (ZMod p)ˣ ↦ ZMod.stdAddChar ((j lastIdx * (b : ZMod p)) * (u : ZMod p)))
      rw [hinv, sum_units_stdAddChar_mul_eq_ite]
      have hjb_ne : j lastIdx * (b : ZMod p) ≠ 0 := mul_ne_zero hlast b.ne_zero
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjb_ne h]
    rw [Finset.sum_congr rfl fun a' _ ↦ hinner a', ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (r : {r : Fin (q - 1) // r ≠ t}) (u : (ZMod p)ˣ) ↦
        ZMod.stdAddChar (j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ * (u : ZMod p)))]
    have hprod_eval :
        (∏ r : {r : Fin (q - 1) // r ≠ t},
            ∑ u : (ZMod p)ˣ,
              ZMod.stdAddChar (j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ * (u : ZMod p))) =
          ∏ r : {r : Fin (q - 1) // r ≠ t},
            if j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ ≠ 0 then (-1 : ℂ) else ((p - 1 : ℕ) : ℂ) :=
      Finset.prod_congr rfl fun r _ ↦ sum_units_stdAddChar_mul_eq_ite _
    rw [hprod_eval, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    let S' : Finset {r : Fin (q - 1) // r ≠ t} :=
      Finset.univ.filter fun r : {r : Fin (q - 1) // r ≠ t} ↦
        j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ ≠ 0
    have hcardS' : #S' = #(tupleSupport j) - 1 := by
      have herase : #((tupleSupport j).erase lastIdx) = #(tupleSupport j) - 1 :=
        Finset.card_erase_of_mem hlast_mem
      rw [← herase]
      refine Finset.card_bij (fun r _ ↦ (⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ : Fin q)) ?_ ?_ ?_
      · intro r hr
        refine Finset.mem_erase.mpr ⟨?_, mem_tupleSupport.mpr (Finset.mem_filter.mp hr).2⟩
        intro hEq
        have := Fin.ext_iff.mp hEq
        dsimp [lastIdx] at this
        have := r.1.2
        omega
      · intro r₁ _ r₂ _ hEq
        exact Subtype.ext (Fin.ext (Fin.mk.inj hEq))
      · intro ν hν
        obtain ⟨hν_ne_last, hν_supp⟩ := Finset.mem_erase.mp hν
        have hν_lt : ν.1 < q - 1 := by
          have : ν.1 ≠ q - 1 := fun hval ↦ hν_ne_last (Fin.ext hval)
          have := ν.2
          omega
        have hν_ne_t : (⟨ν.1, hν_lt⟩ : Fin (q - 1)) ≠ t := by
          intro hEq
          have hval : ν = ν₀ := Fin.ext (Fin.mk.inj hEq)
          exact (mem_tupleSupport.mp hν_supp) (hval ▸ hν₀_zero)
        exact ⟨⟨⟨ν.1, hν_lt⟩, hν_ne_t⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_tupleSupport.mp hν_supp⟩, rfl⟩
    have hcard_sub : Fintype.card {r : Fin (q - 1) // r ≠ t} = q - 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
    have hcard_comp :
        #(Finset.univ.filter fun r : {r : Fin (q - 1) // r ≠ t} ↦
            ¬ j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ ≠ 0) =
          q - 1 - #(tupleSupport j) := by
      have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun r : {r : Fin (q - 1) // r ≠ t} ↦ j ⟨r.1.1, Nat.lt_of_lt_pred r.1.2⟩ ≠ 0)
      rw [Finset.card_univ, hcard_sub] at hadd
      change #S' + _ = q - 2 at hadd
      omega
    change (-1 : ℂ) * ((-1 : ℂ) ^ #S' * ((p - 1 : ℕ) : ℂ) ^ _) = _
    rw [hcardS', hcard_comp, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hs_pos]

/-- Exact sum of `lehmerFreqTerm` over all frequency tuples with a prescribed support
$I \subseteq \mathrm{Fin}\,q$ of size $|I| \le q - 1$. -/
theorem sum_lehmerFreqTerm_fixed_support {p q m h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hm1 : 1 ≤ m) (hmq : m ≤ q - 1) (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q])
    {I : Finset (Fin q)} (hI : #I ≤ q - 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ tupleSupport j = I),
        lehmerFreqTerm p q m j =
      ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) * lehmerPartialRootSum q m h ^ q := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hterm :
      ∀ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ tupleSupport j = I),
        lehmerFreqTerm p q m j =
          ((-1 : ℂ) ^ #I * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I)) *
            ∏ ν : Fin q, lehmerMixedGaussSum p q m (j ν) := by
    intro j hj
    have hsupp : tupleSupport j = I := (Finset.mem_filter.mp hj).2
    rw [lehmerFreqTerm_def, lehmerHyperKloosterman_eq_of_card_tupleSupport_lt hq (hsupp ▸ hI),
      hsupp]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  let g : (I → (ZMod p)ˣ) → (Fin q → ZMod p) := fun u ν ↦
    if hν : ν ∈ I then (u ⟨ν, hν⟩ : ZMod p) else 0
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ tupleSupport j = I),
          ∏ ν : Fin q, lehmerMixedGaussSum p q m (j ν)) =
        ∑ u : I → (ZMod p)ˣ,
          (∏ ν : I, lehmerMixedGaussSum p q m (u ν : ZMod p)) *
            lehmerMixedGaussSum p q m 0 ^ (q - #I) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ g u) ?_ ?_ ?_ ?_
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext ν
      rw [mem_tupleSupport]
      by_cases hν : ν ∈ I
      · simp [g, hν, (u ⟨ν, hν⟩).ne_zero]
      · simp [g, hν]
    · intro u₁ _ u₂ _ hEq
      funext ν
      have hν := congrFun hEq ν.1
      simp only [g, ν.2, ↓reduceDIte] at hν
      exact Units.ext hν
    · intro j hj
      have hsupp : tupleSupport j = I := (Finset.mem_filter.mp hj).2
      let u : I → (ZMod p)ˣ := fun ν ↦
        Units.mk0 (j ν.1) (mem_tupleSupport.mp (hsupp.symm ▸ ν.2))
      refine ⟨u, Finset.mem_univ _, ?_⟩
      funext ν
      by_cases hν : ν ∈ I
      · simp [g, u, hν]
      · simp only [g, hν, ↓reduceDIte]
        exact (not_not.mp (mt mem_tupleSupport.mpr (hsupp.symm ▸ hν))).symm
    · intro u _
      rw [← Finset.prod_mul_prod_compl I]
      congr 1
      · rw [← Finset.prod_attach I]
        refine Finset.prod_congr rfl fun ν _ ↦ ?_
        simp [g, ν.2]
      · have hcompl :
            (∏ ν ∈ Iᶜ, lehmerMixedGaussSum p q m (g u ν)) =
              ∏ _ν ∈ Iᶜ, lehmerMixedGaussSum p q m 0 := by
          refine Finset.prod_congr rfl fun ν hν ↦ ?_
          have hnot : ν ∉ I := Finset.mem_compl.mp hν
          simp [g, hnot]
        rw [hcompl, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  rw [hbij, ← Finset.sum_mul,
    ← Fintype.prod_sum (fun (_ : I) (x : (ZMod p)ˣ) ↦ lehmerMixedGaussSum p q m (x : ZMod p))]
  simp_rw [← lehmerMixedTotalSum_eq_sum_units]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    lehmerMixedTotalSum_eq_neg_lehmerPartialRootSum hm1 hmq hh1 hhq hph,
    lehmerMixedGaussSum_zero hm1 hmq hh1 hhq hph]
  have hneg : (-1 : ℂ) ^ #I * (-lehmerPartialRootSum q m h) ^ #I =
      lehmerPartialRootSum q m h ^ #I := by
    rw [← mul_pow]
    simp
  have hpow : lehmerPartialRootSum q m h ^ #I * lehmerPartialRootSum q m h ^ (q - #I) =
      lehmerPartialRootSum q m h ^ q := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : #I ≤ q)]
  calc
    (-1 : ℂ) ^ #I * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) *
        ((-lehmerPartialRootSum q m h) ^ #I * lehmerPartialRootSum q m h ^ (q - #I))
        = ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) *
            (((-1 : ℂ) ^ #I * (-lehmerPartialRootSum q m h) ^ #I) *
              lehmerPartialRootSum q m h ^ (q - #I)) := by ring
    _ = ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) * lehmerPartialRootSum q m h ^ q := by
      rw [hneg, hpow]

/-- Exact total zero-frequency contribution in terms of `lehmerRootPowerSum`:
$\frac{1}{q p^q} \sum_{m=1}^{q-1} \sum_{\prod_\nu j_\nu = 0} E_{p,q}^{(m)}(\mathbf{j}) =
\frac{\sum_{i=0}^{q-1} p^i}{q p^q} \mathcal{C}_q(h)$. -/
theorem zero_frequency_sum_eq {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    (1 / ((q : ℂ) * (p : ℂ) ^ q)) *
        ∑ m ∈ Finset.Ico 1 q,
          ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν = 0),
            lehmerFreqTerm p q m j =
      ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
        lehmerRootPowerSum q h := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hinner :
      ∀ m ∈ Finset.Ico 1 q,
        (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν = 0),
            lehmerFreqTerm p q m j) =
          (∑ i ∈ Finset.range q, (p : ℂ) ^ i) * lehmerPartialRootSum q m h ^ q := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hhmq : m ≤ q - 1 := by omega
    have hfiber :
        (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν = 0),
            lehmerFreqTerm p q m j) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ #I ≤ q - 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ tupleSupport j = I),
              lehmerFreqTerm p q m j := by
      let T : Finset (Finset (Fin q)) :=
        Finset.univ.filter (fun I : Finset (Fin q) ↦ #I ≤ q - 1)
      rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := tupleSupport) (by
          intro j hj
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (prod_eq_zero_iff_card_tupleSupport_le hq j).mp
              (Finset.mem_filter.mp hj).2⟩)]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun ⟨_, hEq⟩ ↦ hEq
      · intro hEq
        exact ⟨(prod_eq_zero_iff_card_tupleSupport_le hq j).mpr
          (hEq ▸ (Finset.mem_filter.mp hI).2), hEq⟩
    rw [hfiber]
    have hprop :
        ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin q) ↦ #I ≤ q - 1),
          (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ tupleSupport j = I),
              lehmerFreqTerm p q m j) =
            ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) * lehmerPartialRootSum q m h ^ q := by
      intro I hI
      exact sum_lehmerFreqTerm_fixed_support hm.1 hhmq hh1 hhq hph (Finset.mem_filter.mp hI).2
    rw [Finset.sum_congr rfl hprop, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range q)
      (g := fun I : Finset (Fin q) ↦ #I) (by
        intro I hI
        rw [Finset.mem_range]
        have := (Finset.mem_filter.mp hI).2
        omega)]
    have hcard_sum :
        ∀ s ∈ Finset.range q,
          (∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin q) ↦ #I ≤ q - 1)).filter
              (fun I ↦ #I = s), ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I)) =
            (q.choose s : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1 - s) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hset :
          (Finset.univ.filter (fun I : Finset (Fin q) ↦ #I ≤ q - 1)).filter (fun I ↦ #I = s) =
            Finset.powersetCard s (Finset.univ : Finset (Fin q)) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        omega
      rw [hset]
      have hconst :
          ∀ I ∈ Finset.powersetCard s (Finset.univ : Finset (Fin q)),
            ((p - 1 : ℕ) : ℂ) ^ (q - 1 - #I) = ((p - 1 : ℕ) : ℂ) ^ (q - 1 - s) := by
        intro I hI
        rw [(Finset.mem_powersetCard.mp hI).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hcard_sum, sum_choose_mul_sub_one_pow p q hp2]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← lehmerRootPowerSum_def]
  ring

/-- Shifted identity expressing $\mathcal{M}_{p,q} - \frac{q - 1}{q}(p - 1)^{q - 1} +
\frac{\sum_{i=0}^{q-1} p^i}{q p^q} \mathcal{C}_q(h)$ purely in terms of nonzero-frequency
tuples $\prod_\nu j_\nu \ne 0$. -/
theorem lehmerTupleCount_shifted_eq_nonzero_sum {p q h : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    (lehmerTupleCount p q : ℂ) -
        ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
          lehmerRootPowerSum q h =
      -(1 / ((q : ℂ) * (p : ℂ) ^ q)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ∑ m ∈ Finset.Ico 1 q, lehmerFreqTerm p q m j := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hsplit := lehmerTupleCount_sub_main_eq_split (p := p) hq
  have hzero := zero_frequency_sum_eq (p := p) hh1 hhq hph
  rw [Finset.sum_comm] at hzero
  rw [hsplit, ← hzero]
  ring

/-! ### Nonzero-frequency estimate -/

/-- Per-frequency nonzero-tuple upper bound
$\frac{1}{q p^q} \sum_{\prod_\nu j_\nu \ne 0} |E_{p,q}^{(m)}(\mathbf{j})| \le
\frac{p^{(q - 1)/2}}{p^q} A_{q,m}^q$. -/
theorem nonzero_frequency_norm_sum_le {p q m : ℕ} [Fact p.Prime] (hq : 1 ≤ q) :
    (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ‖lehmerFreqTerm p q m j‖ ≤
      (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q * lehmerMixedAbsSum p q m ^ q := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hden_nonneg : 0 ≤ 1 / ((q : ℝ) * (p : ℝ) ^ q) := by positivity
  have hstep :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ‖lehmerFreqTerm p q m j‖) ≤
        ((q : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
            ∏ ν : Fin q, ‖lehmerMixedGaussSum p q m (j ν)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [lehmerFreqTerm_def, norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right
      (norm_lehmerHyperKloosterman_le_deligne hq j (Finset.mem_filter.mp hj).2)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hprod_sum :
      (∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ∏ ν : Fin q, ‖lehmerMixedGaussSum p q m (j ν)‖) =
        lehmerMixedAbsSum p q m ^ q := by
    have hbij :
        (∑ u : Fin q → (ZMod p)ˣ, ∏ ν : Fin q, ‖lehmerMixedGaussSum p q m (u ν : ZMod p)‖) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
            ∏ ν : Fin q, ‖lehmerMixedGaussSum p q m (j ν)‖ := by
      refine Finset.sum_bij (fun (u : Fin q → (ZMod p)ˣ) _ ↦ fun ν ↦ (u ν : ZMod p)) ?_ ?_ ?_ ?_
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact Finset.prod_ne_zero_iff.mpr fun ν _ ↦ (u ν).ne_zero
      · intro u₁ _ u₂ _ hEq
        funext ν
        exact Units.ext (congrFun hEq ν)
      · intro j hj
        have hj_ne : ∀ ν : Fin q, j ν ≠ 0 := fun ν h0 ↦
          (Finset.mem_filter.mp hj).2 (Finset.prod_eq_zero (Finset.mem_univ ν) h0)
        refine ⟨fun ν ↦ Units.mk0 (j ν) (hj_ne ν), Finset.mem_univ _, ?_⟩
        funext ν
        simp
      · intro _ _
        rfl
    rw [← hbij,
      ← Fintype.prod_sum (fun (_ : Fin q) (x : (ZMod p)ˣ) ↦
        ‖lehmerMixedGaussSum p q m (x : ZMod p)‖)]
    simp_rw [← lehmerMixedAbsSum_eq_sum_units]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
          ‖lehmerFreqTerm p q m j‖
        ≤ (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
            (((q : ℝ) * (p : ℝ) ^ (((q : ℝ) - 1) / 2)) * lehmerMixedAbsSum p q m ^ q) := by
      rw [← hprod_sum]
      exact mul_le_mul_of_nonneg_left hstep hden_nonneg
    _ = (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q * lehmerMixedAbsSum p q m ^ q := by
      have hqR_ne : (q : ℝ) ≠ 0 := hqR_pos.ne'
      field_simp [hqR_ne]

/-- Master error bound for the shifted generalised Lehmer tuple count in terms of
$\sum_{m=1}^{q-1} A_{q,m}^q$. -/
theorem norm_lehmerTupleCount_shifted_le_sum_absSum_pow {p q h : ℕ}
    [Fact p.Prime] [Fact q.Prime]
    (hh1 : 1 ≤ h) (hhq : h ≤ q - 1) (hph : p ≡ h [MOD q]) :
    ‖(lehmerTupleCount p q : ℂ) -
        ((q - 1 : ℕ) : ℂ) / (q : ℂ) * ((p - 1 : ℕ) : ℂ) ^ (q - 1) +
        ((∑ i ∈ Finset.range q, (p : ℂ) ^ i) / ((q : ℂ) * (p : ℂ) ^ q)) *
          lehmerRootPowerSum q h‖ ≤
      (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q *
        ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_le
  rw [lehmerTupleCount_shifted_eq_nonzero_sum hh1 hhq hph, norm_mul, norm_neg, norm_div,
    norm_one, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hden_nonneg : 0 ≤ 1 / ((q : ℝ) * (p : ℝ) ^ q) := by positivity
  calc
    (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
            ∑ m ∈ Finset.Ico 1 q, lehmerFreqTerm p q m j‖
        = (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
            ‖∑ m ∈ Finset.Ico 1 q,
                ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
                  lehmerFreqTerm p q m j‖ := by
      rw [Finset.sum_comm]
    _ ≤ (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
          ∑ m ∈ Finset.Ico 1 q,
            ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
              ‖lehmerFreqTerm p q m j‖ := by
      refine mul_le_mul_of_nonneg_left ?_ hden_nonneg
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ m ∈ Finset.Ico 1 q,
          (1 / ((q : ℝ) * (p : ℝ) ^ q)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin q → ZMod p ↦ ∏ ν, j ν ≠ 0),
              ‖lehmerFreqTerm p q m j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ m ∈ Finset.Ico 1 q,
          (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q * lehmerMixedAbsSum p q m ^ q :=
      Finset.sum_le_sum fun m _ ↦ nonzero_frequency_norm_sum_le hq
    _ = (p : ℝ) ^ (((q : ℝ) - 1) / 2) / (p : ℝ) ^ q *
          ∑ m ∈ Finset.Ico 1 q, lehmerMixedAbsSum p q m ^ q := (Finset.mul_sum _ _ _).symm

end Papers.arxiv_2609_24082
