module

/-
Source paper attribution (adapted work):
  Title: "On m-fullness in number fields"
  Authors: Michiel Horikx, Marta Pieropan
  Source: arXiv:2610.12543v1, https://arxiv.org/abs/2610.12543v1
  Copyright © 2026 Michiel Horikx, Marta Pieropan.
  License: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
  Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
  Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
    no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12543.IdealBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2610_12543.CountingTool
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Asymptotics for `m`-Full Ideals of Bounded Norm in Number Fields

For a number field $K$ of degree $d_K = [K : \mathbb{Q}]$ with ring of integers $\mathcal{O}_K$,
ideal class group $\mathrm{Cl}(K)$, class number $h_K$, and Dedekind zeta residue $\rho_K$ at
$s = 1$, we formalize under standard Lean axioms the counting functions $N_{m, c}(x)$
(`NumberField.mFullIdealClassCount`) and $N_m(x)$ (`NumberField.mFullIdealCount`) of nonzero
$m$-full integral ideals of norm at most $x$, the error exponents $\nu$
(`NumberField.mFullErrorExp`) and $\mu$ (`NumberField.mFullLogExp`), the class-restricted
asymptotic formula for $N_{m, c}(x)$ via ideal Dirichlet convolution and the Bateman–Grosswald
transfer theorem, the global Euler-product asymptotic for $N_m(x)$, and the specialization to
$m$-full positive integers (`K = ℚ`).

## Main declarations

- `NumberField.mFullIdealClassCount`, `NumberField.finite_mFullIdealClassSet`,
  `NumberField.mFullIdealClassCount_mono`, `NumberField.mFullIdealClassCount_eq_zero_of_lt_one`,
  `NumberField.mFullIdealClassCount_cast_eq_sum`.
- `NumberField.mFullIdealCount`, `NumberField.finite_mFullIdealSet`,
  `NumberField.mFullIdealCount_eq_sum_class`, `NumberField.mFullIdealCount_one_eq_card_idealsLE`.
- `NumberField.mFullErrorExp`, `NumberField.mFullLogExp`, `NumberField.mFullErrorExp_nonneg`,
  `NumberField.mFullLogExp_nonneg`, `NumberField.mFullErrorExp_eq_max`,
  `NumberField.mFullErrorExp_lt_inv`.
- `NumberField.summable_mResidueIdeals_coset_rpow_neg_inv`,
  `NumberField.isBigO_mFullIdealClassCount_sub`,
  `NumberField.isBigO_mFullIdealClassCount_one_sub`,
  `NumberField.isBigO_mFullIdealClassCount_rpow`.
- `NumberField.isBigO_mFullIdealCount_sub`.
- `Nat.IsMFull`, `Nat.mFullCount`, `Nat.mFullCount_eq_mFullIdealCount_rat`,
  `Nat.isBigO_mFullCount_sub`.

## Source correspondence

Formalizes the ideal-counting results of Section 1 and Section 3 of Michiel Horikx and Marta
Pieropan, *On `m`-fullness in number fields*, `arXiv:2610.12543v1`:
- `\eqref{eq:number_full}`: `NumberField.mFullIdealClassCount`,
  `NumberField.mFullIdealClassCount_cast_eq_sum`, `NumberField.mFullIdealCount`,
  `NumberField.mFullIdealCount_eq_sum_class`.
- `\label{thm}`: `NumberField.mFullErrorExp`, `NumberField.mFullLogExp`,
  `NumberField.mFullErrorExp_eq_max`, `NumberField.mFullErrorExp_lt_inv`,
  `NumberField.summable_mResidueIdeals_coset_rpow_neg_inv`,
  `NumberField.isBigO_mFullIdealClassCount_sub`,
  `NumberField.isBigO_mFullIdealClassCount_one_sub`,
  `NumberField.isBigO_mFullIdealClassCount_rpow`.
- `\label{cor}`: `NumberField.isBigO_mFullIdealCount_sub`.
- `\eqref{eq:m-full integers}`: `Nat.IsMFull`, `Nat.mFullCount`,
  `Nat.mFullCount_eq_mFullIdealCount_rat`, `Nat.isBigO_mFullCount_sub`.
-/

public section

attribute [local instance] Classical.propDecidable

open Asymptotics Filter IsDedekindDomain Module NumberField
open scoped nonZeroDivisors NumberField Topology

namespace Papers.arxiv_2610_12543

/-! ### 1. Counting Functions $N_{m, c}(x)$, $N_m(x)$ and Error Exponents $\nu, \mu$ -/

section CountingDefs
variable (K : Type*) [Field K] [NumberField K]

/-- The number $N_m(x)$ of nonzero $m$-full integral ideals of $\mathcal{O}_K$ of absolute norm at
most $x$. -/
noncomputable def mFullIdealCount (m : ℕ) (x : ℝ) : ℕ :=
  ({I : (Ideal (𝓞 K))⁰ |
    Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}).ncard

theorem mFullIdealCount_def (m : ℕ) (x : ℝ) :
    mFullIdealCount K m x =
      ({I : (Ideal (𝓞 K))⁰ |
        Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}).ncard := by
  rw [mFullIdealCount]

/-- The number $N_{m, c}(x)$ of nonzero $m$-full integral ideals of $\mathcal{O}_K$ in the ideal
class $c \in \mathrm{Cl}(K)$ of absolute norm at most $x$. -/
noncomputable def mFullIdealClassCount (m : ℕ) (c : ClassGroup (𝓞 K)) (x : ℝ) : ℕ :=
  ({I : (Ideal (𝓞 K))⁰ |
    Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}).ncard

theorem mFullIdealClassCount_def (m : ℕ) (c : ClassGroup (𝓞 K)) (x : ℝ) :
    mFullIdealClassCount K m c x =
      ({I : (Ideal (𝓞 K))⁰ |
        Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c ∧
          (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}).ncard := by
  rw [mFullIdealClassCount]

/-- Finiteness guard for the defining set of `mFullIdealClassCount K m c x`. -/
theorem finite_mFullIdealClassSet (m : ℕ) (c : ClassGroup (𝓞 K)) (x : ℝ) :
    {I : (Ideal (𝓞 K))⁰ |
      Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}.Finite :=
  (TauCeti.finite_setOf_absNorm_real_le K x).subset fun _ h ↦ h.2.2

/-- Finiteness guard for the defining set of `mFullIdealCount K m x`. -/
theorem finite_mFullIdealSet (m : ℕ) (x : ℝ) :
    {I : (Ideal (𝓞 K))⁰ |
      Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x}.Finite :=
  (TauCeti.finite_setOf_absNorm_real_le K x).subset fun _ h ↦ h.2

private theorem mFullIdealClassCount_eq_card_filter (m : ℕ) (c : ClassGroup (𝓞 K)) (x : ℝ) :
    mFullIdealClassCount K m c x =
      ((TauCeti.idealsLE K x).filter fun I : (Ideal (𝓞 K))⁰ ↦
        Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c).card := by
  have hset : {I : (Ideal (𝓞 K))⁰ |
      Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} =
      ((TauCeti.idealsLE K x).filter fun I : (Ideal (𝓞 K))⁰ ↦
        Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ ClassGroup.mk0 I = c) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, TauCeti.mem_normLE, and_comm,
      and_left_comm]
  rw [mFullIdealClassCount_def, hset, Set.ncard_coe_finset]

private theorem mFullIdealCount_eq_card_filter (m : ℕ) (x : ℝ) :
    mFullIdealCount K m x =
      ((TauCeti.idealsLE K x).filter
        fun I : (Ideal (𝓞 K))⁰ ↦ Ideal.IsMFull m (I : Ideal (𝓞 K))).card := by
  have hset : {I : (Ideal (𝓞 K))⁰ |
      Ideal.IsMFull m (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x} =
      ((TauCeti.idealsLE K x).filter fun I : (Ideal (𝓞 K))⁰ ↦
        Ideal.IsMFull m (I : Ideal (𝓞 K))) := by
    ext I
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, TauCeti.mem_normLE, and_comm]
  rw [mFullIdealCount_def, hset, Set.ncard_coe_finset]

variable {K} in
/-- `mFullIdealClassCount K m c` is monotone in the norm cutoff `x`. -/
theorem mFullIdealClassCount_mono (m : ℕ) (c : ClassGroup (𝓞 K)) :
    Monotone (mFullIdealClassCount K m c) := fun _ y hxy ↦
  Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.trans hxy⟩)
    (finite_mFullIdealClassSet K m c y)

variable {K} in
/-- `mFullIdealCount K m` is monotone in the norm cutoff `x`. -/
theorem mFullIdealCount_mono (m : ℕ) : Monotone (mFullIdealCount K m) := fun _ y hxy ↦
  Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.trans hxy⟩) (finite_mFullIdealSet K m y)

variable {K} in
/-- Every nonzero integral ideal has absolute norm at least $1$, so `mFullIdealClassCount K m c x`
vanishes for $x < 1$. -/
theorem mFullIdealClassCount_eq_zero_of_lt_one {m : ℕ} {c : ClassGroup (𝓞 K)} {x : ℝ}
    (hx : x < 1) : mFullIdealClassCount K m c x = 0 := by
  rw [mFullIdealClassCount_eq_card_filter, TauCeti.idealsLE_eq_empty_of_lt_one hx,
    Finset.filter_empty, Finset.card_empty]

variable {K} in
/-- Every nonzero integral ideal has absolute norm at least $1$, so `mFullIdealCount K m x`
vanishes for $x < 1$. -/
theorem mFullIdealCount_eq_zero_of_lt_one {m : ℕ} {x : ℝ} (hx : x < 1) :
    mFullIdealCount K m x = 0 := by
  rw [mFullIdealCount_eq_card_filter, TauCeti.idealsLE_eq_empty_of_lt_one hx,
    Finset.filter_empty, Finset.card_empty]

/-- Summatory indicator identity $N_{m, c}(x) = \sum_{N(I) \le x} \mathbf{1}_{\mathcal{F}_m, c}(I)$
for the class-restricted $m$-full ideal counting function. -/
theorem mFullIdealClassCount_cast_eq_sum (m : ℕ) (c : ClassGroup (𝓞 K)) (x : ℝ) :
    (mFullIdealClassCount K m c x : ℝ) =
      ∑ I ∈ TauCeti.idealsLE K x, idealClassInd K (mFullIdeals K m) c I := by
  rw [mFullIdealClassCount_eq_card_filter]
  simp only [idealClassInd_def, mem_mFullIdeals_iff, Finset.sum_boole]

/-- Summatory indicator identity $N_m(x) = \sum_{N(I) \le x} \mathbf{1}_{\mathcal{F}_m}(I)$ for the
total $m$-full ideal counting function. -/
theorem mFullIdealCount_cast_eq_sum (m : ℕ) (x : ℝ) :
    (mFullIdealCount K m x : ℝ) =
      ∑ I ∈ TauCeti.idealsLE K x, if I ∈ mFullIdeals K m then (1 : ℝ) else 0 := by
  rw [mFullIdealCount_eq_card_filter, Finset.sum_boole]
  simp only [mem_mFullIdeals_iff]

/-- Partitioning nonzero $m$-full ideals of norm at most $x$ by their ideal class in
`ClassGroup (𝓞 K)` expresses $N_m(x)$ as $\sum_{c \in \mathrm{Cl}(K)} N_{m, c}(x)$. -/
theorem mFullIdealCount_eq_sum_class (m : ℕ) (x : ℝ) :
    mFullIdealCount K m x = ∑ c : ClassGroup (𝓞 K), mFullIdealClassCount K m c x := by
  apply Nat.cast_injective (R := ℝ)
  rw [mFullIdealCount_cast_eq_sum, Nat.cast_sum]
  simp_rw [mFullIdealClassCount_cast_eq_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun I _ ↦ (sum_idealClassInd_univ (mFullIdeals K m) I).symm

/-- Every ideal is $1$-full, so `mFullIdealCount K 1 x` agrees with `(TauCeti.idealsLE K x).card`.
-/
@[simp] theorem mFullIdealCount_one_eq_card_idealsLE (x : ℝ) :
    mFullIdealCount K 1 x = (TauCeti.idealsLE K x).card := by
  rw [mFullIdealCount_eq_card_filter]
  congr 1
  exact Finset.filter_true_of_mem fun I _ ↦ Ideal.isMFull_one_left (I : Ideal (𝓞 K))

/-- The polynomial error exponent $\nu$ for $m$-full ideal counting in a number field $K$:
equals $1 / (m + 1)$ if $[K : \mathbb{Q}] \le m + 1$, and
$([K : \mathbb{Q}] - 1) / (m [K : \mathbb{Q}])$ otherwise. -/
noncomputable def mFullErrorExp (m : ℕ) : ℝ :=
  if Module.finrank ℚ K ≤ m + 1 then (1 : ℝ) / ((m : ℝ) + 1)
  else ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ))

theorem mFullErrorExp_def (m : ℕ) :
    mFullErrorExp K m =
      if Module.finrank ℚ K ≤ m + 1 then (1 : ℝ) / ((m : ℝ) + 1)
      else ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ)) := by
  rw [mFullErrorExp]

/-- The logarithmic error exponent $\mu$ for $m$-full ideal counting in a number field $K$:
equals $1$ when $[K : \mathbb{Q}] = m + 1$ and $0$ otherwise. -/
noncomputable def mFullLogExp (m : ℕ) : ℝ :=
  if Module.finrank ℚ K = m + 1 then 1 else 0

theorem mFullLogExp_def (m : ℕ) :
    mFullLogExp K m = if Module.finrank ℚ K = m + 1 then 1 else 0 := by
  rw [mFullLogExp]

variable {K}

@[simp, grind =] theorem mFullErrorExp_of_le {m : ℕ} (h : Module.finrank ℚ K ≤ m + 1) :
    mFullErrorExp K m = (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [mFullErrorExp_def, ite_eq_left h]

@[simp, grind =] theorem mFullErrorExp_of_gt {m : ℕ} (h : m + 1 < Module.finrank ℚ K) :
    mFullErrorExp K m = ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ)) := by
  rw [mFullErrorExp_def, ite_eq_right (not_le.mpr h)]

@[simp, grind =] theorem mFullLogExp_of_eq {m : ℕ} (h : Module.finrank ℚ K = m + 1) :
    mFullLogExp K m = 1 := by
  rw [mFullLogExp_def, ite_eq_left h]

@[simp, grind =] theorem mFullLogExp_of_ne {m : ℕ} (h : Module.finrank ℚ K ≠ m + 1) :
    mFullLogExp K m = 0 := by
  rw [mFullLogExp_def, ite_eq_right h]

private theorem div_m_finrank_le_iff {m : ℕ} (hm : 1 ≤ m) :
    ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
      (1 : ℝ) / ((m : ℝ) + 1) ↔ Module.finrank ℚ K ≤ m + 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdpos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [div_le_div_iff₀ (mul_pos hmpos hdpos) (by positivity), one_mul]
  have hcast :
      ((Module.finrank ℚ K : ℝ) - 1) * ((m : ℝ) + 1) ≤ (m : ℝ) * (Module.finrank ℚ K : ℝ) ↔
        (Module.finrank ℚ K : ℝ) ≤ (m : ℝ) + 1 := by
    constructor <;> intro h <;> nlinarith
  rw [hcast, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.cast_le]

private theorem div_m_finrank_eq_iff {m : ℕ} (hm : 1 ≤ m) :
    ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ)) =
      (1 : ℝ) / ((m : ℝ) + 1) ↔ Module.finrank ℚ K = m + 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdpos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [div_eq_div_iff (mul_pos hmpos hdpos).ne' (by positivity), one_mul]
  have hcast :
      ((Module.finrank ℚ K : ℝ) - 1) * ((m : ℝ) + 1) = (m : ℝ) * (Module.finrank ℚ K : ℝ) ↔
        (Module.finrank ℚ K : ℝ) = (m : ℝ) + 1 := by
    constructor <;> intro h <;> nlinarith
  rw [hcast, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Nat.cast_inj]

/-- For $1 \le m$, the error exponent `mFullErrorExp K m` equals
$\max\bigl(1 / (m + 1), ([K : \mathbb{Q}] - 1) / (m [K : \mathbb{Q}])\bigr)$. -/
theorem mFullErrorExp_eq_max {m : ℕ} (hm : 1 ≤ m) :
    mFullErrorExp K m =
      max ((1 : ℝ) / ((m : ℝ) + 1))
        (((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ))) := by
  by_cases hle : Module.finrank ℚ K ≤ m + 1
  · rw [mFullErrorExp_of_le hle, max_eq_left ((div_m_finrank_le_iff hm).mpr hle)]
  · have hgt : m + 1 < Module.finrank ℚ K := Nat.lt_of_not_ge hle
    have hlt := not_le.mp (mt (div_m_finrank_le_iff hm).mp hle)
    rw [mFullErrorExp_of_gt hgt, max_eq_right hlt.le]

/-- For $1 \le m$, `mFullErrorExp K m` is nonnegative. -/
theorem mFullErrorExp_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ mFullErrorExp K m := by
  rw [mFullErrorExp_eq_max hm]
  exact le_trans (by positivity) (le_max_left _ _)

variable (K) in
/-- `mFullLogExp K m` is always nonnegative. -/
theorem mFullLogExp_nonneg (m : ℕ) : 0 ≤ mFullLogExp K m := by
  rw [mFullLogExp_def]
  split_ifs <;> norm_num

/-- For $1 \le m$, the error exponent `mFullErrorExp K m` is strictly less than $1 / m$. -/
theorem mFullErrorExp_lt_inv {m : ℕ} (hm : 1 ≤ m) : mFullErrorExp K m < (m : ℝ)⁻¹ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdpos : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  rw [mFullErrorExp_eq_max hm, max_lt_iff, ← one_div]
  refine ⟨one_div_lt_one_div_of_lt hmpos (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hmpos hdpos) hmpos]
  nlinarith

end CountingDefs

/-! ### 2. Asymptotic Formula in a Fixed Ideal Class -/

section ClassAsymptotic

private theorem tsum_subtype_pred_eq_tsum_ite {α : Type*} (P : α → Prop) [DecidablePred P]
    (g : α → ℝ) :
    (∑' x : {x : α // P x}, g x.1) = ∑' x : α, if P x then g x else 0 := by
  let s : Set α := Set.ofPred P
  let e : {x : α // P x} ≃ s :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_ofPred_eq.mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_ofPred_eq.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (Equiv.tsum_eq e (fun x : s ↦ g x.1)).trans ?_
  rw [tsum_subtype s g]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : P x
  · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hx), ite_eq_left hx]
  · rw [Set.indicator_of_notMem (mt Set.mem_ofPred_eq.mp hx), ite_eq_right hx]

variable {K : Type*} [Field K]

private theorem mem_classGroupPowRange_mul_inv_iff {m : ℕ} (c d : ClassGroup (𝓞 K)) :
    c * d⁻¹ ∈ classGroupPowRange K m ↔ ∃ u : ClassGroup (𝓞 K), d = c * u ^ m := by
  rw [mem_classGroupPowRange_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v⁻¹, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩⟩
  · rw [inv_pow, hv, mul_inv_rev, inv_inv, mul_comm d, ← mul_assoc, mul_inv_cancel, one_mul]
  · rw [inv_pow, hu, mul_inv_rev, mul_comm _ c⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]

variable [NumberField K]

/-- Summability guard for the leading-constant series
$\sum_{I \in \mathcal{R}_m,\, [I] \in c + m\mathrm{Cl}(K)} N(I)^{-1/m}$ (`1 ≤ m`). -/
theorem summable_mResidueIdeals_coset_rpow_neg_inv {m : ℕ} (hm : 1 ≤ m) (c : ClassGroup (𝓞 K)) :
    Summable (fun I : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m} ↦
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) :=
  summable_subtype_mResidueIdeals_and_rpow_neg_inv K hm _

private noncomputable def mFullCosetPiece (m : ℕ) (c d : ClassGroup (𝓞 K))
    (A : (Ideal (𝓞 K))⁰) : ℝ :=
  ∑ p ∈ TauCeti.Ideal.divisorsAntidiagonal A,
    idealClassInd K (mPowerIdeals K m) (c * d⁻¹) p.1 *
      idealClassInd K (mResidueIdeals K m) d p.2

private theorem mFullCosetPiece_eq_one_or_zero {m : ℕ} (hm : 1 ≤ m)
    (c d : ClassGroup (𝓞 K)) (A : (Ideal (𝓞 K))⁰) :
    mFullCosetPiece m c d A = 0 ∨ mFullCosetPiece m c d A = 1 := by
  by_cases hA : A ∈ mFullIdeals K m
  · obtain ⟨⟨I₀, J₀⟩, ⟨hI₀, hJ₀, hmul₀⟩, huniq⟩ := existsUnique_mul_mem_mResidue_and_mPower hm hA
    have hp₀ : (J₀, I₀) ∈ TauCeti.Ideal.divisorsAntidiagonal A :=
      TauCeti.Ideal.mem_divisorsAntidiagonal.mpr (mul_comm J₀ I₀ ▸ hmul₀)
    have hsum : mFullCosetPiece m c d A =
        idealClassInd K (mPowerIdeals K m) (c * d⁻¹) J₀ *
          idealClassInd K (mResidueIdeals K m) d I₀ := by
      rw [mFullCosetPiece, Finset.sum_eq_single (J₀, I₀)]
      · intro p hp hpne
        by_cases hp1 : p.1 ∈ mPowerIdeals K m ∧ p.2 ∈ mResidueIdeals K m
        · have heq := huniq (p.2, p.1)
            ⟨hp1.2, hp1.1, mul_comm p.2 p.1 ▸ TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp⟩
          exact absurd (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1) hpne
        · rcases not_and_or.mp hp1 with h1 | h2
          · rw [idealClassInd_of_not (fun h ↦ h1 h.1), zero_mul]
          · rw [idealClassInd_of_not (fun h ↦ h2 h.1), mul_zero]
      · exact fun hnot ↦ absurd hp₀ hnot
    rw [hsum, idealClassInd_def, idealClassInd_def]
    split_ifs <;> simp
  · rw [mFullCosetPiece]
    refine Or.inl (Finset.sum_eq_zero fun p hp ↦ ?_)
    by_cases hp1 : p.1 ∈ mPowerIdeals K m ∧ p.2 ∈ mResidueIdeals K m
    · have hmem : p.2 * p.1 ∈ mFullIdeals K m :=
        mFullIdealsEquiv_apply_coe hm (⟨p.2, hp1.2⟩, ⟨p.1, hp1.1⟩) ▸
          (mFullIdealsEquiv K hm (⟨p.2, hp1.2⟩, ⟨p.1, hp1.1⟩)).2
      have hprod : p.2 * p.1 = A :=
        (mul_comm p.2 p.1).trans (TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp)
      exact absurd (hprod ▸ hmem) hA
    · rcases not_and_or.mp hp1 with h1 | h2
      · rw [idealClassInd_of_not (fun h ↦ h1 h.1), zero_mul]
      · rw [idealClassInd_of_not (fun h ↦ h2 h.1), mul_zero]

private theorem sum_mFullCosetPiece_eq_idealClassInd {m : ℕ} (hm : 1 ≤ m)
    (c : ClassGroup (𝓞 K)) (A : (Ideal (𝓞 K))⁰) :
    (∑ d ∈ Finset.univ.filter (fun d : ClassGroup (𝓞 K) ↦ c * d⁻¹ ∈ classGroupPowRange K m),
        mFullCosetPiece m c d A) = idealClassInd K (mFullIdeals K m) c A := by
  by_cases hA : A ∈ mFullIdeals K m ∧ ClassGroup.mk0 A = c
  · obtain ⟨hAm, hAc⟩ := hA
    obtain ⟨⟨I₀, J₀⟩, ⟨hI₀, hJ₀, hmul₀⟩, huniq⟩ := existsUnique_mul_mem_mResidue_and_mPower hm hAm
    have hJc : ClassGroup.mk0 J₀ = c * (ClassGroup.mk0 I₀)⁻¹ := by
      rw [← hAc, ← hmul₀, map_mul, mul_comm (ClassGroup.mk0 I₀), mul_inv_cancel_right]
    have hd₀ : ClassGroup.mk0 I₀ ∈
        Finset.univ.filter (fun d : ClassGroup (𝓞 K) ↦ c * d⁻¹ ∈ classGroupPowRange K m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hJc ▸ mk0_mem_classGroupPowRange_of_mem_mPowerIdeals hm hJ₀⟩
    rw [idealClassInd_of_mem hAm hAc, Finset.sum_eq_single (ClassGroup.mk0 I₀)]
    · rw [mFullCosetPiece, Finset.sum_eq_single (J₀, I₀)]
      · rw [idealClassInd_of_mem hJ₀ hJc, idealClassInd_of_mem hI₀ rfl, mul_one]
      · intro p hp hpne
        by_cases hp1 : p.1 ∈ mPowerIdeals K m ∧ p.2 ∈ mResidueIdeals K m
        · have heq := huniq (p.2, p.1)
            ⟨hp1.2, hp1.1, mul_comm p.2 p.1 ▸ TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp⟩
          exact absurd (Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1) hpne
        · rcases not_and_or.mp hp1 with h1 | h2
          · rw [idealClassInd_of_not (fun h ↦ h1 h.1), zero_mul]
          · rw [idealClassInd_of_not (fun h ↦ h2 h.1), mul_zero]
      · exact fun hnot ↦ absurd
          (TauCeti.Ideal.mem_divisorsAntidiagonal.mpr (mul_comm J₀ I₀ ▸ hmul₀)) hnot
    · intro d _ hdne
      rw [mFullCosetPiece]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      by_cases hp1 : p.1 ∈ mPowerIdeals K m ∧ p.2 ∈ mResidueIdeals K m
      · have heq := huniq (p.2, p.1)
          ⟨hp1.2, hp1.1, mul_comm p.2 p.1 ▸ TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp⟩
        have hp2 : p.2 = I₀ := (Prod.mk.inj heq).1
        rw [hp2, idealClassInd_of_not (fun h ↦ hdne h.2.symm), mul_zero]
      · rcases not_and_or.mp hp1 with h1 | h2
        · rw [idealClassInd_of_not (fun h ↦ h1 h.1), zero_mul]
        · rw [idealClassInd_of_not (fun h ↦ h2 h.1), mul_zero]
    · exact fun hnot ↦ absurd hd₀ hnot
  · rw [idealClassInd_of_not hA]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [mFullCosetPiece]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hp1 : (p.1 ∈ mPowerIdeals K m ∧ ClassGroup.mk0 p.1 = c * d⁻¹) ∧
        (p.2 ∈ mResidueIdeals K m ∧ ClassGroup.mk0 p.2 = d)
    · obtain ⟨⟨h1m, h1c⟩, ⟨h2m, h2c⟩⟩ := hp1
      have hpA := TauCeti.Ideal.mem_divisorsAntidiagonal.mp hp
      have hAm : A ∈ mFullIdeals K m := by
        rw [← hpA, mul_comm]
        exact mFullIdealsEquiv_apply_coe hm (⟨p.2, h2m⟩, ⟨p.1, h1m⟩) ▸
          (mFullIdealsEquiv K hm (⟨p.2, h2m⟩, ⟨p.1, h1m⟩)).2
      have hAc : ClassGroup.mk0 A = c := by
        rw [← hpA, map_mul, h1c, h2c, inv_mul_cancel_right]
      exact absurd ⟨hAm, hAc⟩ hA
    · rcases not_and_or.mp hp1 with h1 | h2
      · rw [idealClassInd_of_not h1, zero_mul]
      · rw [idealClassInd_of_not h2, mul_zero]

private theorem isBigO_sum_idealsLE_mFullCosetPiece_sub {m : ℕ} (hm : 1 ≤ m)
    {c d : ClassGroup (𝓞 K)} (hd : c * d⁻¹ ∈ classGroupPowRange K m) :
    (fun x : ℝ ↦ (∑ A ∈ TauCeti.idealsLE K x, mFullCosetPiece m c d A) -
        (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ)) *
          (∑' I : (Ideal (𝓞 K))⁰, idealClassInd K (mResidueIdeals K m) d I *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) *
          x ^ ((m : ℝ)⁻¹)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  let a : (Ideal (𝓞 K))⁰ → ℝ := idealClassInd K (mPowerIdeals K m) (c * d⁻¹)
  let b : (Ideal (𝓞 K))⁰ → ℝ := idealClassInd K (mResidueIdeals K m) d
  let f : (Ideal (𝓞 K))⁰ → ℝ := mFullCosetPiece m c d
  have ha_bd : ∀ I : (Ideal (𝓞 K))⁰, ‖(a I : ℂ)‖ ≤ 1 := fun I ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (idealClassInd_nonneg _ _ I)]
    exact idealClassInd_le_one _ _ I
  have hb_bd : ∀ I : (Ideal (𝓞 K))⁰, ‖(b I : ℂ)‖ ≤ 1 := fun I ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (idealClassInd_nonneg _ _ I)]
    exact idealClassInd_le_one _ _ I
  have hf_bd : ∀ A : (Ideal (𝓞 K))⁰, ‖(f A : ℂ)‖ ≤ 1 := fun A ↦ by
    rcases mFullCosetPiece_eq_one_or_zero hm c d A with h | h <;> simp [f, h]
  have hmul : ∃ C > (0 : ℝ), ∀ s : ℂ, C ≤ s.re →
      (∑' I : (Ideal (𝓞 K))⁰, (a I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
        (∑' I : (Ideal (𝓞 K))⁰, (b I : ℂ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) =
      ∑' A : (Ideal (𝓞 K))⁰, (f A : ℂ) / (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s := by
    refine ⟨2, zero_lt_two, fun s hs ↦ ?_⟩
    let aC : TauCeti.IdealArithmeticFunction K := fun I ↦ (a I : ℂ)
    let bC : TauCeti.IdealArithmeticFunction K := fun I ↦ (b I : ℂ)
    have hsa : Summable (TauCeti.idealTerm K aC s) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re ha_bd (by linarith)
    have hsb : Summable (TauCeti.idealTerm K bC s) :=
      TauCeti.summable_idealTerm_of_bounded_of_one_lt_re hb_bd (by linarith)
    have hconv : aC.convolution bC = fun A ↦ (f A : ℂ) := by
      funext A
      simp [TauCeti.IdealArithmeticFunction.convolution_apply, aC, bC, a, b, f, mFullCosetPiece]
    have htsum := (TauCeti.tsum_idealTerm_convolution hsa hsb).symm
    rw [hconv] at htsum
    simpa only [TauCeti.idealTerm_def, aC, bC] using htsum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ K := by
    exact_mod_cast (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K)))
  let lamErr : ℝ := ((Module.finrank ℚ K : ℝ) - 1) / ((m : ℝ) * (Module.finrank ℚ K : ℝ))
  let ν : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
  have hlam : 0 ≤ lamErr := div_nonneg (by linarith) (by positivity)
  have hν : 0 ≤ ν := by positivity
  have hlt : ν < (m : ℝ)⁻¹ := by
    dsimp only [ν]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt hmpos (by linarith)
  have ha_sum : (fun x : ℝ ↦ (∑ I ∈ TauCeti.idealsLE K x, a I) -
      (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ)) *
        x ^ ((m : ℝ)⁻¹)) =O[Filter.atTop]
        (fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ (0 : ℝ)) := by
    simpa only [Real.rpow_zero, mul_one] using isBigO_sum_idealsLE_mPowerIdeals_sub_of_mem hm hd
  have hBG := isBigO_sum_idealsLE_real_sub_of_lt
    (fun I ↦ idealClassInd_nonneg _ _ I)
    (definesConvergentDirichletSeries_of_bounded ha_bd)
    (definesConvergentDirichletSeries_of_bounded hf_bd)
    hmul
    (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ))
    hlam le_rfl hν hlt ha_sum (isBigO_sum_idealsLE_mResidueIdeals hm d)
  have hlog : (if ν < lamErr then (0 : ℝ) else if lamErr = ν then (0 : ℝ) + 1 else 0) =
      mFullLogExp K m := by
    by_cases heq : Module.finrank ℚ K = m + 1
    · have hle_eq : lamErr = ν := (div_m_finrank_eq_iff hm).mpr heq
      rw [mFullLogExp_of_eq heq, ite_eq_right (by linarith), ite_eq_left hle_eq, zero_add]
    · rw [mFullLogExp_of_ne heq]
      have hne : lamErr ≠ ν := mt (div_m_finrank_eq_iff hm).mp heq
      by_cases h1 : ν < lamErr
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right hne]
  have hmax : max lamErr ν = mFullErrorExp K m := by
    rw [max_comm, mFullErrorExp_eq_max hm]
  refine hBG.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [f, b]
    congr 3
    refine tsum_congr fun I ↦ ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), ← one_div, neg_div]
  · rw [hmax, hlog]

private theorem isBigO_mFullIdealClassCount_sub_of_one_le {m : ℕ} (hm : 1 ≤ m)
    (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ (mFullIdealClassCount K m c x : ℝ) -
        x ^ ((m : ℝ)⁻¹) *
          (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
            (classNumber K : ℝ)) *
          ∑' I : {I : (Ideal (𝓞 K))⁰ //
              I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m},
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  let S := Finset.univ.filter (fun d : ClassGroup (𝓞 K) ↦ c * d⁻¹ ∈ classGroupPowRange K m)
  let α₀ : ℝ := dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
    (classNumber K : ℝ)
  have hsum_O := IsBigO.sum (s := S) fun d hd ↦
    isBigO_sum_idealsLE_mFullCosetPiece_sub (K := K) hm (Finset.mem_filter.mp hd).2
  have hsumm : ∀ d ∈ S, Summable (fun I : (Ideal (𝓞 K))⁰ ↦
      idealClassInd K (mResidueIdeals K m) d I *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) := fun d _ ↦ by
    refine (summable_mResidueIdeals_rpow_neg_inv K hm).of_nonneg_of_le
      (fun I ↦ mul_nonneg (idealClassInd_nonneg _ _ I) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      fun I ↦ ?_
    by_cases hI : I ∈ mResidueIdeals K m
    · rw [ite_eq_left hI]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (idealClassInd_le_one _ _ I)
    · rw [ite_eq_right hI, idealClassInd_of_not (fun h ↦ hI h.1), zero_mul]
  let P : (Ideal (𝓞 K))⁰ → Prop :=
    fun I ↦ I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m
  have htsum_eq : (∑ d ∈ S, ∑' I : (Ideal (𝓞 K))⁰,
      idealClassInd K (mResidueIdeals K m) d I *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =
      ∑' I : {I : (Ideal (𝓞 K))⁰ // P I},
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
    rw [← Summable.tsum_finsetSum hsumm, tsum_subtype_pred_eq_tsum_ite P
      (fun I : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))]
    refine tsum_congr fun I ↦ ?_
    rw [← Finset.sum_mul]
    by_cases hIP : P I
    · have ⟨hIm, hu⟩ := hIP
      have hdI : ClassGroup.mk0 I ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_classGroupPowRange_mul_inv_iff c _).mpr hu⟩
      rw [ite_eq_left hIP, Finset.sum_eq_single (ClassGroup.mk0 I)
        (fun d _ hdne ↦ idealClassInd_of_not fun h ↦ hdne h.2.symm)
        (fun hnot ↦ absurd hdI hnot), idealClassInd_of_mem hIm rfl, one_mul]
    · rw [ite_eq_right hIP]
      have hzero : (∑ d ∈ S, idealClassInd K (mResidueIdeals K m) d I) = 0 :=
        Finset.sum_eq_zero fun d hd ↦ idealClassInd_of_not fun ⟨hIm, hId⟩ ↦
          hIP ⟨hIm, (mem_classGroupPowRange_mul_inv_iff c _).mp
            (hId.symm ▸ (Finset.mem_filter.mp hd).2)⟩
      rw [hzero, zero_mul]
  refine hsum_O.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  have hlhs : (∑ d ∈ S, ∑ A ∈ TauCeti.idealsLE K x, mFullCosetPiece m c d A) =
      (mFullIdealClassCount K m c x : ℝ) := by
    rw [Finset.sum_comm, mFullIdealClassCount_cast_eq_sum]
    exact Finset.sum_congr rfl fun A _ ↦ sum_mFullCosetPiece_eq_idealClassInd hm c A
  have hrhs : (∑ d ∈ S, α₀ * (∑' I : (Ideal (𝓞 K))⁰,
      idealClassInd K (mResidueIdeals K m) d I *
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) * x ^ ((m : ℝ)⁻¹)) =
      x ^ ((m : ℝ)⁻¹) * α₀ *
        ∑' I : {I : (Ideal (𝓞 K))⁰ // P I},
          (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, htsum_eq]
    ring
  dsimp only [α₀, P] at hrhs
  rw [hlhs, hrhs]

/-- **Asymptotic count of $m$-full ideals in a prescribed ideal class**: for $m \ge 2$ and
$c \in \mathrm{Cl}(K)$, the number $N_{m, c}(x)$ of nonzero $m$-full integral ideals of
$\mathcal{O}_K$ in class $c$ with norm at most $x$ satisfies
$$N_{m, c}(x) = x^{1/m} \frac{\rho_K \, \#\mathrm{Cl}(K)[m]}{h_K}
  \sum_{\substack{I \in \mathcal{R}_m \\ [I] \in c + m\mathrm{Cl}(K)}} N(I)^{-1/m}
  + O\bigl(x^\nu (\log(x + 1))^\mu\bigr).$$ -/
theorem isBigO_mFullIdealClassCount_sub {m : ℕ} (hm : 2 ≤ m) (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ (mFullIdealClassCount K m c x : ℝ) -
        x ^ ((m : ℝ)⁻¹) *
          (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
            (classNumber K : ℝ)) *
          ∑' I : {I : (Ideal (𝓞 K))⁰ //
              I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m},
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) :=
  isBigO_mFullIdealClassCount_sub_of_one_le (by omega) c

/-- Principal-class specialization ($c = 1$) of `isBigO_mFullIdealClassCount_sub`: the coset
condition $[I] \in 1 \cdot \mathrm{Cl}(K)^m$ simplifies to
`ClassGroup.mk0 I ∈ classGroupPowRange K m`. -/
theorem isBigO_mFullIdealClassCount_one_sub {m : ℕ} (hm : 2 ≤ m) :
    (fun x : ℝ ↦ (mFullIdealClassCount K m 1 x : ℝ) -
        x ^ ((m : ℝ)⁻¹) *
          (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
            (classNumber K : ℝ)) *
          ∑' I : {I : (Ideal (𝓞 K))⁰ //
              I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m},
            (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  let e : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = 1 * u ^ m} ≃
      {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ClassGroup.mk0 I ∈ classGroupPowRange K m} :=
    { toFun := fun I ↦ ⟨I.1, I.2.1, by
        obtain ⟨u, hu⟩ := I.2.2
        exact mem_classGroupPowRange_iff.mpr ⟨u, by simpa using hu.symm⟩⟩
      invFun := fun I ↦ ⟨I.1, I.2.1, by
        obtain ⟨u, hu⟩ := mem_classGroupPowRange_iff.mp I.2.2
        exact ⟨u, by simp [hu]⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have heq := Equiv.tsum_eq e
    (fun I ↦ (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))
  refine (isBigO_mFullIdealClassCount_sub (K := K) hm 1).congr'
    (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  congr 2

/-- Power upper bound $N_{m, c}(x) = O(x^{1/m})$ valid for all $1 \le m$ and all
$c \in \mathrm{Cl}(K)$. -/
theorem isBigO_mFullIdealClassCount_rpow {m : ℕ} (hm : 1 ≤ m) (c : ClassGroup (𝓞 K)) :
    (fun x : ℝ ↦ (mFullIdealClassCount K m c x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) := by
  have hsub := isBigO_mFullIdealClassCount_sub_of_one_le (K := K) hm c
  set δ : ℝ := (m : ℝ)⁻¹ - mFullErrorExp K m
  have hδ : 0 < δ := sub_pos.mpr (mFullErrorExp_lt_inv hm)
  have hlog : (fun x : ℝ ↦ Real.log (x + 1) ^ mFullLogExp K m) =O[Filter.atTop]
      (fun x : ℝ ↦ (x + 1) ^ δ) :=
    ((isLittleO_log_rpow_rpow_atTop (mFullLogExp K m) hδ).comp_tendsto
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).isBigO
  have hshift : (fun x : ℝ ↦ (x + 1) ^ δ) =O[Filter.atTop] (fun x : ℝ ↦ x ^ δ) := by
    refine IsBigO.of_bound ((2 : ℝ) ^ δ) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _), ← Real.mul_rpow (by norm_num) hx0]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
  have herr : (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) =O[atTop]
      (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) := by
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ mFullErrorExp K m) atTop).mul
      (hlog.trans hshift)).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    dsimp only [δ]
    ring_nf
  set M : ℝ := (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
      (classNumber K : ℝ)) *
    ∑' I : {I : (Ideal (𝓞 K))⁰ //
        I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m},
      (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
  have hmain : (fun x : ℝ ↦ M * x ^ ((m : ℝ)⁻¹)) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ ((m : ℝ)⁻¹)) atTop).const_mul_left M
  refine ((hsub.trans herr).add hmain).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only [M]
  ring

end ClassAsymptotic

/-! ### 3. Global Asymptotic Formula with Euler Product -/

/-- **Global asymptotic count of $m$-full ideals of bounded norm**: for every number field $K$ and
every $1 \le m$, the number $N_m(x)$ of nonzero $m$-full integral ideals of $\mathcal{O}_K$ of
absolute norm at most $x$ satisfies
$$N_m(x) = x^{1/m} \rho_K \prod_{\mathfrak{p}}
  \left(1 + \sum_{i = m + 1}^{2m - 1} N(\mathfrak{p})^{-i/m}\right)
  + O\bigl(x^\nu (\log(x + 1))^\mu\bigr).$$ -/
theorem isBigO_mFullIdealCount_sub {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (mFullIdealCount K m x : ℝ) -
        x ^ ((m : ℝ)⁻¹) * dedekindZeta_residue K *
          ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ)))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ mFullErrorExp K m * Real.log (x + 1) ^ mFullLogExp K m) := by
  have hsum_O := IsBigO.sum (s := (Finset.univ : Finset (ClassGroup (𝓞 K)))) fun c _ ↦
    isBigO_mFullIdealClassCount_sub_of_one_le (K := K) hm c
  let Pc : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰ → Prop := fun c I ↦
    I ∈ mResidueIdeals K m ∧ ∃ u : ClassGroup (𝓞 K), ClassGroup.mk0 I = c * u ^ m
  have hsumm_c : ∀ c ∈ (Finset.univ : Finset (ClassGroup (𝓞 K))),
      Summable (fun I : (Ideal (𝓞 K))⁰ ↦
        if Pc c I then (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
        else 0) := fun c _ ↦ by
    refine (summable_mResidueIdeals_rpow_neg_inv K hm).of_nonneg_of_le
      (fun I ↦ by split_ifs <;> positivity) fun I ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · positivity
    · exact le_rfl
  have hcoset_sum : (∑ c : ClassGroup (𝓞 K), ∑' I : {I : (Ideal (𝓞 K))⁰ // Pc c I},
        (Ideal.absNorm (I.1 : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))) =
      (Nat.card (classGroupPowRange K m) : ℝ) *
        ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
          (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
            (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) := by
    simp_rw [tsum_subtype_pred_eq_tsum_ite (Pc _)
      (fun J : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)))]
    refine (Summable.tsum_finsetSum (s := Finset.univ) hsumm_c).symm.trans ?_
    rw [← tsum_mResidueIdeals_eq_tprod K hm,
      tsum_subtype_pred_eq_tsum_ite (fun J : (Ideal (𝓞 K))⁰ ↦ J ∈ mResidueIdeals K m)
        (fun J : (Ideal (𝓞 K))⁰ ↦ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))),
      ← tsum_mul_left]
    refine tsum_congr fun I ↦ ?_
    by_cases hI : I ∈ mResidueIdeals K m
    · rw [ite_eq_left hI]
      have hcard : (∑ c : ClassGroup (𝓞 K),
          if Pc c I then (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ))
          else 0) =
          ((Finset.univ.filter (fun c : ClassGroup (𝓞 K) ↦
            c * (ClassGroup.mk0 I)⁻¹ ∈ classGroupPowRange K m)).card : ℝ) *
            (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-(1 : ℝ) / (m : ℝ)) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hiff : Pc c I ↔ c * (ClassGroup.mk0 I)⁻¹ ∈ classGroupPowRange K m := by
          dsimp only [Pc]
          rw [and_iff_right hI, mem_classGroupPowRange_mul_inv_iff]
        by_cases hc : c * (ClassGroup.mk0 I)⁻¹ ∈ classGroupPowRange K m
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc), Nat.cast_one, one_mul]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]
      rw [hcard, card_filter_mul_inv_mem_classGroupPowRange]
    · rw [ite_eq_right hI, mul_zero]
      exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hI h.1
  have hclass_cancel :
      (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ)) *
        (Nat.card (classGroupPowRange K m) : ℝ) = dedekindZeta_residue K := by
    have hmul : (Nat.card (classGroupTorsion K m) : ℝ) * (Nat.card (classGroupPowRange K m) : ℝ) =
        (classNumber K : ℝ) := by
      exact_mod_cast natCard_classGroupTorsion_mul_powRange K m
    have hne : (classNumber K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_pos K).ne'
    calc (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ)) *
          (Nat.card (classGroupPowRange K m) : ℝ)
        = dedekindZeta_residue K *
            ((Nat.card (classGroupTorsion K m) : ℝ) * (Nat.card (classGroupPowRange K m) : ℝ)) /
            (classNumber K : ℝ) := by ring
      _ = dedekindZeta_residue K * (classNumber K : ℝ) / (classNumber K : ℝ) := by rw [hmul]
      _ = dedekindZeta_residue K := mul_div_cancel_right₀ _ hne
  refine hsum_O.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Nat.cast_sum, ← mFullIdealCount_eq_sum_class]
  dsimp only [Pc] at hcoset_sum
  rw [hcoset_sum]
  congr 1
  calc x ^ ((m : ℝ)⁻¹) *
        (dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) / (classNumber K : ℝ)) *
        ((Nat.card (classGroupPowRange K m) : ℝ) *
          ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))))
      = x ^ ((m : ℝ)⁻¹) *
          ((dedekindZeta_residue K * (Nat.card (classGroupTorsion K m) : ℝ) /
              (classNumber K : ℝ)) *
            (Nat.card (classGroupPowRange K m) : ℝ)) *
          ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) := by ring
    _ = x ^ ((m : ℝ)⁻¹) * dedekindZeta_residue K *
          ∏' 𝔭 : HeightOneSpectrum (𝓞 K),
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
              (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ))) := by rw [hclass_cancel]

/-! ### 4. Rational Field Specialization ($K = \mathbb{Q}$) -/

/-- The Dedekind zeta function of $\mathbb{Q}$ has residue $1$ at $s = 1$. -/
@[simp] theorem dedekindZeta_residue_rat : dedekindZeta_residue ℚ = 1 := by
  have h1 := TauCeti.isBigO_card_idealsLE_sub ℚ
  rw [Module.finrank_self, Nat.cast_one, inv_one, sub_self] at h1
  have h2 : (fun x : ℝ ↦ ((TauCeti.idealsLE ℚ x).card : ℝ) - x) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ (0 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hcard : ((TauCeti.idealsLE ℚ x).card : ℝ) = (⌊x⌋₊ : ℝ) := by
      let a : TauCeti.IdealArithmeticFunction ℚ := 1
      have hc : (∑ I ∈ TauCeti.idealsLE ℚ x, a I) = (⌊x⌋₊ : ℂ) := by
        rw [sum_idealsLE_eq_sum_Icc_normCoeff, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℂ))
          fun n hn ↦ TauCeti.normCoeff_one_rat_apply (Finset.mem_Icc.mp hn).1]
        simp
      exact Complex.ofReal_injective (by simpa [a] using hc)
    rw [hcard, Real.rpow_zero, Real.norm_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1), mul_one,
      Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one x]
  have hdiff : (fun x : ℝ ↦ (1 - dedekindZeta_residue ℚ) * x) =O[Filter.atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine (h1.sub h2).congr' (Eventually.of_forall fun x ↦ by ring) ?_
    filter_upwards with x
    rw [Real.rpow_zero]
  by_contra hne
  have hpos : 0 < |1 - dedekindZeta_residue ℚ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨C, hC⟩ := hdiff.bound
  have hlim : Tendsto (fun x : ℝ ↦ |1 - dedekindZeta_residue ℚ| * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hpos tendsto_id
  obtain ⟨x, hx0, hxb, hxgt⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hC.and (hlim.eventually_gt_atTop C))).exists
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ x), norm_one,
    mul_one] at hxb
  linarith

/-- Over $\mathbb{Q}$, $[ \mathbb{Q} : \mathbb{Q} ] = 1 \le m + 1$, so `mFullErrorExp ℚ m` equals
$1 / (m + 1)$ for every $m$. -/
theorem mFullErrorExp_rat (m : ℕ) : mFullErrorExp ℚ m = (1 : ℝ) / ((m : ℝ) + 1) :=
  mFullErrorExp_of_le (by rw [Module.finrank_self]; omega)

/-- Over $\mathbb{Q}$, $[ \mathbb{Q} : \mathbb{Q} ] = 1 \ne m + 1$ for $1 \le m$, so
`mFullLogExp ℚ m` vanishes for all $1 \le m$. -/
theorem mFullLogExp_rat_of_one_le {m : ℕ} (hm : 1 ≤ m) : mFullLogExp ℚ m = 0 :=
  mFullLogExp_of_ne (by rw [Module.finrank_self]; omega)

/-! ### 5. `m`-Full Natural Numbers and Classical Integer Asymptotic -/

namespace Nat

/-- A natural number $n$ is $m$-full if $p^m \mid n$ for every prime divisor $p$ of $n$. -/
def IsMFull (m n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n

theorem isMFull_def (m n : ℕ) : IsMFull m n = (∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n) := by
  rw [IsMFull]

@[grind =] theorem isMFull_iff {m n : ℕ} :
    IsMFull m n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ^ m ∣ n := by
  rw [isMFull_def]

@[simp] theorem isMFull_zero_right (m : ℕ) : IsMFull m 0 :=
  isMFull_iff.mpr fun _ _ _ ↦ dvd_zero _
@[simp] theorem isMFull_one_right (m : ℕ) : IsMFull m 1 :=
  isMFull_iff.mpr fun _ hp hd ↦ absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
@[simp] theorem isMFull_zero_left (n : ℕ) : IsMFull 0 n :=
  isMFull_iff.mpr fun _ _ _ ↦ by simp
@[simp] theorem isMFull_one_left (n : ℕ) : IsMFull 1 n :=
  isMFull_iff.mpr fun _ _ hd ↦ by rwa [pow_one]

/-- Bounded prime-divisor characterization of `Nat.IsMFull m n`, making `Nat.IsMFull` decidable. -/
theorem isMFull_iff_forall_Icc {m n : ℕ} :
    IsMFull m n ↔ n = 0 ∨ ∀ p ∈ Finset.Icc 2 n, p.Prime → p ∣ n → p ^ m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [isMFull_iff, hn, false_or, Finset.mem_Icc]
    exact ⟨fun h p _ hp hd ↦ h p hp hd,
      fun h p hp hd ↦ h p ⟨hp.two_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩ hp hd⟩

/-- Computable decidability instance for `Nat.IsMFull m n`. -/
instance instDecidableIsMFull (m n : ℕ) : Decidable (IsMFull m n) :=
  decidable_of_iff' _ isMFull_iff_forall_Icc

/-- The counting function of positive $m$-full integers up to $x$:
$\#\{1 \le n \le \lfloor x \rfloor_+ : n \text{ is } m\text{-full}\}$. -/
noncomputable def mFullCount (m : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsMFull m)).card

theorem mFullCount_def (m : ℕ) (x : ℝ) :
    mFullCount m x = ((Finset.Icc 1 ⌊x⌋₊).filter (Nat.IsMFull m)).card := by
  rw [mFullCount]

/-- Positive and negative benchmark checks: $8 = 2^3$ is $2$-full, $6 = 2 \cdot 3$ is not $2$-full,
and the $2$-full positive integers up to $10$ are $\{1, 4, 8, 9\}$ (count $4$). -/
theorem isMFull_two_eight_and_not_six :
    Nat.IsMFull 2 8 ∧ ¬ Nat.IsMFull 2 6 ∧ Nat.mFullCount 2 10 = 4 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [mFullCount_def, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  decide

private theorem ideal_span_natCast_isMFull_rat_iff (m n : ℕ) :
    Ideal.IsMFull m (Ideal.span {(n : 𝓞 ℚ)}) ↔ Nat.IsMFull m n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Ideal.isMFull_iff, Nat.isMFull_iff]
    have hn_ne : (n : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hn
    have hdvd_iff : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ),
        Ideal.span {(n : 𝓞 ℚ)} ≤ v.asIdeal ^ k ↔ (Ideal.absNorm v.asIdeal) ^ k ∣ n := by
      intro v k
      have hv_eq : v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} :=
        (Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal).symm
      conv_lhs => rw [hv_eq]
      rw [Ideal.span_singleton_pow, ← Nat.cast_pow, Ideal.span_singleton_le_span_singleton,
        ← map_dvd_iff Rat.ringOfIntegersEquiv, map_natCast, map_natCast, Int.ofNat_dvd]
    refine ⟨fun h p hp hpn ↦ ?_, fun h 𝔭 h𝔭 hle ↦ ?_⟩
    · obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      have h1 : Ideal.span {(n : 𝓞 ℚ)} ≤ v.asIdeal := by
        rw [← pow_one v.asIdeal, hdvd_iff v 1, pow_one, hv]
        exact hpn
      exact hv ▸ (hdvd_iff v m).mp (h v.asIdeal v.isPrime h1)
    · have h𝔭0 : 𝔭 ≠ ⊥ := fun h0 ↦ hn_ne (Ideal.mem_bot.mp (h0 ▸ hle (Ideal.subset_span rfl)))
      let v : HeightOneSpectrum (𝓞 ℚ) := ⟨𝔭, h𝔭, h𝔭0⟩
      have hp : (Ideal.absNorm v.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator v
      have hpn : Ideal.absNorm v.asIdeal ∣ n := by
        simpa using (hdvd_iff v 1).mp (by simpa [v] using hle)
      exact (hdvd_iff v m).mpr (h _ hp hpn)

/-- For $x \ge 0$, the number of $m$-full positive integers up to $x$ coincides with the $m$-full
ideal counting function `mFullIdealCount ℚ m x`. -/
theorem mFullCount_eq_mFullIdealCount_rat {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Nat.mFullCount m x = mFullIdealCount ℚ m x := by
  rw [mFullCount_def, mFullIdealCount_eq_card_filter]
  refine Finset.card_bij
    (fun n hn ↦ (⟨Ideal.span {(n : 𝓞 ℚ)}, by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors,
        ← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv,
        Ideal.map_span, Set.image_singleton, map_natCast, Ideal.absNorm_span_singleton]
      simp; omega⟩ : (Ideal (𝓞 ℚ))⁰))
    (fun n hn ↦ ?_) (fun n₁ _ n₂ _ heq ↦ ?_) (fun I hI ↦ ?_)
  · obtain ⟨hnIcc, hnm⟩ := Finset.mem_filter.mp hn
    have hnorm : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
      rw [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, Ideal.map_span,
        Set.image_singleton, map_natCast, Ideal.absNorm_span_singleton]
      simp
    refine Finset.mem_filter.mpr ⟨?_, (ideal_span_natCast_isMFull_rat_iff m n).mpr hnm⟩
    rw [TauCeti.mem_normLE, hnorm]
    exact (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hnIcc).2
  · have hspan : Ideal.span {(n₁ : 𝓞 ℚ)} = Ideal.span {(n₂ : 𝓞 ℚ)} := congrArg Subtype.val heq
    have hnorm := congrArg Ideal.absNorm hspan
    simpa [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, Ideal.map_span,
      Ideal.absNorm_span_singleton] using hnorm
  · obtain ⟨hIx, hIm⟩ := Finset.mem_filter.mp hI
    let n := Ideal.absNorm (I : Ideal (𝓞 ℚ))
    have hn1 : 1 ≤ n := Ideal.absNorm_pos_of_nonZeroDivisors I
    have hspan : Ideal.span {(n : 𝓞 ℚ)} = (I : Ideal (𝓞 ℚ)) :=
      Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I : Ideal (𝓞 ℚ))
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, ?_⟩, ?_⟩, Subtype.ext hspan⟩
    · exact (Nat.le_floor_iff hx).mpr (by simpa [TauCeti.mem_normLE] using hIx)
    · exact (ideal_span_natCast_isMFull_rat_iff m n).mp (hspan.symm ▸ hIm)

/-- **Erdős–Szekeres / Bateman–Grosswald asymptotic for $m$-full positive integers**: for every
$1 \le m$, the number of $m$-full positive integers up to $x$ satisfies
$$\#\{1 \le n \le x : n \text{ is } m\text{-full}\} =
  x^{1/m} \prod_p \left(1 + \sum_{i = m + 1}^{2m - 1} p^{-i/m}\right)
  + O\bigl(x^{1/(m + 1)}\bigr),$$
recovered directly by specializing `NumberField.isBigO_mFullIdealCount_sub` to $K = \mathbb{Q}$. -/
theorem isBigO_mFullCount_sub {m : ℕ} (hm : 1 ≤ m) :
    (fun x : ℝ ↦ (Nat.mFullCount m x : ℝ) -
        x ^ ((m : ℝ)⁻¹) *
          ∏' p : Nat.Primes,
            (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
              (p : ℝ) ^ (-(i : ℝ) / (m : ℝ)))) =O[Filter.atTop]
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((m : ℝ) + 1))) := by
  have hrat := isBigO_mFullIdealCount_sub (K := ℚ) hm
  have htprod : (∏' 𝔭 : HeightOneSpectrum (𝓞 ℚ),
        (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1),
          (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(i : ℝ) / (m : ℝ)))) =
      ∏' p : Nat.Primes,
        (1 + ∑ i ∈ Finset.Icc (m + 1) (2 * m - 1), (p : ℝ) ^ (-(i : ℝ) / (m : ℝ))) := by
    rw [← Equiv.tprod_eq (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm]
    refine tprod_congr fun p ↦ ?_
    have hnorm : Ideal.absNorm ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal =
        (p : ℕ) := by
      have hp := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact congrArg Subtype.val hp
    simp_rw [hnorm]
  refine hrat.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [mFullCount_eq_mFullIdealCount_rat hx, dedekindZeta_residue_rat, mul_one, htprod]
  · filter_upwards with x
    rw [mFullErrorExp_rat, mFullLogExp_rat_of_one_le hm, Real.rpow_zero, mul_one]

end Nat
end Papers.arxiv_2610_12543
end
