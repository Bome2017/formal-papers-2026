module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Helmut Prodinger, "Letters of a given type in Catalan words: A continued fraction approach",
arXiv:2603.23378 (v2, 2026), https://arxiv.org/abs/2603.23378. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2603_23378.CatalanWords
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Multivariate Continued Fractions, Table 1 Continuants, and Chebyshev Bounded Height

Formalizes Section 2 (*Catalan words and continued fractions*, lines 193–225) of Helmut Prodinger,
*"Letters of a given type in Catalan words: A continued fraction approach"* (`arXiv:2603.23378v2`):

* **Multivariate continued-fraction theorem** (`catalanWordGF`, `catalanWordGF_eq_sFraction`):
  the multivariate Catalan-word generating function tracking all forward-step letters `v₁, v₂, …`
  equals the formal Stieltjes continued fraction
  `1 / (1 - z v₁ / (1 - z v₂ / (1 - ⋯))) = PowerSeries.sFraction (fun k ↦ v (k + 1))`.
* **Table 1 continuant scheme and unwinding** (`tablePartialNum`, `tableH`, `tableK`, `unwindCF`,
  `unwoundNum`, `unwoundDen`, `unwindCF_succ_eq_div`): integer-indexed continuants `h_n, k_n`
  (`n ≥ -1`) satisfying `h_i = h_{i-1} - a_i h_{i-2}` and `k_i = k_{i-1} - a_i k_{i-2}`, every
  Table 1 entry (`n = -1, 0, 1, 2, 3, 4`), bridge to `PowerSeries.cfNum` and `PowerSeries.cfDen`,
  and the general unwinding quotient formula `(h_{n-1} - z v_n T h_{n-2}) / (k_{n-1} - z v_n T
  k_{n-2})`.
* **Bounded-height Dyck paths and Chebyshev polynomials** (`boundedCatalanWordGF`,
  `boundedCatalanWordGF_succ_eq_div`, `unweightedKPoly`, `unweightedKPoly_eval_eq_chebyshev_U`,
  `unweightedKPoly_eval_eq_chebyshev_S`): setting the tail `T = 1` gives `h_m / k_m`, which counts
  Catalan words avoiding letters `> m` (equivalently Dyck paths of height `≤ m`), and in the
  unweighted case reduces to Chebyshev polynomials of the second kind.
* **First-`n`-letters multivariate generating function** (`firstNLettersGF`,
  `firstNLettersGF_succ_eq_div`): setting the tail `T = C(z)` yields `F(z; v₁, …, vₙ)` tracking
  semilength and frequencies of letters `1, …, n`.
-/

@[expose] public section

open scoped Polynomial PowerSeries
open PaperLib

namespace Papers.arxiv_2603_23378

section MultivariateCF

variable {A : Type*} [CommRing A]

/-! ### Multivariate Catalan-word generating series and S-fraction representation -/

/-- Multivariate formal power series `C(z; v₁, v₂, …) = ∑_{n ≥ 0} (∑_{w ∈ CatalanWord n}
∏_{j=1}^n v_{a_j}) z^n` in `A⟦X⟧` tracking semilength and forward-step letter types (Section 2). -/
noncomputable def catalanWordGF (v : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ w : CatalanWord n, w.weight v

/-- Coefficient `n` of `catalanWordGF v`. -/
@[simp]
theorem coeff_catalanWordGF (v : ℕ → A) (n : ℕ) :
    PowerSeries.coeff n (catalanWordGF v) = ∑ w : CatalanWord n, w.weight v :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `catalanWordGF v` is `1` (corresponding to the empty Catalan word). -/
@[simp]
theorem constantCoeff_catalanWordGF (v : ℕ → A) :
    PowerSeries.constantCoeff (catalanWordGF v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_catalanWordGF,
    sum_catalanWord_weight_eq_motzkinWeightSum, mul_zero, Combinatorics.motzkinWeightSum_zero]
  simp

/-- `catalanWordGF v` is a unit in `A⟦X⟧` for any weight assignment `v`. -/
theorem isUnit_catalanWordGF (v : ℕ → A) : IsUnit (catalanWordGF v) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_catalanWordGF]
  exact isUnit_one

/-- Identification of `catalanWordGF v` with `Combinatorics.dyckGeneratingSeries` at shifted
weights `k ↦ v (k + 1)`. -/
theorem catalanWordGF_eq_dyckGeneratingSeries (v : ℕ → A) :
    catalanWordGF v = Combinatorics.dyckGeneratingSeries (fun k ↦ v (k + 1)) := by
  ext n
  rw [coeff_catalanWordGF, Combinatorics.coeff_dyckGeneratingSeries,
    sum_catalanWord_weight_eq_motzkinWeightSum]
  rfl

/-- **Continued-fraction theorem for Catalan words** (Section 2):
`catalanWordGF v` equals the formal Stieltjes continued fraction
`1 / (1 - z v₁ / (1 - z v₂ / (1 - ⋯))) = PowerSeries.sFraction (fun k ↦ v (k + 1))`. -/
theorem catalanWordGF_eq_sFraction (v : ℕ → A) :
    catalanWordGF v = PowerSeries.sFraction (fun k ↦ v (k + 1)) := by
  rw [catalanWordGF_eq_dyckGeneratingSeries, Combinatorics.dyckGeneratingSeries_eq_sFraction]

/-- Setting all letter variables `v_j = 1` recovers the ordinary Catalan series `catalanGF A`. -/
@[simp]
theorem catalanWordGF_one : catalanWordGF (fun _ ↦ (1 : A)) = catalanGF A := by
  rw [catalanWordGF_eq_sFraction, catalanGF_eq_sFraction]

/-- Coefficient `n` of `catalanWordGF v` expanded in letter-frequency monomials
`∏_{i=1}^n v_i^{\text{count}_i(w)}`. -/
theorem coeff_catalanWordGF_eq_sum_monomial (v : ℕ → A) (n : ℕ) :
    PowerSeries.coeff n (catalanWordGF v) =
      ∑ w : CatalanWord n, ∏ i ∈ Finset.Icc 1 n, v i ^ w.letterCount i := by
  rw [coeff_catalanWordGF]
  exact Finset.sum_congr rfl fun w _ ↦ w.weight_eq_prod_Icc v

/-- Shift functional equation for `catalanWordGF`:
`catalanWordGF v * (1 - z v₁ · catalanWordGF (j ↦ v (j + 1))) = 1`. -/
theorem catalanWordGF_mul_one_sub (v : ℕ → A) :
    catalanWordGF v *
        (1 - PowerSeries.C (v 1) * PowerSeries.X * catalanWordGF (fun j ↦ v (j + 1))) = 1 := by
  rw [catalanWordGF_eq_sFraction, catalanWordGF_eq_sFraction]
  simpa using PowerSeries.sFraction_mul_one_sub (fun k ↦ v (k + 1))

/-- When the first letter weight `v 1 = 0`, no nonempty Catalan word contributes and
`catalanWordGF v = 1`. -/
theorem catalanWordGF_of_apply_one_eq_zero {v : ℕ → A} (hv : v 1 = 0) :
    catalanWordGF v = 1 := by
  have h := catalanWordGF_mul_one_sub v
  simpa [hv] using h

/-! ### Table 1 continuants (`h_n`, `k_n`) and continued-fraction unwinding -/

/-- Partial numerator sequence `a_n` from Table 1: `a_0 = 1` and `a_n = z v_n` for `n ≥ 1`. -/
noncomputable def tablePartialNum (v : ℕ → A) : ℕ → A⟦X⟧
  | 0 => 1
  | n + 1 => PowerSeries.C (v (n + 1)) * PowerSeries.X

@[simp]
theorem tablePartialNum_zero (v : ℕ → A) : tablePartialNum v 0 = 1 := rfl

@[simp]
theorem tablePartialNum_succ (v : ℕ → A) (n : ℕ) :
    tablePartialNum v (n + 1) = PowerSeries.C (v (n + 1)) * PowerSeries.X := rfl

/-- Natural-indexed Table 1 numerator continuants `h_n` (`n ≥ 0`). -/
noncomputable def tableHNat (v : ℕ → A) : ℕ → A⟦X⟧
  | 0 => 1
  | 1 => 1
  | n + 2 => tableHNat v (n + 1) - PowerSeries.C (v (n + 2)) * PowerSeries.X * tableHNat v n

/-- Natural-indexed Table 1 denominator continuants `k_n` (`n ≥ 0`). -/
noncomputable def tableKNat (v : ℕ → A) : ℕ → A⟦X⟧
  | 0 => 1
  | 1 => 1 - PowerSeries.C (v 1) * PowerSeries.X
  | n + 2 => tableKNat v (n + 1) - PowerSeries.C (v (n + 2)) * PowerSeries.X * tableKNat v n

@[simp]
theorem tableHNat_zero (v : ℕ → A) : tableHNat v 0 = 1 := rfl

@[simp]
theorem tableKNat_zero (v : ℕ → A) : tableKNat v 0 = 1 := rfl

theorem tableKNat_congr_prefix {v₁ v₂ : ℕ → A} :
    ∀ {m : ℕ}, (∀ j, 1 ≤ j → j ≤ m → v₁ j = v₂ j) → tableKNat v₁ m = tableKNat v₂ m
  | 0, _ => rfl
  | 1, hv => by simp [tableKNat, hv 1 (le_refl 1) (le_refl 1)]
  | m + 2, hv => by
    simp only [tableKNat]
    rw [tableKNat_congr_prefix (fun j hj1 hjm ↦ hv j hj1 (by omega)),
      tableKNat_congr_prefix (fun j hj1 hjm ↦ hv j hj1 (by omega)),
      hv (m + 2) (by omega) (le_refl _)]

theorem tableHNat_congr_prefix {v₁ v₂ : ℕ → A} :
    ∀ {m : ℕ}, (∀ j, 1 ≤ j → j ≤ m → v₁ j = v₂ j) → tableHNat v₁ m = tableHNat v₂ m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hv => by
    simp only [tableHNat]
    rw [tableHNat_congr_prefix (fun j hj1 hjm ↦ hv j hj1 (by omega)),
      tableHNat_congr_prefix (fun j hj1 hjm ↦ hv j hj1 (by omega)),
      hv (m + 2) (by omega) (le_refl _)]

/-- Integer-indexed Table 1 numerator continuants `h_i` (`i ≥ -1`), with `h_{-1} = 0`. -/
noncomputable def tableH (v : ℕ → A) : ℤ → A⟦X⟧
  | .ofNat n => tableHNat v n
  | .negSucc _ => 0

/-- Integer-indexed Table 1 denominator continuants `k_i` (`i ≥ -1`), with `k_{-1} = 1`. -/
noncomputable def tableK (v : ℕ → A) : ℤ → A⟦X⟧
  | .ofNat n => tableKNat v n
  | .negSucc 0 => 1
  | .negSucc (_ + 1) => 0

@[simp]
theorem tableH_natCast (v : ℕ → A) (n : ℕ) : tableH v (n : ℤ) = tableHNat v n := rfl

@[simp]
theorem tableK_natCast (v : ℕ → A) (n : ℕ) : tableK v (n : ℤ) = tableKNat v n := rfl

@[simp]
theorem tableH_neg_one (v : ℕ → A) : tableH v (-1) = 0 := rfl

@[simp]
theorem tableK_neg_one (v : ℕ → A) : tableK v (-1) = 1 := rfl

@[simp]
theorem tableH_zero (v : ℕ → A) : tableH v 0 = 1 := rfl

@[simp]
theorem tableK_zero (v : ℕ → A) : tableK v 0 = 1 := rfl

@[simp]
theorem tableH_one (v : ℕ → A) : tableH v 1 = 1 := rfl

@[simp]
theorem tableK_one (v : ℕ → A) : tableK v 1 = 1 - PowerSeries.C (v 1) * PowerSeries.X := rfl

/-- Exact Table 1 recurrence `h_i = h_{i-1} - a_i h_{i-2}` for all `i = m + 1 ≥ 1`. -/
theorem tableH_succ (v : ℕ → A) (m : ℕ) :
    tableH v ((m + 1 : ℕ) : ℤ) =
      tableH v (m : ℤ) - tablePartialNum v (m + 1) * tableH v ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub]
    rfl

/-- Exact Table 1 recurrence `k_i = k_{i-1} - a_i k_{i-2}` for all `i = m + 1 ≥ 1`. -/
theorem tableK_succ (v : ℕ → A) (m : ℕ) :
    tableK v ((m + 1 : ℕ) : ℤ) =
      tableK v (m : ℤ) - tablePartialNum v (m + 1) * tableK v ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hsub]
    rfl

/-- Explicit Table 1 entries for `h_2, h_3, h_4` and `k_2, k_3, k_4`. -/
theorem tableH_two (v : ℕ → A) :
    tableH v 2 = 1 - PowerSeries.C (v 2) * PowerSeries.X := by
  change tableHNat v 2 = _
  simp [tableHNat]

theorem tableH_three (v : ℕ → A) :
    tableH v 3 =
      1 - PowerSeries.C (v 2) * PowerSeries.X - PowerSeries.C (v 3) * PowerSeries.X := by
  change tableHNat v 3 = _
  simp [tableHNat]

theorem tableH_four (v : ℕ → A) :
    tableH v 4 =
      1 - PowerSeries.C (v 2) * PowerSeries.X - PowerSeries.C (v 3) * PowerSeries.X -
        PowerSeries.C (v 4) * PowerSeries.X +
        PowerSeries.C (v 2 * v 4) * PowerSeries.X ^ 2 := by
  change tableHNat v 4 = _
  simp [tableHNat, map_mul]
  ring

theorem tableK_two (v : ℕ → A) :
    tableK v 2 =
      1 - PowerSeries.C (v 1) * PowerSeries.X - PowerSeries.C (v 2) * PowerSeries.X := by
  change tableKNat v 2 = _
  simp [tableKNat]

theorem tableK_three (v : ℕ → A) :
    tableK v 3 =
      1 - PowerSeries.C (v 1) * PowerSeries.X - PowerSeries.C (v 2) * PowerSeries.X -
        PowerSeries.C (v 3) * PowerSeries.X +
        PowerSeries.C (v 1 * v 3) * PowerSeries.X ^ 2 := by
  change tableKNat v 3 = _
  simp [tableKNat, map_mul]
  ring

theorem tableK_four (v : ℕ → A) :
    tableK v 4 =
      1 - PowerSeries.C (v 1) * PowerSeries.X - PowerSeries.C (v 2) * PowerSeries.X -
        PowerSeries.C (v 3) * PowerSeries.X - PowerSeries.C (v 4) * PowerSeries.X +
        PowerSeries.C (v 1 * v 3) * PowerSeries.X ^ 2 +
        PowerSeries.C (v 1 * v 4) * PowerSeries.X ^ 2 +
        PowerSeries.C (v 2 * v 4) * PowerSeries.X ^ 2 := by
  change tableKNat v 4 = _
  simp [tableKNat, map_mul]
  ring

/-- Identification of `tableKNat v n` with `PowerSeries.cfNum` of the S-fraction sequence. -/
theorem tableKNat_eq_cfNum (v : ℕ → A) (n : ℕ) :
    tableKNat v n =
      PowerSeries.cfNum (fun _ ↦ (1 : A⟦X⟧))
        (fun k ↦ -(PowerSeries.C (v (k + 1)) * PowerSeries.X)) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    simp [tableKNat, PowerSeries.cfNum_one, sub_eq_add_neg]
  | more n ih0 ih1 =>
    rw [tableKNat, PowerSeries.cfNum_succ_succ, ih0, ih1]
    ring

/-- Identification of `tableHNat v n` with `PowerSeries.cfDen` of the S-fraction sequence. -/
theorem tableHNat_eq_cfDen (v : ℕ → A) (n : ℕ) :
    tableHNat v n =
      PowerSeries.cfDen (fun _ ↦ (1 : A⟦X⟧))
        (fun k ↦ -(PowerSeries.C (v (k + 1)) * PowerSeries.X)) n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [tableHNat, PowerSeries.cfDen_succ_succ, ih0, ih1]
    ring

/-- Shift identity `h_{m+1}(v₁, v₂, …) = k_m(v₂, v₃, …)`. -/
theorem tableHNat_succ_eq_tableKNat_shift (v : ℕ → A) (m : ℕ) :
    tableHNat v (m + 1) = tableKNat (fun j ↦ v (j + 1)) m := by
  rw [tableHNat_eq_cfDen, tableKNat_eq_cfNum, PowerSeries.cfDen_succ_eq_cfNum_shift]

/-- Shift decomposition `k_m(v) = h_m(v) - z v₁ · h_{m-1}(v ∘ succ)` for all `m : ℕ`. -/
theorem tableK_eq_tableH_sub_shift (v : ℕ → A) (m : ℕ) :
    tableK v (m : ℤ) =
      tableH v (m : ℤ) -
        PowerSeries.C (v 1) * PowerSeries.X * tableH (fun j ↦ v (j + 1)) ((m : ℤ) - 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have hm1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hm2 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
    rw [tableK_natCast, tableH_natCast, hm2]
    change tableKNat v (m + 2) =
      tableHNat v (m + 2) - PowerSeries.C (v 1) * PowerSeries.X *
        tableH (fun j ↦ v (j + 1)) ((m + 1 : ℕ) : ℤ)
    rw [tableH_succ (fun j ↦ v (j + 1)) m]
    simp only [tableKNat, tableHNat, tablePartialNum_succ, tableH_natCast]
    have h0 := ih0
    have h1 := ih1
    rw [hm1] at h1
    simp only [tableK_natCast, tableH_natCast] at h0 h1
    rw [h0, h1]
    ring

@[simp]
theorem constantCoeff_tableHNat (v : ℕ → A) (n : ℕ) :
    PowerSeries.constantCoeff (tableHNat v n) = 1 := by
  rw [tableHNat_eq_cfDen, PowerSeries.constantCoeff_cfDen (fun _ ↦ by simp)]
  simp

@[simp]
theorem constantCoeff_tableKNat (v : ℕ → A) (n : ℕ) :
    PowerSeries.constantCoeff (tableKNat v n) = 1 := by
  rw [tableKNat_eq_cfNum, PowerSeries.constantCoeff_cfNum (fun _ ↦ by simp)]
  simp

theorem isUnit_tableHNat (v : ℕ → A) (n : ℕ) : IsUnit (tableHNat v n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tableHNat]
  exact isUnit_one

theorem isUnit_tableKNat (v : ℕ → A) (n : ℕ) : IsUnit (tableKNat v n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_tableKNat]
  exact isUnit_one

/-- Right-nested finite continued-fraction unwinding operator of depth `n` with tail `T ∈ A⟦X⟧`
(Section 2): `unwindCF v 0 T = T` and
`unwindCF v (n + 1) T = (1 - z v₁ · unwindCF (v ∘ succ) n T)⁻¹`. -/
noncomputable def unwindCF (v : ℕ → A) : ℕ → A⟦X⟧ → A⟦X⟧
  | 0, T => T
  | n + 1, T =>
    Ring.inverse
      (1 - PowerSeries.C (v 1) * PowerSeries.X * unwindCF (fun j ↦ v (j + 1)) n T)

@[simp]
theorem unwindCF_zero (v : ℕ → A) (T : A⟦X⟧) : unwindCF v 0 T = T := rfl

@[simp]
theorem unwindCF_succ (v : ℕ → A) (n : ℕ) (T : A⟦X⟧) :
    unwindCF v (n + 1) T =
      Ring.inverse
        (1 - PowerSeries.C (v 1) * PowerSeries.X * unwindCF (fun j ↦ v (j + 1)) n T) := rfl

/-- Tail-modified numerator `h_{n-1} - z v_n T · h_{n-2}` of the depth-`n` unwound continued
fraction (Section 2). -/
noncomputable def unwoundNum (v : ℕ → A) (n : ℕ) (T : A⟦X⟧) : A⟦X⟧ :=
  tableH v ((n : ℤ) - 1) -
    PowerSeries.C (v n) * PowerSeries.X * T * tableH v ((n : ℤ) - 2)

theorem unwoundNum_def (v : ℕ → A) (n : ℕ) (T : A⟦X⟧) :
    unwoundNum v n T =
      tableH v ((n : ℤ) - 1) -
        PowerSeries.C (v n) * PowerSeries.X * T * tableH v ((n : ℤ) - 2) := rfl

/-- Tail-modified denominator `k_{n-1} - z v_n T · k_{n-2}` of the depth-`n` unwound continued
fraction (Section 2). -/
noncomputable def unwoundDen (v : ℕ → A) (n : ℕ) (T : A⟦X⟧) : A⟦X⟧ :=
  tableK v ((n : ℤ) - 1) -
    PowerSeries.C (v n) * PowerSeries.X * T * tableK v ((n : ℤ) - 2)

theorem unwoundDen_def (v : ℕ → A) (n : ℕ) (T : A⟦X⟧) :
    unwoundDen v n T =
      tableK v ((n : ℤ) - 1) -
        PowerSeries.C (v n) * PowerSeries.X * T * tableK v ((n : ℤ) - 2) := rfl

/-- Replacing the tail `T` by `1` in `unwoundNum` and `unwoundDen` recovers `h_n` and `k_n` for
all `n ≥ 1`. -/
@[simp]
theorem unwoundNum_succ_one (v : ℕ → A) (m : ℕ) :
    unwoundNum v (m + 1) 1 = tableHNat v (m + 1) := by
  unfold unwoundNum
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [hm, hm2, mul_one, ← tableH_natCast, tableH_succ, tablePartialNum_succ]

@[simp]
theorem unwoundDen_succ_one (v : ℕ → A) (m : ℕ) :
    unwoundDen v (m + 1) 1 = tableKNat v (m + 1) := by
  unfold unwoundDen
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have hm2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [hm, hm2, mul_one, ← tableK_natCast, tableK_succ, tablePartialNum_succ]

@[simp]
theorem constantCoeff_unwoundNum_succ (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    PowerSeries.constantCoeff (unwoundNum v (m + 1) T) = 1 := by
  unfold unwoundNum
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hm, tableH_natCast]
  simp

@[simp]
theorem constantCoeff_unwoundDen_succ (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    PowerSeries.constantCoeff (unwoundDen v (m + 1) T) = 1 := by
  unfold unwoundDen
  have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  rw [hm, tableK_natCast]
  simp

theorem isUnit_unwoundDen_succ (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    IsUnit (unwoundDen v (m + 1) T) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_unwoundDen_succ]
  exact isUnit_one

private lemma unwoundNum_succ_succ_eq_shift_den (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    unwoundNum v (m + 2) T = unwoundDen (fun j ↦ v (j + 1)) (m + 1) T := by
  unfold unwoundNum unwoundDen
  have h1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
  have h3 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have h4 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [h1, h2, h3, h4, tableH_natCast, tableK_natCast, tableHNat_succ_eq_tableKNat_shift]
  cases m with
  | zero => simp
  | succ m' =>
    have hsub : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by omega
    rw [hsub, tableH_natCast, tableK_natCast, tableHNat_succ_eq_tableKNat_shift]

private lemma unwoundDen_succ_succ_eq_sub_shift (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    unwoundDen v (m + 2) T =
      unwoundDen (fun j ↦ v (j + 1)) (m + 1) T -
        PowerSeries.C (v 1) * PowerSeries.X * unwoundNum (fun j ↦ v (j + 1)) (m + 1) T := by
  rw [← unwoundNum_succ_succ_eq_shift_den]
  unfold unwoundDen unwoundNum
  have h1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
  have h2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
  have h3 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
  have h4 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by omega
  rw [h1, h2, h3, h4, tableK_eq_tableH_sub_shift v (m + 1), tableK_eq_tableH_sub_shift v m, h3]
  ring

/-- **General continued-fraction unwinding identity** (Section 2, Table 1): for every `n = m + 1 ≥
1` and every tail `T ∈ A⟦X⟧`, the depth-`n` unwound continued fraction equals the continuant
quotient `(h_{n-1} - z v_n T h_{n-2}) / (k_{n-1} - z v_n T k_{n-2})`. -/
theorem unwindCF_succ_eq_div (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    unwindCF v (m + 1) T =
      unwoundNum v (m + 1) T * Ring.inverse (unwoundDen v (m + 1) T) := by
  induction m generalizing v with
  | zero =>
    simp [unwindCF, unwoundNum, unwoundDen]
  | succ m ih =>
    let v' : ℕ → A := fun j ↦ v (j + 1)
    let N' : A⟦X⟧ := unwoundNum v' (m + 1) T
    let D' : A⟦X⟧ := unwoundDen v' (m + 1) T
    have hD' : IsUnit D' := isUnit_unwoundDen_succ v' m T
    have hU : IsUnit (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    have hD : IsUnit (unwoundDen v (m + 2) T) := isUnit_unwoundDen_succ v (m + 1) T
    rw [unwindCF_succ, ih v']
    change Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) =
      unwoundNum v (m + 2) T * Ring.inverse (unwoundDen v (m + 2) T)
    have hkey :
        (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) * D' =
          unwoundDen v (m + 2) T := by
      calc
        (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) * D' =
            D' - PowerSeries.C (v 1) * PowerSeries.X * N' * (Ring.inverse D' * D') := by ring
        _ = D' - PowerSeries.C (v 1) * PowerSeries.X * N' := by
          rw [Ring.inverse_mul_cancel D' hD', mul_one]
        _ = unwoundDen v (m + 2) T := (unwoundDen_succ_succ_eq_sub_shift v m T).symm
    have hcancel :
        (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) *
          (unwoundNum v (m + 2) T * Ring.inverse (unwoundDen v (m + 2) T)) = 1 := by
      rw [unwoundNum_succ_succ_eq_shift_den]
      change (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) *
        (D' * Ring.inverse (unwoundDen v (m + 2) T)) = 1
      rw [← mul_assoc, hkey, Ring.mul_inverse_cancel _ hD]
    calc
      Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) =
          Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) *
            ((1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) *
              (unwoundNum v (m + 2) T * Ring.inverse (unwoundDen v (m + 2) T))) := by
        rw [hcancel, mul_one]
      _ = (Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D')) *
            (1 - PowerSeries.C (v 1) * PowerSeries.X * (N' * Ring.inverse D'))) *
            (unwoundNum v (m + 2) T * Ring.inverse (unwoundDen v (m + 2) T)) := by
        rw [← mul_assoc]
      _ = unwoundNum v (m + 2) T * Ring.inverse (unwoundDen v (m + 2) T) := by
        rw [Ring.inverse_mul_cancel _ hU, one_mul]

/-- Clearing-denominator form of `unwindCF_succ_eq_div`. -/
theorem unwindCF_succ_mul_unwoundDen (v : ℕ → A) (m : ℕ) (T : A⟦X⟧) :
    unwindCF v (m + 1) T * unwoundDen v (m + 1) T = unwoundNum v (m + 1) T := by
  rw [unwindCF_succ_eq_div, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_unwoundDen_succ v m T), mul_one]

/-- Displayed depth-`4` unwinding equation from Section 2 (`h_4 / k_4` with tail `C(z)`). -/
theorem unwound_four_catalan_eq (v : ℕ → A) :
    unwoundNum v 4 (catalanGF A) * Ring.inverse (unwoundDen v 4 (catalanGF A)) =
      Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X *
        Ring.inverse (1 - PowerSeries.C (v 2) * PowerSeries.X *
          Ring.inverse (1 - PowerSeries.C (v 3) * PowerSeries.X *
            Ring.inverse (1 - PowerSeries.C (v 4) * PowerSeries.X * catalanGF A)))) := by
  rw [← unwindCF_succ_eq_div v 3 (catalanGF A)]
  rfl

/-- **Infinite tail factorization of `catalanWordGF`**: at every depth `n`, `catalanWordGF v`
unwinds to `unwindCF v n` applied to the shifted tail `catalanWordGF (j ↦ v (n + j))`. -/
theorem catalanWordGF_eq_unwindCF (v : ℕ → A) (n : ℕ) :
    catalanWordGF v = unwindCF v n (catalanWordGF (fun j ↦ v (n + j))) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    have hmul := catalanWordGF_mul_one_sub v
    have hu : IsUnit (1 - PowerSeries.C (v 1) * PowerSeries.X *
        catalanWordGF (fun j ↦ v (j + 1))) :=
      isUnit_iff_exists_inv'.mpr ⟨catalanWordGF v, hmul⟩
    have hinv : catalanWordGF v =
        Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X *
          catalanWordGF (fun j ↦ v (j + 1))) := by
      calc
        catalanWordGF v = catalanWordGF v *
            ((1 - PowerSeries.C (v 1) * PowerSeries.X * catalanWordGF (fun j ↦ v (j + 1))) *
              Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X *
                catalanWordGF (fun j ↦ v (j + 1)))) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
        _ = (catalanWordGF v *
              (1 - PowerSeries.C (v 1) * PowerSeries.X * catalanWordGF (fun j ↦ v (j + 1)))) *
              Ring.inverse (1 - PowerSeries.C (v 1) * PowerSeries.X *
                catalanWordGF (fun j ↦ v (j + 1))) := by rw [← mul_assoc]
        _ = _ := by rw [hmul, one_mul]
    rw [unwindCF_succ, hinv, ih (fun j ↦ v (j + 1))]
    have hshift : (fun j ↦ v (n + j + 1)) = (fun j ↦ v (n + 1 + j)) :=
      funext fun j ↦ congrArg v (by omega)
    rw [hshift]

/-! ### Bounded-letter Catalan words, bounded-height Dyck paths, and Chebyshev polynomials -/

/-- Generating series of Catalan words avoiding forward letters `> m` (equivalently, Dyck paths
of bounded height `≤ m`; Section 2). -/
noncomputable def boundedCatalanWordGF (m : ℕ) (v : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ w ∈ (Finset.univ : Finset (CatalanWord n)).filter (CatalanWord.IsBounded m), w.weight v

@[simp]
theorem coeff_boundedCatalanWordGF (m : ℕ) (v : ℕ → A) (n : ℕ) :
    PowerSeries.coeff n (boundedCatalanWordGF m v) =
      ∑ w ∈ (Finset.univ : Finset (CatalanWord n)).filter (CatalanWord.IsBounded m), w.weight v :=
  PowerSeries.coeff_mk n _

/-- Truncating `v_j = 0` for `j > m` in `catalanWordGF` yields `boundedCatalanWordGF m v`. -/
theorem boundedCatalanWordGF_eq_catalanWordGF_ite (m : ℕ) (v : ℕ → A) :
    boundedCatalanWordGF m v = catalanWordGF (fun j ↦ if j ≤ m then v j else 0) := by
  let v' : ℕ → A := fun j ↦ if j ≤ m then v j else 0
  ext n
  rw [coeff_boundedCatalanWordGF, coeff_catalanWordGF,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (CatalanWord n))
      (CatalanWord.IsBounded m) (fun w ↦ w.weight v')]
  have h_in :
      ∑ w ∈ (Finset.univ : Finset (CatalanWord n)).filter (CatalanWord.IsBounded m), w.weight v' =
        ∑ w ∈ (Finset.univ : Finset (CatalanWord n)).filter (CatalanWord.IsBounded m),
          w.weight v := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hbd : w.IsBounded m := (Finset.mem_filter.mp hw).2
    rw [CatalanWord.weight_def, CatalanWord.weight_def]
    congr 1
    exact List.map_congr_left fun a ha ↦ by simp [v', hbd a ha]
  have h_out :
      ∑ w ∈ (Finset.univ : Finset (CatalanWord n)).filter
          (fun w : CatalanWord n ↦ ¬ w.IsBounded m), w.weight v' = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hnbd : ¬ w.IsBounded m := (Finset.mem_filter.mp hw).2
    rw [CatalanWord.isBounded_iff] at hnbd
    push Not at hnbd
    rcases hnbd with ⟨a, ha, ham⟩
    rw [CatalanWord.weight_def]
    apply List.prod_eq_zero
    rw [List.mem_map]
    refine ⟨a, ha, ?_⟩
    have hle : ¬ a ≤ m := by omega
    simp [v', hle]
  rw [h_in, h_out, add_zero]

private lemma unwindCF_congr_prefix {v₁ v₂ : ℕ → A} {n : ℕ}
    (hv : ∀ j, 1 ≤ j → j ≤ n → v₁ j = v₂ j) (T : A⟦X⟧) :
    unwindCF v₁ n T = unwindCF v₂ n T := by
  induction n generalizing v₁ v₂ with
  | zero => rfl
  | succ n ih =>
    rw [unwindCF_succ, unwindCF_succ, hv 1 (le_refl 1) (by omega),
      ih (fun j hj1 hjn ↦ hv (j + 1) (by omega) (by omega))]

/-- **Bounded-height specialization (`T = 1`, Section 2)**: replacing `C(z)` by `1` in the
depth-`m` (`m = k + 1 ≥ 1`) unwound continued fraction yields `h_m / k_m`, the exact generating
function of Catalan words where forward letters `> m` do not occur. -/
theorem boundedCatalanWordGF_succ_eq_div (k : ℕ) (v : ℕ → A) :
    boundedCatalanWordGF (k + 1) v =
      tableHNat v (k + 1) * Ring.inverse (tableKNat v (k + 1)) := by
  let v' : ℕ → A := fun j ↦ if j ≤ k + 1 then v j else 0
  rw [boundedCatalanWordGF_eq_catalanWordGF_ite, catalanWordGF_eq_unwindCF v' (k + 1)]
  have htail : catalanWordGF (fun j ↦ v' (k + 1 + j)) = 1 :=
    catalanWordGF_of_apply_one_eq_zero (by simp [v'])
  rw [htail, unwindCF_congr_prefix (v₂ := v) (fun j _ hjk ↦ by simp [v', hjk]) 1,
    unwindCF_succ_eq_div, unwoundNum_succ_one, unwoundDen_succ_one]

/-- Unweighted bounded-height denominator polynomial `k_m(z) ∈ R[X]`:
`k_0(z) = 1`, `k_1(z) = 1 - z`, and `k_{m+2}(z) = k_{m+1}(z) - z k_m(z)`. -/
noncomputable def unweightedKPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => 1 - Polynomial.X
  | m + 2 => unweightedKPoly R (m + 1) - Polynomial.X * unweightedKPoly R m

@[simp]
theorem unweightedKPoly_zero (R : Type*) [CommRing R] : unweightedKPoly R 0 = 1 := rfl

@[simp]
theorem unweightedKPoly_one (R : Type*) [CommRing R] :
    unweightedKPoly R 1 = 1 - Polynomial.X := rfl

@[simp]
theorem unweightedKPoly_succ_succ (R : Type*) [CommRing R] (m : ℕ) :
    unweightedKPoly R (m + 2) =
      unweightedKPoly R (m + 1) - Polynomial.X * unweightedKPoly R m := rfl

/-- Embedding `unweightedKPoly A m` into `A⟦X⟧` equals `tableKNat (fun _ ↦ 1) m`. -/
theorem toPowerSeries_unweightedKPoly (m : ℕ) :
    (unweightedKPoly A m).toPowerSeries = tableKNat (fun _ ↦ (1 : A)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [tableKNat]
  | one => simp [tableKNat]
  | more m ih0 ih1 =>
    rw [unweightedKPoly_succ_succ]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, ih0, ih1, tableKNat,
      map_one, one_mul]

/-- In the unweighted case (`v_j = 1`), `h_{m+1} = k_m` for every `m : ℕ`. -/
theorem tableHNat_one_succ (m : ℕ) :
    tableHNat (fun _ ↦ (1 : A)) (m + 1) = tableKNat (fun _ ↦ (1 : A)) m :=
  tableHNat_succ_eq_tableKNat_shift (fun _ ↦ (1 : A)) m

private lemma choose_tsub_recurrence (m j : ℕ) :
    (m + 2 - j).choose (j + 1) = (m + 1 - j).choose (j + 1) + (m + 1 - j).choose j := by
  by_cases hj : j ≤ m + 1
  · have hsub : m + 2 - j = (m + 1 - j) + 1 := by omega
    rw [hsub, Nat.choose_succ_succ, add_comm]
  · have h1 : m + 1 - j = 0 := by omega
    have h2 : m + 2 - j = 0 := by omega
    have hj_pos : 1 ≤ j := by omega
    cases j with
    | zero => omega
    | succ j' => simp [h1, h2]

/-- Exact alternating binomial formula for the coefficients of `unweightedKPoly R m`:
`[z^j] k_m(z) = (-1)^j \binom{m + 1 - j}{j}`. -/
theorem coeff_unweightedKPoly (R : Type*) [CommRing R] (m j : ℕ) :
    (unweightedKPoly R m).coeff j = (-1 : R) ^ j * ((m + 1 - j).choose j : R) := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Polynomial.coeff_one]
  | one =>
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [Polynomial.coeff_one]
      | succ j => simp [Polynomial.coeff_one, Polynomial.coeff_X]
  | more m ih0 ih1 =>
    rw [unweightedKPoly_succ_succ, Polynomial.coeff_sub]
    cases j with
    | zero => simp [ih1 0]
    | succ j =>
      rw [Polynomial.coeff_X_mul, ih1 (j + 1), ih0 j]
      have hidx : m + 2 + 1 - (j + 1) = m + 2 - j := by omega
      have hidx1 : m + 1 + 1 - (j + 1) = m + 1 - j := by omega
      rw [hidx, hidx1, choose_tsub_recurrence m j]
      push_cast
      rw [pow_succ]
      ring

/-- **Chebyshev `S`-polynomial identity for unweighted bounded-height continuants** (Section 2):
whenever `u * x = 1` in `R`, `k_m(u^2) = u^{m+1} S_{m+1}(x)`. -/
theorem unweightedKPoly_eval_eq_chebyshev_S {R : Type*} [CommRing R] (m : ℕ) {x u : R}
    (hux : u * x = 1) :
    (unweightedKPoly R m).eval (u ^ 2) =
      u ^ (m + 1) * (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [hux]
  | one =>
    have hs2 : Polynomial.Chebyshev.S R 2 = Polynomial.X ^ 2 - 1 := Polynomial.Chebyshev.S_two R
    have h12 : ((1 : ℕ) : ℤ) + 1 = 2 := by decide
    rw [unweightedKPoly_one, h12, hs2]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
    calc
      1 - u ^ 2 = (u * x) ^ 2 - u ^ 2 := by rw [hux, one_pow]
      _ = u ^ 2 * (x ^ 2 - 1) := by ring
  | more m ih0 ih1 =>
    rw [unweightedKPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      ih1, ih0]
    have hs : Polynomial.Chebyshev.S R ((m : ℤ) + 1 + 2) =
        Polynomial.X * Polynomial.Chebyshev.S R ((m : ℤ) + 2) -
          Polynomial.Chebyshev.S R ((m : ℤ) + 1) := by
      simpa [add_assoc] using Polynomial.Chebyshev.S_add_two R ((m : ℤ) + 1)
    have hc2 : ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 2 := by omega
    have hc1 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
    rw [hc2, hc1, hs, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    calc
      u ^ (m + 1 + 1) * (Polynomial.Chebyshev.S R ((m : ℤ) + 2)).eval x -
          u ^ 2 * (u ^ (m + 1) * (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).eval x) =
        u ^ (m + 2) * ((u * x) * (Polynomial.Chebyshev.S R ((m : ℤ) + 2)).eval x) -
          u ^ (m + 3) * (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).eval x := by
        rw [hux, one_mul]
        ring
      _ = u ^ (m + 2 + 1) *
          (x * (Polynomial.Chebyshev.S R ((m : ℤ) + 2)).eval x -
            (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).eval x) := by ring

/-- **Chebyshev `U`-polynomial identity for unweighted bounded-height continuants** (Section 2):
whenever `2 * u * x = 1` in `R`, `k_m(u^2) = u^{m+1} U_{m+1}(x)`. -/
theorem unweightedKPoly_eval_eq_chebyshev_U {R : Type*} [CommRing R] (m : ℕ) {x u : R}
    (hux : 2 * u * x = 1) :
    (unweightedKPoly R m).eval (u ^ 2) =
      u ^ (m + 1) * (Polynomial.Chebyshev.U R ((m : ℤ) + 1)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [unweightedKPoly_zero, Polynomial.eval_one, zero_add, pow_one, Nat.cast_zero,
      Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    linear_combination -hux
  | one =>
    have hu2 : Polynomial.Chebyshev.U R 2 = 4 * Polynomial.X ^ 2 - 1 :=
      Polynomial.Chebyshev.U_two R
    have h12 : ((1 : ℕ) : ℤ) + 1 = 2 := by decide
    rw [unweightedKPoly_one, h12, hu2]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow]
    calc
      1 - u ^ 2 = (2 * u * x) ^ 2 - u ^ 2 := by rw [hux, one_pow]
      _ = u ^ 2 * (4 * x ^ 2 - 1) := by ring
  | more m ih0 ih1 =>
    rw [unweightedKPoly_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      ih1, ih0]
    have hu : Polynomial.Chebyshev.U R ((m : ℤ) + 1 + 2) =
        2 * Polynomial.X * Polynomial.Chebyshev.U R ((m : ℤ) + 2) -
          Polynomial.Chebyshev.U R ((m : ℤ) + 1) := by
      simpa [add_assoc] using Polynomial.Chebyshev.U_add_two R ((m : ℤ) + 1)
    have hc2 : ((m + 2 : ℕ) : ℤ) + 1 = (m : ℤ) + 1 + 2 := by omega
    have hc1 : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
    rw [hc2, hc1, hu, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    calc
      u ^ (m + 1 + 1) * (Polynomial.Chebyshev.U R ((m : ℤ) + 2)).eval x -
          u ^ 2 * (u ^ (m + 1) * (Polynomial.Chebyshev.U R ((m : ℤ) + 1)).eval x) =
        u ^ (m + 2) * ((2 * u * x) * (Polynomial.Chebyshev.U R ((m : ℤ) + 2)).eval x) -
          u ^ (m + 3) * (Polynomial.Chebyshev.U R ((m : ℤ) + 1)).eval x := by
        rw [hux, one_mul]
        ring
      _ = u ^ (m + 2 + 1) *
          (2 * x * (Polynomial.Chebyshev.U R ((m : ℤ) + 2)).eval x -
            (Polynomial.Chebyshev.U R ((m : ℤ) + 1)).eval x) := by ring

/-! ### Multivariate generating function `F(z; v₁, …, vₙ)` tracking letters `1, …, n` -/

/-- The generating function `F(z; v₁, …, vₙ)` tracking semilength and occurrences of letters
`1, …, n` in Catalan words (setting `v_j = 1` for all `j > n`; Section 2). -/
noncomputable def firstNLettersGF (n : ℕ) (v : ℕ → A) : A⟦X⟧ :=
  catalanWordGF (fun j ↦ if j ≤ n then v j else 1)

theorem firstNLettersGF_def (n : ℕ) (v : ℕ → A) :
    firstNLettersGF n v = catalanWordGF (fun j ↦ if j ≤ n then v j else 1) := rfl

/-- Coefficient `m` of `F(z; v₁, …, vₙ)` counts Catalan words of semilength `m` weighted by
`∏_{i=1}^n v_i^{\text{count}_i(w)}`. -/
theorem coeff_firstNLettersGF (n : ℕ) (v : ℕ → A) (m : ℕ) :
    PowerSeries.coeff m (firstNLettersGF n v) =
      ∑ w : CatalanWord m, ∏ i ∈ Finset.Icc 1 n, v i ^ w.letterCount i := by
  unfold firstNLettersGF
  rw [coeff_catalanWordGF]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let v' : ℕ → A := fun j ↦ if j ≤ n then v j else 1
  rw [w.weight_eq_prod_Icc v']
  have hexpand : ∏ i ∈ Finset.Icc 1 m, v' i ^ w.letterCount i =
      ∏ i ∈ Finset.Icc 1 (max m n), v' i ^ w.letterCount i := by
    apply Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_left m n))
    intro i hi hni
    have him : m < i := by
      rw [Finset.mem_Icc] at hi hni
      omega
    have hcnt : w.letterCount i = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ not_le_of_gt him (w.le_length_of_mem hmem)
    simp [hcnt]
  rw [hexpand]
  symm
  calc
    ∏ i ∈ Finset.Icc 1 n, v i ^ w.letterCount i =
        ∏ i ∈ Finset.Icc 1 n, v' i ^ w.letterCount i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      simp [v', hin]
    _ = ∏ i ∈ Finset.Icc 1 (max m n), v' i ^ w.letterCount i := by
      apply Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_right m n))
      intro i hi hni
      have hin : ¬ i ≤ n := fun hle ↦ hni (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hle⟩)
      simp [v', hin]

/-- `F(z; v₁, …, vₙ)` equals the depth-`n` unwound continued fraction `unwindCF v n (catalanGF A)`.
-/
theorem firstNLettersGF_eq_unwindCF (n : ℕ) (v : ℕ → A) :
    firstNLettersGF n v = unwindCF v n (catalanGF A) := by
  let v' : ℕ → A := fun j ↦ if j ≤ n then v j else 1
  rw [firstNLettersGF, catalanWordGF_eq_unwindCF v' n]
  have htail : catalanWordGF (fun j ↦ v' (n + j)) = catalanGF A := by
    rw [catalanWordGF_eq_sFraction, catalanGF_eq_sFraction]
    congr 1
    funext k
    simp [v']
  rw [htail]
  exact unwindCF_congr_prefix (fun j _ hjn ↦ by simp [v', hjn]) (catalanGF A)

/-- **Rational formula in `C(z)` for `F(z; v₁, …, vₙ)`** (Section 2): for every `n = k + 1 ≥ 1`,
replacing the depth-`n` continued-fraction tail by `C(z)` yields `F(z; v₁, …, vₙ) =
(h_{n-1} - z v_n C(z) h_{n-2}) / (k_{n-1} - z v_n C(z) k_{n-2})`. -/
theorem firstNLettersGF_succ_eq_div (k : ℕ) (v : ℕ → A) :
    firstNLettersGF (k + 1) v =
      unwoundNum v (k + 1) (catalanGF A) * Ring.inverse (unwoundDen v (k + 1) (catalanGF A)) := by
  rw [firstNLettersGF_eq_unwindCF, unwindCF_succ_eq_div]

end MultivariateCF

end Papers.arxiv_2603_23378
