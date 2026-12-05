module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, Henrique M.
   Oliveira, "Evolutionary Entropy Shapes Lifespan of the Greenland Shark", arXiv:2607.19203
   (v2), https://arxiv.org/abs/2607.19203. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Open-Group Leslie Representation and Evolutionary Entropy

This module formalizes the open-group Leslie matrix representation, the normalized geometric
reproductive-age distribution, cycle entropy, generation time, evolutionary entropy, and the
entropic decomposition of population growth rate from Sections 1 and 2 of
*Evolutionary Entropy Shapes Lifespan of the Greenland Shark* (`arXiv:2607.19203v2`).

## Main declarations

- `openGroupLeslieMatrix`: the `(A + 1) × (A + 1)` open-group Leslie projection matrix with
  subadult survival rates `s`, constant post-maturity fertility `f`, and open-class survival `ρ`.
- `openGroupLeslieMatrix_mulVec_iff`: Euler–Lotka eigenvector characterization for positive growth
  rates `λ > ρ`.
- `openGroupLeslieMatrix_geometric_tail`: under constant post-maturity adult survival `s_{A-1} = ρ`,
  normalized age-specific reproductive contributions follow the geometric distribution
  `p_j = (1 - q) q^(j - A)` (`j ≥ A`) with persistence ratio `q = ρ / λ`.
- `reproductivePMF`: canonical `PMF ℕ` for the shifted geometric reproductive-age distribution.
- `cycleEntropy`, `generationTime`, `evolutionaryEntropy`, `reproductivePotential`: closed-form
  demographic entropy invariants and series identities (`hasSum_cycleEntropy`,
  `hasSum_generationTime`, `evolutionaryEntropy_eq_div_tsum`).
- `log_growthRate_eq_entropy_add_potential` and `log_growthRate_le_neg_log_persistence`: the
  entropic decomposition `log λ = H(A, q) + Φ` and Perron growth bound `log λ ≤ -log q`.

## Source correspondence

- `greenlandshark_EL.tex`, Section 1
  (`\label{eq:entropy-decomposition}`) and Section 2 (`\label{eq:Hq}`, `\label{eq:growth-bound}`).
-/

public section

namespace Papers.arxiv_2607_19203

open Filter Topology
open scoped Matrix

/-- The `(A + 1) × (A + 1)` open-group Leslie projection matrix with maturity age `A`,
subadult survival rates `s : Fin A → ℝ`, post-maturity fertility `f`, and open-class adult
survival `ρ`. Row `0` carries fertility `f` in the mature classes `A - 1` and `A`, the
subdiagonal carries `s`, and entry `(A, A)` carries `ρ`. -/
noncomputable def openGroupLeslieMatrix (A : ℕ) (s : Fin A → ℝ) (f ρ : ℝ) :
    Matrix (Fin (A + 1)) (Fin (A + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ (j.1 = A - 1 ∨ j.1 = A) then f
    else if h : j.1 < A ∧ i.1 = j.1 + 1 then s ⟨j.1, h.1⟩
    else if i.1 = A ∧ j.1 = A then ρ
    else 0

/-- Entry formula for `openGroupLeslieMatrix`. -/
theorem openGroupLeslieMatrix_def (A : ℕ) (s : Fin A → ℝ) (f ρ : ℝ)
    (i j : Fin (A + 1)) :
    openGroupLeslieMatrix A s f ρ i j =
      if i.1 = 0 ∧ (j.1 = A - 1 ∨ j.1 = A) then f
      else if h : j.1 < A ∧ i.1 = j.1 + 1 then s ⟨j.1, h.1⟩
      else if i.1 = A ∧ j.1 = A then ρ
      else 0 := by
  unfold openGroupLeslieMatrix
  rfl

@[simp]
theorem openGroupLeslieMatrix_zero_of_lt {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ) (f ρ : ℝ) :
    openGroupLeslieMatrix A s f ρ 0 ⟨A - 1, by omega⟩ = f := by
  simp [openGroupLeslieMatrix_def]

@[simp]
theorem openGroupLeslieMatrix_zero_last (A : ℕ) (s : Fin A → ℝ) (f ρ : ℝ) :
    openGroupLeslieMatrix A s f ρ 0 (Fin.last A) = f := by
  simp [openGroupLeslieMatrix_def]

@[simp]
theorem openGroupLeslieMatrix_subdiag {A : ℕ} (s : Fin A → ℝ) (f ρ : ℝ) (k : Fin A) :
    openGroupLeslieMatrix A s f ρ k.succ k.castSucc = s k := by
  simp [openGroupLeslieMatrix_def, k.isLt]

@[simp]
theorem openGroupLeslieMatrix_last_last {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ) (f ρ : ℝ) :
    openGroupLeslieMatrix A s f ρ (Fin.last A) (Fin.last A) = ρ := by
  simp [openGroupLeslieMatrix_def, hA.ne']

private lemma openGroupLeslieMatrix_mulVec_zero {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ) (f ρ : ℝ)
    (v : Fin (A + 1) → ℝ) :
    (openGroupLeslieMatrix A s f ρ *ᵥ v) 0 =
      f * v ⟨A - 1, by omega⟩ + f * v (Fin.last A) := by
  simp only [Matrix.mulVec, dotProduct, openGroupLeslieMatrix_def, Fin.val_zero, true_and]
  let idxA1 : Fin (A + 1) := ⟨A - 1, by omega⟩
  have hne : idxA1 ≠ Fin.last A := by
    intro h
    have hv := congr_arg Fin.val h
    simp [idxA1] at hv
    omega
  rw [Finset.sum_eq_add idxA1 (Fin.last A) hne]
  · simp [idxA1]
  · intro j _ hj
    have hjv1 : j.1 ≠ A - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hjv2 : j.1 ≠ A := fun h ↦ hj.2 (Fin.ext h)
    simp [hjv1, hjv2]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma openGroupLeslieMatrix_mulVec_succ_of_lt {A : ℕ} (s : Fin A → ℝ) (f ρ : ℝ)
    (v : Fin (A + 1) → ℝ) (k : Fin A) (hk : k.1 + 1 < A) :
    (openGroupLeslieMatrix A s f ρ *ᵥ v) k.succ = s k * v k.castSucc := by
  simp only [Matrix.mulVec, dotProduct, openGroupLeslieMatrix_def, Fin.val_succ]
  rw [Finset.sum_eq_single k.castSucc]
  · simp [k.isLt]
  · intro j _ hjk
    have hjv : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    have h1 : ¬(k.1 + 1 = 0 ∧ (j.1 = A - 1 ∨ j.1 = A)) := by omega
    have h2 : ¬(j.1 < A ∧ k.1 + 1 = j.1 + 1) := by omega
    have h3 : ¬(k.1 + 1 = A ∧ j.1 = A) := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      dite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h3), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma openGroupLeslieMatrix_mulVec_last {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ) (f ρ : ℝ)
    (v : Fin (A + 1) → ℝ) :
    (openGroupLeslieMatrix A s f ρ *ᵥ v) (Fin.last A) =
      s ⟨A - 1, by omega⟩ * v ⟨A - 1, by omega⟩ + ρ * v (Fin.last A) := by
  simp only [Matrix.mulVec, dotProduct, openGroupLeslieMatrix_def, Fin.val_last]
  let idxA1 : Fin (A + 1) := ⟨A - 1, by omega⟩
  have hne : idxA1 ≠ Fin.last A := by
    intro h
    have hv := congr_arg Fin.val h
    simp [idxA1] at hv
    omega
  rw [Finset.sum_eq_add idxA1 (Fin.last A) hne]
  · simp only [idxA1, Fin.val_last, hA.ne', false_and, ↓reduceIte, and_self]
    split_ifs <;> first | rfl | omega
  · intro j _ hj
    have hjv1 : j.1 ≠ A - 1 := fun h ↦ hj.1 (Fin.ext h)
    have hjv2 : j.1 ≠ A := fun h ↦ hj.2 (Fin.ext h)
    have h2 : ¬(j.1 < A ∧ A = j.1 + 1) := by omega
    simp [hA.ne', hjv1, hjv2, h2]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Euler–Lotka eigenvector characterization for `openGroupLeslieMatrix`: for maturity age `A ≥ 1`,
growth rate `λ > 0`, and open-class survival `ρ < λ`, a vector `v` normalized by `v 0 = 1` satisfies
`L_q *ᵥ v = λ • v` if and only if its entries follow the discounted survivorship profile and `λ`
satisfies the open-group Euler–Lotka characteristic equation. -/
theorem openGroupLeslieMatrix_mulVec_iff {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ) (f ρ growthRate : ℝ)
    (hlam : 0 < growthRate) (hrho : ρ < growthRate)
    (v : Fin (A + 1) → ℝ) (hv0 : v 0 = 1) :
    openGroupLeslieMatrix A s f ρ *ᵥ v = growthRate • v ↔
      (∀ (k : ℕ) (hk : k < A),
        v ⟨k, by omega⟩ =
          (∏ i ∈ Finset.range k, if hi : i < A then s ⟨i, hi⟩ else 1) / growthRate ^ k) ∧
      v (Fin.last A) =
        (∏ i : Fin A, s i) / (growthRate ^ (A - 1) * (growthRate - ρ)) ∧
      f * ((∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) /
          growthRate ^ A) *
        (1 + s ⟨A - 1, by omega⟩ / (growthRate - ρ)) = 1 := by
  have hlam_ne : growthRate ≠ 0 := hlam.ne'
  have hsub_ne : growthRate - ρ ≠ 0 := sub_ne_zero.mpr hrho.ne'
  let sExt : ℕ → ℝ := fun i ↦ if hi : i < A then s ⟨i, hi⟩ else 1
  have hprod_eq : (∏ i ∈ Finset.range A, sExt i) = ∏ i : Fin A, s i := by
    rw [← Fin.prod_univ_eq_prod_range sExt]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [sExt, i.isLt]
  have hprod_split :
      (∏ i : Fin A, s i) = (∏ i ∈ Finset.range (A - 1), sExt i) * s ⟨A - 1, by omega⟩ := by
    rw [← hprod_eq]
    conv_lhs => rw [show A = (A - 1) + 1 by omega, Finset.prod_range_succ]
    simp [sExt, Nat.sub_lt hA zero_lt_one]
  constructor
  · intro heig
    have hv_sub : ∀ (k : ℕ) (hk : k < A),
        v ⟨k, by omega⟩ = (∏ i ∈ Finset.range k, sExt i) / growthRate ^ k := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hv0
      | succ k ih =>
        intro hk
        have hklt : k < A := by omega
        have hrow := congr_fun heig (⟨k, hklt⟩ : Fin A).succ
        rw [openGroupLeslieMatrix_mulVec_succ_of_lt s f ρ v ⟨k, hklt⟩ hk, Pi.smul_apply,
          smul_eq_mul] at hrow
        have hstep : v ⟨k + 1, by omega⟩ = s ⟨k, hklt⟩ * v ⟨k, by omega⟩ / growthRate := by
          change s ⟨k, hklt⟩ * v ⟨k, by omega⟩ = growthRate * v ⟨k + 1, by omega⟩ at hrow
          field_simp [hlam_ne] at hrow ⊢
          linarith
        rw [hstep, ih hklt, Finset.prod_range_succ, pow_succ]
        simp only [sExt, hklt, ↓reduceDIte]
        field_simp [hlam_ne]
    have hlast_row := congr_fun heig (Fin.last A)
    rw [openGroupLeslieMatrix_mulVec_last hA s f ρ v, Pi.smul_apply, smul_eq_mul,
      hv_sub (A - 1) (by omega)] at hlast_row
    have hlast_prod :
        s ⟨A - 1, by omega⟩ * ((∏ i ∈ Finset.range (A - 1), sExt i) / growthRate ^ (A - 1)) =
          (∏ i : Fin A, s i) / growthRate ^ (A - 1) := by
      rw [hprod_split]
      ring
    rw [hlast_prod] at hlast_row
    have hv_last :
        v (Fin.last A) = (∏ i : Fin A, s i) / (growthRate ^ (A - 1) * (growthRate - ρ)) := by
      have h1 : (growthRate - ρ) * v (Fin.last A) =
          (∏ i : Fin A, s i) / growthRate ^ (A - 1) := by
        linarith
      calc v (Fin.last A)
          = ((growthRate - ρ) * v (Fin.last A)) / (growthRate - ρ) := by
            field_simp [hsub_ne]
        _ = ((∏ i : Fin A, s i) / growthRate ^ (A - 1)) / (growthRate - ρ) := by rw [h1]
        _ = (∏ i : Fin A, s i) / (growthRate ^ (A - 1) * (growthRate - ρ)) := by
            rw [div_div]
    have hzero_row := congr_fun heig 0
    rw [openGroupLeslieMatrix_mulVec_zero hA s f ρ v, Pi.smul_apply, smul_eq_mul, hv0,
      hv_sub (A - 1) (by omega), hv_last, hprod_split] at hzero_row
    have hel :
        f * ((∏ i ∈ Finset.range (A - 1), sExt i) / growthRate ^ A) *
          (1 + s ⟨A - 1, by omega⟩ / (growthRate - ρ)) = 1 := by
      have hpowA : growthRate ^ A = growthRate ^ (A - 1) * growthRate := by
        conv_lhs => rw [show A = (A - 1) + 1 by omega, pow_succ]
      rw [hpowA]
      field_simp [hlam_ne, hsub_ne] at hzero_row ⊢
      linarith
    exact ⟨hv_sub, hv_last, hel⟩
  · rintro ⟨hv_sub, hv_last, hel⟩
    ext i
    rcases eq_or_ne i.1 0 with hi0 | hi0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      rw [openGroupLeslieMatrix_mulVec_zero hA s f ρ v, Pi.smul_apply, smul_eq_mul, hv0,
        hv_sub (A - 1) (by omega), hv_last, hprod_split]
      have hpowA : growthRate ^ A = growthRate ^ (A - 1) * growthRate := by
        conv_lhs => rw [show A = (A - 1) + 1 by omega, pow_succ]
      rw [hpowA] at hel
      field_simp [hlam_ne, hsub_ne] at hel ⊢
      linarith
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hiA | hiA
      · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        have hklt : k < A := by omega
        have hk1 : k + 1 < A := by omega
        have hi_eq : i = (⟨k, hklt⟩ : Fin A).succ := Fin.ext hk_eq
        rw [hi_eq, openGroupLeslieMatrix_mulVec_succ_of_lt s f ρ v ⟨k, hklt⟩ hk1,
          Pi.smul_apply, smul_eq_mul]
        change s ⟨k, hklt⟩ * v ⟨k, by omega⟩ = growthRate * v ⟨k + 1, by omega⟩
        rw [hv_sub k hklt, hv_sub (k + 1) hk1, Finset.prod_range_succ, pow_succ]
        simp only [hklt, ↓reduceDIte]
        field_simp [hlam_ne]
      · have hi_eq : i = Fin.last A := Fin.ext hiA
        subst hi_eq
        rw [openGroupLeslieMatrix_mulVec_last hA s f ρ v, Pi.smul_apply, smul_eq_mul,
          hv_sub (A - 1) (by omega), hv_last, hprod_split]
        field_simp [hlam_ne, hsub_ne]
        ring

/-- Under constant post-maturity adult survival `s_{A-1} = ρ` and the open-group Euler–Lotka
equation, the reproductive contribution at age `j ≥ A` equals the geometric distribution
`(1 - q) q^(j - A)` where `q = ρ / λ`. -/
theorem openGroupLeslieMatrix_geometric_tail {A : ℕ} (hA : 0 < A) (s : Fin A → ℝ)
    (f ρ growthRate : ℝ) (hlam : 0 < growthRate) (hrho : ρ < growthRate)
    (hs_const : s ⟨A - 1, by omega⟩ = ρ)
    (hel : f * ((∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) /
        growthRate ^ A) *
      (1 + s ⟨A - 1, by omega⟩ / (growthRate - ρ)) = 1)
    {j : ℕ} (hAj : A ≤ j) :
    f * (∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) *
      ρ ^ (j - A) / growthRate ^ j =
      (1 - ρ / growthRate) * (ρ / growthRate) ^ (j - A) := by
  have hlam_ne : growthRate ≠ 0 := hlam.ne'
  have hsub_ne : growthRate - ρ ≠ 0 := sub_ne_zero.mpr hrho.ne'
  rw [hs_const] at hel
  have hnorm : f * ((∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) /
      growthRate ^ A) = 1 - ρ / growthRate := by
    have h1 : 1 + ρ / (growthRate - ρ) = growthRate / (growthRate - ρ) := by
      field_simp [hsub_ne]
      ring
    rw [h1] at hel
    have h2 : f * ((∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) /
        growthRate ^ A) = (growthRate - ρ) / growthRate := by
      field_simp [hlam_ne, hsub_ne] at hel ⊢
      linarith
    rw [h2]
    field_simp [hlam_ne]
  have hj_split : j = A + (j - A) := (Nat.add_sub_of_le hAj).symm
  conv_lhs => rw [hj_split, pow_add]
  calc f * (∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) *
        ρ ^ (A + (j - A) - A) / (growthRate ^ A * growthRate ^ (j - A))
      = (f * ((∏ i ∈ Finset.range (A - 1), if hi : i < A then s ⟨i, hi⟩ else 1) /
          growthRate ^ A)) * (ρ ^ (j - A) / growthRate ^ (j - A)) := by
        rw [Nat.add_sub_cancel_left]
        ring
    _ = (1 - ρ / growthRate) * (ρ / growthRate) ^ (j - A) := by
        rw [hnorm, div_pow]

private lemma hasSum_shifted_geometric (A : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦ if A ≤ j then (1 - q) * q ^ (j - A) else 0) 1 := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 - q) * q ^ k) 1 := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (1 - q)
    rwa [mul_inv_cancel₀ (sub_ne_zero.mpr hq1.ne')] at h
  have hzero :
      (∑ i ∈ Finset.range A, if A ≤ i then (1 - q) * q ^ (i - A) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hi))
  have hshift :
      HasSum (fun j : ℕ ↦ if A ≤ j then (1 - q) * q ^ (j - A) else 0)
        (1 + ∑ i ∈ Finset.range A, if A ≤ i then (1 - q) * q ^ (i - A) else 0) := by
    rw [← hasSum_nat_add_iff A]
    convert hgeom using 1
    ext k
    simp
  rwa [hzero, add_zero] at hshift

private lemma hasSum_ennreal_shifted_geometric (A : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦ if A ≤ j then ENNReal.ofReal ((1 - q) * q ^ (j - A)) else 0) 1 := by
  have hnonneg : ∀ j : ℕ, 0 ≤ if A ≤ j then (1 - q) * q ^ (j - A) else 0 := by
    intro j
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0 _)
    · exact le_rfl
  rw [ENNReal.hasSum_iff_tendsto_nat]
  have ht := (ENNReal.continuous_ofReal.tendsto 1).comp
    (hasSum_shifted_geometric A hq0 hq1).tendsto_sum_nat
  rw [ENNReal.ofReal_one] at ht
  refine ht.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnonneg i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Canonical `PMF ℕ` representing the normalized geometric reproductive-age distribution
`p_j = (1 - q) q^(j - A)` for `j ≥ A` and `0` for `j < A`. -/
noncomputable def reproductivePMF (A : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : PMF ℕ :=
  ⟨fun j ↦ if A ≤ j then ENNReal.ofReal ((1 - q) * q ^ (j - A)) else 0,
    hasSum_ennreal_shifted_geometric A hq0.le hq1⟩

@[simp]
theorem reproductivePMF_apply_of_le {A j : ℕ} (hAj : A ≤ j) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    reproductivePMF A q hq0 hq1 j = ENNReal.ofReal ((1 - q) * q ^ (j - A)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hAj h

@[simp]
theorem reproductivePMF_apply_of_lt {A j : ℕ} (hjA : j < A) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    reproductivePMF A q hq0 hq1 j = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hjA)

/-- Real-valued probability mass of `reproductivePMF` at age `j ≥ A`. -/
theorem reproductivePMF_toReal_of_le {A j : ℕ} (hAj : A ≤ j) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (reproductivePMF A q hq0 hq1 j).toReal = (1 - q) * q ^ (j - A) := by
  rw [reproductivePMF_apply_of_le hAj,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hq1.le) (pow_nonneg hq0.le _))]

/-- Real-valued probability mass of `reproductivePMF` at pre-reproductive age `j < A`. -/
theorem reproductivePMF_toReal_of_lt {A j : ℕ} (hjA : j < A) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (reproductivePMF A q hq0 hq1 j).toReal = 0 := by
  simp [hjA]

/-- Cycle entropy `S(q) = -log(1 - q) - (q / (1 - q)) log q`, the Shannon entropy of the
normalized geometric reproductive-age distribution. -/
noncomputable def cycleEntropy (q : ℝ) : ℝ :=
  -Real.log (1 - q) - (q / (1 - q)) * Real.log q

/-- Definitional expansion of `cycleEntropy`. -/
theorem cycleEntropy_def (q : ℝ) :
    cycleEntropy q = -Real.log (1 - q) - (q / (1 - q)) * Real.log q := by
  unfold cycleEntropy
  rfl

/-- Generation time `T(A, q) = A + q / (1 - q)` of the geometric open-group family. -/
noncomputable def generationTime (A q : ℝ) : ℝ :=
  A + q / (1 - q)

/-- Definitional expansion of `generationTime`. -/
theorem generationTime_def (A q : ℝ) :
    generationTime A q = A + q / (1 - q) := by
  unfold generationTime
  rfl

/-- Evolutionary entropy `H(A, q) = S(q) / T(A, q)` of the geometric open-group family. -/
noncomputable def evolutionaryEntropy (A q : ℝ) : ℝ :=
  cycleEntropy q / generationTime A q

/-- Definitional expansion of `evolutionaryEntropy`. -/
theorem evolutionaryEntropy_def (A q : ℝ) :
    evolutionaryEntropy A q = cycleEntropy q / generationTime A q := by
  unfold evolutionaryEntropy
  rfl

/-- Reproductive potential `Φ(A, q, λ) = log λ - H(A, q)` complementary to evolutionary entropy in
the Malthusian growth rate decomposition `log λ = H + Φ`. -/
noncomputable def reproductivePotential (A q growthRate : ℝ) : ℝ :=
  Real.log growthRate - evolutionaryEntropy A q

/-- Definitional expansion of `reproductivePotential`. -/
theorem reproductivePotential_def (A q growthRate : ℝ) :
    reproductivePotential A q growthRate = Real.log growthRate - evolutionaryEntropy A q := by
  unfold reproductivePotential
  rfl

private lemma hasSum_nat_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * q ^ k) (q / (1 - q) ^ 2) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by rwa [Real.norm_of_nonneg hq0])
  simpa using h

/-- Infinite-series identity `∑_{j ≥ A} j p_j = T(A, q)` for the generation time of
`reproductivePMF`. -/
theorem hasSum_generationTime (A : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * (reproductivePMF A q hq0 hq1 j).toReal)
      (generationTime (A : ℝ) q) := by
  have hzero :
      (∑ i ∈ Finset.range A, (i : ℝ) * (reproductivePMF A q hq0 hq1 i).toReal) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [reproductivePMF_toReal_of_lt (Finset.mem_range.mp hi), mul_zero]
  rw [← add_zero (generationTime (A : ℝ) q), ← hzero, ← hasSum_nat_add_iff A]
  have h1 := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left ((A : ℝ) * (1 - q))
  have h2 := (hasSum_nat_mul_geometric hq0.le hq1).mul_left (1 - q)
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hsum : HasSum (fun k : ℕ ↦ ((k + A : ℕ) : ℝ) * (1 - q) * q ^ k)
      ((A : ℝ) * (1 - q) * (1 - q)⁻¹ + (1 - q) * (q / (1 - q) ^ 2)) := by
    convert h1.add h2 using 1
    ext k
    push_cast
    ring
  convert hsum using 1
  · ext k
    rw [reproductivePMF_toReal_of_le (Nat.le_add_left A k), Nat.add_sub_cancel]
    ring
  · unfold generationTime
    field_simp [hsub]

/-- `tsum` formulation of `hasSum_generationTime`. -/
theorem tsum_generationTime (A : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' j : ℕ, (j : ℝ) * (reproductivePMF A q hq0 hq1 j).toReal) = generationTime (A : ℝ) q :=
  (hasSum_generationTime A hq0 hq1).tsum_eq

/-- Infinite-series identity `∑_{j ≥ A} (-p_j log p_j) = S(q)` for the cycle entropy of
`reproductivePMF`. -/
theorem hasSum_cycleEntropy (A : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun j : ℕ ↦ Real.negMulLog (reproductivePMF A q hq0 hq1 j).toReal)
      (cycleEntropy q) := by
  have hzero :
      (∑ i ∈ Finset.range A, Real.negMulLog (reproductivePMF A q hq0 hq1 i).toReal) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [reproductivePMF_toReal_of_lt (Finset.mem_range.mp hi), Real.negMulLog_zero]
  rw [← add_zero (cycleEntropy q), ← hzero, ← hasSum_nat_add_iff A]
  have h1 := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (-(1 - q) * Real.log (1 - q))
  have h2 := (hasSum_nat_mul_geometric hq0.le hq1).mul_left (-(1 - q) * Real.log q)
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hsum : HasSum
      (fun k : ℕ ↦ -(1 - q) * Real.log (1 - q) * q ^ k +
        -(1 - q) * Real.log q * ((k : ℝ) * q ^ k))
      (-(1 - q) * Real.log (1 - q) * (1 - q)⁻¹ +
        -(1 - q) * Real.log q * (q / (1 - q) ^ 2)) :=
    h1.add h2
  convert hsum using 1
  · ext k
    rw [reproductivePMF_toReal_of_le (Nat.le_add_left A k), Nat.add_sub_cancel]
    simp only [Real.negMulLog]
    have hq_pow : q ^ k ≠ 0 := pow_ne_zero k hq0.ne'
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
    rw [Real.log_mul h1q hq_pow, Real.log_pow]
    ring
  · unfold cycleEntropy
    field_simp [hsub]
    ring

/-- `tsum` formulation of `hasSum_cycleEntropy`. -/
theorem tsum_cycleEntropy (A : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' j : ℕ, Real.negMulLog (reproductivePMF A q hq0 hq1 j).toReal) = cycleEntropy q :=
  (hasSum_cycleEntropy A hq0 hq1).tsum_eq

/-- Evolutionary entropy `H(A, q)` equals the ratio of Shannon cycle entropy to generation time
expressed directly as infinite sums over `reproductivePMF`. -/
theorem evolutionaryEntropy_eq_div_tsum (A : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    evolutionaryEntropy (A : ℝ) q =
      (∑' j : ℕ, Real.negMulLog (reproductivePMF A q hq0 hq1 j).toReal) /
        (∑' j : ℕ, (j : ℝ) * (reproductivePMF A q hq0 hq1 j).toReal) := by
  rw [tsum_cycleEntropy, tsum_generationTime, evolutionaryEntropy_def]

/-- Cycle entropy `S(q)` is strictly positive for `0 < q < 1`. -/
theorem cycleEntropy_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < cycleEntropy q := by
  have h1 : 0 < -Real.log (1 - q) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hq1) (sub_lt_self 1 hq0))
  have h2 : 0 < -(q / (1 - q)) * Real.log q :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos hq0 (sub_pos.mpr hq1))) (Real.log_neg hq0 hq1)
  unfold cycleEntropy
  linarith

/-- Generation time `T(A, q)` is strictly positive for `A > 0` and `0 < q < 1`. -/
theorem generationTime_pos {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < generationTime A q := by
  unfold generationTime
  linarith [div_pos hq0 (sub_pos.mpr hq1)]

/-- Evolutionary entropy `H(A, q)` is strictly positive for `A > 0` and `0 < q < 1`. -/
theorem evolutionaryEntropy_pos {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < evolutionaryEntropy A q :=
  div_pos (cycleEntropy_pos hq0 hq1) (generationTime_pos hA hq0 hq1)

/-- For fixed persistence `0 < q < 1`, evolutionary entropy `A ↦ H(A, q)` is strictly decreasing
on `(0, ∞)`: delayed sexual maturity lowers evolutionary entropy at fixed persistence. -/
theorem strictAntiOn_evolutionaryEntropy_age {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (fun A ↦ evolutionaryEntropy A q) (Set.Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  unfold evolutionaryEntropy
  refine div_lt_div_of_pos_left (cycleEntropy_pos hq0 hq1) (generationTime_pos hA₁ hq0 hq1) ?_
  unfold generationTime
  linarith

private lemma continuous_one_sub : Continuous (fun q : ℝ ↦ 1 - q) :=
  continuous_const.sub continuous_id

/-- As `q → 0+`, evolutionary entropy `H(A, q)` converges to `0` for any `A > 0`. -/
theorem tendsto_evolutionaryEntropy_nhdsGT_zero {A : ℝ} (hA : 0 < A) :
    Tendsto (evolutionaryEntropy A) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hS : Tendsto cycleEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog1 : Tendsto (fun q : ℝ ↦ -Real.log (1 - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun q : ℝ ↦ -Real.log (1 - q)) 0 :=
        ((Real.continuousAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
          continuous_one_sub.continuousAt).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hqlog : Tendsto (fun q : ℝ ↦ (1 - q)⁻¹ * (q * Real.log q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun q : ℝ ↦ (1 - q)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : ContinuousAt (fun q : ℝ ↦ (1 - q)⁻¹) 0 :=
          (continuousAt_inv₀ (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp
            continuous_one_sub.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun q : ℝ ↦ q * Real.log q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h1.mul h2
    have heq : cycleEntropy =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun q ↦ -Real.log (1 - q) - (1 - q)⁻¹ * (q * Real.log q) := by
      refine Eventually.of_forall fun q ↦ ?_
      unfold cycleEntropy
      ring
    rw [tendsto_congr' heq]
    simpa using hlog1.sub hqlog
  have hT : Tendsto (generationTime A) (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
    have hc : ContinuousAt (generationTime A) 0 := by
      unfold generationTime
      exact continuousAt_const.add
        (continuousAt_id.div continuous_one_sub.continuousAt (by norm_num : (1 - (0 : ℝ)) ≠ 0))
    simpa [generationTime] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun q ↦ cycleEntropy q / generationTime A q)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / A)) :=
    hS.div hT hA.ne'
  rw [zero_div] at hdiv
  exact hdiv

/-- As `q → 1-`, evolutionary entropy `H(A, q)` converges to `0` for any `A > 0`. -/
theorem tendsto_evolutionaryEntropy_nhdsLT_one {A : ℝ} (_hA : 0 < A) :
    Tendsto (evolutionaryEntropy A) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have heq : evolutionaryEntropy A =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun q ↦ (-(1 - q) * Real.log (1 - q) - q * Real.log q) / (A * (1 - q) + q) := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : q < 1)
    have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
    unfold evolutionaryEntropy cycleEntropy generationTime
    field_simp [hsub]
  rw [tendsto_congr' heq]
  have hnum : Tendsto (fun q : ℝ ↦ -(1 - q) * Real.log (1 - q) - q * Real.log q)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h1 : Tendsto (fun q : ℝ ↦ -(1 - q) * Real.log (1 - q))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : Continuous (fun q : ℝ ↦ -(1 - q) * Real.log (1 - q)) := by
        convert (Real.continuous_mul_log.comp continuous_one_sub).neg using 1
        ext q
        dsimp only [Function.comp_apply, Pi.neg_apply]
        ring
      have hval : -(1 - (1 : ℝ)) * Real.log (1 - 1) = 0 := by simp
      rw [← hval]
      exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun q : ℝ ↦ q * Real.log q) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hval : (1 : ℝ) * Real.log 1 = 0 := by simp
      rw [← hval]
      exact (Real.continuous_mul_log.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using h1.sub h2
  have hden : Tendsto (fun q : ℝ ↦ A * (1 - q) + q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hc : ContinuousAt (fun q : ℝ ↦ A * (1 - q) + q) 1 :=
      (continuousAt_const.mul continuous_one_sub.continuousAt).add continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto
      (fun q ↦ (-(1 - q) * Real.log (1 - q) - q * Real.log q) / (A * (1 - q) + q))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (0 / 1)) :=
    hnum.div hden one_ne_zero
  rw [zero_div] at hdiv
  exact hdiv

/-- Entropic decomposition of the discrete-time Malthusian growth rate:
`log λ = H(A, q) + Φ(A, q, λ)`. -/
theorem log_growthRate_eq_entropy_add_potential (A q growthRate : ℝ) :
    Real.log growthRate =
      evolutionaryEntropy A q + reproductivePotential A q growthRate := by
  unfold reproductivePotential
  ring

/-- Upper bound on the Perron growth rate compatible with calibrated persistence `q = ρ / λ`:
since `0 < ρ ≤ 1` and `λ > 0`, `q λ = ρ ≤ 1` implies `log λ ≤ -log q`. -/
theorem log_growthRate_le_neg_log_persistence {ρ growthRate q : ℝ}
    (hrho0 : 0 < ρ) (hrho1 : ρ ≤ 1) (hlam : 0 < growthRate) (hq : q = ρ / growthRate) :
    0 < q ∧ Real.log growthRate ≤ -Real.log q := by
  have hq_pos : 0 < q := by rw [hq]; exact div_pos hrho0 hlam
  refine ⟨hq_pos, ?_⟩
  have hprod : q * growthRate ≤ 1 := by
    rw [hq, div_mul_cancel₀ _ hlam.ne']
    exact hrho1
  have hlog : Real.log (q * growthRate) ≤ 0 := Real.log_nonpos (mul_pos hq_pos hlam).le hprod
  rw [Real.log_mul hq_pos.ne' hlam.ne'] at hlog
  linarith

end Papers.arxiv_2607_19203
