module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.Operators

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Properties of Generating Operators on Conjugate `(m, q)`-ary Partitions

This file formalizes Remark 2.2, Lemma 2.3, Lemma 2.4, and Example 2.5 of Dietz, Flowers, and
Lockard (2026), *A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`),
establishing injectivity, iterated identities on `(1)_m`, conjugation duality between `(R, M)` and
`(S, J)`, cross-pair commutation laws, and non-commutation of `RM` vs `MR` and `SJ` vs `JS` via
explicit size formulas.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.raise_injective`,
  `Papers.arxiv_2609_08799.ConjAryPartition.migrate_injective`,
  `Papers.arxiv_2609_08799.ConjAryPartition.shift_injective`,
  `Papers.arxiv_2609_08799.ConjAryPartition.jump_injective`: injectivity of `R`, `M`, `S`, and
  `J`.
- `Papers.arxiv_2609_08799.ConjAryPartition.jump_iterate_raise_trivial`,
  `Papers.arxiv_2609_08799.ConjAryPartition.shift_iterate_trivial_eq_migrate_iterate`:
  iterated operator identities on `(1)_m`.
- `Papers.arxiv_2609_08799.ConjAryPartition.conjugate_raise`,
  `Papers.arxiv_2609_08799.ConjAryPartition.conjugate_shift`,
  `Papers.arxiv_2609_08799.ConjAryPartition.conjugate_migrate`,
  `Papers.arxiv_2609_08799.ConjAryPartition.conjugate_jump`: conjugation duality between
  `(R, M)` and `(S, J)`.
- `Papers.arxiv_2609_08799.ConjAryPartition.raise_shift`,
  `Papers.arxiv_2609_08799.ConjAryPartition.migrate_shift`,
  `Papers.arxiv_2609_08799.ConjAryPartition.raise_jump`,
  `Papers.arxiv_2609_08799.ConjAryPartition.migrate_jump`: commutation laws across dual pairs.
- `Papers.arxiv_2609_08799.ConjAryPartition.raise_migrate_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.migrate_raise_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.raise_migrate_ne_migrate_raise`,
  `Papers.arxiv_2609_08799.ConjAryPartition.shift_jump_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.jump_shift_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.shift_jump_ne_jump_shift`: explicit size formulas and
  non-commutation of `R` with `M` and of `S` with `J`.

## Source correspondence

- Remark 2.2: `raise_injective`, `migrate_injective`,
  `shift_injective`, `jump_injective`, `jump_iterate_raise_trivial`,
  `shift_iterate_trivial_eq_migrate_iterate`.
- Lemma 2.3: `conjugate_raise`, `conjugate_shift`, `conjugate_migrate`,
  `conjugate_jump`.
- Lemma 2.4: `raise_shift`, `migrate_shift`, `raise_jump`, `migrate_jump`.
- Example 2.5 (lines 249–271): `raise_migrate_size`, `migrate_raise_size`,
  `raise_migrate_ne_migrate_raise`, `shift_jump_size`, `jump_shift_size`,
  `shift_jump_ne_jump_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section RemarkAndDuality

/-! ### Injectivity, Iterated Trivial Cases, Conjugation Duality, and Commutation Laws -/

/-- `raise` (`R`) is injective on conjugate `(m, q)`-ary partitions. -/
theorem raise_injective {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    Function.Injective (raise (m := m) (q := q) hm hq) := by
  intro μ₁ μ₂ h
  apply ext_mult
  intro i
  have hi := congrArg (fun ν ↦ ν.mult i) h
  rw [raise_mult, raise_mult] at hi
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hi

/-- `migrate` (`M`) is injective on conjugate `(m, q)`-ary partitions. -/
theorem migrate_injective {m q : ℕ} (hm : 2 ≤ m) :
    Function.Injective (migrate (m := m) (q := q) hm) := by
  intro μ₁ μ₂ h
  have hk : μ₁.maxExp = μ₂.maxExp := by
    have := congrArg (fun ν ↦ ν.maxExp) h
    simpa [migrate_maxExp] using this
  apply ext_mult
  intro i
  rcases lt_trichotomy i μ₁.maxExp with hi | rfl | hi
  · have hm1 := congrArg (fun ν ↦ ν.mult i) h
    rwa [migrate_mult_lt hm μ₁ hi, migrate_mult_lt hm μ₂ (hk ▸ hi)] at hm1
  · have hm1 := congrArg (fun ν ↦ ν.mult μ₁.maxExp) h
    have hm2 : (migrate hm μ₂).mult μ₁.maxExp = (migrate hm μ₂).mult μ₂.maxExp := by rw [hk]
    rw [migrate_mult_maxExp, hm2, migrate_mult_maxExp] at hm1
    have h1 := mult_maxExp_pos hm μ₁
    have h2 := mult_maxExp_pos hm μ₂
    have htop : μ₁.mult μ₁.maxExp = μ₂.mult μ₂.maxExp := by omega
    simpa [hk] using htop
  · rw [mult_eq_zero_of_gt_maxExp hm μ₁ hi, mult_eq_zero_of_gt_maxExp hm μ₂ (hk ▸ hi)]

/-- `shift` (`S`) is injective on conjugate `(m, q)`-ary partitions. -/
theorem shift_injective {m q : ℕ} (hm : 2 ≤ m) :
    Function.Injective (shift (m := m) (q := q) hm) := by
  intro μ₁ μ₂ h
  apply ext_mult
  intro i
  have hi := congrArg (fun ν ↦ ν.mult (i + 1)) h
  simpa [shift_mult_succ] using hi

/-- `jump` (`J`) is injective on conjugate `(m, q)`-ary partitions. -/
theorem jump_injective {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    Function.Injective (jump (m := m) (q := q) hm hq) := by
  intro μ₁ μ₂ h
  have ht : μ₁.totalMultExp hq = μ₂.totalMultExp hq := by
    have := congrArg (fun ν ↦ ν.totalMultExp hq) h
    simpa [jump_totalMultExp] using this
  apply ext_mult
  intro i
  rcases eq_or_ne i 0 with rfl | hi
  · have h0 := congrArg (fun ν ↦ ν.mult 0) h
    rw [jump_mult_zero, jump_mult_zero, ht] at h0
    have hqle : q ^ μ₂.totalMultExp hq ≤ q ^ (μ₂.totalMultExp hq + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
    omega
  · have hi' := congrArg (fun ν ↦ ν.mult i) h
    rwa [jump_mult_ne_zero hm hq μ₁ hi, jump_mult_ne_zero hm hq μ₂ hi] at hi'

/-- `R^t(1)_m` has multiplicity `q^t` at exponent `0` and `0` elsewhere. -/
theorem raise_iterate_trivial_mult {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t i : ℕ) :
    ((raise hm hq)^[t] (trivial m q)).mult i = if i = 0 then q ^ t else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    exact mult_trivial hm i
  | succ t ih =>
    rw [Function.iterate_succ_apply', raise_mult, ih i]
    split_ifs <;> simp [pow_succ']

/-- `R^t(1)_m` has size `q^t`. -/
@[simp]
theorem raise_iterate_trivial_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ) :
    ((raise hm hq)^[t] (trivial m q)).size = q ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', raise_size, ih, pow_succ']

/-- `R^t(1)_m` has maximum exponent `0`. -/
@[simp]
theorem raise_iterate_trivial_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ) :
    ((raise hm hq)^[t] (trivial m q)).maxExp = 0 := by
  induction t with
  | zero => exact maxExp_trivial hm
  | succ t ih => rw [Function.iterate_succ_apply', raise_maxExp, ih]

/-- `R^t(1)_m` has total-multiplicity exponent `t`. -/
@[simp]
theorem raise_iterate_trivial_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ) :
    ((raise hm hq)^[t] (trivial m q)).totalMultExp hq = t := by
  induction t with
  | zero => exact totalMultExp_trivial hq
  | succ t ih => rw [Function.iterate_succ_apply', raise_totalMultExp, ih]

/-- Iterating `jump` on `R^t(1)_m` agrees with iterating `raise`:
`J^s(R^t(1)_m) = R^s(R^t(1)_m) = (q^(t+s))_m`. -/
theorem jump_iterate_raise_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    (jump hm hq)^[s] ((raise hm hq)^[t] (trivial m q)) =
      (raise hm hq)^[s] ((raise hm hq)^[t] (trivial m q)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hcomp : (raise hm hq)^[s] ((raise hm hq)^[t] (trivial m q)) =
        (raise hm hq)^[s + t] (trivial m q) := by
      rw [← Function.iterate_add_apply]
    apply ext_mult
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [jump_mult_zero, raise_mult, hcomp, raise_iterate_trivial_mult hm hq (s + t) 0,
        raise_iterate_trivial_totalMultExp]
      simp only [↓reduceIte]
      have hqle : q ^ (s + t) ≤ q ^ (s + t + 1) :=
        Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
      rw [pow_succ']
      omega
    · rw [jump_mult_ne_zero hm hq _ hi, raise_mult, hcomp,
        raise_iterate_trivial_mult hm hq (s + t) i]
      simp [hi]

/-- `M^r(1)_m` has multiplicity `1` at exponent `r` and `0` elsewhere. -/
theorem migrate_iterate_trivial_mult {m q : ℕ} (hm : 2 ≤ m) (r i : ℕ) :
    ((migrate (q := q) hm)^[r] (trivial m q)).mult i = if i = r then 1 else 0 := by
  induction r generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact mult_trivial hm i
  | succ r ih =>
    have hmax : ((migrate (q := q) hm)^[r] (trivial m q)).maxExp = r := by
      clear ih
      induction r with
      | zero => exact maxExp_trivial hm
      | succ r ihr => rw [Function.iterate_succ_apply', migrate_maxExp, ihr]
    rw [Function.iterate_succ_apply', migrate_mult, hmax]
    by_cases hi : i = r + 1
    · simp [hi]
    · by_cases hir : i = r
      · subst hir; simp [ih]
      · simp [hi, hir, ih i]

/-- `S^r(1)_m` has multiplicity `1` at exponent `r` and `0` elsewhere. -/
theorem shift_iterate_trivial_mult {m q : ℕ} (hm : 2 ≤ m) (r i : ℕ) :
    ((shift (q := q) hm)^[r] (trivial m q)).mult i = if i = r then 1 else 0 := by
  induction r generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact mult_trivial hm i
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp [shift_mult_zero]
    | succ i => simp [shift_mult_succ, ih i]

/-- Iterated `shift` and iterated `migrate` agree on `(1)_m`:
`S^r(1)_m = (1, 0, ..., 0)_m = M^r(1)_m`. -/
theorem shift_iterate_trivial_eq_migrate_iterate {m q : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    (shift (q := q) hm)^[r] (trivial m q) = (migrate (q := q) hm)^[r] (trivial m q) := by
  apply ext_mult
  intro i
  rw [shift_iterate_trivial_mult, migrate_iterate_trivial_mult]

private lemma colLen_ofPartition_eq_partialSum {m q : ℕ} (hm : 2 ≤ m)
    (μ : ConjAryPartition m q) {j : ℕ} (hj : j < m ^ μ.maxExp) :
    (YoungDiagram.ofPartition μ.partition).colLen j =
      if j = 0 then μ.partialSum 0 else μ.partialSum (Nat.log m j + 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    rw [colLen_ofPartition_zero_of_isMAry hm μ.isMAry, partialSum_def, maxExp_def]
  · simp only [hj0, ↓reduceIte]
    set r := Nat.log m j + 1
    have hr1 : 1 ≤ r := Nat.succ_pos _
    have hj1 : m ^ (r - 1) ≤ j := by simpa [r] using Nat.pow_log_le_self m hj0
    have hj2 : j < m ^ r := Nat.lt_pow_succ_log_self (by omega : 1 < m) j
    rw [colLen_ofPartition_of_isMAry_between hm μ.isMAry hr1 hj1 hj2, partialSum_def, maxExp_def]

/-- Conjugation intertwines `raise` with `shift`: `R_{mq}(μ)' = S_{qm}(μ')`. -/
theorem conjugate_raise {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq μ).conjugate = shift hq μ.conjugate := by
  apply ext_mult
  intro i
  rw [mult_def, powMultiplicity_def, conjugate_partition_parts]
  rw [count_conjugate_parts_eq hm (raise hm hq μ).isMAry (Nat.pow_pos (by omega : 0 < q)),
    ← maxExp_def, raise_maxExp]
  have hcol : ∀ j ∈ Finset.range (m ^ μ.maxExp),
      (YoungDiagram.ofPartition (raise hm hq μ).partition).colLen j =
        q * (YoungDiagram.ofPartition μ.partition).colLen j := by
    intro j hj
    have hjlt : j < m ^ μ.maxExp := Finset.mem_range.mp hj
    rw [colLen_ofPartition_eq_partialSum hm μ hjlt,
      colLen_ofPartition_eq_partialSum hm (raise hm hq μ) (by simpa [raise_maxExp] using hjlt)]
    split_ifs <;> simp [raise_partialSum]
  rw [Finset.filter_congr fun j hj ↦ by rw [hcol j hj]]
  cases i with
  | zero =>
    rw [shift_mult_zero, pow_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    simp [mul_eq_one, show q ≠ 1 by omega]
  | succ i =>
    rw [shift_mult_succ, pow_succ']
    have hfilt : (Finset.range (m ^ μ.maxExp)).filter
        (fun j ↦ q * (YoungDiagram.ofPartition μ.partition).colLen j = q * q ^ i) =
        (Finset.range (m ^ μ.maxExp)).filter
        (fun j ↦ (YoungDiagram.ofPartition μ.partition).colLen j = q ^ i) :=
      Finset.filter_congr fun j _ ↦
        ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h, fun h ↦ by rw [h]⟩
    rw [hfilt]
    rw [mult_def, powMultiplicity_def, conjugate_partition_parts]
    rw [count_conjugate_parts_eq hm μ.isMAry (Nat.pow_pos (by omega : 0 < q)), ← maxExp_def]

/-- Conjugation intertwines `shift` with `raise`: `S_{mq}(μ)' = R_{qm}(μ')`. -/
theorem conjugate_shift {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (shift hm μ).conjugate = raise hq hm μ.conjugate := by
  have h := congrArg conjugate (conjugate_raise hq hm μ.conjugate)
  simpa [conjugate_conjugate] using h.symm

/-- Conjugation intertwines `migrate` with `jump`: `M_{mq}(μ)' = J_{qm}(μ')`. -/
theorem conjugate_migrate {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (migrate hm μ).conjugate = jump hq hm μ.conjugate := by
  apply ext_mult
  intro i
  rw [mult_def, powMultiplicity_def, conjugate_partition_parts]
  rw [count_conjugate_parts_eq hm (migrate hm μ).isMAry (Nat.pow_pos (by omega : 0 < q)),
    ← maxExp_def, migrate_maxExp]
  have hpow_le : m ^ μ.maxExp ≤ m ^ (μ.maxExp + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_succ _)
  have hsplit : Finset.range (m ^ (μ.maxExp + 1)) =
      Finset.range (m ^ μ.maxExp) ∪ Finset.Ico (m ^ μ.maxExp) (m ^ (μ.maxExp + 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (m ^ μ.maxExp))
      (Finset.Ico (m ^ μ.maxExp) (m ^ (μ.maxExp + 1))) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  have hlow : ∀ j ∈ Finset.range (m ^ μ.maxExp),
      (YoungDiagram.ofPartition (migrate hm μ).partition).colLen j =
        (YoungDiagram.ofPartition μ.partition).colLen j := by
    intro j hj
    have hjlt : j < m ^ μ.maxExp := Finset.mem_range.mp hj
    have hjlt' : j < m ^ (migrate hm μ).maxExp := by
      rw [migrate_maxExp]; exact lt_of_lt_of_le hjlt hpow_le
    rw [colLen_ofPartition_eq_partialSum hm μ hjlt,
      colLen_ofPartition_eq_partialSum hm (migrate hm μ) hjlt']
    by_cases hj0 : j = 0
    · subst hj0
      simp [migrate_partialSum_le hm μ (Nat.zero_le _)]
    · simp only [hj0, ↓reduceIte]
      have hrle : Nat.log m j + 1 ≤ μ.maxExp := by
        by_contra hgt
        have hpow_j : m ^ μ.maxExp ≤ m ^ Nat.log m j :=
          Nat.pow_le_pow_right (by omega : 0 < m) (by omega)
        have hlog_j : m ^ Nat.log m j ≤ j := Nat.pow_log_le_self m hj0
        omega
      exact migrate_partialSum_le hm μ hrle
  have hhigh : ∀ j ∈ Finset.Ico (m ^ μ.maxExp) (m ^ (μ.maxExp + 1)),
      (YoungDiagram.ofPartition (migrate hm μ).partition).colLen j = 1 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [colLen_ofPartition_of_isMAry_between hm (migrate hm μ).isMAry (r := μ.maxExp + 1)
      (by omega) (by simpa using hj.1) hj.2, ← maxExp_def, ← partialSum_def,
      migrate_partialSum_succ hm μ]
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hc1 : ((Finset.range (m ^ μ.maxExp)).filter
      (fun j ↦ (YoungDiagram.ofPartition (migrate hm μ).partition).colLen j = q ^ i)).card =
      μ.conjugate.mult i := by
    rw [Finset.filter_congr fun j hj ↦ by rw [hlow j hj]]
    rw [mult_def, powMultiplicity_def, conjugate_partition_parts]
    rw [count_conjugate_parts_eq hm μ.isMAry (Nat.pow_pos (by omega : 0 < q)), ← maxExp_def]
  have hc2 : ((Finset.Ico (m ^ μ.maxExp) (m ^ (μ.maxExp + 1))).filter
      (fun j ↦ (YoungDiagram.ofPartition (migrate hm μ).partition).colLen j = q ^ i)).card =
      if i = 0 then m ^ (μ.maxExp + 1) - m ^ μ.maxExp else 0 := by
    rw [Finset.filter_congr fun j hj ↦ by rw [hhigh j hj]]
    cases i with
    | zero =>
      simp [Nat.card_Ico]
    | succ i =>
      have hne : 1 ≠ q ^ (i + 1) :=
        ne_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero i) (by omega : 1 < q))
      simp [hne]
  rw [hc1, hc2]
  cases i with
  | zero =>
    simp only [↓reduceIte]
    rw [jump_mult_zero, conjugate_totalMultExp_eq_maxExp hm μ]
    omega
  | succ i =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    exact (jump_mult_ne_zero hq hm μ.conjugate (Nat.succ_ne_zero i)).symm

/-- Conjugation intertwines `jump` with `migrate`: `J_{mq}(μ)' = M_{qm}(μ')`. -/
theorem conjugate_jump {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).conjugate = migrate hq μ.conjugate := by
  have h := congrArg conjugate (conjugate_migrate hq hm μ.conjugate)
  simpa [conjugate_conjugate] using h.symm

/-- `raise` (`R`) and `shift` (`S`) commute. -/
theorem raise_shift {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    raise hm hq (shift hm μ) = shift hm (raise hm hq μ) := by
  apply ext_mult
  intro i
  cases i with
  | zero => simp
  | succ i => simp

/-- `migrate` (`M`) and `shift` (`S`) commute. -/
theorem migrate_shift {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    migrate hm (shift hm μ) = shift hm (migrate hm μ) := by
  apply ext_mult
  intro i
  cases i with
  | zero =>
    have hlt : 0 < (shift hm μ).maxExp := by rw [shift_maxExp]; omega
    rw [migrate_mult_lt hm _ hlt, shift_mult_zero, shift_mult_zero]
  | succ i =>
    rw [shift_mult_succ, migrate_mult, shift_maxExp, migrate_mult]
    by_cases h1 : i = μ.maxExp + 1
    · subst h1; simp
    · by_cases h2 : i = μ.maxExp
      · subst h2; simp [shift_mult_succ]
      · simp [h1, h2]

/-- `raise` (`R`) and `jump` (`J`) commute. -/
theorem raise_jump {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    raise hm hq (jump hm hq μ) = jump hm hq (raise hm hq μ) := by
  apply ext_mult
  intro i
  cases i with
  | zero =>
    rw [raise_mult, jump_mult_zero, jump_mult_zero, raise_mult, raise_totalMultExp]
    have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
      Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, ← pow_succ', ← pow_succ']
  | succ i =>
    rw [raise_mult, jump_mult_ne_zero hm hq _ (Nat.succ_ne_zero i),
      jump_mult_ne_zero hm hq _ (Nat.succ_ne_zero i), raise_mult]

/-- `migrate` (`M`) and `jump` (`J`) commute. -/
theorem migrate_jump {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    migrate hm (jump hm hq μ) = jump hm hq (migrate hm μ) := by
  apply ext_mult
  intro i
  rcases eq_or_ne i 0 with rfl | hi
  · by_cases h0 : μ.maxExp = 0
    · have htop : 0 < μ.mult 0 := h0 ▸ mult_maxExp_pos hm μ
      have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
        Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
      have hL : (migrate hm (jump hm hq μ)).mult 0 =
          μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq - 1 := by
        have hm0 : (jump hm hq μ).maxExp = 0 := by rw [jump_maxExp, h0]
        calc
          (migrate hm (jump hm hq μ)).mult 0
              = (migrate hm (jump hm hq μ)).mult (jump hm hq μ).maxExp := by rw [hm0]
          _ = (jump hm hq μ).mult (jump hm hq μ).maxExp - 1 := migrate_mult_maxExp hm _
          _ = (jump hm hq μ).mult 0 - 1 := by rw [hm0]
          _ = μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq - 1 := by
              rw [jump_mult_zero]
      have hR : (jump hm hq (migrate hm μ)).mult 0 =
          μ.mult 0 - 1 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq := by
        rw [jump_mult_zero, migrate_totalMultExp]
        have hm0 : (migrate hm μ).mult 0 = μ.mult 0 - 1 := by
          calc
            (migrate hm μ).mult 0 = (migrate hm μ).mult μ.maxExp := by rw [h0]
            _ = μ.mult μ.maxExp - 1 := migrate_mult_maxExp hm μ
            _ = μ.mult 0 - 1 := by rw [h0]
        rw [hm0]
      rw [hL, hR]
      omega
    · have hlt : 0 < μ.maxExp := Nat.pos_of_ne_zero h0
      have hlt' : 0 < (jump hm hq μ).maxExp := by rwa [jump_maxExp]
      rw [migrate_mult_lt hm _ hlt', jump_mult_zero, jump_mult_zero, migrate_totalMultExp,
        migrate_mult_lt hm μ hlt]
  · rw [jump_mult_ne_zero hm hq _ hi, migrate_mult, jump_maxExp, migrate_mult]
    by_cases h1 : i = μ.maxExp + 1
    · simp [h1]
    · by_cases h2 : i = μ.maxExp
      · simp [h2, jump_mult_ne_zero hm hq μ (h2 ▸ hi)]
      · simp [h1, h2, jump_mult_ne_zero hm hq μ hi]

/-- Size of `R(M(μ))`:
`q * μ.size + q * m ^ (μ.maxExp + 1) - q * m ^ μ.maxExp`. -/
theorem raise_migrate_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq (migrate hm μ)).size =
      q * μ.size + q * m ^ (μ.maxExp + 1) - q * m ^ μ.maxExp := by
  rw [raise_size]
  exact Nat.eq_sub_of_add_eq (by
    calc
      q * (migrate hm μ).size + q * m ^ μ.maxExp
          = q * ((migrate hm μ).size + m ^ μ.maxExp) := by ring
      _ = q * (μ.size + m ^ (μ.maxExp + 1)) := by rw [migrate_size_add hm μ]
      _ = q * μ.size + q * m ^ (μ.maxExp + 1) := by ring)

/-- Size of `M(R(μ))`:
`q * μ.size + m ^ (μ.maxExp + 1) - m ^ μ.maxExp`. -/
theorem migrate_raise_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (migrate hm (raise hm hq μ)).size =
      q * μ.size + m ^ (μ.maxExp + 1) - m ^ μ.maxExp := by
  rw [migrate_size, raise_size, raise_maxExp]

/-- `R` and `M` do not commute on any conjugate `(m, q)`-ary partition when `m, q ≥ 2`. -/
theorem raise_migrate_ne_migrate_raise {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    raise hm hq (migrate hm μ) ≠ migrate hm (raise hm hq μ) := by
  intro heq
  have hsz := congrArg size heq
  rw [raise_size] at hsz
  have h1 := migrate_size_add hm μ
  have h2 := migrate_size_add hm (raise hm hq μ)
  rw [raise_size, raise_maxExp] at h2
  have hpow : m ^ μ.maxExp < m ^ (μ.maxExp + 1) :=
    Nat.pow_lt_pow_right (by omega : 1 < m) (Nat.lt_succ_self _)
  nlinarith

/-- Size relation `(J λ).size + q ^ λ.totalMultExp = λ.size + q ^ (λ.totalMultExp + 1)`. -/
theorem jump_size_add {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).size + q ^ μ.totalMultExp hq = μ.size + q ^ (μ.totalMultExp hq + 1) := by
  rw [jump_size]
  have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
  omega

/-- Size of `S(J(μ))`:
`m * μ.size + m * q ^ (μ.totalMultExp hq + 1) - m * q ^ μ.totalMultExp hq`. -/
theorem shift_jump_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (shift hm (jump hm hq μ)).size =
      m * μ.size + m * q ^ (μ.totalMultExp hq + 1) - m * q ^ μ.totalMultExp hq := by
  rw [shift_size]
  exact Nat.eq_sub_of_add_eq (by
    calc
      m * (jump hm hq μ).size + m * q ^ μ.totalMultExp hq
          = m * ((jump hm hq μ).size + q ^ μ.totalMultExp hq) := by ring
      _ = m * (μ.size + q ^ (μ.totalMultExp hq + 1)) := by rw [jump_size_add hm hq μ]
      _ = m * μ.size + m * q ^ (μ.totalMultExp hq + 1) := by ring)

/-- Size of `J(S(μ))`:
`m * μ.size + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq`. -/
theorem jump_shift_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq (shift hm μ)).size =
      m * μ.size + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq := by
  rw [jump_size, shift_size, shift_totalMultExp]

/-- `S` and `J` do not commute on any conjugate `(m, q)`-ary partition when `m, q ≥ 2`. -/
theorem shift_jump_ne_jump_shift {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    shift hm (jump hm hq μ) ≠ jump hm hq (shift hm μ) := by
  intro heq
  have hsz := congrArg size heq
  rw [shift_size] at hsz
  have h1 := jump_size_add hm hq μ
  have h2 := jump_size_add hm hq (shift hm μ)
  rw [shift_size, shift_totalMultExp] at h2
  have hpow : q ^ μ.totalMultExp hq < q ^ (μ.totalMultExp hq + 1) :=
    Nat.pow_lt_pow_right (by omega : 1 < q) (Nat.lt_succ_self _)
  nlinarith

end RemarkAndDuality

end Papers.arxiv_2609_08799.ConjAryPartition
