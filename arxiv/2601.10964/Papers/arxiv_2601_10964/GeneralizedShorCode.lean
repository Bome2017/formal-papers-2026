module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. C. Papadopoulos, Ramin
   Ayanzadeh, "Stabilizer Code-Generic Universal Fault-Tolerant Quantum Computation",
   arXiv:2601.10964, https://arxiv.org/abs/2601.10964. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import Papers.arxiv_2601_10964.EncodedQubit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Shor Code (`GSC`) and Its Hadamard Dual (`GSCH`)

This module formalizes the Generalized Shor Code `GSC_{a, b}` (Bacon–Casaccino 2006) and its
Hadamard dual `GSCH_{a, b}` on `a` subregisters of `b` qubits (`Fin a × Fin b`) as used in
Papadopoulos and Ayanzadeh (`arXiv:2601.10964`, `main.tex:83-84, 91-92, 150, 157-178`).

## Main definitions

* `Papers.arxiv_2601_10964.gscCSS`: the CSS parity-check presentation of `GSC_{a, b}` with
  inner `Z`-repetition checks `Z_{i, j} Z_{i, j+1}` and outer `X`-parity checks
  `X_i^{⊗ b} X_{i+1}^{⊗ b}`.
* `Papers.arxiv_2601_10964.gscCode`: the stabilizer code `(gscCSS a b).toStabilizerCode`.
* `Papers.arxiv_2601_10964.subregisterX`, `Papers.arxiv_2601_10964.subregisterZSingle`,
  `Papers.arxiv_2601_10964.subregisterZAll`, `Papers.arxiv_2601_10964.gscLogZ`,
  `Papers.arxiv_2601_10964.gscLogX`: subregister observables and logical Pauli operators.
* `Papers.arxiv_2601_10964.gscEncoded`, `Papers.arxiv_2601_10964.gschEncoded`: canonical
  `EncodedQubit (Fin a × Fin b)` realizations of `GSC_{a, b}` and its Hadamard dual `GSCH_{a, b}`.

## Main results

* `Papers.arxiv_2601_10964.numLogicalQubits_gscCode`: `GSC_{a, b}` encodes `k = 1` logical
  qubit for all `0 < a` and `0 < b`.
* `Papers.arxiv_2601_10964.distX_gscCSS`, `Papers.arxiv_2601_10964.distZ_gscCSS`,
  `Papers.arxiv_2601_10964.minDist_gscCode`: `distX = a`, `distZ = b`, and
  `minDist = min a b` (giving distance `3` for `GSC_{3, 5}` and distance `5` for `GSC_{5, 5}`,
  `main.tex:164`).
* `Papers.arxiv_2601_10964.gschKet0_ofLp`, `Papers.arxiv_2601_10964.gschKet1_ofLp`:
  computational-basis amplitudes of `|0_L⟩_{GSCH}` and `|1_L⟩_{GSCH}` supported on even- and
  odd-parity block-constant configurations.
* `Papers.arxiv_2601_10964.subregisterZAll_mul_single_mem_stabilizer`: for odd `b`, the
  full-subregister `Z`-observable and single-qubit `Z`-observable differ by an element of the
  stabilizer group (`main.tex:176-178`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10964

open Complex Finset Matrix Submodule
open InformationTheory.Coding
open Cslib.Quantum
open scoped BigOperators

/-! ### 1. CSS parity-check matrices and stabilizer subspace characterization -/

section CSSDefinition

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

private lemma zmod2_eq_iff_add_eq_zero (x y : ZMod 2) : x = y ↔ x + y = 0 := by
  revert x y; decide

/-- Binary `X`-parity-check matrix of `GSC_{a, b}`: row `i : Fin (a - 1)` has `1`s on
subregisters `i` and `i + 1`. -/
def gscHX (a b : ℕ) : Matrix (Fin (a - 1)) (Fin a × Fin b) (ZMod 2) :=
  Matrix.of fun i p ↦ if p.1.val = i.val ∨ p.1.val = i.val + 1 then 1 else 0

/-- Binary `Z`-parity-check matrix of `GSC_{a, b}`: row `(i, j) : Fin a × Fin (b - 1)` has `1`s
at qubits `(i, j)` and `(i, j + 1)` inside subregister `i`. -/
def gscHZ (a b : ℕ) : Matrix (Fin a × Fin (b - 1)) (Fin a × Fin b) (ZMod 2) :=
  Matrix.of fun ij p ↦
    if p.1 = ij.1 ∧ (p.2.val = ij.2.val ∨ p.2.val = ij.2.val + 1) then 1 else 0

/-- CSS code presentation of the Generalized Shor Code `GSC_{a, b}` on `Fin a × Fin b`. -/
def gscCSS (a b : ℕ) : CSSCode (Fin (a - 1)) (Fin a × Fin (b - 1)) (Fin a × Fin b) where
  hX := gscHX a b
  hZ := gscHZ a b
  orth := by
    ext i ⟨i', j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, gscHX, gscHZ,
      Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · have hj0 : j.val < b := lt_of_lt_of_le j.isLt (Nat.sub_le b 1)
      have hj1 : j.val + 1 < b := by omega
      let r0 : Fin b := ⟨j.val, hj0⟩
      let r1 : Fin b := ⟨j.val + 1, hj1⟩
      have hrne : r0 ≠ r1 := fun h ↦ by
        have := congrArg Fin.val h; simp [r0, r1] at this
      have hpair : (∑ r : Fin b,
          (if i'.val = i.val ∨ i'.val = i.val + 1 then (1 : ZMod 2) else 0) *
            if i' = i' ∧ (r.val = j.val ∨ r.val = j.val + 1) then 1 else 0) =
          ∑ r ∈ ({r0, r1} : Finset (Fin b)),
            (if i'.val = i.val ∨ i'.val = i.val + 1 then (1 : ZMod 2) else 0) *
              if i' = i' ∧ (r.val = j.val ∨ r.val = j.val + 1) then 1 else 0 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : r.val ≠ j.val := fun h ↦ hr.1 (Fin.ext h)
        have h2 : r.val ≠ j.val + 1 := fun h ↦ hr.2 (Fin.ext h)
        simp [h1, h2]
      rw [hpair, Finset.sum_pair hrne]
      simp [r0, r1, zmod2_add_self]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (mem_univ i')).elim

/-- The Generalized Shor Code `GSC_{a, b}` as a `StabilizerCode (Fin a × Fin b)`. -/
def gscCode (a b : ℕ) : StabilizerCode (Fin a × Fin b) :=
  (gscCSS a b).toStabilizerCode

theorem mem_stabilizer_gscCode_iff {a b : ℕ} {P : PauliOp (Fin a × Fin b)} :
    P ∈ (gscCode a b).stabilizer ↔
      P.phase = 0 ∧ P.xVec ∈ (gscHX a b).generatedBy ∧ P.zVec ∈ (gscHZ a b).generatedBy := by
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff]
  rfl

private lemma gscHZ_row_sum {a b : ℕ} (i' : Fin a) (j : Fin (b - 1)) (k : Fin a) :
    (∑ r : Fin b, gscHZ a b (i', j) (k, r)) = 0 := by
  by_cases hk : k = i'
  · subst hk
    have hj0 : j.val < b := lt_of_lt_of_le j.isLt (Nat.sub_le b 1)
    have hj1 : j.val + 1 < b := by omega
    let r0 : Fin b := ⟨j.val, hj0⟩
    let r1 : Fin b := ⟨j.val + 1, hj1⟩
    have hrne : r0 ≠ r1 := fun h ↦ by
      have := congrArg Fin.val h; simp [r0, r1] at this
    have hpair : (∑ r : Fin b, gscHZ a b (k, j) (k, r)) =
        ∑ r ∈ ({r0, r1} : Finset (Fin b)), gscHZ a b (k, j) (k, r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have h1 : r.val ≠ j.val := fun h ↦ hr.1 (Fin.ext h)
      have h2 : r.val ≠ j.val + 1 := fun h ↦ hr.2 (Fin.ext h)
      simp [gscHZ, h1, h2]
    rw [hpair, Finset.sum_pair hrne]
    simp [gscHZ, r0, r1, zmod2_add_self]
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [gscHZ, hk]

/-- Exact characterization of the `Z`-stabilizer row space of `GSC_{a, b}`: vectors whose sum on
every subregister `i` vanishes in `ZMod 2`. -/
theorem mem_generatedBy_gscHZ_iff {a b : ℕ} {v : Fin a × Fin b → ZMod 2} :
    v ∈ (gscHZ a b).generatedBy ↔ ∀ i : Fin a, (∑ r : Fin b, v (i, r)) = 0 := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨c, rfl⟩ i
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, gscHZ_row_sum, mul_zero]
  · intro hv
    let c : Fin a × Fin (b - 1) → ZMod 2 := fun ⟨i, j⟩ ↦
      ∑ r : Fin b with r.val ≤ j.val, v (i, r)
    refine ⟨c, funext fun ⟨i, r⟩ ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · by_cases hr0 : r.val = 0
      · by_cases hb1 : b = 1
        · subst hb1
          have hv0 : v (i, r) = 0 := by
            have := hv i
            rw [Finset.sum_eq_single r] at this
            · exact this
            · intro s _ hs; exact (hs (Subsingleton.elim _ _)).elim
            · intro h; exact (h (mem_univ r)).elim
          simp [hv0]
        · have hlt : 0 < b - 1 := by omega
          let j0 : Fin (b - 1) := ⟨0, hlt⟩
          rw [Finset.sum_eq_single j0]
          · simp only [gscHZ, Matrix.of_apply, true_and, j0, hr0, true_or, ↓reduceIte, mul_one, c]
            rw [Finset.sum_eq_single r]
            · intro s hs hne
              rw [Finset.mem_filter] at hs
              exact (hne (Fin.ext (by omega))).elim
            · intro h; exact (h (Finset.mem_filter.mpr ⟨mem_univ r, by omega⟩)).elim
          · intro j _ hj
            have hjpos : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [gscHZ, hr0, hjpos.symm]
          · intro h; exact (h (mem_univ j0)).elim
      · by_cases hrlast : r.val + 1 = b
        · have hlt : r.val - 1 < b - 1 := by omega
          let jprev : Fin (b - 1) := ⟨r.val - 1, hlt⟩
          rw [Finset.sum_eq_single jprev]
          · have heq : r.val = jprev.val + 1 := by simp [jprev]; omega
            simp only [gscHZ, Matrix.of_apply, true_and, heq, or_true, ↓reduceIte, mul_one, c]
            have hcompl : (Finset.univ.filter fun s : Fin b ↦ s.val ≤ jprev.val) =
                Finset.univ.erase r := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
                jprev]
              constructor
              · intro h hs; subst hs; omega
              · intro hs; have hne : s.val ≠ r.val := fun h ↦ hs (Fin.ext h); omega
            rw [hcompl]
            have htot := Finset.add_sum_erase Finset.univ (fun s : Fin b ↦ v (i, s)) (mem_univ r)
            rw [hv i] at htot
            exact (zmod2_eq_iff_add_eq_zero _ _).mpr (by rw [add_comm, htot])
          · intro j _ hj
            have hne : j.val ≠ r.val - 1 := fun h ↦ hj (Fin.ext h)
            have h1 : r.val ≠ j.val := by omega
            have h2 : r.val ≠ j.val + 1 := by omega
            simp [gscHZ, h1, h2]
          · intro h; exact (h (mem_univ jprev)).elim
        · have hlt1 : r.val - 1 < b - 1 := by omega
          have hlt2 : r.val < b - 1 := by omega
          let jprev : Fin (b - 1) := ⟨r.val - 1, hlt1⟩
          let jcur : Fin (b - 1) := ⟨r.val, hlt2⟩
          have hjne : jprev ≠ jcur := fun h ↦ by
            have := congrArg Fin.val h; simp [jprev, jcur] at this; omega
          have hpair : (∑ j : Fin (b - 1), c (i, j) * gscHZ a b (i, j) (i, r)) =
              ∑ j ∈ ({jprev, jcur} : Finset (Fin (b - 1))), c (i, j) * gscHZ a b (i, j) (i, r) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h1 : r.val ≠ j.val := fun h ↦ hj.2 (Fin.ext h.symm)
            have h2 : r.val ≠ j.val + 1 := fun h ↦ hj.1 (Fin.ext (by simp [jprev]; omega))
            simp [gscHZ, h1, h2]
          rw [hpair, Finset.sum_pair hjne]
          have hval1 : gscHZ a b (i, jprev) (i, r) = 1 := by
            have : r.val = jprev.val + 1 := by simp [jprev]; omega
            simp [gscHZ, this]
          have hval2 : gscHZ a b (i, jcur) (i, r) = 1 := by simp [gscHZ, jcur]
          rw [hval1, hval2, mul_one, mul_one]
          have hsplit : (Finset.univ.filter fun s : Fin b ↦ s.val ≤ jcur.val) =
              insert r (Finset.univ.filter fun s : Fin b ↦ s.val ≤ jprev.val) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jcur, jprev]
            constructor
            · intro h
              by_cases hsr : s = r
              · exact .inl hsr
              · right; have hne : s.val ≠ r.val := fun h' ↦ hsr (Fin.ext h'); omega
            · rintro (rfl | h) <;> omega
          have hnotmem : r ∉ Finset.univ.filter (fun s : Fin b ↦ s.val ≤ jprev.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, jprev]; omega
          simp only [c, hsplit, Finset.sum_insert hnotmem]
          rw [← add_assoc, add_comm (∑ s ∈ _, v (i, s)) (v (i, r)), add_assoc, zmod2_add_self,
            add_zero]
    · intro k _ hk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [gscHZ, Ne.symm hk]
    · intro h; exact (h (mem_univ i)).elim

/-- Exact characterization of the `X`-stabilizer row space of `GSC_{a, b}`: block-constant vectors
whose sum over subregisters vanishes in `ZMod 2`. -/
theorem mem_generatedBy_gscHX_iff {a b : ℕ} (hb : 0 < b) {v : Fin a × Fin b → ZMod 2} :
    v ∈ (gscHX a b).generatedBy ↔
      (∀ i r₁ r₂, v (i, r₁) = v (i, r₂)) ∧ (∑ i : Fin a, v (i, ⟨0, hb⟩)) = 0 := by
  rw [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i r₁ r₂ ↦ ?_, ?_⟩
    · simp only [Matrix.vecMul, dotProduct, gscHX, Matrix.of_apply]
    · simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      have hi0 : i.val < a := lt_of_lt_of_le i.isLt (Nat.sub_le a 1)
      have hi1 : i.val + 1 < a := by omega
      let k0 : Fin a := ⟨i.val, hi0⟩
      let k1 : Fin a := ⟨i.val + 1, hi1⟩
      have hkne : k0 ≠ k1 := fun h ↦ by
        have := congrArg Fin.val h; simp [k0, k1] at this
      have hpair : (∑ k : Fin a, gscHX a b i (k, ⟨0, hb⟩)) =
          ∑ k ∈ ({k0, k1} : Finset (Fin a)), gscHX a b i (k, ⟨0, hb⟩) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ i.val := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ i.val + 1 := fun h ↦ hk.2 (Fin.ext h)
        simp [gscHX, h1, h2]
      rw [hpair, Finset.sum_pair hkne]
      simp [gscHX, k0, k1, zmod2_add_self]
  · rintro ⟨hconst, hsum⟩
    let c : Fin (a - 1) → ZMod 2 := fun j ↦
      ∑ k : Fin a with k.val ≤ j.val, v (k, ⟨0, hb⟩)
    refine ⟨c, funext fun ⟨i, r⟩ ↦ ?_⟩
    rw [hconst i r ⟨0, hb⟩]
    simp only [Matrix.vecMul, dotProduct]
    by_cases hi0 : i.val = 0
    · by_cases ha1 : a = 1
      · subst ha1
        have hv0 : v (i, ⟨0, hb⟩) = 0 := by
          rw [Finset.sum_eq_single i] at hsum
          · exact hsum
          · intro k _ hk; exact (hk (Subsingleton.elim _ _)).elim
          · intro h; exact (h (mem_univ i)).elim
        simp [hv0]
      · have hlt : 0 < a - 1 := by omega
        let j0 : Fin (a - 1) := ⟨0, hlt⟩
        rw [Finset.sum_eq_single j0]
        · simp only [gscHX, Matrix.of_apply, j0, hi0, true_or, ↓reduceIte, mul_one, c]
          rw [Finset.sum_eq_single i]
          · intro k hk hne
            rw [Finset.mem_filter] at hk
            exact (hne (Fin.ext (by omega))).elim
          · intro h; exact (h (Finset.mem_filter.mpr ⟨mem_univ i, by omega⟩)).elim
        · intro j _ hj
          have hjpos : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [gscHX, hi0, hjpos.symm]
        · intro h; exact (h (mem_univ j0)).elim
    · by_cases hilast : i.val + 1 = a
      · have hlt : i.val - 1 < a - 1 := by omega
        let jprev : Fin (a - 1) := ⟨i.val - 1, hlt⟩
        rw [Finset.sum_eq_single jprev]
        · have heq : i.val = jprev.val + 1 := by simp [jprev]; omega
          simp only [gscHX, Matrix.of_apply, heq, or_true, ↓reduceIte, mul_one, c]
          have hcompl : (Finset.univ.filter fun k : Fin a ↦ k.val ≤ jprev.val) =
              Finset.univ.erase i := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
              jprev]
            constructor
            · intro h hk; subst hk; omega
            · intro hk; have hne : k.val ≠ i.val := fun h ↦ hk (Fin.ext h); omega
          rw [hcompl]
          have htot :=
            Finset.add_sum_erase Finset.univ (fun k : Fin a ↦ v (k, ⟨0, hb⟩)) (mem_univ i)
          rw [hsum] at htot
          exact (zmod2_eq_iff_add_eq_zero _ _).mpr (by rw [add_comm, htot])
        · intro j _ hj
          have hne : j.val ≠ i.val - 1 := fun h ↦ hj (Fin.ext h)
          have h1 : i.val ≠ j.val := by omega
          have h2 : i.val ≠ j.val + 1 := by omega
          simp [gscHX, h1, h2]
        · intro h; exact (h (mem_univ jprev)).elim
      · have hlt1 : i.val - 1 < a - 1 := by omega
        have hlt2 : i.val < a - 1 := by omega
        let jprev : Fin (a - 1) := ⟨i.val - 1, hlt1⟩
        let jcur : Fin (a - 1) := ⟨i.val, hlt2⟩
        have hjne : jprev ≠ jcur := fun h ↦ by
          have := congrArg Fin.val h; simp [jprev, jcur] at this; omega
        have hpair : (∑ j : Fin (a - 1), c j * gscHX a b j (i, r)) =
            ∑ j ∈ ({jprev, jcur} : Finset (Fin (a - 1))), c j * gscHX a b j (i, r) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h1 : i.val ≠ j.val := fun h ↦ hj.2 (Fin.ext h.symm)
          have h2 : i.val ≠ j.val + 1 := fun h ↦ hj.1 (Fin.ext (by simp [jprev]; omega))
          simp [gscHX, h1, h2]
        rw [hpair, Finset.sum_pair hjne]
        have hval1 : gscHX a b jprev (i, r) = 1 := by
          have : i.val = jprev.val + 1 := by simp [jprev]; omega
          simp [gscHX, this]
        have hval2 : gscHX a b jcur (i, r) = 1 := by simp [gscHX, jcur]
        rw [hval1, hval2, mul_one, mul_one]
        have hsplit : (Finset.univ.filter fun k : Fin a ↦ k.val ≤ jcur.val) =
            insert i (Finset.univ.filter fun k : Fin a ↦ k.val ≤ jprev.val) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jcur, jprev]
          constructor
          · intro h
            by_cases hki : k = i
            · exact .inl hki
            · right; have hne : k.val ≠ i.val := fun h' ↦ hki (Fin.ext h'); omega
          · rintro (rfl | h) <;> omega
        have hnotmem : i ∉ Finset.univ.filter (fun k : Fin a ↦ k.val ≤ jprev.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, jprev]; omega
        simp only [c, hsplit, Finset.sum_insert hnotmem]
        rw [← add_assoc, add_comm (∑ k ∈ _, v (k, ⟨0, hb⟩)) (v (i, ⟨0, hb⟩)), add_assoc,
          zmod2_add_self, add_zero]

/-- Rank of `gscHZ a b` equals `a * (b - 1)` when `0 < b`. -/
theorem rank_gscHZ {a b : ℕ} (hb : 0 < b) : (gscHZ a b).rank = a * (b - 1) := by
  rw [← Matrix.finrank_generatedBy]
  let f : (Fin a × Fin b → ZMod 2) →ₗ[ZMod 2] (Fin a → ZMod 2) :=
    { toFun := fun v i ↦ ∑ r : Fin b, v (i, r)
      map_add' := fun u v ↦ funext fun i ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun i ↦ by simp [Finset.mul_sum] }
  have hker : LinearMap.ker f = (gscHZ a b).generatedBy := by
    ext v
    rw [LinearMap.mem_ker, mem_generatedBy_gscHZ_iff]
    exact funext_iff
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun p ↦ if p.2 = ⟨0, hb⟩ then y p.1 else 0, funext fun i ↦ ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
    · simp
    · intro r _ hr; simp [hr]
    · intro h; exact (h (mem_univ _)).elim
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hrange, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    at hrn
  have hmul : a * b = a + a * (b - 1) := by
    cases b with
    | zero => omega
    | succ b' => simp [Nat.mul_succ, Nat.add_comm]
  omega

/-- Rank of `gscHX a b` equals `a - 1` when `0 < a` and `0 < b`. -/
theorem rank_gscHX {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (gscHX a b).rank = a - 1 := by
  rw [← Matrix.finrank_generatedBy]
  let f : (Fin a → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ ∑ i : Fin a, u i
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.mul_sum] }
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨fun i ↦ if i = ⟨0, ha⟩ then y else 0, ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact (h (mem_univ _)).elim
  let e : (gscHX a b).generatedBy ≃ₗ[ZMod 2] LinearMap.ker f :=
    { toFun := fun v ↦ ⟨fun i ↦ v.1 (i, ⟨0, hb⟩),
        ((mem_generatedBy_gscHX_iff hb).mp v.2).2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨fun p ↦ u.1 p.1,
        (mem_generatedBy_gscHX_iff hb).mpr ⟨fun _ _ _ ↦ rfl, u.2⟩⟩
      left_inv := fun v ↦ Subtype.ext (funext fun ⟨i, r⟩ ↦
        (((mem_generatedBy_gscHX_iff hb).mp v.2).1 i r ⟨0, hb⟩).symm)
      right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  rw [e.finrank_eq]
  omega

/-- `GSC_{a, b}` encodes exactly `1` logical qubit for all `a, b ≥ 1`. -/
theorem numLogicalQubits_gscCode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (gscCode a b).numLogicalQubits = 1 := by
  rw [gscCode, CSSCode.numLogicalQubits_toStabilizerCode]
  change Fintype.card (Fin a × Fin b) - (gscHX a b).rank - (gscHZ a b).rank = 1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, rank_gscHX ha hb, rank_gscHZ hb]
  cases b with
  | zero => omega
  | succ b' => simp [Nat.mul_succ]; omega

/-- Kernel of `gscHZ a b`: vectors constant on every subregister `i`. -/
theorem mulVec_gscHZ_eq_zero_iff {a b : ℕ} {x : Fin a × Fin b → ZMod 2} :
    gscHZ a b *ᵥ x = 0 ↔ ∀ i r₁ r₂, x (i, r₁) = x (i, r₂) := by
  constructor
  · intro hx i r₁ r₂
    have hadj : ∀ k : ℕ, (hk : k + 1 < b) →
        x (i, ⟨k, by omega⟩) = x (i, ⟨k + 1, hk⟩) := by
      intro k hk
      have hrow := congrFun hx (i, ⟨k, by omega⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at hrow
      rw [Finset.sum_eq_single i] at hrow
      · let r0 : Fin b := ⟨k, by omega⟩
        let r1 : Fin b := ⟨k + 1, hk⟩
        have hrne : r0 ≠ r1 := fun h ↦ by
          have := congrArg Fin.val h; simp [r0, r1] at this
        have hpair : (∑ r : Fin b, gscHZ a b (i, ⟨k, by omega⟩) (i, r) * x (i, r)) =
            ∑ r ∈ ({r0, r1} : Finset (Fin b)),
              gscHZ a b (i, ⟨k, by omega⟩) (i, r) * x (i, r) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : r.val ≠ k := fun h ↦ hr.1 (Fin.ext h)
          have h2 : r.val ≠ k + 1 := fun h ↦ hr.2 (Fin.ext h)
          simp [gscHZ, h1, h2]
        rw [hpair, Finset.sum_pair hrne] at hrow
        simp only [gscHZ, Matrix.of_apply, r0, r1, true_and, true_or, or_true, ↓reduceIte,
          one_mul] at hrow
        exact (zmod2_eq_iff_add_eq_zero _ _).mpr hrow
      · intro k' _ hk'; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [gscHZ, hk']
      · intro h; exact (h (mem_univ i)).elim
    have hconst0 : ∀ n : ℕ, (hn : n < b) → x (i, ⟨n, hn⟩) = x (i, ⟨0, by omega⟩) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← hadj k hk, ih (by omega)]
    rw [hconst0 r₁.val r₁.isLt, hconst0 r₂.val r₂.isLt]
  · intro hconst
    ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · have hj0 : j.val < b := lt_of_lt_of_le j.isLt (Nat.sub_le b 1)
      have hj1 : j.val + 1 < b := by omega
      let r0 : Fin b := ⟨j.val, hj0⟩
      let r1 : Fin b := ⟨j.val + 1, hj1⟩
      have hrne : r0 ≠ r1 := fun h ↦ by
        have := congrArg Fin.val h; simp [r0, r1] at this
      have hpair : (∑ r : Fin b, gscHZ a b (i, j) (i, r) * x (i, r)) =
          ∑ r ∈ ({r0, r1} : Finset (Fin b)), gscHZ a b (i, j) (i, r) * x (i, r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h1 : r.val ≠ j.val := fun h ↦ hr.1 (Fin.ext h)
        have h2 : r.val ≠ j.val + 1 := fun h ↦ hr.2 (Fin.ext h)
        simp [gscHZ, h1, h2]
      rw [hpair, Finset.sum_pair hrne]
      simp only [gscHZ, Matrix.of_apply, r0, r1, true_and, true_or, or_true, ↓reduceIte, one_mul]
      rw [hconst i r0 r1, zmod2_add_self]
    · intro k _ hk; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [gscHZ, hk]
    · intro h; exact (h (mem_univ i)).elim

/-- Kernel of `gscHX a b`: vectors whose subregister parities are all equal. -/
theorem mulVec_gscHX_eq_zero_iff {a b : ℕ} {z : Fin a × Fin b → ZMod 2} :
    gscHX a b *ᵥ z = 0 ↔ ∀ i₁ i₂ : Fin a, (∑ r : Fin b, z (i₁, r)) = ∑ r : Fin b, z (i₂, r) := by
  constructor
  · intro hz i₁ i₂
    have hadj : ∀ k : ℕ, (hk : k + 1 < a) →
        (∑ r : Fin b, z (⟨k, by omega⟩, r)) = ∑ r : Fin b, z (⟨k + 1, hk⟩, r) := by
      intro k hk
      have hrow := congrFun hz ⟨k, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type] at hrow
      let k0 : Fin a := ⟨k, by omega⟩
      let k1 : Fin a := ⟨k + 1, hk⟩
      have hkne : k0 ≠ k1 := fun h ↦ by
        have := congrArg Fin.val h; simp [k0, k1] at this
      have hpair : (∑ i : Fin a, ∑ r : Fin b, gscHX a b ⟨k, by omega⟩ (i, r) * z (i, r)) =
          ∑ i ∈ ({k0, k1} : Finset (Fin a)),
            ∑ r : Fin b, gscHX a b ⟨k, by omega⟩ (i, r) * z (i, r) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h1 : i.val ≠ k := fun h ↦ hi.1 (Fin.ext h)
        have h2 : i.val ≠ k + 1 := fun h ↦ hi.2 (Fin.ext h)
        refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [gscHX, h1, h2]
      rw [hpair, Finset.sum_pair hkne] at hrow
      simp only [gscHX, Matrix.of_apply, k0, k1, true_or, or_true, ↓reduceIte, one_mul] at hrow
      exact (zmod2_eq_iff_add_eq_zero _ _).mpr hrow
    have hconst0 : ∀ n : ℕ, (hn : n < a) →
        (∑ r : Fin b, z (⟨n, hn⟩, r)) = ∑ r : Fin b, z (⟨0, by omega⟩, r) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [← hadj k hk, ih (by omega)]
    rw [hconst0 i₁.val i₁.isLt, hconst0 i₂.val i₂.isLt]
  · intro heq
    ext j
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type]
    have hj0 : j.val < a := lt_of_lt_of_le j.isLt (Nat.sub_le a 1)
    have hj1 : j.val + 1 < a := by omega
    let k0 : Fin a := ⟨j.val, hj0⟩
    let k1 : Fin a := ⟨j.val + 1, hj1⟩
    have hkne : k0 ≠ k1 := fun h ↦ by
      have := congrArg Fin.val h; simp [k0, k1] at this
    have hpair : (∑ i : Fin a, ∑ r : Fin b, gscHX a b j (i, r) * z (i, r)) =
        ∑ i ∈ ({k0, k1} : Finset (Fin a)), ∑ r : Fin b, gscHX a b j (i, r) * z (i, r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.val ≠ j.val := fun h ↦ hi.1 (Fin.ext h)
      have h2 : i.val ≠ j.val + 1 := fun h ↦ hi.2 (Fin.ext h)
      refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [gscHX, h1, h2]
    rw [hpair, Finset.sum_pair hkne]
    simp only [gscHX, Matrix.of_apply, k0, k1, true_or, or_true, ↓reduceIte, one_mul]
    rw [heq k0 k1, zmod2_add_self]

/-- The `X`-direction coset distance of `GSC_{a, b}` equals `a`. -/
theorem distX_gscCSS {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (gscCSS a b).distX = a := by
  rw [CSSCode.distX_def]
  refine le_antisymm ?_ ?_
  · let z₀ : Fin a × Fin b → ZMod 2 := fun p ↦ if p.2 = ⟨0, hb⟩ then 1 else 0
    have hz₀_ker : (gscCSS a b).hX *ᵥ z₀ = 0 := by
      change gscHX a b *ᵥ z₀ = 0
      rw [mulVec_gscHX_eq_zero_iff]
      intro i₁ i₂
      simp [z₀]
    have hz₀_not : z₀ ∉ (gscCSS a b).hZ.generatedBy := by
      change z₀ ∉ (gscHZ a b).generatedBy
      rw [mem_generatedBy_gscHZ_iff]
      intro h
      have h0 := h ⟨0, ha⟩
      simp [z₀] at h0
    have hz₀_wt : hammingNorm z₀ = a := by
      rw [hammingNorm]
      have hfilt : (Finset.univ.filter fun p : Fin a × Fin b ↦ z₀ p ≠ 0) =
          Finset.univ.image (fun i : Fin a ↦ (i, (⟨0, hb⟩ : Fin b))) := by
        ext ⟨i, r⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          exists_eq_left, z₀]
        by_cases hr : r = ⟨0, hb⟩ <;> simp [hr, eq_comm]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    exact Nat.sInf_le ⟨z₀, hz₀_ker, hz₀_not, hz₀_wt⟩
  · have hne : {w : ℕ | ∃ z, (gscCSS a b).hX *ᵥ z = 0 ∧
        z ∉ (gscCSS a b).hZ.generatedBy ∧ hammingNorm z = w}.Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := (gscCSS a b).exists_mem_ker_HX_notMem_generatedBy_HZ
        (by rw [← gscCode, numLogicalQubits_gscCode ha hb]; decide)
      exact ⟨hammingNorm z, z, hz1, hz2, rfl⟩
    refine le_csInf hne ?_
    rintro w ⟨z, hz_ker, hz_not, rfl⟩
    change gscHX a b *ᵥ z = 0 at hz_ker
    change z ∉ (gscHZ a b).generatedBy at hz_not
    rw [mulVec_gscHX_eq_zero_iff] at hz_ker
    rw [mem_generatedBy_gscHZ_iff] at hz_not
    push Not at hz_not
    obtain ⟨i₀, hi₀⟩ := hz_not
    have hall : ∀ i : Fin a, ∃ r : Fin b, z (i, r) ≠ 0 := by
      intro i
      have hnz : (∑ r : Fin b, z (i, r)) ≠ 0 := by rw [hz_ker i i₀]; exact hi₀
      by_contra hall0
      push Not at hall0
      exact hnz (Finset.sum_eq_zero fun r _ ↦ hall0 r)
    choose rOf hrOf using hall
    have hsub : Finset.univ.image (fun i : Fin a ↦ (i, rOf i)) ⊆
        Finset.univ.filter (fun p : Fin a × Fin b ↦ z p ≠ 0) := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨mem_univ _, hrOf i⟩
    calc a = (Finset.univ : Finset (Fin a)).card := by simp
      _ = (Finset.univ.image (fun i : Fin a ↦ (i, rOf i))).card :=
          (Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)).symm
      _ ≤ (Finset.univ.filter (fun p : Fin a × Fin b ↦ z p ≠ 0)).card := Finset.card_le_card hsub
      _ = hammingNorm z := rfl

/-- The `Z`-direction coset distance of `GSC_{a, b}` equals `b`. -/
theorem distZ_gscCSS {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (gscCSS a b).distZ = b := by
  rw [CSSCode.distZ_def]
  refine le_antisymm ?_ ?_
  · let x₀ : Fin a × Fin b → ZMod 2 := fun p ↦ if p.1 = ⟨0, ha⟩ then 1 else 0
    have hx₀_ker : (gscCSS a b).hZ *ᵥ x₀ = 0 := by
      change gscHZ a b *ᵥ x₀ = 0
      rw [mulVec_gscHZ_eq_zero_iff]
      intro i r₁ r₂; rfl
    have hx₀_not : x₀ ∉ (gscCSS a b).hX.generatedBy := by
      change x₀ ∉ (gscHX a b).generatedBy
      rw [mem_generatedBy_gscHX_iff hb]
      rintro ⟨_, hsum⟩
      simp [x₀] at hsum
    have hx₀_wt : hammingNorm x₀ = b := by
      rw [hammingNorm]
      have hfilt : (Finset.univ.filter fun p : Fin a × Fin b ↦ x₀ p ≠ 0) =
          Finset.univ.image (fun r : Fin b ↦ ((⟨0, ha⟩ : Fin a), r)) := by
        ext ⟨i, r⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq,
          exists_eq_right, x₀]
        by_cases hi : i = ⟨0, ha⟩ <;> simp [hi, eq_comm]
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    exact Nat.sInf_le ⟨x₀, hx₀_ker, hx₀_not, hx₀_wt⟩
  · have hne : {w : ℕ | ∃ x, (gscCSS a b).hZ *ᵥ x = 0 ∧
        x ∉ (gscCSS a b).hX.generatedBy ∧ hammingNorm x = w}.Nonempty := by
      obtain ⟨x, hx1, hx2⟩ := (gscCSS a b).exists_mem_ker_HZ_notMem_generatedBy_HX
        (by rw [← gscCode, numLogicalQubits_gscCode ha hb]; decide)
      exact ⟨hammingNorm x, x, hx1, hx2, rfl⟩
    refine le_csInf hne ?_
    rintro w ⟨x, hx_ker, hx_not, rfl⟩
    change gscHZ a b *ᵥ x = 0 at hx_ker
    change x ∉ (gscHX a b).generatedBy at hx_not
    rw [mulVec_gscHZ_eq_zero_iff] at hx_ker
    rw [mem_generatedBy_gscHX_iff hb] at hx_not
    have hsum_ne : (∑ i : Fin a, x (i, ⟨0, hb⟩)) ≠ 0 := fun h ↦ hx_not ⟨hx_ker, h⟩
    have hex : ∃ i₀ : Fin a, x (i₀, ⟨0, hb⟩) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      exact hsum_ne (Finset.sum_eq_zero fun i _ ↦ hall0 i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsub : Finset.univ.image (fun r : Fin b ↦ (i₀, r)) ⊆
        Finset.univ.filter (fun p : Fin a × Fin b ↦ x p ≠ 0) := by
      intro p hp
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨mem_univ _, by rw [hx_ker i₀ r ⟨0, hb⟩]; exact hi₀⟩
    calc b = (Finset.univ : Finset (Fin b)).card := by simp
      _ = (Finset.univ.image (fun r : Fin b ↦ (i₀, r))).card :=
          (Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)).symm
      _ ≤ (Finset.univ.filter (fun p : Fin a × Fin b ↦ x p ≠ 0)).card := Finset.card_le_card hsub
      _ = hammingNorm x := rfl

/-- **Minimum Distance of `GSC_{a, b}`**: for all `0 < a` and `0 < b`,
`(gscCode a b).minDist = min a b` (`main.tex:164`). -/
theorem minDist_gscCode {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (gscCode a b).minDist = min a b := by
  have hk : 0 < (gscCSS a b).toStabilizerCode.numLogicalQubits := by
    rw [← gscCode, numLogicalQubits_gscCode ha hb]; decide
  rw [gscCode, (gscCSS a b).minDist_toStabilizerCode hk, distX_gscCSS ha hb, distZ_gscCSS ha hb]

end CSSDefinition

/-! ### 2. Subregister observables, logical operators, `GSC` and `GSCH` encodings -/

section EncodedGSC

/-- Full-subregister `X` operator `X^{\otimes b}` on subregister `i : Fin a`
(`main.tex:170`). -/
def subregisterX {a b : ℕ} (i : Fin a) : PauliOp (Fin a × Fin b) :=
  PauliOp.pauliX fun p ↦ if p.1 = i then 1 else 0

@[simp] theorem phase_subregisterX {a b : ℕ} (i : Fin a) :
    (subregisterX (b := b) i).phase = 0 := by
  simp [subregisterX]

@[simp] theorem xVec_subregisterX {a b : ℕ} (i : Fin a) (p : Fin a × Fin b) :
    (subregisterX (b := b) i).xVec p = if p.1 = i then 1 else 0 := by
  simp [subregisterX]

@[simp] theorem zVec_subregisterX {a b : ℕ} (i : Fin a) (p : Fin a × Fin b) :
    (subregisterX (b := b) i).zVec p = 0 := by
  simp [subregisterX]

/-- Single-qubit `Z` operator on qubit `(i, r)` of subregister `i` (`main.tex:176`). -/
def subregisterZSingle {a b : ℕ} (i : Fin a) (r : Fin b) : PauliOp (Fin a × Fin b) :=
  PauliOp.pauliZ fun p ↦ if p = (i, r) then 1 else 0

/-- Full-subregister `Z` operator `Z^{\otimes b}` on subregister `i : Fin a`
(`main.tex:172, 176`). -/
def subregisterZAll {a b : ℕ} (i : Fin a) : PauliOp (Fin a × Fin b) :=
  PauliOp.pauliZ fun p ↦ if p.1 = i then 1 else 0

/-- Logical `Z̄` of `GSC_{a, b}` (= logical `X̄` of `GSCH_{a, b}`): `X^{\otimes b}` on
subregister `0`. -/
def gscLogZ {a b : ℕ} (ha : 0 < a) : PauliOp (Fin a × Fin b) :=
  subregisterX ⟨0, ha⟩

/-- Logical `X̄` of `GSC_{a, b}` (= logical `Z̄` of `GSCH_{a, b}`): `∏_{i} Z_{(i, 0)}`, one `Z`
per subregister (`main.tex:176`). -/
def gscLogX {a b : ℕ} (hb : 0 < b) : PauliOp (Fin a × Fin b) :=
  PauliOp.pauliZ fun p ↦ if p.2 = ⟨0, hb⟩ then 1 else 0

/-- Outer `X`-stabilizer `X^{\otimes b}_i X^{\otimes b}_j` between any two subregisters `i` and
`j`. -/
theorem subregisterX_mul_mem_stabilizer {a b : ℕ} (hb : 0 < b) (i j : Fin a) :
    subregisterX (b := b) i * subregisterX j ∈ (gscCode a b).stabilizer := by
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff]
  refine ⟨by simp [subregisterX], ?_, by simp [subregisterX]⟩
  change (subregisterX (b := b) i * subregisterX j).xVec ∈ (gscHX a b).generatedBy
  rw [mem_generatedBy_gscHX_iff hb]
  refine ⟨fun k r₁ r₂ ↦ by simp [subregisterX], ?_⟩
  simp only [subregisterX, PauliOp.pauliX_mul_pauliX, PauliOp.xVec_pauliX, Pi.add_apply,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zmod2_add_self]

/-- **Subregister `Z`-Observable Equivalence (`main.tex:176-178`)**: when `b` is odd, measuring
`Z` on all `b` qubits of subregister `i` differs from measuring `Z` on a single qubit `(i, r)`
by an element of the `GSC_{a, b}` (`GSCH_{a, b}`) stabilizer group. -/
theorem subregisterZAll_mul_single_mem_stabilizer {a b : ℕ} (hodd : Odd b) (i : Fin a)
    (r : Fin b) :
    subregisterZAll i * subregisterZSingle i r ∈ (gscCode a b).stabilizer := by
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff]
  refine ⟨by simp [subregisterZAll, subregisterZSingle], by simp [subregisterZAll,
    subregisterZSingle], ?_⟩
  change (subregisterZAll i * subregisterZSingle i r).zVec ∈ (gscHZ a b).generatedBy
  rw [mem_generatedBy_gscHZ_iff]
  intro k
  simp only [subregisterZAll, subregisterZSingle, PauliOp.pauliZ_mul_pauliZ, PauliOp.zVec_pauliZ,
    Pi.add_apply, Finset.sum_add_distrib]
  by_cases hk : k = i
  · subst hk
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Prod.mk.injEq, true_and, Finset.sum_ite_eq', Finset.mem_univ]
    obtain ⟨m, rfl⟩ := hodd
    have h2 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul, zero_add]
    rw [h2, zmod2_add_self]
  · simp [hk]

/-- Full-subregister `Z` and single-qubit `Z` have the exact same action on the `GSC`/`GSCH`
code subspace when `b` is odd (`main.tex:176-178`). -/
theorem subregisterZAll_toLin_eq_single {a b : ℕ} (hodd : Odd b) (i : Fin a) (r : Fin b)
    {ψ : QubitHilbert (Fin a × Fin b)} (hψ : ψ ∈ (gscCode a b).codeSubspace) :
    (subregisterZAll i).toLin ψ = (subregisterZSingle i r).toLin ψ := by
  have hmem := subregisterZAll_mul_single_mem_stabilizer hodd i r
  have hfix := (StabilizerCode.mem_codeSubspace_iff.mp hψ) _ hmem
  have hsq : subregisterZSingle i r * subregisterZSingle i r = 1 := by
    ext p <;> simp [subregisterZSingle, zmod2_add_self]
  calc (subregisterZAll i).toLin ψ
      = ((subregisterZAll i * subregisterZSingle i r) * subregisterZSingle i r).toLin ψ := by
        rw [mul_assoc, hsq, mul_one]
    _ = (subregisterZAll i * subregisterZSingle i r).toLin ((subregisterZSingle i r).toLin ψ) := by
        rw [PauliOp.toLin_mul]; rfl
    _ = (subregisterZSingle i r).toLin ((subregisterZAll i * subregisterZSingle i r).toLin ψ) := by
        have hcomm : Commute (subregisterZAll i * subregisterZSingle i r)
            (subregisterZSingle i r) := by
          rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp [subregisterZAll, subregisterZSingle]
        rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, hcomm.eq, PauliOp.toLin_mul,
          LinearMap.comp_apply]
    _ = (subregisterZSingle i r).toLin ψ := by rw [hfix]

/-- Normalized `|0_L⟩_{GSC} = |+_b⟩^{⊗ a}` basis vector of `GSC_{a, b}`: equal amplitude
`(√2)⁻ᵃ` on all `2^a` block-constant bit-strings `Fin a × Fin b → ZMod 2`. -/
def gscKet0 (a b : ℕ) (hb : 0 < b) : QubitHilbert (Fin a × Fin b) :=
  WithLp.toLp 2 fun x ↦
    if ∀ i r, x (i, r) = x (i, ⟨0, hb⟩) then ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a) else 0

theorem gscKet0_ofLp (a b : ℕ) (hb : 0 < b) (x : Fin a × Fin b → ZMod 2) :
    (gscKet0 a b hb).ofLp x =
      if ∀ i r, x (i, r) = x (i, ⟨0, hb⟩) then ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a) else 0 := by
  rfl

private lemma blockConst_card (a b : ℕ) (hb : 0 < b) :
    (Finset.univ.filter fun x : Fin a × Fin b → ZMod 2 ↦
      ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)).card = 2 ^ a := by
  have heq : (Finset.univ.filter fun x : Fin a × Fin b → ZMod 2 ↦
      ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)) =
      Finset.univ.image (fun (c : Fin a → ZMod 2) (p : Fin a × Fin b) ↦ c p.1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨fun i ↦ x (i, ⟨0, hb⟩), funext fun ⟨i, r⟩ ↦ (h i r).symm⟩
    · rintro ⟨c, rfl⟩ i r; rfl
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h
    funext i
    exact congrFun h (i, ⟨0, hb⟩)

theorem norm_gscKet0 (a b : ℕ) (hb : 0 < b) : ‖gscKet0 a b hb‖ = 1 := by
  have hsq : ‖gscKet0 a b hb‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [gscKet0_ofLp, apply_ite norm, norm_zero, apply_ite (fun t : ℝ ↦ t ^ 2),
      zero_pow two_ne_zero]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, blockConst_card a b hb, nsmul_eq_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow]
    rw [← pow_mul, mul_comm a 2, pow_mul, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero a (by norm_num))]
  nlinarith [norm_nonneg (gscKet0 a b hb)]

private lemma prod_neg_one_pow_val_eq {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
    rcases zmod2_cases (f a) with h1 | h1 <;> rcases zmod2_cases (∑ x ∈ t, f x) with h2 | h2 <;>
      rw [h1, h2] <;> simp [zmod2_add_self, ZMod.val_one]

theorem gscKet0_mem_codeSubspace {a b : ℕ} (hb : 0 < b) :
    gscKet0 a b hb ∈ (gscCode a b).codeSubspace := by
  rw [StabilizerCode.mem_codeSubspace_iff]
  intro P hP
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP
  rcases hP with ⟨hph, hx, hz⟩
  change P.xVec ∈ (gscHX a b).generatedBy at hx
  change P.zVec ∈ (gscHZ a b).generatedBy at hz
  have hx_const : ∀ i r₁ r₂, P.xVec (i, r₁) = P.xVec (i, r₂) :=
    ((mem_generatedBy_gscHX_iff hb).mp hx).1
  have hz_sum : ∀ i : Fin a, (∑ r : Fin b, P.zVec (i, r)) = 0 :=
    mem_generatedBy_gscHZ_iff.mp hz
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, hph, ZMod.val_zero, pow_zero,
    one_mul]
  let v₀ : Fin a × Fin b → ZMod 2 := x + P.xVec
  have hv₀ : x = v₀ + P.xVec := by
    ext p; simp [v₀, add_assoc, zmod2_add_self]
  rw [Finset.sum_eq_single v₀]
  · rw [ite_eq_left hv₀]
    have hiff : (∀ i r, v₀ (i, r) = v₀ (i, ⟨0, hb⟩)) ↔
        (∀ i r, x (i, r) = x (i, ⟨0, hb⟩)) := by
      constructor <;> intro h i r
      · have := h i r
        simp only [v₀, Pi.add_apply, hx_const i r ⟨0, hb⟩] at this
        exact add_right_cancel this
      · simp only [v₀, Pi.add_apply, h i r, hx_const i r ⟨0, hb⟩]
    by_cases hbc : ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)
    · have hbc' : ∀ i r, v₀ (i, r) = v₀ (i, ⟨0, hb⟩) := hiff.mpr hbc
      rw [gscKet0_ofLp, gscKet0_ofLp, ite_eq_left hbc', ite_eq_left hbc]
      rw [prod_neg_one_pow_val_eq]
      have hdot0 : (∑ p : Fin a × Fin b, P.zVec p * v₀ p) = 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hstep : (∑ r : Fin b, P.zVec (i, r) * v₀ (i, r)) =
            (∑ r : Fin b, P.zVec (i, r)) * v₀ (i, ⟨0, hb⟩) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [hbc' i r]
        rw [hstep, hz_sum i, zero_mul]
      rw [hdot0, ZMod.val_zero, pow_zero, one_mul]
    · have hbc' : ¬ ∀ i r, v₀ (i, r) = v₀ (i, ⟨0, hb⟩) := fun h ↦ hbc (hiff.mp h)
      rw [gscKet0_ofLp, gscKet0_ofLp, ite_eq_right hbc', ite_eq_right hbc, mul_zero]
  · intro v _ hv
    have hne : x ≠ v + P.xVec := fun h ↦ hv (by
      ext p
      have hp := congrFun h p
      simp only [v₀, Pi.add_apply, hp, add_assoc, zmod2_add_self, add_zero])
    simp [hne]
  · intro h; exact (h (mem_univ _)).elim

theorem gscLogZ_ket0 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (gscLogZ (b := b) ha).toLin (gscKet0 a b hb) = gscKet0 a b hb := by
  ext x
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, gscLogZ, subregisterX,
    PauliOp.phase_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliX, ZMod.val_zero, pow_zero,
    Pi.zero_apply, zero_mul, prod_const_one, mul_one]
  let u : Fin a × Fin b → ZMod 2 := fun p ↦ if p.1 = ⟨0, ha⟩ then 1 else 0
  let v₀ : Fin a × Fin b → ZMod 2 := x + u
  have hv₀ : x = v₀ + u := by ext p; simp [v₀, add_assoc, zmod2_add_self]
  rw [Finset.sum_eq_single v₀]
  · rw [ite_eq_left hv₀, one_mul, gscKet0_ofLp, gscKet0_ofLp]
    have hiff : (∀ i r, v₀ (i, r) = v₀ (i, ⟨0, hb⟩)) ↔
        (∀ i r, x (i, r) = x (i, ⟨0, hb⟩)) := by
      constructor <;> intro h i r
      · have := h i r
        simp only [v₀, u, Pi.add_apply] at this
        exact add_right_cancel this
      · simp only [v₀, u, Pi.add_apply, h i r]
    by_cases hbc : ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)
    · rw [ite_eq_left (hiff.mpr hbc), ite_eq_left hbc]
    · rw [ite_eq_right (fun h ↦ hbc (hiff.mp h)), ite_eq_right hbc]
  · intro v _ hv
    have hne : x ≠ v + u := fun h ↦ hv (by
      ext p; have hp := congrFun h p
      simp only [v₀, Pi.add_apply, hp, add_assoc, zmod2_add_self, add_zero])
    rw [ite_eq_right hne, zero_mul]
  · intro h; exact (h (mem_univ _)).elim

theorem gscLogX_mem_centralizer {a b : ℕ} (hb : 0 < b) :
    gscLogX (a := a) hb ∈ (gscCode a b).centralizer := by
  rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
  intro v hv
  obtain ⟨P, hP, rfl⟩ := (gscCode a b).mem_symplecticSubspace_iff.mp hv
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP
  have hx : P.xVec ∈ (gscHX a b).generatedBy := hP.2.1
  have hsum := ((mem_generatedBy_gscHX_iff hb).mp hx).2
  rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type]
  simp only [PauliOp.symplecticVec_apply, gscLogX, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
    Pi.zero_apply, mul_zero, add_zero, mul_ite, mul_one]
  convert hsum using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact (h (mem_univ _)).elim

theorem gscLogZ_mem_centralizer {a b : ℕ} (ha : 0 < a) :
    gscLogZ (b := b) ha ∈ (gscCode a b).centralizer := by
  rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
  intro v hv
  obtain ⟨P, hP, rfl⟩ := (gscCode a b).mem_symplecticSubspace_iff.mp hv
  rw [gscCode, CSSCode.mem_stabilizer_toStabilizerCode_iff] at hP
  have hz := mem_generatedBy_gscHZ_iff.mp hP.2.2
  rw [PauliOp.symplecticInner_def, Fintype.sum_prod_type]
  simp only [PauliOp.symplecticVec_apply, gscLogZ, subregisterX, PauliOp.xVec_pauliX,
    PauliOp.zVec_pauliX, Pi.zero_apply, mul_zero, zero_add]
  rw [Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
  · simpa using hz ⟨0, ha⟩
  · intro i _ hi; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hi]
  · intro h; exact (h (mem_univ _)).elim

theorem gscLogX_mul_gscLogZ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    gscLogX (a := a) hb * gscLogZ ha = PauliOp.negOne * (gscLogZ ha * gscLogX hb) := by
  apply PauliOp.ext
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne,
      Pi.zero_apply, zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, add_zero, gscLogX,
      gscLogZ, subregisterX, PauliOp.phase_pauliZ, PauliOp.phase_pauliX, PauliOp.zVec_pauliZ,
      PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliZ, zero_add]
    have hdot : (∑ p : Fin a × Fin b,
        (if p.2 = ⟨0, hb⟩ then (1 : ZMod 2) else 0) *
          (if p.1 = ⟨0, ha⟩ then 1 else 0)) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, ha⟩ : Fin a)]
      · rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact (h (mem_univ _)).elim
      · intro i _ hi; refine Finset.sum_eq_zero fun r _ ↦ ?_; simp [hi]
      · intro h; exact (h (mem_univ _)).elim
    rw [hdot]; decide
  · ext p; simp [gscLogX, gscLogZ, subregisterX]
  · ext p; simp [gscLogX, gscLogZ, subregisterX]

/-- Canonical `EncodedQubit` realization of the Generalized Shor Code `GSC_{a, b}`
(`arXiv:2601.10964`, `main.tex:83-84, 91-92`). -/
def gscEncoded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : EncodedQubit (Fin a × Fin b) where
  code := gscCode a b
  num_logical := numLogicalQubits_gscCode ha hb
  logX := gscLogX hb
  logZ := gscLogZ ha
  logX_mem_centralizer := gscLogX_mem_centralizer hb
  logZ_mem_centralizer := gscLogZ_mem_centralizer ha
  logX_mul_self := by ext p <;> simp [gscLogX, zmod2_add_self]
  logZ_mul_self := by ext p <;> simp [gscLogZ, subregisterX, zmod2_add_self]
  logX_mul_logZ := gscLogX_mul_gscLogZ ha hb
  ket0 := gscKet0 a b hb
  ket0_mem := gscKet0_mem_codeSubspace hb
  norm_ket0 := norm_gscKet0 a b hb
  logZ_ket0 := gscLogZ_ket0 ha hb

/-- Canonical `EncodedQubit` realization of `GSCH_{a, b}`, the Hadamard dual of `GSC_{a, b}`
(`arXiv:2601.10964`, `main.tex:91-92, 169-178`). -/
def gschEncoded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : EncodedQubit (Fin a × Fin b) :=
  (gscEncoded a b ha hb).hadamardDual

@[simp] theorem code_gschEncoded (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (gschEncoded a b ha hb).code = gscCode a b := by
  rw [gschEncoded, EncodedQubit.code_hadamardDual]; rfl

/-- Explicit amplitude formula for `|1_L⟩_{GSC}` on computational-basis strings. -/
theorem gscKet1_ofLp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Fin a × Fin b → ZMod 2) :
    (gscEncoded a b ha hb).ket1.ofLp x =
      if ∀ i r, x (i, r) = x (i, ⟨0, hb⟩) then
        ((-1 : ℂ) ^ (∑ i : Fin a, x (i, ⟨0, hb⟩)).val) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a)
      else 0 := by
  rw [← EncodedQubit.logX_ket0]
  change ((gscLogX (a := a) hb).toLin (gscKet0 a b hb)).ofLp x = _
  rw [pauliToLin_ofLp]
  simp only [Matrix.mulVec, dotProduct, PauliOp.toMatrix_apply, gscLogX, PauliOp.phase_pauliZ,
    PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, ZMod.val_zero, pow_zero, one_mul, add_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte, gscKet0_ofLp]
    by_cases hbc : ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)
    · rw [ite_eq_left hbc, ite_eq_left hbc, prod_neg_one_pow_val_eq]
      have hsum : (∑ p : Fin a × Fin b, (if p.2 = ⟨0, hb⟩ then (1 : ZMod 2) else 0) * x p) =
          ∑ i : Fin a, x (i, ⟨0, hb⟩) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (⟨0, hb⟩ : Fin b)]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact (h (mem_univ _)).elim
      rw [hsum]
    · rw [ite_eq_right hbc, ite_eq_right hbc, mul_zero]
  · intro v _ hv; simp [Ne.symm hv]
  · intro h; exact (h (mem_univ _)).elim

/-- Exact computational-basis amplitude of `|0_L⟩_{GSCH}`: supported exclusively on block-constant
strings of even subregister parity `∑ i, x (i, 0) = 0`. -/
theorem gschKet0_ofLp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Fin a × Fin b → ZMod 2) :
    (gschEncoded a b ha hb).ket0.ofLp x =
      if (∀ i r, x (i, r) = x (i, ⟨0, hb⟩)) ∧ (∑ i : Fin a, x (i, ⟨0, hb⟩)) = 0 then
        ((Real.sqrt 2 : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a)
      else 0 := by
  rw [gschEncoded, EncodedQubit.ket0_hadamardDual, EncodedQubit.ketPlus_eq]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((gscKet0 a b hb).ofLp x + (gscEncoded a b ha hb).ket1.ofLp x) = _
  rw [gscKet0_ofLp, gscKet1_ofLp]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one]
    have hsqc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hsq
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by
          rw [hsqc]
      _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) := by
          ring
      _ = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hmul, one_mul]
  by_cases hbc : ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)
  · rw [ite_eq_left hbc, ite_eq_left hbc]
    rcases zmod2_cases (∑ i : Fin a, x (i, ⟨0, hb⟩)) with hpar | hpar
    · rw [ite_eq_left ⟨hbc, hpar⟩, hpar, ZMod.val_zero, pow_zero, one_mul]
      linear_combination ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a) * h2
    · have hne : (∑ i : Fin a, x (i, ⟨0, hb⟩)) ≠ 0 := by rw [hpar]; decide
      rw [ite_eq_right (fun h ↦ hne h.2), hpar, ZMod.val_one, pow_one, neg_one_mul]
      ring
  · rw [ite_eq_right hbc, ite_eq_right hbc, ite_eq_right (fun h ↦ hbc h.1)]
    ring

/-- Exact computational-basis amplitude of `|1_L⟩_{GSCH}`: supported exclusively on block-constant
strings of odd subregister parity `∑ i, x (i, 0) = 1`. -/
theorem gschKet1_ofLp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Fin a × Fin b → ZMod 2) :
    (gschEncoded a b ha hb).ket1.ofLp x =
      if (∀ i r, x (i, r) = x (i, ⟨0, hb⟩)) ∧ (∑ i : Fin a, x (i, ⟨0, hb⟩)) = 1 then
        ((Real.sqrt 2 : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a)
      else 0 := by
  have hk1 : (gschEncoded a b ha hb).ket1 = (gscEncoded a b ha hb).ketMinus :=
    (gscEncoded a b ha hb).ket1_hadamardDual
  rw [hk1, EncodedQubit.ketMinus_eq]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((gscKet0 a b hb).ofLp x - (gscEncoded a b ha hb).ket1.ofLp x) = _
  rw [gscKet0_ofLp, gscKet1_ofLp]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
        Complex.ofReal_one]
    have hsqc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hsq
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2
        = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) := by
          rw [hsqc]
      _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) := by
          ring
      _ = ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hmul, one_mul]
  by_cases hbc : ∀ i r, x (i, r) = x (i, ⟨0, hb⟩)
  · rw [ite_eq_left hbc, ite_eq_left hbc]
    rcases zmod2_cases (∑ i : Fin a, x (i, ⟨0, hb⟩)) with hpar | hpar
    · have hne : (∑ i : Fin a, x (i, ⟨0, hb⟩)) ≠ 1 := by rw [hpar]; decide
      rw [ite_eq_right (fun h ↦ hne h.2), hpar, ZMod.val_zero, pow_zero, one_mul]
      ring
    · rw [ite_eq_left ⟨hbc, hpar⟩, hpar, ZMod.val_one, pow_one, neg_one_mul]
      linear_combination ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ a) * h2
  · rw [ite_eq_right hbc, ite_eq_right hbc, ite_eq_right (fun h ↦ hbc h.1)]
    ring

/-- **Basis-Change Relation (`main.tex:92`)**: encoding a logical state in `GSC_{a, b}` equals
applying logical Hadamard before encoding in `GSCH_{a, b}`. -/
theorem encode_gsc_eq_gsch_hadamard (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ψ : EuclideanSpace ℂ Bool) :
    (gscEncoded a b ha hb).encode ψ =
      (gschEncoded a b ha hb).encode
        (unitaryEquiv ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩ ψ) := by
  have h := (gschEncoded a b ha hb).encode_hadamardDual ψ
  rw [gschEncoded, EncodedQubit.hadamardDual_hadamardDual] at h
  exact h

/-- The `|+_L⟩` state of `GSCH_{a, b}` coincides with `|0_L⟩` of `GSC_{a, b}`. -/
theorem gschEncoded_ketPlus_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (gschEncoded a b ha hb).ketPlus = gscKet0 a b hb := by
  rw [gschEncoded, ← EncodedQubit.ket0_hadamardDual, EncodedQubit.hadamardDual_hadamardDual]
  rfl

/-- The logical `Z̄` of `GSCH_{a, b}` has physical Pauli weight `a` (one `Z` per subregister). -/
theorem weight_gschEncoded_logZ (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (gschEncoded a b ha hb).logZ.weight = a := by
  rw [gschEncoded, EncodedQubit.logZ_hadamardDual]
  have hsupp : (gscEncoded a b ha hb).logX.support =
      Finset.univ.image (fun i : Fin a ↦ (i, (⟨0, hb⟩ : Fin b))) := by
    ext p
    simp only [PauliOp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    change (gscLogX (a := a) hb).xVec p ≠ 0 ∨ (gscLogX (a := a) hb).zVec p ≠ 0 ↔ _
    simp only [gscLogX, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq, not_true,
      false_or]
    constructor
    · intro h
      have hp2 : p.2 = ⟨0, hb⟩ := by by_contra hne; simp [hne] at h
      exact ⟨p.1, Prod.ext rfl hp2.symm⟩
    · rintro ⟨i, rfl⟩; simp
  rw [PauliOp.weight_def, hsupp, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

/-- Every subregister `X`-observable `subregisterX j` stabilizes `|+_L⟩_{GSCH} = |0_L⟩_{GSC}`
(`main.tex:169-171`). -/
theorem subregisterX_gschKetPlus (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (j : Fin a) :
    (subregisterX j).toLin (gschEncoded a b ha hb).ketPlus = (gschEncoded a b ha hb).ketPlus := by
  rw [gschEncoded_ketPlus_eq]
  have hprod : subregisterX (b := b) j = (subregisterX j * gscLogZ ha) * gscLogZ ha := by
    have hsq : gscLogZ (b := b) ha * gscLogZ ha = 1 := by
      ext p <;> simp [gscLogZ, subregisterX, zmod2_add_self]
    rw [mul_assoc, hsq, mul_one]
  rw [hprod, PauliOp.toLin_mul, LinearMap.comp_apply, gscLogZ_ket0]
  exact (StabilizerCode.mem_codeSubspace_iff.mp (gscKet0_mem_codeSubspace hb)) _
    (subregisterX_mul_mem_stabilizer hb j ⟨0, ha⟩)

end EncodedGSC

end Papers.arxiv_2601_10964
