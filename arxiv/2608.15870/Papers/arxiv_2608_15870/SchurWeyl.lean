module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artus Krohn-Grimberghe, "A certified lower
   bound on the quantum-capacity threshold of the depolarizing channel", arXiv:2608.15870,
   https://arxiv.org/abs/2608.15870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15870.ClebschGordan

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Schur–Weyl Decomposition (Lemma E1, Part 1)

This module formalizes the sector index set, Specht multiplicities, and inductive Schur–Weyl
unitary for Lemma E1 (`lem:schurweyl`) of Appendix E of arXiv:2608.15870:

- `Sector n` (`f = ⌈n/2⌉, ..., n`) and Specht multiplicities `spechtDim n f` satisfying
  `m_f = C(n, q) - C(n, q - 1) = C(n + 1, f + 1) * (d + 1) / (n + 1)`.
- Explicit inductive construction of the Schur–Weyl unitary
  `schurWeylUnitary n : Matrix (SchurIdx n) (Fin n → Fin 2) ℂ` from `cgMatrix`.
- **Lemma E1, part 1 (`schurWeyl_intertwines_kroneckerPower`)**: block-diagonalization of every
  `T^{⊗ n}` into `⨁_f (det(T)^q • Sym^d(T)) ⊗ I_{m_f}`.
-/

public section

namespace Papers.arxiv_2608_15870

open Matrix
open scoped Kronecker

/-! ### Two-row Young sectors and Specht multiplicities -/

/-- Two-row Schur–Weyl sectors `f ∈ {⌈n/2⌉, ..., n}` of `n` qubits. -/
abbrev Sector (n : ℕ) := { f : ℕ // f ∈ Finset.Icc ((n + 1) / 2) n }

/-- Membership in `Sector n` is equivalent to `n ≤ 2 * f ∧ f ≤ n`. -/
lemma mem_sector_iff {n f : ℕ} : f ∈ Finset.Icc ((n + 1) / 2) n ↔ n ≤ 2 * f ∧ f ≤ n := by
  rw [Finset.mem_Icc]
  omega

/-- Every sector `s : Sector n` satisfies `n ≤ 2 * s.1`. -/
lemma sector_two_mul_ge {n : ℕ} (s : Sector n) : n ≤ 2 * s.1 :=
  (mem_sector_iff.mp s.2).1

/-- Every sector `s : Sector n` satisfies `s.1 ≤ n`. -/
lemma sector_le {n : ℕ} (s : Sector n) : s.1 ≤ n :=
  (mem_sector_iff.mp s.2).2

/-- The Specht multiplicity `m_f = dim S_{(f, n - f)} = C(n, q) - C(n, q - 1)` for a two-row
partition `(f, n - f)` (returning `1` for `f = n` and `0` outside the valid sector range). -/
def spechtDim (n f : ℕ) : ℕ :=
  if n ≤ 2 * f ∧ f ≤ n then
    if f = n then 1 else Nat.choose n (n - f) - Nat.choose n (n - f - 1)
  else 0

/-- For `f = n` (`q = 0`), the Specht multiplicity is `1`. -/
lemma spechtDim_self (n : ℕ) : spechtDim n n = 1 := by
  unfold spechtDim
  have h : n ≤ 2 * n ∧ n ≤ n := ⟨by omega, le_rfl⟩
  simp [h]

/-- For `n ≤ 2 * f` and `f < n` (`q = n - f ≥ 1`), `m_f = C(n, q) - C(n, q - 1)`. -/
lemma spechtDim_eq_choose_sub {n f : ℕ} (h1 : n ≤ 2 * f) (h2 : f < n) :
    spechtDim n f = Nat.choose n (n - f) - Nat.choose n (n - f - 1) := by
  unfold spechtDim
  have h : n ≤ 2 * f ∧ f ≤ n := ⟨h1, h2.le⟩
  simp [h, h2.ne]

/-- Outside `n ≤ 2 * f ∧ f ≤ n`, `spechtDim n f = 0`. -/
lemma spechtDim_eq_zero_of_not_mem {n f : ℕ} (h : ¬(n ≤ 2 * f ∧ f ≤ n)) :
    spechtDim n f = 0 := by
  unfold spechtDim
  simp [h]

private lemma choose_mul_sub_eq {n f : ℕ} (h2 : f < n) :
    (n - f) * Nat.choose n (n - f) = (f + 1) * Nat.choose n (n - f - 1) := by
  set q := n - f - 1 with hq_def
  have hnf : n - f = q + 1 := by omega
  have hnq : n - q = f + 1 := by omega
  rw [hnf]
  have h := Nat.choose_succ_right_eq n q
  rw [hnq] at h
  linarith

/-- Every valid two-row sector has strictly positive Specht multiplicity. -/
lemma spechtDim_pos {n f : ℕ} (h1 : n ≤ 2 * f) (h2 : f ≤ n) : 0 < spechtDim n f := by
  by_cases hfn : f = n
  · subst hfn; rw [spechtDim_self]; norm_num
  · have hlt : f < n := lt_of_le_of_ne h2 hfn
    rw [spechtDim_eq_choose_sub h1 hlt]
    have hmul := choose_mul_sub_eq hlt
    have hc_pos : 0 < Nat.choose n (n - f) := Nat.choose_pos (by omega)
    have hlt_c : Nat.choose n (n - f - 1) < Nat.choose n (n - f) := by
      by_contra hle
      push Not at hle
      have h1' : (f + 1) * Nat.choose n (n - f) ≤ (f + 1) * Nat.choose n (n - f - 1) :=
        Nat.mul_le_mul_left _ hle
      have h2' : (n - f) * Nat.choose n (n - f) < (f + 1) * Nat.choose n (n - f) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hc_pos
      omega
    omega

/-- **Lemma E1 (closed-form multiplicity in `ℕ`)**:
`(n + 1) * m_f = C(n + 1, f + 1) * (2 f - n + 1)`. -/
theorem spechtDim_mul_succ {n f : ℕ} (h1 : n ≤ 2 * f) (h2 : f ≤ n) :
    (n + 1) * spechtDim n f = Nat.choose (n + 1) (f + 1) * (2 * f - n + 1) := by
  by_cases hfn : f = n
  · subst hfn
    rw [spechtDim_self, Nat.choose_self]
    omega
  · have hlt : f < n := lt_of_le_of_ne h2 hfn
    rw [spechtDim_eq_choose_sub h1 hlt]
    have hmul := choose_mul_sub_eq hlt
    have hle_c : Nat.choose n (n - f - 1) ≤ Nat.choose n (n - f) := by
      by_contra hgt
      push Not at hgt
      have h1' : (n - f) * Nat.choose n (n - f) < (f + 1) * Nat.choose n (n - f - 1) := by
        have ha : (n - f) * Nat.choose n (n - f) < (n - f) * Nat.choose n (n - f - 1) :=
          Nat.mul_lt_mul_of_pos_left hgt (by omega)
        have hb : (n - f) * Nat.choose n (n - f - 1) ≤ (f + 1) * Nat.choose n (n - f - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    have hstep1 : (f + 1) * (Nat.choose n (n - f) - Nat.choose n (n - f - 1)) =
        (2 * f - n + 1) * Nat.choose n (n - f) := by
      have hsub : (f + 1) * (Nat.choose n (n - f) - Nat.choose n (n - f - 1)) =
          (f + 1) * Nat.choose n (n - f) - (f + 1) * Nat.choose n (n - f - 1) :=
        Nat.mul_sub_left_distrib _ _ _
      rw [hsub, ← hmul, ← Nat.sub_mul]
      congr 1
      omega
    have hstep2 : (f + 1) * Nat.choose (n + 1) (f + 1) = (n + 1) * Nat.choose n (n - f) := by
      have hs := Nat.add_one_mul_choose_eq n f
      rw [← Nat.choose_symm h2] at hs
      linarith
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos f)
    calc
      (f + 1) * ((n + 1) * (Nat.choose n (n - f) - Nat.choose n (n - f - 1)))
          = (n + 1) * ((f + 1) * (Nat.choose n (n - f) - Nat.choose n (n - f - 1))) := by ring
      _ = (n + 1) * ((2 * f - n + 1) * Nat.choose n (n - f)) := by rw [hstep1]
      _ = ((n + 1) * Nat.choose n (n - f)) * (2 * f - n + 1) := by ring
      _ = ((f + 1) * Nat.choose (n + 1) (f + 1)) * (2 * f - n + 1) := by rw [← hstep2]
      _ = (f + 1) * (Nat.choose (n + 1) (f + 1) * (2 * f - n + 1)) := by ring

/-- **Lemma E1 (closed-form multiplicity in `ℝ`)**:
`m_f = C(n + 1, f + 1) * (2 f - n + 1) / (n + 1)`. -/
theorem spechtDim_cast_real {n f : ℕ} (h1 : n ≤ 2 * f) (h2 : f ≤ n) :
    (spechtDim n f : ℝ) =
      (Nat.choose (n + 1) (f + 1) : ℝ) * (((2 * f - n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hmul : ((n + 1 : ℕ) : ℝ) * (spechtDim n f : ℝ) =
      (Nat.choose (n + 1) (f + 1) : ℝ) * ((2 * f - n + 1 : ℕ) : ℝ) := by
    exact_mod_cast spechtDim_mul_succ h1 h2
  rw [mul_div_assoc', eq_div_iff hne]
  linarith

/-- Young branching recurrence for two-row Specht dimensions:
`m(n + 1, f) = m(n, f - 1) + m(n, f)`. -/
lemma spechtDim_succ_eq {n f : ℕ} (h1 : n + 1 ≤ 2 * f) (h2 : f ≤ n + 1) :
    spechtDim (n + 1) f = spechtDim n (f - 1) + spechtDim n f := by
  by_cases htop : f = n + 1
  · subst htop
    have hout : ¬(n ≤ 2 * (n + 1) ∧ n + 1 ≤ n) := by omega
    rw [spechtDim_self, Nat.add_sub_cancel, spechtDim_self, spechtDim_eq_zero_of_not_mem hout]
  · have hfn : f ≤ n := by omega
    have hlt_succ : f < n + 1 := lt_of_le_of_ne h2 htop
    by_cases hbot : 2 * f = n + 1
    · have hout : ¬(n ≤ 2 * (f - 1) ∧ f - 1 ≤ n) := by omega
      rw [spechtDim_eq_zero_of_not_mem hout, zero_add]
      by_cases hfn' : f = n
      · have hn1 : n = 1 := by omega
        subst hn1
        have hf1 : f = 1 := by omega
        subst hf1
        simp [spechtDim]
      · have hlt : f < n := lt_of_le_of_ne hfn hfn'
        rw [spechtDim_eq_choose_sub h1 hlt_succ, spechtDim_eq_choose_sub (by omega) hlt]
        have hq : n + 1 - f = f := by omega
        have hq1 : n + 1 - f - 1 = f - 1 := by omega
        have hnf : n - f = f - 1 := by omega
        have hnf1 : n - f - 1 = f - 2 := by omega
        rw [hq1, hq, hnf1, hnf]
        have hf2 : 2 ≤ f := by omega
        obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by omega⟩
        have hn_eq : n = 2 * k + 3 := by omega
        rw [hn_eq]
        have hsym : Nat.choose (2 * k + 3) (k + 2) = Nat.choose (2 * k + 3) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k + 2 ≤ 2 * k + 3)]
          congr 1; omega
        have h1' : Nat.choose (2 * k + 3 + 1) (k + 2) =
            Nat.choose (2 * k + 3) (k + 1) + Nat.choose (2 * k + 3) (k + 2) :=
          Nat.choose_succ_succ (2 * k + 3) (k + 1)
        have h2' : Nat.choose (2 * k + 3 + 1) (k + 1) =
            Nat.choose (2 * k + 3) k + Nat.choose (2 * k + 3) (k + 1) :=
          Nat.choose_succ_succ (2 * k + 3) k
        have hle1 : Nat.choose (2 * k + 3) k ≤ Nat.choose (2 * k + 3) (k + 1) := by
          have := spechtDim_pos (n := 2 * k + 3) (f := k + 2) (by omega) (by omega)
          rw [spechtDim_eq_choose_sub (by omega) (by omega)] at this
          have hsub1 : 2 * k + 3 - (k + 2) = k + 1 := by omega
          have hsub2 : 2 * k + 3 - (k + 2) - 1 = k := by omega
          rw [hsub2, hsub1] at this
          omega
        simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
        omega
    · have h1_prev : n ≤ 2 * (f - 1) := by omega
      have hlt_prev : f - 1 < n := by omega
      rw [spechtDim_eq_choose_sub h1 hlt_succ, spechtDim_eq_choose_sub h1_prev hlt_prev]
      by_cases hfn' : f = n
      · subst hfn'
        rw [spechtDim_self]
        have h1a : f + 1 - f = 1 := by omega
        have h1b : f + 1 - f - 1 = 0 := by omega
        have h2a : f - (f - 1) = 1 := by omega
        have h2b : f - (f - 1) - 1 = 0 := by omega
        rw [h1b, h1a, h2b, h2a]
        simp only [Nat.choose_one_right, Nat.choose_zero_right]
        omega
      · have hlt : f < n := lt_of_le_of_ne hfn hfn'
        rw [spechtDim_eq_choose_sub (by omega) hlt]
        set q := n - f with hq_def
        have hq_pos : 1 ≤ q := by omega
        have hnf1 : n + 1 - f = q + 1 := by omega
        have hnf2 : n + 1 - f - 1 = q := by omega
        have hp1 : n - (f - 1) = q + 1 := by omega
        have hp2 : n - (f - 1) - 1 = q := by omega
        rw [hnf2, hnf1, hp2, hp1]
        have hpa1 : Nat.choose (n + 1) (q + 1) = Nat.choose n q + Nat.choose n (q + 1) :=
          Nat.choose_succ_succ n q
        have hpa2 : Nat.choose (n + 1) q = Nat.choose n (q - 1) + Nat.choose n q := by
          obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          rw [hr]
          simpa using Nat.choose_succ_succ n r
        have hle_a : Nat.choose n q ≤ Nat.choose n (q + 1) := by
          have := spechtDim_pos h1_prev hlt_prev.le
          rw [spechtDim_eq_choose_sub h1_prev hlt_prev, hp2, hp1] at this
          omega
        have hle_b : Nat.choose n (q - 1) ≤ Nat.choose n q := by
          have := spechtDim_pos (by omega : n ≤ 2 * f) hlt.le
          rw [spechtDim_eq_choose_sub (by omega) hlt, ← hq_def] at this
          omega
        omega

/-! ### Block-diagonal Schur–Weyl operators and entropy -/

/-- Index type for the two-row Schur–Weyl basis of `(ℂ²)^{⊗ n}`:
a sector `s : Sector n`, a `Sym^{2f-n}(ℂ²)` index, and a Specht multiplicity index. -/
abbrev SchurIdx (n : ℕ) :=
  Σ s : Sector n, Fin (2 * s.1 - n + 1) × Fin (spechtDim n s.1)

/-- Block-diagonal operator `⨁_s B_s ⊗ I_{m_s}` on `SchurIdx n`. -/
def schurBlockDiag (n : ℕ)
    (B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    Matrix (SchurIdx n) (SchurIdx n) ℂ :=
  Matrix.of fun p q ↦
    if h : p.1 = q.1 then
      if p.2.2 = h ▸ q.2.2 then B p.1 p.2.1 (h ▸ q.2.1) else 0
    else 0

/-- Entry evaluation of `schurBlockDiag` on the same sector. -/
lemma schurBlockDiag_apply_same {n : ℕ}
    (B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ)
    (s : Sector n) (i j : Fin (2 * s.1 - n + 1)) (α β : Fin (spechtDim n s.1)) :
    schurBlockDiag n B ⟨s, i, α⟩ ⟨s, j, β⟩ = if α = β then B s i j else 0 := by
  simp [schurBlockDiag]

/-- Entry evaluation of `schurBlockDiag` across distinct sectors is `0`. -/
lemma schurBlockDiag_apply_ne {n : ℕ}
    (B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ)
    {p q : SchurIdx n} (h : p.1 ≠ q.1) :
    schurBlockDiag n B p q = 0 := by
  simp [schurBlockDiag, h]

/-- `schurBlockDiag` preserves the identity matrix. -/
lemma schurBlockDiag_one (n : ℕ) :
    schurBlockDiag n (fun _ ↦ 1) = 1 := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    rw [schurBlockDiag_apply_same]
    by_cases hα : α₁ = α₂ <;> by_cases hi : i₁ = i₂ <;> simp [hα, hi, Matrix.one_apply]
  · rw [schurBlockDiag_apply_ne _ hs, Matrix.one_apply_ne]
    intro h
    exact hs (congrArg Sigma.fst h)

/-- `schurBlockDiag` is additive. -/
lemma schurBlockDiag_add {n : ℕ}
    (A B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    schurBlockDiag n (fun s ↦ A s + B s) = schurBlockDiag n A + schurBlockDiag n B := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [Matrix.add_apply, schurBlockDiag_apply_same]
    split_ifs <;> simp
  · rw [Matrix.add_apply,
      schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs,
      schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs,
      schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs, add_zero]

/-- `schurBlockDiag` is `ℂ`-homogeneous. -/
lemma schurBlockDiag_smul {n : ℕ} (c : ℂ)
    (A : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    schurBlockDiag n (fun s ↦ c • A s) = c • schurBlockDiag n A := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [Matrix.smul_apply, schurBlockDiag_apply_same, smul_eq_mul]
    split_ifs <;> simp
  · rw [Matrix.smul_apply, smul_eq_mul,
      schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs,
      schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs, mul_zero]

/-- `schurBlockDiag` is multiplicative. -/
lemma schurBlockDiag_mul {n : ℕ}
    (A B : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    schurBlockDiag n (fun s ↦ A s * B s) = schurBlockDiag n A * schurBlockDiag n B := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [schurBlockDiag_apply_same, Finset.sum_eq_single s₁]
    · rw [Fintype.sum_prod_type]
      by_cases hα : α₁ = α₂
      · subst hα
        rw [ite_eq_left rfl, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single α₁]
        · simp [schurBlockDiag_apply_same]
        · intro β _ hβ; simp [schurBlockDiag_apply_same, hβ.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hα]
        symm
        refine Finset.sum_eq_zero fun (k : Fin (2 * s₁.1 - n + 1)) _ ↦
          Finset.sum_eq_zero fun (β : Fin (spechtDim n s₁.1)) _ ↦ ?_
        by_cases h1 : α₁ = β
        · subst h1; simp [schurBlockDiag_apply_same, hα]
        · simp [schurBlockDiag_apply_same, h1]
    · intro s' _ hs'
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s', p⟩) _ (Ne.symm hs'), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs]
    symm
    refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases h1 : s₁ = s'
    · subst h1
      rw [schurBlockDiag_apply_ne (p := ⟨s₁, p⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs, mul_zero]
    · rw [schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s', p⟩) _ h1, zero_mul]

/-- `schurBlockDiag` commutes with conjugate transpose. -/
lemma schurBlockDiag_conjTranspose {n : ℕ}
    (A : ∀ s : Sector n, Matrix (Fin (2 * s.1 - n + 1)) (Fin (2 * s.1 - n + 1)) ℂ) :
    (schurBlockDiag n A)ᴴ = schurBlockDiag n (fun s ↦ (A s)ᴴ) := by
  ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [conjTranspose_apply, schurBlockDiag_apply_same]
    by_cases hα : α₁ = α₂
    · subst hα; simp
    · simp [hα, Ne.symm hα]
  · rw [conjTranspose_apply, schurBlockDiag_apply_ne _ (Ne.symm hs), schurBlockDiag_apply_ne _ hs,
      star_zero]

/-! ### Inductive construction of the two-row Schur–Weyl unitary -/

private abbrev MidIdx (n : ℕ) :=
  Σ t : Sector n, (Fin (2 * t.1 - n + 2) ⊕ Fin (2 * t.1 - n)) × Fin (spechtDim n t.1)

private lemma schurIdx_ext {n : ℕ} {p q : SchurIdx n}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1.1 = q.2.1.1) (h3 : p.2.2.1 = q.2.2.1) : p = q := by
  rcases p with ⟨⟨f₁, hf₁⟩, ⟨i₁, hi₁⟩, ⟨α₁, hα₁⟩⟩
  rcases q with ⟨⟨f₂, hf₂⟩, ⟨i₂, hi₂⟩, ⟨α₂, hα₂⟩⟩
  dsimp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

private lemma midIdx_inl_ext {n : ℕ} {t₁ t₂ : Sector n}
    {i₁ : Fin (2 * t₁.1 - n + 2)} {i₂ : Fin (2 * t₂.1 - n + 2)}
    {α₁ : Fin (spechtDim n t₁.1)} {α₂ : Fin (spechtDim n t₂.1)}
    (h1 : t₁.1 = t₂.1) (h2 : i₁.1 = i₂.1) (h3 : α₁.1 = α₂.1) :
    (⟨t₁, Sum.inl i₁, α₁⟩ : MidIdx n) = ⟨t₂, Sum.inl i₂, α₂⟩ := by
  rcases t₁ with ⟨f₁, hf₁⟩; rcases t₂ with ⟨f₂, hf₂⟩
  dsimp only at h1; subst h1
  rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩
  rcases α₁ with ⟨α₁, hα₁⟩; rcases α₂ with ⟨α₂, hα₂⟩
  dsimp only at h2 h3; subst h2; subst h3; rfl

private def stepEquiv (n : ℕ) : MidIdx n ≃ SchurIdx (n + 1) where
  toFun := fun ⟨t, side, α⟩ ↦
    match side with
    | Sum.inl i =>
        ⟨⟨t.1 + 1, mem_sector_iff.mpr
            ⟨by have := sector_two_mul_ge t; omega, by have := sector_le t; omega⟩⟩,
          ⟨i.1, by dsimp only; have := sector_two_mul_ge t; have := i.2; omega⟩,
          ⟨α.1, by
            dsimp only
            have hrec := spechtDim_succ_eq (n := n) (f := t.1 + 1)
              (by have := sector_two_mul_ge t; omega) (by have := sector_le t; omega)
            rw [Nat.add_sub_cancel] at hrec
            have hα := α.2
            omega⟩⟩
    | Sum.inr i =>
        ⟨⟨t.1, mem_sector_iff.mpr
            ⟨by have := i.2; omega, by have := sector_le t; omega⟩⟩,
          ⟨i.1, by dsimp only; have := i.2; omega⟩,
          ⟨spechtDim n (t.1 - 1) + α.1, by
            dsimp only
            have hrec := spechtDim_succ_eq (n := n) (f := t.1)
              (by have := i.2; omega) (by have := sector_le t; omega)
            have hα := α.2
            omega⟩⟩
  invFun := fun ⟨s, i, α⟩ ↦
    if hlt : α.1 < spechtDim n (s.1 - 1) then
      have hmem : n ≤ 2 * (s.1 - 1) ∧ s.1 - 1 ≤ n := by
        by_contra h
        have hz := spechtDim_eq_zero_of_not_mem h
        omega
      ⟨⟨s.1 - 1, mem_sector_iff.mpr hmem⟩,
        Sum.inl ⟨i.1, by dsimp only; have := sector_two_mul_ge s; have := i.2; omega⟩,
        ⟨α.1, hlt⟩⟩
    else
      have h1 := sector_two_mul_ge s
      have h2 := sector_le s
      have hrec := spechtDim_succ_eq h1 h2
      have hpos : 0 < spechtDim n s.1 := by have := α.2; omega
      have hmem : n ≤ 2 * s.1 ∧ s.1 ≤ n := by
        by_contra h
        have hz := spechtDim_eq_zero_of_not_mem h
        omega
      ⟨⟨s.1, mem_sector_iff.mpr hmem⟩,
        Sum.inr ⟨i.1, by dsimp only; have := sector_two_mul_ge s; have := i.2; omega⟩,
        ⟨α.1 - spechtDim n (s.1 - 1), by dsimp only; have := α.2; omega⟩⟩
  left_inv := fun ⟨t, side, α⟩ ↦ by
    cases side with
    | inl i =>
      dsimp only
      have hsub : t.1 + 1 - 1 = t.1 := Nat.add_sub_cancel t.1 1
      have hlt : α.1 < spechtDim n (t.1 + 1 - 1) := by rw [hsub]; exact α.2
      rw [dite_eq_left hlt]
      exact midIdx_inl_ext hsub rfl rfl
    | inr i =>
      dsimp only
      have hnot : ¬(spechtDim n (t.1 - 1) + α.1 < spechtDim n (t.1 - 1)) := by omega
      rw [dite_eq_right hnot]
      refine Sigma.ext (Subtype.ext rfl) ?_
      simp
  right_inv := fun ⟨s, i, α⟩ ↦ by
    dsimp only
    by_cases hlt : α.1 < spechtDim n (s.1 - 1)
    · rw [dite_eq_left hlt]
      dsimp only
      have hspos : 1 ≤ s.1 := by have := sector_two_mul_ge s; omega
      exact schurIdx_ext (Nat.sub_add_cancel hspos) rfl rfl
    · rw [dite_eq_right hlt]
      dsimp only
      have hge : spechtDim n (s.1 - 1) ≤ α.1 := not_lt.mp hlt
      exact schurIdx_ext rfl rfl (Nat.add_sub_cancel' hge)

private lemma stepEquiv_symm_of_lt {n : ℕ} (s : Sector (n + 1))
    (i : Fin (2 * s.1 - (n + 1) + 1)) (α : Fin (spechtDim (n + 1) s.1))
    (hlt : α.1 < spechtDim n (s.1 - 1))
    (hmem : n ≤ 2 * (s.1 - 1) ∧ s.1 - 1 ≤ n) :
    (stepEquiv n).symm ⟨s, i, α⟩ =
      ⟨⟨s.1 - 1, mem_sector_iff.mpr hmem⟩,
        Sum.inl ⟨i.1, by dsimp only; have := sector_two_mul_ge s; have := i.2; omega⟩,
        ⟨α.1, hlt⟩⟩ := by
  change (if h : α.1 < spechtDim n (s.1 - 1) then _ else _) = _
  rw [dite_eq_left hlt]

private lemma stepEquiv_symm_of_ge {n : ℕ} (s : Sector (n + 1))
    (i : Fin (2 * s.1 - (n + 1) + 1)) (α : Fin (spechtDim (n + 1) s.1))
    (hge : ¬(α.1 < spechtDim n (s.1 - 1)))
    (hmem : n ≤ 2 * s.1 ∧ s.1 ≤ n) :
    (stepEquiv n).symm ⟨s, i, α⟩ =
      ⟨⟨s.1, mem_sector_iff.mpr hmem⟩,
        Sum.inr ⟨i.1, by dsimp only; have := sector_two_mul_ge s; have := i.2; omega⟩,
        ⟨α.1 - spechtDim n (s.1 - 1), by
          dsimp only
          have hrec := spechtDim_succ_eq (sector_two_mul_ge s) (sector_le s)
          have := α.2; omega⟩⟩ := by
  change (if h : α.1 < spechtDim n (s.1 - 1) then _ else _) = _
  rw [dite_eq_right hge]

private lemma fromBlocks_eqRec_inr_zero {n : ℕ} {t₁ t₂ : Sector n} (h : t₁ = t₂)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin (2 * t₁.1 - n + 2)) (b : Fin (2 * t₂.1 - n)) :
    Matrix.fromBlocks (symPowerMatrix (2 * t₁.1 - n + 1) T) 0 0
      (cgBottomBlock T (2 * t₁.1 - n)) (Sum.inl a) (h ▸ Sum.inr b) = 0 := by
  subst h
  exact fromBlocks_apply₁₂ _ _ _ _ _ _

private lemma fromBlocks_eqRec_inl_zero {n : ℕ} {t₁ t₂ : Sector n} (h : t₁ = t₂)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin (2 * t₁.1 - n)) (b : Fin (2 * t₂.1 - n + 2)) :
    Matrix.fromBlocks (symPowerMatrix (2 * t₁.1 - n + 1) T) 0 0
      (cgBottomBlock T (2 * t₁.1 - n)) (Sum.inr a) (h ▸ Sum.inl b) = 0 := by
  subst h
  exact fromBlocks_apply₂₁ _ _ _ _ _ _

/-- The explicit inductive two-row Schur–Weyl unitary
`schurWeylUnitary n : Matrix (SchurIdx n) (Fin n → Fin 2) ℂ`. -/
noncomputable def schurWeylUnitary : (n : ℕ) → Matrix (SchurIdx n) (Fin n → Fin 2) ℂ
  | 0 => Matrix.of fun _ _ ↦ 1
  | n + 1 =>
      Matrix.of fun p x ↦
        let ⟨t, side, α⟩ := (stepEquiv n).symm p
        ∑ j : Fin (2 * t.1 - n + 1),
          (cgMatrix (2 * t.1 - n))ᴴ side (j, x (Fin.last n)) *
            schurWeylUnitary n ⟨t, j, α⟩ (Fin.init x)

private def stepPermMat (n : ℕ) : Matrix (SchurIdx (n + 1)) (MidIdx n) ℂ :=
  Matrix.of fun p m ↦ if m = (stepEquiv n).symm p then 1 else 0

private noncomputable def stepCGMat (n : ℕ) : Matrix (MidIdx n) (SchurIdx n × Fin 2) ℂ :=
  Matrix.of fun m r ↦
    if h : m.1 = r.1.1 then
      if m.2.2 = h ▸ r.1.2.2 then
        (cgMatrix (2 * m.1.1 - n))ᴴ m.2.1 (h ▸ r.1.2.1, r.2)
      else 0
    else 0

private noncomputable def stepLiftMat (n : ℕ) :
    Matrix (SchurIdx n × Fin 2) (Fin (n + 1) → Fin 2) ℂ :=
  Matrix.of fun r x ↦ schurWeylUnitary n r.1 (Fin.init x) *
    if r.2 = x (Fin.last n) then 1 else 0

private def snocEquiv (n : ℕ) : (Fin (n + 1) → Fin 2) ≃ (Fin n → Fin 2) × Fin 2 where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]

private lemma schurWeylUnitary_succ_eq_mul (n : ℕ) :
    schurWeylUnitary (n + 1) = stepPermMat n * stepCGMat n * stepLiftMat n := by
  ext p x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hPC (r : SchurIdx n) (b : Fin 2) :
      (stepPermMat n * stepCGMat n) p (r, b) = stepCGMat n ((stepEquiv n).symm p) (r, b) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ((stepEquiv n).symm p)]
    · simp [stepPermMat]
    · intro m _ hm; simp [stepPermMat, hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hPC]
  have hinner (r : SchurIdx n) :
      (∑ b : Fin 2, stepCGMat n ((stepEquiv n).symm p) (r, b) * stepLiftMat n (r, b) x) =
        stepCGMat n ((stepEquiv n).symm p) (r, x (Fin.last n)) *
          schurWeylUnitary n r (Fin.init x) := by
    rw [Finset.sum_eq_single (x (Fin.last n))]
    · simp [stepLiftMat]
    · intro b _ hb; simp [stepLiftMat, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Fintype.sum_sigma]
  dsimp only [schurWeylUnitary]
  rw [of_apply]
  rcases hq : (stepEquiv n).symm p with ⟨t, side, α⟩
  rw [Finset.sum_eq_single t]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · simp [stepCGMat]
    · intro β _ hβ; simp [stepCGMat, hβ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun r _ ↦ by simp [stepCGMat, Ne.symm ht']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Lemma E1 (unitarity, left/right)**: `U_n * U_nᴴ = 1` and `U_nᴴ * U_n = 1`. -/
theorem schurWeylUnitary_unitary (n : ℕ) :
    schurWeylUnitary n * (schurWeylUnitary n)ᴴ = 1 ∧
      (schurWeylUnitary n)ᴴ * schurWeylUnitary n = 1 := by
  induction n with
  | zero =>
    have h0 : schurWeylUnitary 0 * (schurWeylUnitary 0)ᴴ = 1 := by
      ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
      have hs1 : s₁.1 = 0 := by have := sector_le s₁; omega
      have hs2 : s₂.1 = 0 := by have := sector_le s₂; omega
      have hs : s₁ = s₂ := Subtype.ext (hs1.trans hs2.symm)
      subst hs
      have hcard : Fintype.card (Fin 0 → Fin 2) = 1 := by simp
      have h1 : i₁ = i₂ := Fin.ext (by have := i₁.2; have := i₂.2; omega)
      have h2 : α₁ = α₂ := Fin.ext (by
        have hsd : spechtDim 0 s₁.1 = 1 := by rw [hs1, spechtDim_self]
        have := α₁.2; have := α₂.2; omega)
      subst h1; subst h2
      simp [schurWeylUnitary, Matrix.mul_apply]
    have h0' : (schurWeylUnitary 0)ᴴ * schurWeylUnitary 0 = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim _ _
      subst hxy
      rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply_eq]
      let s0 : Sector 0 := ⟨0, mem_sector_iff.mpr ⟨by omega, le_rfl⟩⟩
      rw [Finset.sum_eq_single s0]
      · rw [Fintype.sum_prod_type]
        have h1 : (∑ i : Fin (2 * s0.1 - 0 + 1), ∑ α : Fin (spechtDim 0 s0.1),
            (schurWeylUnitary 0)ᴴ x ⟨s0, i, α⟩ * schurWeylUnitary 0 ⟨s0, i, α⟩ x) = 1 := by
          have hsd : spechtDim 0 s0.1 = 1 := spechtDim_self 0
          simp only [schurWeylUnitary, conjTranspose_apply, of_apply, star_one, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsd]
          simp [s0]
        exact h1
      · intro s _ hs
        exfalso; apply hs; exact Subtype.ext (by dsimp only [s0]; have := sector_le s; omega)
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨h0, h0'⟩
  | succ n ih =>
    have hP1 : stepPermMat n * (stepPermMat n)ᴴ = 1 := by
      ext p₁ p₂
      rw [Matrix.mul_apply, Finset.sum_eq_single ((stepEquiv n).symm p₁)]
      · simp only [stepPermMat, of_apply, conjTranspose_apply, ↓reduceIte, one_mul,
          Matrix.one_apply]
        by_cases h : p₁ = p₂
        · subst h; simp
        · have hne : (stepEquiv n).symm p₁ ≠ (stepEquiv n).symm p₂ :=
            fun heq ↦ h ((stepEquiv n).symm.injective heq)
          simp [h, hne]
      · intro m _ hm; simp [stepPermMat, hm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP2 : (stepPermMat n)ᴴ * stepPermMat n = 1 := by
      ext m₁ m₂
      rw [Matrix.mul_apply, Finset.sum_eq_single (stepEquiv n m₁)]
      · simp only [stepPermMat, of_apply, conjTranspose_apply, Equiv.symm_apply_apply, ↓reduceIte,
          star_one, one_mul, Matrix.one_apply]
        by_cases h : m₁ = m₂
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro p _ hp
        have hne : m₁ ≠ (stepEquiv n).symm p := fun h ↦ hp (by rw [h, Equiv.apply_symm_apply])
        simp [stepPermMat, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hC1 : stepCGMat n * (stepCGMat n)ᴴ = 1 := by
      ext ⟨t₁, side₁, α₁⟩ ⟨t₂, side₂, α₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
      by_cases ht : t₁ = t₂
      · subst ht
        rw [Finset.sum_eq_single t₁]
        · rw [Fintype.sum_prod_type]
          by_cases hα : α₁ = α₂
          · subst hα
            have hsum_eq :
                (∑ j : Fin (2 * t₁.1 - n + 1), ∑ β : Fin (spechtDim n t₁.1),
                    ∑ b : Fin 2, stepCGMat n ⟨t₁, side₁, α₁⟩ (⟨t₁, j, β⟩, b) *
                      (stepCGMat n)ᴴ (⟨t₁, j, β⟩, b) ⟨t₁, side₂, α₁⟩) =
                  ((cgMatrix (2 * t₁.1 - n))ᴴ * cgMatrix (2 * t₁.1 - n)) side₁ side₂ := by
              rw [Matrix.mul_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single α₁]
              · refine Finset.sum_congr rfl fun b _ ↦ ?_
                simp [stepCGMat, conjTranspose_apply]
              · intro β _ hβ
                exact Finset.sum_eq_zero fun b _ ↦ by simp [stepCGMat, hβ.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hcg := congr_fun (congr_fun (cgMatrix_conjTranspose_mul_self (2 * t₁.1 - n))
              side₁) side₂
            rw [hsum_eq, hcg]
            by_cases hs : side₁ = side₂ <;> simp [hs, Matrix.one_apply]
          · rw [Matrix.one_apply_ne (by simp [hα])]
            refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦
              Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases h1 : α₁ = β
            · subst h1; simp [stepCGMat, conjTranspose_apply, Ne.symm hα]
            · simp [stepCGMat, h1]
        · intro t' _ ht'
          exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [stepCGMat, Ne.symm ht']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Matrix.one_apply_ne (fun h ↦ ht (congrArg Sigma.fst h))]
        refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun r _ ↦
          Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases h1 : t₁ = t'
        · subst h1; simp [stepCGMat, conjTranspose_apply, Ne.symm ht]
        · simp [stepCGMat, h1]
    have hC2 : (stepCGMat n)ᴴ * stepCGMat n = 1 := by
      ext ⟨⟨t₁, j₁, α₁⟩, b₁⟩ ⟨⟨t₂, j₂, α₂⟩, b₂⟩
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      by_cases ht : t₁ = t₂
      · subst ht
        rw [Finset.sum_eq_single t₁]
        · rw [Fintype.sum_prod_type]
          by_cases hα : α₁ = α₂
          · subst hα
            have hsum_eq :
                (∑ side : Fin (2 * t₁.1 - n + 2) ⊕ Fin (2 * t₁.1 - n),
                    ∑ β : Fin (spechtDim n t₁.1),
                      (stepCGMat n)ᴴ (⟨t₁, j₁, α₁⟩, b₁) ⟨t₁, side, β⟩ *
                        stepCGMat n ⟨t₁, side, β⟩ (⟨t₁, j₂, α₁⟩, b₂)) =
                  (cgMatrix (2 * t₁.1 - n) * (cgMatrix (2 * t₁.1 - n))ᴴ) (j₁, b₁) (j₂, b₂) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun side _ ↦ ?_
              rw [Finset.sum_eq_single α₁]
              · simp [stepCGMat, conjTranspose_apply]
              · intro β _ hβ; simp [stepCGMat, conjTranspose_apply, hβ]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_eq, cgMatrix_mul_conjTranspose_self]
            by_cases hj : j₁ = j₂ <;> by_cases hb : b₁ = b₂ <;> simp [hj, hb, Matrix.one_apply]
          · rw [Matrix.one_apply_ne (by simp [hα])]
            refine Finset.sum_eq_zero fun side _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
            by_cases h1 : β = α₁
            · subst h1; simp [stepCGMat, conjTranspose_apply, hα]
            · simp [stepCGMat, conjTranspose_apply, h1]
        · intro t' _ ht'
          exact Finset.sum_eq_zero fun r _ ↦ by simp [stepCGMat, conjTranspose_apply, ht']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Matrix.one_apply_ne (fun h ↦ ht (by
          have h1 := (Prod.mk.inj h).1; exact congrArg Sigma.fst h1))]
        refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases h1 : t' = t₁
        · subst h1; simp [stepCGMat, conjTranspose_apply, ht]
        · simp [stepCGMat, conjTranspose_apply, h1]
    have hE1 : stepLiftMat n * (stepLiftMat n)ᴴ = 1 := by
      ext ⟨r₁, b₁⟩ ⟨r₂, b₂⟩
      rw [Matrix.mul_apply, ← Equiv.sum_comp (snocEquiv n).symm, Fintype.sum_prod_type]
      have hterm (y : Fin n → Fin 2) (c : Fin 2) :
          stepLiftMat n (r₁, b₁) ((snocEquiv n).symm (y, c)) *
              (stepLiftMat n)ᴴ ((snocEquiv n).symm (y, c)) (r₂, b₂) =
            (schurWeylUnitary n r₁ y * (schurWeylUnitary n)ᴴ y r₂) *
              ((if b₁ = c then (1 : ℂ) else 0) * if b₂ = c then (1 : ℂ) else 0) := by
        simp only [stepLiftMat, conjTranspose_apply, of_apply, snocEquiv, Equiv.coe_fn_symm_mk,
          Fin.init_snoc, Fin.snoc_last, star_mul']
        have hs : star (if b₂ = c then (1 : ℂ) else 0) = if b₂ = c then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hs]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : (∑ y : Fin n → Fin 2, schurWeylUnitary n r₁ y * (schurWeylUnitary n)ᴴ y r₂) =
          (1 : Matrix (SchurIdx n) (SchurIdx n) ℂ) r₁ r₂ := by
        have h := congr_fun (congr_fun ih.1 r₁) r₂
        simpa [Matrix.mul_apply] using h
      have h2 : (∑ c : Fin 2, (if b₁ = c then (1 : ℂ) else 0) * if b₂ = c then (1 : ℂ) else 0) =
          if b₁ = b₂ then 1 else 0 := by
        rw [Finset.sum_eq_single b₁]
        · by_cases hb : b₁ = b₂ <;> simp [hb, Ne.symm]
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      by_cases hr : r₁ = r₂ <;> by_cases hb : b₁ = b₂ <;> simp [hr, hb, Matrix.one_apply]
    have hE2 : (stepLiftMat n)ᴴ * stepLiftMat n = 1 := by
      ext x₁ x₂
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hterm (r : SchurIdx n) (b : Fin 2) :
          (stepLiftMat n)ᴴ x₁ (r, b) * stepLiftMat n (r, b) x₂ =
            ((schurWeylUnitary n)ᴴ (Fin.init x₁) r * schurWeylUnitary n r (Fin.init x₂)) *
              ((if b = x₁ (Fin.last n) then (1 : ℂ) else 0) *
                if b = x₂ (Fin.last n) then (1 : ℂ) else 0) := by
        simp only [stepLiftMat, conjTranspose_apply, of_apply, star_mul']
        have hs : star (if b = x₁ (Fin.last n) then (1 : ℂ) else 0) =
            if b = x₁ (Fin.last n) then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hs]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have h1 : (∑ r : SchurIdx n,
          (schurWeylUnitary n)ᴴ (Fin.init x₁) r * schurWeylUnitary n r (Fin.init x₂)) =
          (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (Fin.init x₁) (Fin.init x₂) := by
        have h := congr_fun (congr_fun ih.2 (Fin.init x₁)) (Fin.init x₂)
        simpa [Matrix.mul_apply] using h
      have h2 : (∑ b : Fin 2, (if b = x₁ (Fin.last n) then (1 : ℂ) else 0) *
          if b = x₂ (Fin.last n) then (1 : ℂ) else 0) =
          if x₁ (Fin.last n) = x₂ (Fin.last n) then 1 else 0 := by
        rw [Finset.sum_eq_single (x₁ (Fin.last n))]
        · by_cases hb : x₁ (Fin.last n) = x₂ (Fin.last n) <;> simp [hb]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · rw [Matrix.one_apply_ne hx]
        by_cases hi : Fin.init x₁ = Fin.init x₂
        · have hl : x₁ (Fin.last n) ≠ x₂ (Fin.last n) := by
            intro h
            apply hx
            rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hi, h]
          simp [hl]
        · simp [hi]
    have hfac := schurWeylUnitary_succ_eq_mul n
    refine ⟨?_, ?_⟩
    · rw [hfac, conjTranspose_mul, conjTranspose_mul]
      calc
        stepPermMat n * stepCGMat n * stepLiftMat n *
            ((stepLiftMat n)ᴴ * ((stepCGMat n)ᴴ * (stepPermMat n)ᴴ))
            = stepPermMat n * (stepCGMat n * ((stepLiftMat n * (stepLiftMat n)ᴴ) *
                (stepCGMat n)ᴴ)) * (stepPermMat n)ᴴ := by simp only [Matrix.mul_assoc]
        _ = stepPermMat n * (stepCGMat n * (stepCGMat n)ᴴ) * (stepPermMat n)ᴴ := by
            rw [hE1, Matrix.one_mul]
        _ = stepPermMat n * (stepPermMat n)ᴴ := by rw [hC1, Matrix.mul_one]
        _ = 1 := hP1
    · rw [hfac, conjTranspose_mul, conjTranspose_mul]
      calc
        (stepLiftMat n)ᴴ * ((stepCGMat n)ᴴ * (stepPermMat n)ᴴ) *
            (stepPermMat n * stepCGMat n * stepLiftMat n)
            = (stepLiftMat n)ᴴ * ((stepCGMat n)ᴴ * (((stepPermMat n)ᴴ * stepPermMat n) *
                stepCGMat n)) * stepLiftMat n := by simp only [Matrix.mul_assoc]
        _ = (stepLiftMat n)ᴴ * ((stepCGMat n)ᴴ * stepCGMat n) * stepLiftMat n := by
            rw [hP2, Matrix.one_mul]
        _ = (stepLiftMat n)ᴴ * stepLiftMat n := by rw [hC2, Matrix.mul_one]
        _ = 1 := hE2

/-- **Lemma E1, part 1 (`lem:schurweyl`, `GL₂(ℂ)` action)**:
The Schur–Weyl unitary `U_n` block-diagonalizes `T^{⊗ n}` into
`⨁_{f = ⌈n/2⌉}^n (det(T)^{n - f} • Sym^{2f - n}(T)) ⊗ I_{m_f}` for every `2 × 2` matrix `T`. -/
theorem schurWeyl_intertwines_kroneckerPower (n : ℕ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    schurWeylUnitary n * T.kroneckerPower (Fin n) * (schurWeylUnitary n)ᴴ =
      schurBlockDiag n fun s ↦ T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T := by
  induction n with
  | zero =>
    ext ⟨s₁, i₁, α₁⟩ ⟨s₂, i₂, α₂⟩
    have hs1 : s₁.1 = 0 := by have := sector_le s₁; omega
    have hs2 : s₂.1 = 0 := by have := sector_le s₂; omega
    have hs : s₁ = s₂ := Subtype.ext (hs1.trans hs2.symm)
    subst hs
    have h1 : i₁ = i₂ := Fin.ext (by have := i₁.2; have := i₂.2; omega)
    have h2 : α₁ = α₂ := Fin.ext (by
      have hsd : spechtDim 0 s₁.1 = 1 := by rw [hs1, spechtDim_self]
      have := α₁.2; have := α₂.2; omega)
    subst h1; subst h2
    rw [schurBlockDiag_apply_same, ite_eq_left rfl]
    have hpow0 : 0 - s₁.1 = 0 := by omega
    simp only [hpow0, pow_zero, one_smul]
    have hsym_s : symPowerMatrix (2 * s₁.1 - 0) T i₁ i₁ = 1 := by
      generalize h0 : (2 * s₁.1 - 0) = m at i₁ ⊢
      have hm : m = 0 := by omega
      subst hm
      have hi0 : i₁ = 0 := Fin.ext (by have := i₁.2; omega)
      subst hi0
      have h := symPowerMatrix_apply_eq 0 T 0 0
      simpa [symPowerPoly_zero] using h
    rw [hsym_s]
    simp [schurWeylUnitary, Matrix.mul_apply, Matrix.kroneckerPower_apply]
  | succ n ih =>
    -- Step 1: `stepLiftMat n * T^{⊗(n+1)} * (stepLiftMat n)ᴴ = (U_n T^{⊗n} U_nᴴ) ⊗ₖ T`.
    have hstep1 :
        stepLiftMat n * T.kroneckerPower (Fin (n + 1)) * (stepLiftMat n)ᴴ =
          (schurBlockDiag n fun s ↦ T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T) ⊗ₖ T := by
      rw [← ih]
      ext ⟨r₁, a⟩ ⟨r₂, b⟩
      simp only [Matrix.mul_apply, kroneckerMap_apply]
      rw [← Equiv.sum_comp (snocEquiv n).symm, Fintype.sum_prod_type]
      have hinner (y : Fin n → Fin 2) (c : Fin 2) :
          (∑ x : Fin (n + 1) → Fin 2,
              stepLiftMat n (r₁, a) x *
                T.kroneckerPower (Fin (n + 1)) x ((snocEquiv n).symm (y, c))) =
            (schurWeylUnitary n * T.kroneckerPower (Fin n)) r₁ y * T a c := by
        rw [← Equiv.sum_comp (snocEquiv n).symm, Fintype.sum_prod_type]
        have hterm (z : Fin n → Fin 2) (u : Fin 2) :
            stepLiftMat n (r₁, a) ((snocEquiv n).symm (z, u)) *
                T.kroneckerPower (Fin (n + 1)) ((snocEquiv n).symm (z, u))
                  ((snocEquiv n).symm (y, c)) =
              (schurWeylUnitary n r₁ z * T.kroneckerPower (Fin n) z y) *
                ((if a = u then (1 : ℂ) else 0) * T u c) := by
          simp only [stepLiftMat, of_apply, snocEquiv, Equiv.coe_fn_symm_mk, Fin.init_snoc,
            Fin.snoc_last, Matrix.kroneckerPower_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
          ring
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        have hu : (∑ u : Fin 2, (if a = u then (1 : ℂ) else 0) * T u c) = T a c := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro u _ hu; simp [hu.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hu, Matrix.mul_apply]
      simp_rw [hinner]
      have houter (y : Fin n → Fin 2) (c : Fin 2) :
          (schurWeylUnitary n * T.kroneckerPower (Fin n)) r₁ y * T a c *
              (stepLiftMat n)ᴴ ((snocEquiv n).symm (y, c)) (r₂, b) =
            ((schurWeylUnitary n * T.kroneckerPower (Fin n)) r₁ y * (schurWeylUnitary n)ᴴ y r₂) *
              (T a c * if b = c then (1 : ℂ) else 0) := by
        simp only [stepLiftMat, conjTranspose_apply, of_apply, snocEquiv, Equiv.coe_fn_symm_mk,
          Fin.init_snoc, Fin.snoc_last, star_mul']
        have hs : star (if b = c then (1 : ℂ) else 0) = if b = c then (1 : ℂ) else 0 := by
          split_ifs <;> simp
        rw [hs]; ring
      simp_rw [houter, ← Finset.mul_sum, ← Finset.sum_mul]
      have hc : (∑ c : Fin 2, T a c * if b = c then (1 : ℂ) else 0) = T a b := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc]
      simp only [Matrix.mul_apply]
    -- Step 2: `stepCGMat n * ((schurBlockDiag n ...) ⊗ₖ T) * (stepCGMat n)ᴴ` via CG intertwining.
    let midBlock (t : Sector n) :
        Matrix (Fin (2 * t.1 - n + 2) ⊕ Fin (2 * t.1 - n))
          (Fin (2 * t.1 - n + 2) ⊕ Fin (2 * t.1 - n)) ℂ :=
      T.det ^ (n - t.1) •
        Matrix.fromBlocks (symPowerMatrix (2 * t.1 - n + 1) T) 0 0 (cgBottomBlock T (2 * t.1 - n))
    have hstep2 :
        stepCGMat n *
            ((schurBlockDiag n fun s ↦ T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T) ⊗ₖ T) *
            (stepCGMat n)ᴴ =
          Matrix.of fun m₁ m₂ ↦
            if h : m₁.1 = m₂.1 then
              if m₁.2.2 = h ▸ m₂.2.2 then midBlock m₁.1 m₁.2.1 (h ▸ m₂.2.1) else 0
            else 0 := by
      ext ⟨t₁, side₁, α₁⟩ ⟨t₂, side₂, α₂⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
      have hleft (r : SchurIdx n) (b : Fin 2) :
          (stepCGMat n * ((schurBlockDiag n fun s ↦
              T.det ^ (n - s.1) • symPowerMatrix (2 * s.1 - n) T) ⊗ₖ T))
              ⟨t₁, side₁, α₁⟩ (r, b) =
            if h : t₁ = r.1 then
              if α₁ = h ▸ r.2.2 then
                T.det ^ (n - t₁.1) *
                  ((cgMatrix (2 * t₁.1 - n))ᴴ * (symPowerMatrix (2 * t₁.1 - n) T ⊗ₖ T))
                    side₁ (h ▸ r.2.1, b)
              else 0
            else 0 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sigma]
        rw [Finset.sum_eq_single t₁]
        · rw [Fintype.sum_prod_type]
          by_cases htr : t₁ = r.1
          · rcases r with ⟨tr, jr, βr⟩
            dsimp only at htr
            subst htr
            rw [dite_eq_left rfl]
            by_cases hα : α₁ = βr
            · subst hα
              rw [ite_eq_left rfl, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_eq_single α₁]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp only [stepCGMat, of_apply, ↓reduceDIte, ↓reduceIte, kroneckerMap_apply,
                  schurBlockDiag_apply_same, Matrix.smul_apply, smul_eq_mul]
                ring
              · intro β _ hβ
                exact Finset.sum_eq_zero fun a _ ↦ by simp [stepCGMat, hβ.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right hα]
              refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦
                Finset.sum_eq_zero fun a _ ↦ ?_
              by_cases h1 : α₁ = β
              · subst h1; simp [kroneckerMap_apply, schurBlockDiag_apply_same, hα]
              · simp [stepCGMat, h1]
          · rw [dite_eq_right htr]
            refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦
              Finset.sum_eq_zero fun a _ ↦ ?_
            rw [kroneckerMap_apply,
              schurBlockDiag_apply_ne (p := ⟨t₁, j, β⟩) (q := r) _ htr, zero_mul, mul_zero]
        · intro t' _ ht'
          exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun a _ ↦ by
            simp [stepCGMat, Ne.symm ht']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hleft]
      by_cases ht : t₁ = t₂
      · subst ht
        rw [Finset.sum_eq_single t₁]
        · rw [Fintype.sum_prod_type]
          simp only [of_apply, ↓reduceDIte]
          by_cases hα : α₁ = α₂
          · subst hα
            rw [ite_eq_left rfl]
            have hcg := congr_fun (congr_fun (cgMatrix_intertwines (2 * t₁.1 - n) T) side₁) side₂
            dsimp only [midBlock]
            rw [Matrix.smul_apply, smul_eq_mul, ← hcg, Matrix.mul_apply, Fintype.sum_prod_type,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single α₁]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [stepCGMat, conjTranspose_apply, of_apply, ↓reduceDIte, ↓reduceIte,
                star_star]
              rw [mul_assoc]
            · intro β _ hβ
              exact Finset.sum_eq_zero fun b _ ↦ by simp [hβ.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hα]
            refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun β _ ↦
              Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases h1 : α₁ = β
            · subst h1; simp [stepCGMat, conjTranspose_apply, Ne.symm hα]
            · simp [h1]
        · intro t' _ ht'
          exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun b _ ↦ by
            simp [Ne.symm ht']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [of_apply, dite_eq_right ht]
        refine Finset.sum_eq_zero fun t' _ ↦ Finset.sum_eq_zero fun p _ ↦
          Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases h1 : t₁ = t'
        · subst h1; simp [stepCGMat, conjTranspose_apply, Ne.symm ht]
        · simp [h1]
    -- Step 3: reindex by `stepPermMat n` and match `schurBlockDiag (n + 1)`.
    rw [schurWeylUnitary_succ_eq_mul n, conjTranspose_mul, conjTranspose_mul]
    calc
      stepPermMat n * stepCGMat n * stepLiftMat n * T.kroneckerPower (Fin (n + 1)) *
          ((stepLiftMat n)ᴴ * ((stepCGMat n)ᴴ * (stepPermMat n)ᴴ))
          = stepPermMat n * (stepCGMat n *
              (stepLiftMat n * T.kroneckerPower (Fin (n + 1)) * (stepLiftMat n)ᴴ) *
              (stepCGMat n)ᴴ) * (stepPermMat n)ᴴ := by simp only [Matrix.mul_assoc]
      _ = stepPermMat n *
            (Matrix.of fun m₁ m₂ : MidIdx n ↦
              if h : m₁.1 = m₂.1 then
                if m₁.2.2 = h ▸ m₂.2.2 then midBlock m₁.1 m₁.2.1 (h ▸ m₂.2.1) else 0
              else 0) * (stepPermMat n)ᴴ := by rw [hstep1, hstep2]
      _ = schurBlockDiag (n + 1) fun s ↦
            T.det ^ (n + 1 - s.1) • symPowerMatrix (2 * s.1 - (n + 1)) T := by
          ext p₁ p₂
          have hre (M : Matrix (MidIdx n) (MidIdx n) ℂ) :
              (stepPermMat n * M * (stepPermMat n)ᴴ) p₁ p₂ =
                M ((stepEquiv n).symm p₁) ((stepEquiv n).symm p₂) := by
            rw [Matrix.mul_apply, Finset.sum_eq_single ((stepEquiv n).symm p₂)]
            · rw [Matrix.mul_apply, Finset.sum_eq_single ((stepEquiv n).symm p₁)]
              · simp [stepPermMat, conjTranspose_apply]
              · intro m _ hm; simp [stepPermMat, hm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro m _ hm; simp [stepPermMat, conjTranspose_apply, hm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hre]
          rcases p₁ with ⟨s₁, i₁, α₁⟩
          rcases p₂ with ⟨s₂, i₂, α₂⟩
          have hmem_of_lt (s : Sector (n + 1)) (α : Fin (spechtDim (n + 1) s.1))
              (hlt : α.1 < spechtDim n (s.1 - 1)) : n ≤ 2 * (s.1 - 1) ∧ s.1 - 1 ≤ n := by
            by_contra h; have := spechtDim_eq_zero_of_not_mem h; omega
          have hmem_of_ge (s : Sector (n + 1)) (α : Fin (spechtDim (n + 1) s.1))
              (hge : ¬(α.1 < spechtDim n (s.1 - 1))) : n ≤ 2 * s.1 ∧ s.1 ≤ n := by
            have hrec := spechtDim_succ_eq (sector_two_mul_ge s) (sector_le s)
            by_contra h; have := spechtDim_eq_zero_of_not_mem h; have := α.2; omega
          by_cases hs : s₁ = s₂
          · subst hs
            rw [schurBlockDiag_apply_same]
            by_cases h1 : α₁.1 < spechtDim n (s₁.1 - 1) <;>
              by_cases h2 : α₂.1 < spechtDim n (s₁.1 - 1)
            · have hm1 := hmem_of_lt s₁ α₁ h1
              rw [stepEquiv_symm_of_lt s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_lt s₁ i₂ α₂ h2 hm1]
              simp only [of_apply, ↓reduceDIte]
              have hα_iff : (⟨α₁.1, h1⟩ : Fin (spechtDim n (s₁.1 - 1))) = ⟨α₂.1, h2⟩ ↔ α₁ = α₂ := by
                simp [Fin.ext_iff]
              by_cases hα : α₁ = α₂
              · rw [ite_eq_left hα, ite_eq_left (hα_iff.mpr hα)]
                dsimp only [midBlock]
                rw [Matrix.smul_apply, fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
                  smul_eq_mul]
                have hq_eq : n - (s₁.1 - 1) = n + 1 - s₁.1 := by
                  have := sector_two_mul_ge s₁; omega
                have hd_eq : 2 * (s₁.1 - 1) - n + 1 = 2 * s₁.1 - (n + 1) := by
                  have := sector_two_mul_ge s₁; omega
                rw [hq_eq]
                congr 1
                have hsym_cast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (a b : Fin (d₁ + 1)),
                    symPowerMatrix d₁ T a b =
                      symPowerMatrix d₂ T ⟨a.1, hd ▸ a.2⟩ ⟨b.1, hd ▸ b.2⟩ := by
                  intro d₁ d₂ hd a b; subst hd; rfl
                exact hsym_cast _ _ hd_eq _ _
              · rw [ite_eq_right hα, ite_eq_right (mt hα_iff.mp hα)]
            · have hm1 := hmem_of_lt s₁ α₁ h1
              have hm2 := hmem_of_ge s₁ α₂ h2
              rw [stepEquiv_symm_of_lt s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_ge s₁ i₂ α₂ h2 hm2]
              have hne_α : α₁ ≠ α₂ := fun h ↦ h2 (h ▸ h1)
              have hne_t : (⟨s₁.1 - 1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                  ⟨s₁.1, mem_sector_iff.mpr hm2⟩ := by
                intro h
                have hv := congrArg (Subtype.val : Sector n → ℕ) h
                dsimp only at hv
                have := sector_two_mul_ge s₁
                omega
              simp [hne_α, hne_t]
            · have hm1 := hmem_of_ge s₁ α₁ h1
              have hm2 := hmem_of_lt s₁ α₂ h2
              rw [stepEquiv_symm_of_ge s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_lt s₁ i₂ α₂ h2 hm2]
              have hne_α : α₁ ≠ α₂ := fun h ↦ h1 (h ▸ h2)
              have hne_t : (⟨s₁.1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                  ⟨s₁.1 - 1, mem_sector_iff.mpr hm2⟩ := by
                intro h
                have hv := congrArg (Subtype.val : Sector n → ℕ) h
                dsimp only at hv
                have := sector_two_mul_ge s₁
                omega
              simp [hne_α, hne_t]
            · have hm1 := hmem_of_ge s₁ α₁ h1
              rw [stepEquiv_symm_of_ge s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_ge s₁ i₂ α₂ h2 hm1]
              simp only [of_apply, ↓reduceDIte]
              have hrec := spechtDim_succ_eq (sector_two_mul_ge s₁) (sector_le s₁)
              have hlt1 : α₁.1 - spechtDim n (s₁.1 - 1) < spechtDim n s₁.1 := by
                have := α₁.2; omega
              have hlt2 : α₂.1 - spechtDim n (s₁.1 - 1) < spechtDim n s₁.1 := by
                have := α₂.2; omega
              have hα_iff :
                  (⟨α₁.1 - spechtDim n (s₁.1 - 1), hlt1⟩ : Fin (spechtDim n s₁.1)) =
                    ⟨α₂.1 - spechtDim n (s₁.1 - 1), hlt2⟩ ↔ α₁ = α₂ := by
                simp only [Fin.ext_iff]
                constructor <;> intro h <;> omega
              by_cases hα : α₁ = α₂
              · rw [ite_eq_left hα, ite_eq_left (hα_iff.mpr hα)]
                dsimp only [midBlock]
                rw [Matrix.smul_apply, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
                  smul_eq_mul]
                have hd_pos : 0 < 2 * s₁.1 - n := by
                  have := sector_two_mul_ge s₁; omega
                set d' := 2 * s₁.1 - (n + 1) with hd'_def
                have hd_eq : 2 * s₁.1 - n = d' + 1 := by omega
                have hq_eq : n + 1 - s₁.1 = (n - s₁.1) + 1 := by omega
                rw [hq_eq, pow_succ, mul_assoc]
                congr 1
                have hcg_eq :
                    ∀ (d : ℕ) (hd : d = d' + 1) (a b : Fin d),
                      cgBottomBlock T d a b =
                        T.det * symPowerMatrix d' T ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := by
                  intro d hd a b
                  subst hd
                  rw [cgBottomBlock_succ, Matrix.smul_apply, smul_eq_mul]
                exact hcg_eq (2 * s₁.1 - n) hd_eq _ _
              · rw [ite_eq_right hα, ite_eq_right (mt hα_iff.mp hα)]
          · rw [schurBlockDiag_apply_ne (p := ⟨s₁, i₁, α₁⟩) (q := ⟨s₂, i₂, α₂⟩) _ hs]
            have hne_val : s₁.1 ≠ s₂.1 := fun h ↦ hs (Subtype.ext h)
            by_cases h1 : α₁.1 < spechtDim n (s₁.1 - 1) <;>
              by_cases h2 : α₂.1 < spechtDim n (s₂.1 - 1)
            · have hm1 := hmem_of_lt s₁ α₁ h1
              have hm2 := hmem_of_lt s₂ α₂ h2
              rw [stepEquiv_symm_of_lt s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_lt s₂ i₂ α₂ h2 hm2]
              have hne_t : (⟨s₁.1 - 1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                  ⟨s₂.1 - 1, mem_sector_iff.mpr hm2⟩ := by
                intro h
                have hv := congrArg (Subtype.val : Sector n → ℕ) h
                dsimp only at hv
                have := sector_two_mul_ge s₁; have := sector_two_mul_ge s₂
                omega
              simp [hne_t]
            · have hm1 := hmem_of_lt s₁ α₁ h1
              have hm2 := hmem_of_ge s₂ α₂ h2
              rw [stepEquiv_symm_of_lt s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_ge s₂ i₂ α₂ h2 hm2]
              by_cases heq_t : s₁.1 - 1 = s₂.1
              · have hst : (⟨s₁.1 - 1, mem_sector_iff.mpr hm1⟩ : Sector n) =
                    ⟨s₂.1, mem_sector_iff.mpr hm2⟩ := Subtype.ext heq_t
                simp only [of_apply, dite_eq_left hst]
                split_ifs with hα
                · dsimp only [midBlock]
                  rw [Matrix.smul_apply, smul_eq_mul, fromBlocks_eqRec_inr_zero hst T, mul_zero]
                · rfl
              · have hne_t : (⟨s₁.1 - 1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                    ⟨s₂.1, mem_sector_iff.mpr hm2⟩ :=
                  fun h ↦ heq_t (congrArg (Subtype.val : Sector n → ℕ) h)
                simp [hne_t]
            · have hm1 := hmem_of_ge s₁ α₁ h1
              have hm2 := hmem_of_lt s₂ α₂ h2
              rw [stepEquiv_symm_of_ge s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_lt s₂ i₂ α₂ h2 hm2]
              by_cases heq_t : s₁.1 = s₂.1 - 1
              · have hst : (⟨s₁.1, mem_sector_iff.mpr hm1⟩ : Sector n) =
                    ⟨s₂.1 - 1, mem_sector_iff.mpr hm2⟩ := Subtype.ext heq_t
                simp only [of_apply, dite_eq_left hst]
                split_ifs with hα
                · dsimp only [midBlock]
                  rw [Matrix.smul_apply, smul_eq_mul, fromBlocks_eqRec_inl_zero hst T, mul_zero]
                · rfl
              · have hne_t : (⟨s₁.1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                    ⟨s₂.1 - 1, mem_sector_iff.mpr hm2⟩ :=
                  fun h ↦ heq_t (congrArg (Subtype.val : Sector n → ℕ) h)
                simp [hne_t]
            · have hm1 := hmem_of_ge s₁ α₁ h1
              have hm2 := hmem_of_ge s₂ α₂ h2
              rw [stepEquiv_symm_of_ge s₁ i₁ α₁ h1 hm1, stepEquiv_symm_of_ge s₂ i₂ α₂ h2 hm2]
              have hne_t : (⟨s₁.1, mem_sector_iff.mpr hm1⟩ : Sector n) ≠
                  ⟨s₂.1, mem_sector_iff.mpr hm2⟩ :=
                fun h ↦ hne_val (congrArg (Subtype.val : Sector n → ℕ) h)
              simp [hne_t]

end Papers.arxiv_2608_15870
