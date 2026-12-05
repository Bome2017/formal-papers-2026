module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22363.ChainComplexDefs

import Mathlib.Tactic.FinCases

/-!
# Tetra-Digit (TD) Quantum CSS Codes `[d_n, d_s, d_l, D]`

Formalizes the family of tetra-digit (TD) CSS codes `[d_n, d_s, d_l, D]` on `D`-dimensional
periodic hypercubic lattices of linear size `L` (`arXiv:2601.22363v1`, SM §S1 `sec:td`,
`QBP20260129.tex:250, 1241-1267`, Fig. S1) under standard Lean axioms:

1. **Cell geometry and TD CSS code (`TDCellIdx`, `TDZCheckIdx`, `tdCode`)**:
   qubits on `d_s`-cells, `X`-checks on `D`-cells acting on incident `d_s`-cells, and `Z`-checks on
   pairs of a `d_n`-cell and a `d_l`-dimensional coordinate subsystem `P`.
2. **Exact CSS commutation criterion (`tdCode_hX_mul_hZ_transpose`, `tdCode_commutes_iff`)**:
   proves that `(tdCode D L d_n d_s d_l).Commutes ↔ Even (Nat.choose (d_l - d_n) (d_s - d_n))`
   for `2 ≤ L` and `d_n ≤ d_s ≤ d_l ≤ D`.
3. **Check weights and X-cube specialization (`tdCode_xCheckWeight`, `tdCode_zCheckWeight`,
   `xcubeTDCode`, `xcubeTDCode_zCheck_redundant`)**:
   proves `X`-check weight `Nat.choose D d_s * 2 ^ (D - d_s)` (`12` for X-cube `[0, 1, 2, 3]`),
   `Z`-check weight `Nat.choose (d_l - d_n) (d_s - d_n) * 2 ^ (d_s - d_n)` (`4` for `d_s = d_n + 1`,
   `d_l = d_s + 1`), and local vertex redundancy `B_v^x + B_v^y + B_v^z = 0`.

## Main declarations

* `Papers.«arxiv-2601.22363».TDCellIdx`, `TDZCheckIdx`, `tdCode`, `tdCode_card_qubits`.
* `Papers.«arxiv-2601.22363».tdCode_hX_mul_hZ_transpose`, `tdCode_commutes_of_even_choose`,
  `tdCode_commutes_iff`, `tdCode_commutes_of_step_one`.
* `Papers.«arxiv-2601.22363».tdCode_xCheckWeight`, `tdCode_zCheckWeight`.
* `Papers.«arxiv-2601.22363».xcubeTDCode`, `xcubeTDCode_commutes`, `xcubeTDCode_xCheckWeight`,
  `xcubeTDCode_zCheckWeight`, `xcubeTDCode_zCheck_redundant`.

## Source correspondence

* `QBP20260129.tex:250, 1241-1267` (SM §S1, Fig. S1): definition of `[d_n, d_s, d_l, D]` TD codes,
  binomial commutation parity `Nat.choose (d_l - d_n) (d_s - d_n) ≡ 0 (mod 2)`, and X-cube
  `[0, 1, 2, 3]` / `[1, 2, 3, 4]` / `[D-2, D-1, D, D]` examples.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module QuantumCoding

/-! ### 1. Hypercubic Cell Indices and `[d_n, d_s, d_l, D]` TD CSS Code -/

section TDCodeDef

/-- Index of a `k`-cell on the `D`-dimensional periodic hypercubic lattice of linear size `L`:
an axis subset `S` of cardinality `k` and a base vertex `x : Fin D → Fin L`. -/
abbrev TDCellIdx (D L k : ℕ) : Type :=
  {S : Finset (Fin D) // S.card = k} × (Fin D → Fin L)

/-- Index of a `Z`-check in a `[d_n, d_s, d_l, D]` TD code: a `d_n`-cell `(N, v)` together with a
`d_l`-dimensional coordinate subsystem `P ⊇ N`. -/
abbrev TDZCheckIdx (D L d_n d_l : ℕ) : Type :=
  {NP : Finset (Fin D) × Finset (Fin D) //
    NP.1.card = d_n ∧ NP.2.card = d_l ∧ NP.1 ⊆ NP.2} × (Fin D → Fin L)

/-- Incidence matrix of `[d_n, d_s, d_l, D]` TD `X`-checks (`D`-cells vs `d_s`-cells). -/
def tdHXMatrix (D L d_s : ℕ) [NeZero L] :
    Matrix (Fin D → Fin L) (TDCellIdx D L d_s) (ZMod 2) :=
  Matrix.of fun c q ↦
    (∏ i ∈ q.1.1, if q.2 i = c i then (1 : ZMod 2) else 0) *
      (∏ i ∈ q.1.1ᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (q.2 i))

/-- Entrywise evaluation of `tdHXMatrix`. -/
@[simp]
theorem tdHXMatrix_apply (D L d_s : ℕ) [NeZero L] (c : Fin D → Fin L) (q : TDCellIdx D L d_s) :
    tdHXMatrix D L d_s c q =
      (∏ i ∈ q.1.1, if q.2 i = c i then (1 : ZMod 2) else 0) *
        (∏ i ∈ q.1.1ᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (q.2 i)) :=
  (rfl)

/-- Incidence matrix of `[d_n, d_s, d_l, D]` TD `Z`-checks (`(N, P, v)` vs `d_s`-cells). -/
def tdHZMatrix (D L d_n d_s d_l : ℕ) [NeZero L] :
    Matrix (TDZCheckIdx D L d_n d_l) (TDCellIdx D L d_s) (ZMod 2) :=
  Matrix.of fun z q ↦
    if z.1.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ z.1.1.2 then
      (∏ i ∈ (q.1.1 \ z.1.1.1)ᶜ, if q.2 i = z.2 i then (1 : ZMod 2) else 0) *
        (∏ i ∈ q.1.1 \ z.1.1.1, (rep1DCode L).δ (Pi.single (q.2 i) 1) (z.2 i))
    else 0

/-- Entrywise evaluation of `tdHZMatrix`. -/
@[simp]
theorem tdHZMatrix_apply (D L d_n d_s d_l : ℕ) [NeZero L] (z : TDZCheckIdx D L d_n d_l)
    (q : TDCellIdx D L d_s) :
    tdHZMatrix D L d_n d_s d_l z q =
      if z.1.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ z.1.1.2 then
        (∏ i ∈ (q.1.1 \ z.1.1.1)ᶜ, if q.2 i = z.2 i then (1 : ZMod 2) else 0) *
          (∏ i ∈ q.1.1 \ z.1.1.1, (rep1DCode L).δ (Pi.single (q.2 i) 1) (z.2 i))
      else 0 :=
  (rfl)

/-- The `[d_n, d_s, d_l, D]` tetra-digit (TD) quantum CSS code on a `D`-dimensional periodic
hypercubic lattice of linear size `L` (`QBP20260129.tex:1244-1253`). -/
def tdCode (D L d_n d_s d_l : ℕ) [NeZero L] :
    CSSCode (TDCellIdx D L d_s) (Fin D → Fin L) (TDZCheckIdx D L d_n d_l) where
  hX := tdHXMatrix D L d_s
  hZ := tdHZMatrix D L d_n d_s d_l

/-- Definitional unfolding of `tdCode`. -/
theorem tdCode_def (D L d_n d_s d_l : ℕ) [NeZero L] :
    tdCode D L d_n d_s d_l = ⟨tdHXMatrix D L d_s, tdHZMatrix D L d_n d_s d_l⟩ := (rfl)

/-- Physical qubit count of `tdCode D L d_n d_s d_l`: `Nat.choose D d_s * L ^ D`. -/
theorem tdCode_card_qubits (D L _d_n d_s _d_l : ℕ) :
    Fintype.card (TDCellIdx D L d_s) = Nat.choose D d_s * L ^ D := by
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_pi]
  simp [Finset.prod_const]

end TDCodeDef

/-! ### 2. Exact Commutation Criterion: `Even (Nat.choose (d_l - d_n) (d_s - d_n))` -/

section CommutationCriterion

private lemma finset_prod_split {α R : Type*} [Fintype α] [DecidableEq α] [CommMonoid R]
    (s : Finset α) (a b : α → R) :
    (∏ i : α, if i ∈ s then a i else b i) = (∏ i ∈ s, a i) * (∏ i ∈ sᶜ, b i) := by
  classical
  have h1 : (∏ i ∈ s, if i ∈ s then a i else b i) = ∏ i ∈ s, a i :=
    Finset.prod_congr rfl fun i hi ↦ ite_eq_left hi
  have h2 : (∏ i ∈ sᶜ, if i ∈ s then a i else b i) = ∏ i ∈ sᶜ, b i :=
    Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_compl.mp hi)
  rw [← Finset.prod_mul_prod_compl s, h1, h2]

private lemma sum_cell_incidence_inner {D L : ℕ} [NeZero L] (c v : Fin D → Fin L)
    (S N : Finset (Fin D)) (hNS : N ⊆ S) :
    (∑ x : Fin D → Fin L,
      ((∏ i ∈ S, if x i = c i then (1 : ZMod 2) else 0) *
        (∏ i ∈ Sᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (x i))) *
      ((∏ i ∈ (S \ N)ᶜ, if x i = v i then (1 : ZMod 2) else 0) *
        (∏ i ∈ S \ N, (rep1DCode L).δ (Pi.single (x i) 1) (v i)))) =
      (∏ i ∈ N, if c i = v i then (1 : ZMod 2) else 0) *
        (∏ i ∈ Nᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (v i)) := by
  classical
  let f : Fin D → Fin L → ZMod 2 := fun i u ↦
    (if i ∈ S then (if u = c i then 1 else 0) else (rep1DCode L).δ (Pi.single (c i) 1) u) *
      (if i ∈ S \ N then (rep1DCode L).δ (Pi.single u 1) (v i) else (if u = v i then 1 else 0))
  have hterm : ∀ x : Fin D → Fin L,
      ((∏ i ∈ S, if x i = c i then (1 : ZMod 2) else 0) *
        (∏ i ∈ Sᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (x i))) *
      ((∏ i ∈ (S \ N)ᶜ, if x i = v i then (1 : ZMod 2) else 0) *
        (∏ i ∈ S \ N, (rep1DCode L).δ (Pi.single (x i) 1) (v i))) =
      ∏ i : Fin D, f i (x i) := fun x ↦ by
    have hA : (∏ i ∈ S, if x i = c i then (1 : ZMod 2) else 0) *
        (∏ i ∈ Sᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (x i)) =
        ∏ i : Fin D, if i ∈ S then (if x i = c i then 1 else 0)
          else (rep1DCode L).δ (Pi.single (c i) 1) (x i) :=
      (finset_prod_split S _ _).symm
    have hB : (∏ i ∈ (S \ N)ᶜ, if x i = v i then (1 : ZMod 2) else 0) *
        (∏ i ∈ S \ N, (rep1DCode L).δ (Pi.single (x i) 1) (v i)) =
        ∏ i : Fin D, if i ∈ S \ N then (rep1DCode L).δ (Pi.single (x i) 1) (v i)
          else (if x i = v i then 1 else 0) := by
      rw [mul_comm]
      exact (finset_prod_split (S \ N) _ _).symm
    rw [hA, hB, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i u ↦ f i u)]
  have hfac : ∀ i : Fin D, (∑ u : Fin L, f i u) =
      if i ∈ N then (if c i = v i then 1 else 0)
      else (rep1DCode L).δ (Pi.single (c i) 1) (v i) := fun i ↦ by
    by_cases hiN : i ∈ N
    · have hiS : i ∈ S := hNS hiN
      have hiSN : i ∉ S \ N := fun h ↦ (Finset.mem_sdiff.mp h).2 hiN
      rw [ite_eq_left hiN, Finset.sum_eq_single (c i)]
      · simp only [f, ite_eq_left hiS, ite_eq_right hiSN, ↓reduceIte, one_mul]
      · intro u _ huc; simp only [f, ite_eq_left hiS, ite_eq_right huc, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ (c i)) hm
    · rw [ite_eq_right hiN]
      by_cases hiS : i ∈ S
      · have hiSN : i ∈ S \ N := Finset.mem_sdiff.mpr ⟨hiS, hiN⟩
        rw [Finset.sum_eq_single (c i)]
        · simp only [f, ite_eq_left hiS, ite_eq_left hiSN, ↓reduceIte, one_mul]
        · intro u _ huc; simp only [f, ite_eq_left hiS, ite_eq_right huc, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ (c i)) hm
      · have hiSN : i ∉ S \ N := fun h ↦ hiS (Finset.mem_sdiff.mp h).1
        rw [Finset.sum_eq_single (v i)]
        · simp only [f, ite_eq_right hiS, ite_eq_right hiSN, ↓reduceIte, mul_one]
        · intro u _ huv; simp only [f, ite_eq_right hiSN, ite_eq_right huv, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ (v i)) hm
  simp_rw [hfac]
  exact finset_prod_split N _ _

private lemma card_intermediate_subsets {D d_n d_s d_l : ℕ} {N P : Finset (Fin D)}
    (hNP : N ⊆ P) (hN : N.card = d_n) (hP : P.card = d_l) (hns : d_n ≤ d_s) :
    (Finset.univ.filter fun S : {S : Finset (Fin D) // S.card = d_s} ↦ N ⊆ S.1 ∧ S.1 ⊆ P).card =
      Nat.choose (d_l - d_n) (d_s - d_n) := by
  classical
  let s1 := Finset.univ.filter fun S : {S : Finset (Fin D) // S.card = d_s} ↦ N ⊆ S.1 ∧ S.1 ⊆ P
  let s2 := (P \ N).powersetCard (d_s - d_n)
  have hbij : s1.card = s2.card := by
    refine Finset.card_bij (fun S _ ↦ S.1 \ N) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
        (fun T hT ↦ ?_)
    · rcases (Finset.mem_filter.mp hS).2 with ⟨hNS, hSP⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSP Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hNS, S.2, hN]⟩
    · have h1 := (Finset.mem_filter.mp hS₁).2.1
      have h2 := (Finset.mem_filter.mp hS₂).2.1
      apply Subtype.ext
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · rcases Finset.mem_powersetCard.mp hT with ⟨hTPN, hTc⟩
      have hdisj : Disjoint T N := disjoint_sdiff_self_left.mono_left hTPN
      have hcard : (T ∪ N).card = d_s := by
        rw [Finset.card_union_of_disjoint hdisj, hTc, hN]; omega
      refine ⟨⟨T ∪ N, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
        Finset.union_subset (hTPN.trans Finset.sdiff_subset) hNP⟩, ?_⟩
      simpa using Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hNP, hP, hN]

/-- Exact entrywise formula for `hX * hZᵀ` of `tdCode D L d_n d_s d_l` when `d_n ≤ d_s`. -/
theorem tdCode_hX_mul_hZ_transpose (D L d_n d_s d_l : ℕ) [NeZero L] (hns : d_n ≤ d_s)
    (c : Fin D → Fin L) (z : TDZCheckIdx D L d_n d_l) :
    ((tdCode D L d_n d_s d_l).hX * (tdCode D L d_n d_s d_l).hZᵀ) c z =
      (Nat.choose (d_l - d_n) (d_s - d_n) : ZMod 2) *
        ((∏ i ∈ z.1.1.1, if c i = z.2 i then (1 : ZMod 2) else 0) *
          (∏ i ∈ z.1.1.1ᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (z.2 i))) := by
  classical
  rcases z with ⟨⟨⟨N, P⟩, hN, hP, hNP⟩, v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [tdCode_def, Matrix.transpose_apply, tdHXMatrix_apply, tdHZMatrix_apply]
  have hS : ∀ S : {S : Finset (Fin D) // S.card = d_s},
      (∑ x : Fin D → Fin L,
        ((∏ i ∈ S.1, if x i = c i then (1 : ZMod 2) else 0) *
          (∏ i ∈ S.1ᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (x i))) *
        if N ⊆ S.1 ∧ S.1 ⊆ P then
          (∏ i ∈ (S.1 \ N)ᶜ, if x i = v i then (1 : ZMod 2) else 0) *
            (∏ i ∈ S.1 \ N, (rep1DCode L).δ (Pi.single (x i) 1) (v i))
        else 0) =
      if N ⊆ S.1 ∧ S.1 ⊆ P then
        (∏ i ∈ N, if c i = v i then (1 : ZMod 2) else 0) *
          (∏ i ∈ Nᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (v i))
      else 0 := fun S ↦ by
    by_cases h : N ⊆ S.1 ∧ S.1 ⊆ P
    · simp_rw [ite_eq_left h]
      exact sum_cell_incidence_inner c v S.1 N h.1
    · simp_rw [ite_eq_right h]
      simp only [mul_zero, Finset.sum_const_zero]
  simp_rw [hS, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_intermediate_subsets hNP hN hP hns]

/-- `tdCode D L d_n d_s d_l` satisfies CSS commutativity whenever `d_n ≤ d_s` and
`Even (Nat.choose (d_l - d_n) (d_s - d_n))`. -/
theorem tdCode_commutes_of_even_choose (D L d_n d_s d_l : ℕ) [NeZero L] (hns : d_n ≤ d_s)
    (heven : Even (Nat.choose (d_l - d_n) (d_s - d_n))) :
    (tdCode D L d_n d_s d_l).Commutes := by
  rw [CSSCode.commutes_iff]
  ext c z
  rw [tdCode_hX_mul_hZ_transpose D L d_n d_s d_l hns, Matrix.zero_apply]
  have hz : (Nat.choose (d_l - d_n) (d_s - d_n) : ZMod 2) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp heven)
  rw [hz, zero_mul]

private lemma rep1D_δ_single_self_eq_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : Fin L) :
    (rep1DCode L).δ (Pi.single u 1) u = 1 := by
  have hne : u ≠ u + 1 := fun h ↦ by
    have h1 : (0 : Fin L) = 1 := add_left_cancel ((add_zero u).trans h)
    have hval := congrArg Fin.val h1
    change 0 = 1 % L at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    exact Nat.zero_ne_one hval
  rw [rep1DCode_δ_single, ite_eq_left rfl, ite_eq_right hne, add_zero]

/-- **Exact CSS commutation criterion (`QBP20260129.tex:1253`)**: for `2 ≤ L` and
`d_n ≤ d_s ≤ d_l ≤ D`,
`(tdCode D L d_n d_s d_l).Commutes ↔ Even (Nat.choose (d_l - d_n) (d_s - d_n))`. -/
theorem tdCode_commutes_iff (D L d_n d_s d_l : ℕ) [NeZero L] (hL : 2 ≤ L)
    (hns : d_n ≤ d_s) (hsl : d_s ≤ d_l) (hlD : d_l ≤ D) :
    (tdCode D L d_n d_s d_l).Commutes ↔ Even (Nat.choose (d_l - d_n) (d_s - d_n)) := by
  refine ⟨fun hcomm ↦ ?_, tdCode_commutes_of_even_choose D L d_n d_s d_l hns⟩
  obtain ⟨P, hP_sub, hP_card⟩ :=
    Finset.exists_subset_card_eq (by simp; omega : d_l ≤ (Finset.univ : Finset (Fin D)).card)
  obtain ⟨N, hNP, hN_card⟩ := Finset.exists_subset_card_eq (by rw [hP_card]; omega : d_n ≤ P.card)
  let c : Fin D → Fin L := fun _ ↦ 0
  let z : TDZCheckIdx D L d_n d_l := ⟨⟨(N, P), hN_card, hP_card, hNP⟩, c⟩
  have h0 := congrArg (fun M : Matrix _ _ (ZMod 2) ↦ M c z) hcomm
  rw [tdCode_hX_mul_hZ_transpose D L d_n d_s d_l hns, Matrix.zero_apply] at h0
  have h1 : (∏ i ∈ N, if c i = c i then (1 : ZMod 2) else 0) *
      (∏ i ∈ Nᶜ, (rep1DCode L).δ (Pi.single (c i) 1) (c i)) = 1 := by
    simp [rep1D_δ_single_self_eq_one hL]
  rw [h1, mul_one] at h0
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h0)

/-- Any TD code with `d_s = d_n + 1` and `d_l = d_s + 1` (`d_l - d_n = 2`) commutes. -/
theorem tdCode_commutes_of_step_one (D L d_n : ℕ) [NeZero L] :
    (tdCode D L d_n (d_n + 1) (d_n + 2)).Commutes :=
  tdCode_commutes_of_even_choose D L d_n (d_n + 1) (d_n + 2) (Nat.le_succ d_n)
    (by rw [show d_n + 2 - d_n = 2 by omega, show d_n + 1 - d_n = 1 by omega]; decide)

end CommutationCriterion

/-! ### 3. Check Weights and X-Cube `[0, 1, 2, 3]` Specialization -/

section CheckWeightsAndXCube

private lemma fin_add_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : Fin L) : u + 1 ≠ u := by
  intro h
  have h1 : (1 : Fin L) = 0 := add_left_cancel (h.trans (add_zero u).symm)
  have hval := congrArg Fin.val h1
  change 1 % L = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  exact Nat.one_ne_zero hval

private lemma fin_sub_one_ne_self {L : ℕ} [NeZero L] (hL : 2 ≤ L) (u : Fin L) : u - 1 ≠ u := by
  intro h
  have h1 : u = u + 1 := eq_add_of_sub_eq h
  exact fin_add_one_ne_self hL u h1.symm

private lemma card_prod_bool_eq {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (f : α → Fin L) :
    Fintype.card {x : α → Fin L // ∀ i, x i = f i ∨ x i = f i + 1} = 2 ^ Fintype.card α := by
  classical
  let e : {x : α → Fin L // ∀ i, x i = f i ∨ x i = f i + 1} ≃ (α → Bool) :=
    { toFun := fun ⟨x, _⟩ i ↦ decide (x i = f i)
      invFun := fun b ↦ ⟨fun i ↦ if b i then f i else f i + 1, fun i ↦ by
        cases hbi : b i <;> simp [hbi]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun i ↦ by
        rcases hx i with h | h <;> simp [h, fin_add_one_ne_self hL])
      right_inv := fun b ↦ funext fun i ↦ by
        cases hbi : b i <;> simp [hbi, fin_add_one_ne_self hL] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

/-- Support size (weight) of every `X`-check `c` of `tdCode D L d_n d_s d_l` (`2 ≤ L`, `d_s ≤ D`):
`Nat.choose D d_s * 2 ^ (D - d_s)`. -/
theorem tdCode_xCheckWeight (D L d_n d_s d_l : ℕ) [NeZero L] (hL : 2 ≤ L) (_hsD : d_s ≤ D)
    (c : Fin D → Fin L) :
    (Finset.univ.filter fun q : TDCellIdx D L d_s ↦
      (tdCode D L d_n d_s d_l).hX c q ≠ 0).card = Nat.choose D d_s * 2 ^ (D - d_s) := by
  classical
  let s := Finset.univ.filter fun q : TDCellIdx D L d_s ↦
    (tdCode D L d_n d_s d_l).hX c q ≠ 0
  have hmem : ∀ q : TDCellIdx D L d_s,
      q ∈ s ↔ (∀ i ∈ q.1.1, q.2 i = c i) ∧ (∀ i ∈ q.1.1ᶜ, q.2 i = c i ∨ q.2 i = c i + 1) := by
    intro ⟨S, x⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, tdCode_def, tdHXMatrix_apply,
      mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    refine and_congr (forall₂_congr fun i _ ↦ by split_ifs <;> simp [*])
      (forall₂_congr fun i _ ↦ ?_)
    rw [rep1DCode_δ_single]
    by_cases h1 : x i = c i
    · rw [ite_eq_left h1, ite_eq_right (h1 ▸ (fin_add_one_ne_self hL (c i)).symm), add_zero]
      simp [h1]
    · by_cases h2 : x i = c i + 1
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        simp [h2]
      · simp [h1, h2]
  let T := Σ S : {S : Finset (Fin D) // S.card = d_s},
    {y : ↑(S.1ᶜ) → Fin L // ∀ i, y i = c i.1 ∨ y i = c i.1 + 1}
  let e : {q : TDCellIdx D L d_s // q ∈ s} ≃ T :=
    { toFun := fun ⟨⟨S, x⟩, hq⟩ ↦
        ⟨S, ⟨fun i ↦ x i.1, fun i ↦ ((hmem ⟨S, x⟩).mp hq).2 i.1 i.2⟩⟩
      invFun := fun ⟨S, ⟨y, hy⟩⟩ ↦
        ⟨⟨S, fun i ↦ if hi : i ∈ S.1 then c i else y ⟨i, Finset.mem_compl.mpr hi⟩⟩,
          (hmem _).mpr ⟨fun i hi ↦ by simp [hi],
            fun i hi ↦ by simp [Finset.mem_compl.mp hi, hy ⟨i, hi⟩]⟩⟩
      left_inv := fun ⟨⟨S, x⟩, hq⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ by
        by_cases hi : i ∈ S.1
        · simp [hi, (((hmem ⟨S, x⟩).mp hq).1 i hi).symm]
        · simp [hi]))
      right_inv := fun ⟨S, ⟨y, hy⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨i, hi⟩ ↦ by
        simp [Finset.mem_compl.mp hi]))) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ S : {S : Finset (Fin D) // S.card = d_s},
      Fintype.card {y : ↑(S.1ᶜ) → Fin L // ∀ i, y i = c i.1 ∨ y i = c i.1 + 1} =
        2 ^ (D - d_s) := fun S ↦ by
    rw [card_prod_bool_eq hL, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, S.2]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
    smul_eq_mul]

/-- Support size (weight) of every `Z`-check `z` of `tdCode D L d_n d_s d_l` (`2 ≤ L`,
`d_n ≤ d_s ≤ d_l`): `Nat.choose (d_l - d_n) (d_s - d_n) * 2 ^ (d_s - d_n)`. -/
theorem tdCode_zCheckWeight (D L d_n d_s d_l : ℕ) [NeZero L] (hL : 2 ≤ L)
    (hns : d_n ≤ d_s) (_hsl : d_s ≤ d_l) (z : TDZCheckIdx D L d_n d_l) :
    (Finset.univ.filter fun q : TDCellIdx D L d_s ↦
      (tdCode D L d_n d_s d_l).hZ z q ≠ 0).card =
      Nat.choose (d_l - d_n) (d_s - d_n) * 2 ^ (d_s - d_n) := by
  classical
  rcases z with ⟨⟨⟨N, P⟩, hN, hP, hNP⟩, v⟩
  let s := Finset.univ.filter fun q : TDCellIdx D L d_s ↦
    (tdCode D L d_n d_s d_l).hZ ⟨⟨(N, P), hN, hP, hNP⟩, v⟩ q ≠ 0
  have hmem : ∀ q : TDCellIdx D L d_s,
      q ∈ s ↔ (N ⊆ q.1.1 ∧ q.1.1 ⊆ P) ∧ (∀ i ∈ (q.1.1 \ N)ᶜ, q.2 i = v i) ∧
        (∀ i ∈ q.1.1 \ N, q.2 i = v i ∨ q.2 i = v i - 1) := by
    intro ⟨S, x⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, tdCode_def, tdHZMatrix_apply]
    by_cases hsub : N ⊆ S.1 ∧ S.1 ⊆ P
    · rw [ite_eq_left hsub]
      simp only [hsub, true_and, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
      refine and_congr (forall₂_congr fun i _ ↦ by split_ifs <;> simp [*])
        (forall₂_congr fun i _ ↦ ?_)
      rw [rep1DCode_δ_single]
      have hsub_eq : v i = x i + 1 ↔ x i = v i - 1 := by
        rw [eq_comm, eq_sub_iff_add_eq]
      by_cases h1 : v i = x i
      · rw [ite_eq_left h1, ite_eq_right fun h ↦ fin_add_one_ne_self hL (x i) (h.symm.trans h1),
          add_zero]
        simp [h1.symm]
      · by_cases h2 : v i = x i + 1
        · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
          simp [hsub_eq.mp h2]
        · simp [h1, h2, Ne.symm h1, hsub_eq.not.mp h2]
    · simp [hsub]
  let S₀ := {S : Finset (Fin D) // S.card = d_s ∧ N ⊆ S ∧ S ⊆ P}
  let T := Σ S : S₀,
    {y : ↑(S.1 \ N) → Fin L // ∀ i, y i = v i.1 ∨ y i = v i.1 - 1}
  have card_sub_eq : ∀ (S : Finset (Fin D)),
      Fintype.card {y : ↑(S \ N) → Fin L // ∀ i, y i = v i.1 ∨ y i = v i.1 - 1} =
        2 ^ (S \ N).card := fun S ↦ by
    have hshift : ∀ i : ↑(S \ N), ∀ u : Fin L,
        (u = v i.1 ∨ u = v i.1 - 1) ↔ (u = (v i.1 - 1) ∨ u = (v i.1 - 1) + 1) := by
      intro i u; simp [sub_add_cancel, or_comm]
    let eqv : {y : ↑(S \ N) → Fin L // ∀ i, y i = v i.1 ∨ y i = v i.1 - 1} ≃
        {y : ↑(S \ N) → Fin L // ∀ i, y i = (v i.1 - 1) ∨ y i = (v i.1 - 1) + 1} :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y, fun i ↦ (hshift i (y i)).mp (hy i)⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, fun i ↦ (hshift i (y i)).mpr (hy i)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, card_prod_bool_eq hL, Fintype.card_coe]
  let e : {q : TDCellIdx D L d_s // q ∈ s} ≃ T :=
    { toFun := fun ⟨⟨S, x⟩, hq⟩ ↦
        let hm := (hmem ⟨S, x⟩).mp hq
        ⟨⟨S.1, S.2, hm.1⟩, ⟨fun i ↦ x i.1, fun i ↦ hm.2.2 i.1 i.2⟩⟩
      invFun := fun ⟨S, ⟨y, hy⟩⟩ ↦
        ⟨⟨⟨S.1, S.2.1⟩, fun i ↦ if hi : i ∈ S.1 \ N then y ⟨i, hi⟩ else v i⟩,
          (hmem _).mpr ⟨S.2.2, fun i hi ↦ by simp [Finset.mem_compl.mp hi],
            fun i hi ↦ by simp [hi, hy ⟨i, hi⟩]⟩⟩
      left_inv := fun ⟨⟨S, x⟩, hq⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ by
        by_cases hi : i ∈ S.1 \ N
        · simp [hi]
        · simp [hi, (((hmem ⟨S, x⟩).mp hq).2.1 i (Finset.mem_compl.mpr hi)).symm]))
      right_inv := fun ⟨S, ⟨y, hy⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ⟨i, hi⟩ ↦ by
        simp [hi]))) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ S : S₀,
      Fintype.card {y : ↑(S.1 \ N) → Fin L // ∀ i, y i = v i.1 ∨ y i = v i.1 - 1} =
        2 ^ (d_s - d_n) := fun S ↦ by
    rw [card_sub_eq, Finset.card_sdiff_of_subset S.2.2.1, S.2.1, hN]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hS₀ : Fintype.card S₀ =
      (Finset.univ.filter fun S : {S : Finset (Fin D) // S.card = d_s} ↦
        N ⊆ S.1 ∧ S.1 ⊆ P).card := by
    let es : S₀ ≃
        {S : {S : Finset (Fin D) // S.card = d_s} // N ⊆ S.1 ∧ S.1 ⊆ P} :=
      { toFun := fun ⟨S, hc, h1, h2⟩ ↦ ⟨⟨S, hc⟩, h1, h2⟩
        invFun := fun ⟨⟨S, hc⟩, h1, h2⟩ ↦ ⟨S, hc, h1, h2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr es, Fintype.card_subtype]
  rw [hS₀, card_intermediate_subsets hNP hN hP hns]

/-- The `[0, 1, 2, 3]` X-cube tetra-digit CSS code on a 3D cubic lattice (`QBP20260129.tex:1255`,
Fig. S1(a)). -/
def xcubeTDCode (L : ℕ) [NeZero L] :
    CSSCode (TDCellIdx 3 L 1) (Fin 3 → Fin L) (TDZCheckIdx 3 L 0 2) :=
  tdCode 3 L 0 1 2

/-- Definitional unfolding of `xcubeTDCode`. -/
theorem xcubeTDCode_def (L : ℕ) [NeZero L] :
    xcubeTDCode L = tdCode 3 L 0 1 2 := (rfl)

/-- X-cube TD code commutes for every `[NeZero L]`. -/
theorem xcubeTDCode_commutes (L : ℕ) [NeZero L] : (xcubeTDCode L).Commutes :=
  tdCode_commutes_of_step_one 3 L 0

/-- Every cube `X`-check `A_c` of `xcubeTDCode L` (`2 ≤ L`) has weight `12`. -/
theorem xcubeTDCode_xCheckWeight (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c : Fin 3 → Fin L) :
    (Finset.univ.filter fun q : TDCellIdx 3 L 1 ↦ (xcubeTDCode L).hX c q ≠ 0).card = 12 := by
  rw [xcubeTDCode]
  exact tdCode_xCheckWeight 3 L 0 1 2 hL (by decide) c

/-- Every vertex `Z`-check `B_v^μ` of `xcubeTDCode L` (`2 ≤ L`) has weight `4`. -/
theorem xcubeTDCode_zCheckWeight (L : ℕ) [NeZero L] (hL : 2 ≤ L) (z : TDZCheckIdx 3 L 0 2) :
    (Finset.univ.filter fun q : TDCellIdx 3 L 1 ↦ (xcubeTDCode L).hZ z q ≠ 0).card = 4 := by
  rw [xcubeTDCode]
  exact tdCode_zCheckWeight 3 L 0 1 2 hL (by decide) (by decide) z

/-- Local redundancy of the three `Z`-checks at any vertex `v` in `xcubeTDCode L`
(`QBP20260129.tex:1255`): `B_v^x + B_v^y + B_v^z = 0`. -/
theorem xcubeTDCode_zCheck_redundant (L : ℕ) [NeZero L] (v : Fin 3 → Fin L) :
    (xcubeTDCode L).hZ ⟨⟨(∅, {1, 2}), by decide, by decide, Finset.empty_subset _⟩, v⟩ +
      (xcubeTDCode L).hZ ⟨⟨(∅, {0, 2}), by decide, by decide, Finset.empty_subset _⟩, v⟩ +
      (xcubeTDCode L).hZ ⟨⟨(∅, {0, 1}), by decide, by decide, Finset.empty_subset _⟩, v⟩ = 0 := by
  ext ⟨⟨S, hS⟩, x⟩
  simp only [xcubeTDCode, tdCode_def, Pi.add_apply, Pi.zero_apply, tdHZMatrix_apply]
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Finset.empty_subset, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, or_false, or_true,
      and_self, and_false, ↓reduceIte, zero_add, add_zero] <;>
    exact CharTwo.add_self_eq_zero _

/-- Failure of commutation when the binomial parity condition is violated (`[0, 1, 3, 4]`,
`Nat.choose 3 1 = 3` is odd, non-vacuity witness for `tdCode_commutes_iff`). -/
theorem tdCode_commutes_step_two_false : ¬ (tdCode 4 2 0 1 3).Commutes := by
  rw [tdCode_commutes_iff 4 2 0 1 3 (by decide) (by decide) (by decide) (by decide)]
  decide

end CheckWeightsAndXCube

end Papers.arxiv_2601_22363
