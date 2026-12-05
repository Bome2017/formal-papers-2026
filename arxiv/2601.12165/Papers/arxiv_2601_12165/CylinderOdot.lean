module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.IrreducibleEstimates
public import Papers.arxiv_2601_12165.WavefunctionExpansions

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cylinder Shift-Concatenation Product `⊙` and Irreducible Wavefunction Bounds

Formalization of the cylinder shift-concatenation product `⊙` (`eq:productSlater`,
`eq:Slaterfact`), the `q`-symmetrized tensor product `⊗_q` on `CylSectorSpace`, the irreducible
cylinder state `cylIrredWavefn` (`eq:irredexp`), and its exponential norm-square decay bounds
(`eq:normirrep` and `q ≥ 2` slack form) from Sections 1.3 (`FQHS_as_MPS_Arxiv.tex`,
lines 426--466) and 3.4 of Severin Schraven and Simone Warzel, *"Fractional Quantum Hall States:
Infinite Matrix Product Representation and its Implications"* (`arXiv:2601.12165v1`).

## Formalization Notes

- In `FQHS_as_MPS_Arxiv.tex` (lines 433--434), the displayed shift formula
  `T_{b^{(1)}, N_1} λ^{(2)}` writes shift `q(N_1 - 1) + |b^{(1)}|` instead of the true orbital
  offset `q N_1 + b^{(1)}_{N_1}` (`partConcat` / `lem:Deltafact`).
  `literal_T_shift_overlap_counterexample` proves that for `q = 1`, `N₁ = 2`, `b₁ = (0, 2)`,
  `b₂ = (0)`, the literal formula collides at orbital `3`, breaking fermionic strict
  monotonicity and contradicting `rootPart_bConcat` (`4`). See `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate Papers.arxiv_2601_12165

/-! ### 1. Ordered Partition Shifting and Concatenation Helpers -/

section ShiftAndConcat

/-- Shift every part of an ordered partition `lam : OrdPartition N` upward by `S : ℕ`. -/
def shiftOrdPart (S : ℕ) {N : ℕ} (lam : OrdPartition N) : OrdPartition N where
  toFun i := S + lam i
  monotone' _ _ hij := Nat.add_le_add_left (lam.monotone hij) S

/-- Definitional unfolding lemma for `shiftOrdPart`. -/
theorem shiftOrdPart_def (S : ℕ) {N : ℕ} (lam : OrdPartition N) :
    shiftOrdPart S lam =
      ⟨fun i ↦ S + lam i, fun _ _ hij ↦ Nat.add_le_add_left (lam.monotone hij) S⟩ := by rfl

/-- Evaluation of a shifted ordered partition. -/
@[simp] theorem shiftOrdPart_apply (S : ℕ) {N : ℕ} (lam : OrdPartition N) (i : Fin N) :
    shiftOrdPart S lam i = S + lam i := by rfl

/-- Shifting by `0` leaves an ordered partition unchanged. -/
@[simp] theorem shiftOrdPart_zero {N : ℕ} (lam : OrdPartition N) : shiftOrdPart 0 lam = lam := by
  ext i; simp

/-- Composition law for ordered partition shifts. -/
theorem shiftOrdPart_add (S₁ S₂ : ℕ) {N : ℕ} (lam : OrdPartition N) :
    shiftOrdPart (S₁ + S₂) lam = shiftOrdPart S₁ (shiftOrdPart S₂ lam) := by
  ext i; simp [add_assoc]

/-- Shifting preserves strict monotonicity. -/
theorem shiftOrdPart_strictMono (S : ℕ) {N : ℕ} {lam : OrdPartition N}
    (h : StrictMono lam) : StrictMono (shiftOrdPart S lam) :=
  fun _ _ hij ↦ Nat.add_lt_add_left (h hij) S

/-- Shifting preserves and reflects strict monotonicity. -/
theorem shiftOrdPart_strictMono_iff (S : ℕ) {N : ℕ} {lam : OrdPartition N} :
    StrictMono (shiftOrdPart S lam) ↔ StrictMono lam :=
  ⟨fun h _ _ hij ↦ Nat.lt_of_add_lt_add_left (h hij), shiftOrdPart_strictMono S⟩

/-- Shifting is injective on ordered partitions of fixed length. -/
theorem shiftOrdPart_injective (S : ℕ) {N : ℕ} :
    Function.Injective (shiftOrdPart S (N := N)) := fun _ _ h ↦
  OrdPartition.ext (funext fun i ↦ Nat.add_left_cancel (congrArg (fun x : OrdPartition N ↦ x i) h))

/-- Occupation numbers of `shiftOrdPart S lam` at `S + j` equal `lam.occ j`. -/
theorem shiftOrdPart_occ_add (S : ℕ) {N : ℕ} (lam : OrdPartition N) (j : ℕ) :
    (shiftOrdPart S lam).occ (S + j) = lam.occ j := by
  simp only [OrdPartition.occ_def, shiftOrdPart_apply, Nat.add_left_cancel_iff]

/-- Occupation numbers of `shiftOrdPart S lam` vanish strictly below `S`. -/
theorem shiftOrdPart_occ_lt (S : ℕ) {N : ℕ} (lam : OrdPartition N) {j : ℕ} (hj : j < S) :
    (shiftOrdPart S lam).occ j = 0 := by
  rw [OrdPartition.occ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp only [shiftOrdPart_apply]; omega

/-- Occupation factorial is invariant under shifting all parts by `S`. -/
@[simp] theorem shiftOrdPart_occFact (S : ℕ) {N : ℕ} (lam : OrdPartition N) :
    (shiftOrdPart S lam).occFact = lam.occFact := by
  let M : ℕ := Finset.univ.sup lam.toFun
  have hM : ∀ i : Fin N, lam i ≤ M := fun i ↦ Finset.le_sup (f := lam.toFun) (Finset.mem_univ i)
  have hSM : ∀ i : Fin N, shiftOrdPart S lam i ≤ S + M := fun i ↦ Nat.add_le_add_left (hM i) S
  rw [(shiftOrdPart S lam).occFact_eq_prod_of_le hSM, lam.occFact_eq_prod_of_le hM,
    add_assoc, Finset.prod_range_add]
  have hlow : ∏ j ∈ Finset.range S, Nat.factorial ((shiftOrdPart S lam).occ j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [shiftOrdPart_occ_lt S lam (Finset.mem_range.mp hj), Nat.factorial_zero]
  rw [hlow, one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [shiftOrdPart_occ_add]

/-- Shift a sector partition upward by `S : ℕ`. -/
def shiftSectorPart (S : ℕ) {q N : ℕ} (lam : SectorPart q N) : SectorPart q N :=
  ⟨shiftOrdPart S lam.1, fun hq ↦ shiftOrdPart_strictMono S (lam.2 hq)⟩

/-- Definitional unfolding lemma for `shiftSectorPart`. -/
theorem shiftSectorPart_def (S : ℕ) {q N : ℕ} (lam : SectorPart q N) :
    shiftSectorPart S lam =
      ⟨shiftOrdPart S lam.1, fun hq ↦ shiftOrdPart_strictMono S (lam.2 hq)⟩ := by rfl

/-- Underlying ordered partition of `shiftSectorPart`. -/
@[simp] theorem shiftSectorPart_coe (S : ℕ) {q N : ℕ} (lam : SectorPart q N) :
    (shiftSectorPart S lam).1 = shiftOrdPart S lam.1 := by rfl

/-- Shifting by `0` is the identity on `SectorPart`. -/
@[simp] theorem shiftSectorPart_zero {q N : ℕ} (lam : SectorPart q N) :
    shiftSectorPart 0 lam = lam := by ext i; simp

/-- Composition law for sector partition shifts. -/
theorem shiftSectorPart_add (S₁ S₂ : ℕ) {q N : ℕ} (lam : SectorPart q N) :
    shiftSectorPart (S₁ + S₂) lam = shiftSectorPart S₁ (shiftSectorPart S₂ lam) := by
  ext i; simp [add_assoc]

/-- Shifting is injective on `SectorPart q N`. -/
theorem shiftSectorPart_injective (S : ℕ) {q N : ℕ} :
    Function.Injective (shiftSectorPart S (q := q) (N := N)) :=
  fun _ _ h ↦ SectorPart.ext (shiftOrdPart_injective S (congrArg Subtype.val h))

/-- Last entry of a concatenated void partition `bConcat b₁ b₂`. -/
theorem bConcat_lastVal {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂) :
    (bConcat b₁ b₂).lastVal = b₁.lastVal + b₂.lastVal := by
  by_cases hN₂ : 0 < N₂
  · have hlt : N₁ ≤ N₁ + N₂ - 1 := by omega
    rw [(bConcat b₁ b₂).lastVal_of_pos (by omega), b₂.lastVal_of_pos hN₂,
      bConcat_apply_ge b₁ b₂ hlt]
    congr 2; exact Fin.ext (by simp; omega)
  · obtain rfl : N₂ = 0 := Nat.eq_zero_of_not_pos hN₂
    rw [b₂.lastVal_zero, Nat.add_zero b₁.lastVal]
    by_cases hN₁ : 0 < N₁
    · rw [(bConcat b₁ b₂).lastVal_of_pos (by omega), b₁.lastVal_of_pos hN₁,
        bConcat_apply_lt b₁ b₂ (by simp; omega)]
      congr 1
    · obtain rfl : N₁ = 0 := Nat.eq_zero_of_not_pos hN₁; simp

/-- For `q ≥ 1`, every part of `mu ⪯ rootPart q N b` is strictly below `q * N + b.lastVal`. -/
theorem domLE_rootPart_lt {q N : ℕ} (hq : 1 ≤ q) {b mu : OrdPartition N}
    (hdom : mu ⪯ rootPart q N b) (i : Fin N) : mu i < q * N + b.lastVal := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hle : mu i ≤ (rootPart q N b).lastVal := (mu.le_lastVal i).trans (domLE_lastVal_le hdom)
  rw [(rootPart q N b).lastVal_of_pos hN, rootPart_apply] at hle
  have hlt : q * (N - 1) + b ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < q * N + b.lastVal := by
    rw [b.lastVal_of_pos hN]
    have hqN : q * (N - 1) + 1 ≤ q * N := by
      nth_rw 2 [show N = (N - 1) + 1 by omega]; rw [mul_add, mul_one]; omega
    omega
  exact lt_of_le_of_lt hle hlt

/-- Concatenate two ordered partitions when every entry of `mu₁` is at most every entry of
`mu₂`. -/
def concatOrd {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j) : OrdPartition (N₁ + N₂) where
  toFun k := if hk : k.1 < N₁ then mu₁ ⟨k.1, hk⟩ else mu₂ ⟨k.1 - N₁, by omega⟩
  monotone' i j hij := by
    dsimp only; split_ifs with hi hj hj
    · exact mu₁.monotone (Fin.mk_le_mk.mpr hij)
    · exact h ⟨i.1, hi⟩ ⟨j.1 - N₁, by omega⟩
    · omega
    · exact mu₂.monotone (Fin.mk_le_mk.mpr (by omega))

/-- Definitional unfolding lemma for `concatOrd`. -/
theorem concatOrd_def {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j) (k : Fin (N₁ + N₂)) :
    concatOrd mu₁ mu₂ h k =
      if hk : k.1 < N₁ then mu₁ ⟨k.1, hk⟩ else mu₂ ⟨k.1 - N₁, by omega⟩ := by rfl

@[simp] theorem concatOrd_apply_lt {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j) {k : Fin (N₁ + N₂)} (hk : k.1 < N₁) :
    concatOrd mu₁ mu₂ h k = mu₁ ⟨k.1, hk⟩ := by simp [concatOrd_def, hk]

@[simp] theorem concatOrd_apply_ge {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j) {k : Fin (N₁ + N₂)} (hk : N₁ ≤ k.1) :
    concatOrd mu₁ mu₂ h k = mu₂ ⟨k.1 - N₁, by omega⟩ := by simp [concatOrd_def, not_lt.mpr hk]

/-- Concatenation of two strictly increasing partitions with strict gap preserves strict
monotonicity. -/
theorem concatOrd_strictMono {N₁ N₂ : ℕ} {mu₁ : OrdPartition N₁} {mu₂ : OrdPartition N₂}
    {h : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j}
    (hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < mu₂ j)
    (hsm₁ : StrictMono mu₁) (hsm₂ : StrictMono mu₂) : StrictMono (concatOrd mu₁ mu₂ h) := by
  intro i j hij
  by_cases hi : i.1 < N₁ <;> by_cases hj : j.1 < N₁
  · rw [concatOrd_apply_lt _ _ _ hi, concatOrd_apply_lt _ _ _ hj]
    exact hsm₁ (Fin.lt_def.mpr hij)
  · rw [concatOrd_apply_lt _ _ _ hi, concatOrd_apply_ge _ _ _ (not_lt.mp hj)]
    exact hlt ⟨i.1, hi⟩ ⟨j.1 - N₁, by omega⟩
  · have hlt' : (i : ℕ) < (j : ℕ) := hij
    omega
  · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hi), concatOrd_apply_ge _ _ _ (not_lt.mp hj)]
    have hlt' : (i : ℕ) < (j : ℕ) := hij
    exact hsm₂ (Fin.lt_def.mpr (show i.1 - N₁ < j.1 - N₁ by omega))

private lemma concatOrd_occ {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h : ∀ i, ∀ j, mu₁ i ≤ mu₂ j) (k : ℕ) :
    (concatOrd mu₁ mu₂ h).occ k = mu₁.occ k + mu₂.occ k := by
  classical
  simp only [OrdPartition.occ_def, Finset.card_filter, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [concatOrd_apply_ge _ _ _ (Nat.le_add_right N₁ j.1)]
      simp

/-- If every entry of `mu₁` is strictly less than every entry of `mu₂`, then the occupation
factorial of `concatOrd mu₁ mu₂` factors as `mu₁.occFact * mu₂.occFact`. -/
theorem concatOrd_occFact_eq {N₁ N₂ : ℕ} (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < mu₂ j)
    (hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j := fun i j ↦ (hlt i j).le) :
    (concatOrd mu₁ mu₂ hle).occFact = mu₁.occFact * mu₂.occFact := by
  let M : ℕ := max (Finset.univ.sup mu₁.toFun) (Finset.univ.sup mu₂.toFun)
  have hM₁ : ∀ i : Fin N₁, mu₁ i ≤ M :=
    fun i ↦ (Finset.le_sup (f := mu₁.toFun) (Finset.mem_univ i)).trans (le_max_left _ _)
  have hM₂ : ∀ j : Fin N₂, mu₂ j ≤ M :=
    fun j ↦ (Finset.le_sup (f := mu₂.toFun) (Finset.mem_univ j)).trans (le_max_right _ _)
  have hMc : ∀ k : Fin (N₁ + N₂), concatOrd mu₁ mu₂ hle k ≤ M := fun k ↦ by
    by_cases hk : k.1 < N₁
    · rw [concatOrd_apply_lt _ _ _ hk]; exact hM₁ _
    · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hk)]; exact hM₂ _
  rw [(concatOrd mu₁ mu₂ hle).occFact_eq_prod_of_le hMc, mu₁.occFact_eq_prod_of_le hM₁,
    mu₂.occFact_eq_prod_of_le hM₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [concatOrd_occ]
  by_cases h0 : mu₁.occ k = 0
  · simp [h0]
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have h2 : mu₂.occ k = 0 := Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr
      fun j _ hj ↦ (hlt i j).ne ((Finset.mem_filter.mp hi).2.trans hj.symm)
    simp [h2]

/-- Multiplicative factorization of `occFact` under `partConcat` for `1 ≤ q`. -/
theorem partConcat_occFact_eq {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (b₁ : OrdPartition N₁)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    (partConcat q b₁ mu₁ mu₂ h₁).occFact = mu₁.occFact * mu₂.occFact := by
  let S : ℕ := q * N₁ + b₁.lastVal
  have hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < shiftOrdPart S mu₂ j :=
    fun i j ↦ (domLE_rootPart_lt hq h₁ i).trans_le (Nat.le_add_right S (mu₂ j))
  have hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ shiftOrdPart S mu₂ j := fun i j ↦ (hlt i j).le
  have heq : partConcat q b₁ mu₁ mu₂ h₁ = concatOrd mu₁ (shiftOrdPart S mu₂) hle := by
    ext k; by_cases hk : k.1 < N₁
    · rw [partConcat_apply_lt _ _ _ _ _ hk, concatOrd_apply_lt _ _ _ hk]
    · rw [partConcat_apply_ge _ _ _ _ _ (not_lt.mp hk), concatOrd_apply_ge _ _ _ (not_lt.mp hk)]
      rfl
  rw [heq, concatOrd_occFact_eq mu₁ (shiftOrdPart S mu₂) hlt hle, shiftOrdPart_occFact]

/-- Strict monotonicity of `partConcat` (`1 ≤ q`) holds iff both components are strictly
increasing. -/
theorem partConcat_strictMono_iff {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (b₁ : OrdPartition N₁)
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    StrictMono (partConcat q b₁ mu₁ mu₂ h₁) ↔ StrictMono mu₁ ∧ StrictMono mu₂ := by
  constructor
  · intro hsm
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hlt := hsm (show Fin.castAdd N₂ i < Fin.castAdd N₂ j from Fin.lt_def.mpr hij)
      rwa [partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ i),
        partConcat_apply_lt _ _ _ _ _ (Fin.castAdd_lt N₂ j)] at hlt
    · have hlt := hsm (show Fin.natAdd N₁ i < Fin.natAdd N₁ j from
        Fin.lt_def.mpr (Nat.add_lt_add_left hij N₁))
      rw [partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ i.1),
        partConcat_apply_ge _ _ _ _ _ (Nat.le_add_right N₁ j.1)] at hlt
      have hlt' : q * N₁ + b₁.lastVal + mu₂ i < q * N₁ + b₁.lastVal + mu₂ j := by
        simpa using hlt
      omega
  · rintro ⟨hsm₁, hsm₂⟩ i j hij
    by_cases hi : i.1 < N₁ <;> by_cases hj : j.1 < N₁
    · rw [partConcat_apply_lt _ _ _ _ _ hi, partConcat_apply_lt _ _ _ _ _ hj]
      exact hsm₁ (Fin.lt_def.mpr hij)
    · rw [partConcat_apply_lt _ _ _ _ _ hi, partConcat_apply_ge _ _ _ _ _ (not_lt.mp hj)]
      exact (domLE_rootPart_lt hq h₁ ⟨i.1, hi⟩).trans_le (Nat.le_add_right _ _)
    · have hlt' : (i : ℕ) < (j : ℕ) := hij
      omega
    · rw [partConcat_apply_ge _ _ _ _ _ (not_lt.mp hi),
        partConcat_apply_ge _ _ _ _ _ (not_lt.mp hj)]
      have hlt' : (i : ℕ) < (j : ℕ) := hij
      exact Nat.add_lt_add_left (hsm₂ (Fin.lt_def.mpr (show i.1 - N₁ < j.1 - N₁ by omega))) _

/-- Factorization of the cylinder geometric weight `g_b` under concatenation. -/
theorem cylGeomWeight_partConcat {q N₁ N₂ : ℕ} (γ : ℝ) (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (h₂ : mu₂ ⪯ rootPart q N₂ b₂) :
    cylGeomWeight q γ (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ h₁) =
      cylGeomWeight q γ b₁ mu₁ * cylGeomWeight q γ b₂ mu₂ := by
  rw [cylGeomWeight_def, cylGeomWeight_def, cylGeomWeight_def,
    deltaWeight_partConcat q b₁ b₂ mu₁ mu₂ h₁ h₂, Int.cast_add, mul_add, Real.exp_add]

/-- Factorization of the cylinder expansion coefficient `h_b(μ₁ ∪ μ₂) = h_{b₁}(μ₁) h_{b₂}(μ₂)`
(`eq:fact` / Section 3.1). -/
theorem cylCoeff_partConcat {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) (b₁ : OrdPartition N₁)
    (b₂ : OrdPartition N₂) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) (h₂ : mu₂ ⪯ rootPart q N₂ b₂) :
    cylCoeff q γ (bConcat b₁ b₂) (partConcat q b₁ mu₁ mu₂ h₁) =
      cylCoeff q γ b₁ mu₁ * cylCoeff q γ b₂ mu₂ := by
  rw [cylCoeff_def, cylCoeff_def, cylCoeff_def, cylGeomWeight_partConcat γ b₁ b₂ mu₁ mu₂ h₁ h₂,
    wCoeff_partConcat q b₁ b₂ mu₁ mu₂ h₁, partConcat_occFact_eq hq b₁ mu₁ mu₂ h₁, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_mul]
  ring

end ShiftAndConcat

/-! ### 2. `q`-Symmetrized Tensor Product `⊗_q`, Orbital Shift, and `⊙` Product -/

section CylinderOdotProduct

private def eSplit (N₁ N₂ : ℕ) :
    (Fin (N₁ + N₂) → ℝ × ℝ) ≃ᵐ (Fin N₁ → ℝ × ℝ) × (Fin N₂ → ℝ × ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (N₁ + N₂) ↦ ℝ × ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin N₁ ⊕ Fin N₂ ↦ ℝ × ℝ))

private lemma eSplit_fst {N₁ N₂ : ℕ} (p : Fin (N₁ + N₂) → ℝ × ℝ) (i : Fin N₁) :
    (eSplit N₁ N₂ p).1 i = p (Fin.castAdd N₂ i) := by rfl

private lemma eSplit_snd {N₁ N₂ : ℕ} (p : Fin (N₁ + N₂) → ℝ × ℝ) (j : Fin N₂) :
    (eSplit N₁ N₂ p).2 j = p (Fin.natAdd N₁ j) := by rfl

private lemma measurePreserving_eSplit (γ : ℝ) (N₁ N₂ : ℕ) :
    MeasurePreserving (eSplit N₁ N₂) (cylNMeasure γ (N₁ + N₂))
      ((cylNMeasure γ N₁).prod (cylNMeasure γ N₂)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin N₁ ⊕ Fin N₂ ↦ cylMeasure γ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (N₁ + N₂) ↦ cylMeasure γ) finSumFinEquiv).symm

private lemma memLp_prodFun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun z : α × β ↦ (f : α → ℂ) z.1 * (g : β → ℂ) z.2) 2 (μ.prod ν) := by
  have hmul : AEStronglyMeasurable (fun z : α × β ↦ (f : α → ℂ) z.1 * (g : β → ℂ) z.2)
      (μ.prod ν) :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hf_int : Integrable (fun x : α ↦ ‖(f : α → ℂ) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg_int : Integrable (fun y : β ↦ ‖(g : β → ℂ) y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  rw [memLp_two_iff_integrable_sq_norm hmul]
  simpa [norm_mul, mul_pow] using hf_int.mul_prod hg_int

private def prodTensorRaw (γ : ℝ) (N₁ N₂ : ℕ)
    (f : Lp ℂ 2 (cylNMeasure γ N₁)) (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    Lp ℂ 2 ((cylNMeasure γ N₁).prod (cylNMeasure γ N₂)) :=
  (memLp_prodFun f g).toLp _

private lemma prodTensorRaw_add_right (γ : ℝ) (N₁ N₂ : ℕ) (f : Lp ℂ 2 (cylNMeasure γ N₁))
    (g₁ g₂ : Lp ℂ 2 (cylNMeasure γ N₂)) :
    prodTensorRaw γ N₁ N₂ f (g₁ + g₂) = prodTensorRaw γ N₁ N₂ f g₁ + prodTensorRaw γ N₁ N₂ f g₂ :=
  Lp.ext (by
    filter_upwards [(memLp_prodFun f (g₁ + g₂)).coeFn_toLp, (memLp_prodFun f g₁).coeFn_toLp,
      (memLp_prodFun f g₂).coeFn_toLp,
      Lp.coeFn_add (prodTensorRaw γ N₁ N₂ f g₁) (prodTensorRaw γ N₁ N₂ f g₂),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add g₁ g₂)] with z h0 h1 h2 hadd hgz
    dsimp only [prodTensorRaw] at hadd ⊢
    rw [h0, hadd, Pi.add_apply, h1, h2, hgz, Pi.add_apply, mul_add])

private lemma prodTensorRaw_smul_right (γ : ℝ) (N₁ N₂ : ℕ) (f : Lp ℂ 2 (cylNMeasure γ N₁))
    (c : ℂ) (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    prodTensorRaw γ N₁ N₂ f (c • g) = c • prodTensorRaw γ N₁ N₂ f g :=
  Lp.ext (by
    filter_upwards [(memLp_prodFun f (c • g)).coeFn_toLp, (memLp_prodFun f g).coeFn_toLp,
      Lp.coeFn_smul c (prodTensorRaw γ N₁ N₂ f g),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c g)] with z h0 h1 hsm hgz
    dsimp only [prodTensorRaw] at hsm ⊢
    rw [h0, hsm, Pi.smul_apply, h1, hgz, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

private lemma prodTensorRaw_add_left (γ : ℝ) (N₁ N₂ : ℕ) (f₁ f₂ : Lp ℂ 2 (cylNMeasure γ N₁))
    (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    prodTensorRaw γ N₁ N₂ (f₁ + f₂) g = prodTensorRaw γ N₁ N₂ f₁ g + prodTensorRaw γ N₁ N₂ f₂ g :=
  Lp.ext (by
    filter_upwards [(memLp_prodFun (f₁ + f₂) g).coeFn_toLp, (memLp_prodFun f₁ g).coeFn_toLp,
      (memLp_prodFun f₂ g).coeFn_toLp,
      Lp.coeFn_add (prodTensorRaw γ N₁ N₂ f₁ g) (prodTensorRaw γ N₁ N₂ f₂ g),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add f₁ f₂)] with z h0 h1 h2 hadd hfz
    dsimp only [prodTensorRaw] at hadd ⊢
    rw [h0, hadd, Pi.add_apply, h1, h2, hfz, Pi.add_apply, add_mul])

private lemma prodTensorRaw_smul_left (γ : ℝ) (N₁ N₂ : ℕ) (c : ℂ)
    (f : Lp ℂ 2 (cylNMeasure γ N₁)) (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    prodTensorRaw γ N₁ N₂ (c • f) g = c • prodTensorRaw γ N₁ N₂ f g :=
  Lp.ext (by
    filter_upwards [(memLp_prodFun (c • f) g).coeFn_toLp, (memLp_prodFun f g).coeFn_toLp,
      Lp.coeFn_smul c (prodTensorRaw γ N₁ N₂ f g),
      Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c f)] with z h0 h1 hsm hfz
    dsimp only [prodTensorRaw] at hsm ⊢
    rw [h0, hsm, Pi.smul_apply, h1, hfz, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

private lemma inner_prodTensorRaw (γ : ℝ) (N₁ N₂ : ℕ)
    (f₁ f₂ : Lp ℂ 2 (cylNMeasure γ N₁)) (g₁ g₂ : Lp ℂ 2 (cylNMeasure γ N₂)) :
    ⟪prodTensorRaw γ N₁ N₂ f₁ g₁, prodTensorRaw γ N₁ N₂ f₂ g₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hae : (fun z : (Fin N₁ → ℝ × ℝ) × (Fin N₂ → ℝ × ℝ) ↦
        ⟪(prodTensorRaw γ N₁ N₂ f₁ g₁ : _ → ℂ) z, (prodTensorRaw γ N₁ N₂ f₂ g₂ : _ → ℂ) z⟫_ℂ)
      =ᵐ[(cylNMeasure γ N₁).prod (cylNMeasure γ N₂)]
      fun z ↦ ⟪(f₁ : _ → ℂ) z.1, (f₂ : _ → ℂ) z.1⟫_ℂ * ⟪(g₁ : _ → ℂ) z.2, (g₂ : _ → ℂ) z.2⟫_ℂ := by
    filter_upwards [(memLp_prodFun f₁ g₁).coeFn_toLp, (memLp_prodFun f₂ g₂).coeFn_toLp]
      with z hz1 hz2
    dsimp only [prodTensorRaw]
    rw [hz1, hz2, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul]; ring
  rw [integral_congr_ae hae]
  exact integral_prod_mul (L := ℂ)
    (fun x : Fin N₁ → ℝ × ℝ ↦ ⟪(f₁ : _ → ℂ) x, (f₂ : _ → ℂ) x⟫_ℂ)
    (fun y : Fin N₂ → ℝ × ℝ ↦ ⟪(g₁ : _ → ℂ) y, (g₂ : _ → ℂ) y⟫_ℂ)

/-- Continuous bilinear product `f ⊗ g` of `L²` wavefunctions on `N₁` and `N₂` cylinder
coordinates into `N₁ + N₂` cylinder coordinates. -/
def prodTensor (γ : ℝ) (N₁ N₂ : ℕ) :
    Lp ℂ 2 (cylNMeasure γ N₁) →L[ℂ] Lp ℂ 2 (cylNMeasure γ N₂) →L[ℂ]
      Lp ℂ 2 (cylNMeasure γ (N₁ + N₂)) :=
  let iso := Lp.compMeasurePreservingₗᵢ ℂ (eSplit N₁ N₂) (measurePreserving_eSplit γ N₁ N₂)
  let B : Lp ℂ 2 (cylNMeasure γ N₁) →ₗ[ℂ] Lp ℂ 2 (cylNMeasure γ N₂) →ₗ[ℂ]
      Lp ℂ 2 (cylNMeasure γ (N₁ + N₂)) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ iso (prodTensorRaw γ N₁ N₂ f g)
          map_add' := fun g₁ g₂ ↦ by rw [prodTensorRaw_add_right, map_add]
          map_smul' := fun c g ↦ by rw [prodTensorRaw_smul_right, map_smul]; rfl }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [prodTensorRaw_add_left, map_add]
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [prodTensorRaw_smul_left, map_smul] }
  B.mkContinuous₂ 1 fun f g ↦ by
    have hsq : ‖B f g‖ ^ 2 = (‖f‖ * ‖g‖) ^ 2 := by
      calc ‖iso (prodTensorRaw γ N₁ N₂ f g)‖ ^ 2 = ‖prodTensorRaw γ N₁ N₂ f g‖ ^ 2 := by
            rw [LinearIsometry.norm_map]
        _ = RCLike.re ⟪prodTensorRaw γ N₁ N₂ f g, prodTensorRaw γ N₁ N₂ f g⟫_ℂ :=
            norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = RCLike.re (⟪f, f⟫_ℂ * ⟪g, g⟫_ℂ) := by rw [inner_prodTensorRaw]
        _ = (‖f‖ * ‖g‖) ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
            simp [sq]; ring
    have hnorm : ‖B f g‖ = ‖f‖ * ‖g‖ := by
      nlinarith [norm_nonneg (B f g), mul_nonneg (norm_nonneg f) (norm_nonneg g)]
    rw [hnorm, one_mul]

/-- Almost-everywhere evaluation of `prodTensor γ N₁ N₂ f g`. -/
theorem prodTensor_ae_eq (γ : ℝ) (N₁ N₂ : ℕ)
    (f : Lp ℂ 2 (cylNMeasure γ N₁)) (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    (prodTensor γ N₁ N₂ f g : (Fin (N₁ + N₂) → ℝ × ℝ) → ℂ) =ᵐ[cylNMeasure γ (N₁ + N₂)]
      fun p ↦ (f : (Fin N₁ → ℝ × ℝ) → ℂ) (fun i ↦ p (Fin.castAdd N₂ i)) *
        (g : (Fin N₂ → ℝ × ℝ) → ℂ) (fun j ↦ p (Fin.natAdd N₁ j)) := by
  change (Lp.compMeasurePreserving (eSplit N₁ N₂) (measurePreserving_eSplit γ N₁ N₂)
    (prodTensorRaw γ N₁ N₂ f g) : _ → ℂ) =ᵐ[_] _
  have h1 := Lp.coeFn_compMeasurePreserving (prodTensorRaw γ N₁ N₂ f g)
    (measurePreserving_eSplit γ N₁ N₂)
  have h2 := (measurePreserving_eSplit γ N₁ N₂).quasiMeasurePreserving.ae
    (memLp_prodFun f g).coeFn_toLp
  filter_upwards [h1, h2] with p hp1 hp2
  dsimp only [prodTensorRaw, Function.comp_apply] at h1 hp1 hp2 ⊢
  rw [hp1, hp2]; rfl

/-- `prodTensor` acts on product orbital vectors by `Fin.append`. -/
theorem prodTensor_cylProdOrbitalVec (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (k₁ : Fin N₁ → ℕ) (k₂ : Fin N₂ → ℕ) :
    prodTensor γ N₁ N₂ (cylProdOrbitalVec γ k₁) (cylProdOrbitalVec γ k₂) =
      cylProdOrbitalVec γ (Fin.append k₁ k₂) := by
  refine Lp.ext ?_
  have ha : (fun p : Fin (N₁ + N₂) → ℝ × ℝ ↦
        (cylProdOrbitalVec γ k₁ : (Fin N₁ → ℝ × ℝ) → ℂ) (fun i ↦ p (Fin.castAdd N₂ i)))
      =ᵐ[cylNMeasure γ (N₁ + N₂)]
      fun p ↦ cylProdOrbitalFun γ k₁ (fun i ↦ p (Fin.castAdd N₂ i)) :=
    (Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_eSplit γ N₁ N₂).quasiMeasurePreserving).ae
      (cylProdOrbitalVec_ae_eq γ k₁) |>.mono fun p hp ↦ by
        simpa [show (fun i ↦ p (Fin.castAdd N₂ i)) = (eSplit N₁ N₂ p).1 from
          funext fun i ↦ (eSplit_fst p i).symm] using hp
  have hb : (fun p : Fin (N₁ + N₂) → ℝ × ℝ ↦
        (cylProdOrbitalVec γ k₂ : (Fin N₂ → ℝ × ℝ) → ℂ) (fun j ↦ p (Fin.natAdd N₁ j)))
      =ᵐ[cylNMeasure γ (N₁ + N₂)]
      fun p ↦ cylProdOrbitalFun γ k₂ (fun j ↦ p (Fin.natAdd N₁ j)) :=
    (Measure.quasiMeasurePreserving_snd.comp
      (measurePreserving_eSplit γ N₁ N₂).quasiMeasurePreserving).ae
      (cylProdOrbitalVec_ae_eq γ k₂) |>.mono fun p hp ↦ by
        simpa [show (fun j ↦ p (Fin.natAdd N₁ j)) = (eSplit N₁ N₂ p).2 from
          funext fun j ↦ (eSplit_snd p j).symm] using hp
  filter_upwards [prodTensor_ae_eq γ N₁ N₂ (cylProdOrbitalVec γ k₁) (cylProdOrbitalVec γ k₂),
    ha, hb, cylProdOrbitalVec_ae_eq γ (Fin.append k₁ k₂)] with p hp hpa hpb hpc
  rw [hp, hpa, hpb, hpc, cylProdOrbitalFun_def, cylProdOrbitalFun_def, cylProdOrbitalFun_def,
    Fin.prod_univ_add (f := fun r : Fin (N₁ + N₂) ↦
      (cylHalfOrbital γ (Fin.append k₁ k₂ r) : CylinderBargmannSpace γ)
        (((p r).1 : ℂ) + ((p r).2 : ℂ) * Complex.I))]
  simp only [Fin.append_left, Fin.append_right]

/-- Isometric coordinate-permutation action on `Lp ℂ 2 (cylNMeasure γ N)` sending
`∏ φ_{k_j}(z_j)` to `∏ φ_{k_{σ j}}(z_j)`. -/
def permAction (γ : ℝ) (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    Lp ℂ 2 (cylNMeasure γ N) →ₗᵢ[ℂ] Lp ℂ 2 (cylNMeasure γ N) :=
  Lp.compMeasurePreservingₗᵢ ℂ
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ × ℝ) σ)
    (measurePreserving_piCongrLeft (fun _ : Fin N ↦ cylMeasure γ) σ)

/-- Definitional unfolding lemma for `permAction`. -/
theorem permAction_def (γ : ℝ) (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    permAction γ N σ = Lp.compMeasurePreservingₗᵢ ℂ
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ × ℝ) σ)
      (measurePreserving_piCongrLeft (fun _ : Fin N ↦ cylMeasure γ) σ) := by rfl

/-- `permAction` permutes the indices of product orbital vectors `cylProdOrbitalVec`. -/
theorem permAction_cylProdOrbitalVec (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (k : Fin N → ℕ) :
    permAction γ N σ (cylProdOrbitalVec γ k) = cylProdOrbitalVec γ (k ∘ ⇑σ) := by
  refine Lp.ext ?_
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ × ℝ) σ)
      (cylNMeasure γ N) (cylNMeasure γ N) := by
    rw [cylNMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin N ↦ cylMeasure γ) σ
  change (Lp.compMeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ × ℝ) σ)
    hmp (cylProdOrbitalVec γ k) : _ → ℂ) =ᵐ[cylNMeasure γ N] _
  have h1 := Lp.coeFn_compMeasurePreserving (cylProdOrbitalVec γ k) hmp
  have h2 := hmp.quasiMeasurePreserving.ae (cylProdOrbitalVec_ae_eq γ k)
  filter_upwards [h1, h2, cylProdOrbitalVec_ae_eq γ (k ∘ ⇑σ)] with p hp1 hp2 hp3
  dsimp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2, hp3, cylProdOrbitalFun_def, cylProdOrbitalFun_def]
  exact (Fintype.prod_equiv σ _ _ fun i ↦ by
    simp [MeasurableEquiv.piCongrLeft_apply_apply]).symm

/-- Raw `q`-symmetrized tensor product on `Lp ℂ 2 (cylNMeasure γ _)`, implementing
`(N₁! N₂! (N₁ + N₂)!)^{-1/2} ∑_{σ ∈ S_{N₁+N₂}} (sgn σ)^q permAction σ (f ⊗ g)`. -/
def rawQProd (q : ℕ) (γ : ℝ) (N₁ N₂ : ℕ) :
    Lp ℂ 2 (cylNMeasure γ N₁) →L[ℂ] Lp ℂ 2 (cylNMeasure γ N₂) →L[ℂ]
      Lp ℂ 2 (cylNMeasure γ (N₁ + N₂)) :=
  let c : ℂ := ((Real.sqrt ((N₁.factorial * N₂.factorial * (N₁ + N₂).factorial : ℕ) : ℝ) :
    ℝ) : ℂ)⁻¹
  let B : Lp ℂ 2 (cylNMeasure γ N₁) →ₗ[ℂ] Lp ℂ 2 (cylNMeasure γ N₂) →ₗ[ℂ]
      Lp ℂ 2 (cylNMeasure γ (N₁ + N₂)) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ c • ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
            slaterCoeff q (N₁ + N₂) σ • permAction γ (N₁ + N₂) σ (prodTensor γ N₁ N₂ f g)
          map_add' := fun g₁ g₂ ↦ by
            simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
          map_smul' := fun a g ↦ by
            simp only [RingHom.id_apply]
            simp_rw [map_smul, smul_comm (slaterCoeff q (N₁ + N₂) _) a, ← Finset.smul_sum,
              smul_comm c a] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp_rw [map_add, add_apply, map_add, smul_add,
          Finset.sum_add_distrib, smul_add]
      map_smul' := fun a f ↦ LinearMap.ext fun g ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        simp_rw [map_smul, smul_apply, map_smul,
          smul_comm (slaterCoeff q (N₁ + N₂) _) a, ← Finset.smul_sum, smul_comm c a] }
  B.mkContinuous₂ (‖c‖ * ((N₁ + N₂).factorial : ℝ)) fun f g ↦ by
    change ‖c • ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
        slaterCoeff q (N₁ + N₂) σ • permAction γ (N₁ + N₂) σ (prodTensor γ N₁ N₂ f g)‖ ≤ _
    rw [norm_smul]
    have hsum : ‖∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
        slaterCoeff q (N₁ + N₂) σ • permAction γ (N₁ + N₂) σ (prodTensor γ N₁ N₂ f g)‖ ≤
        ((N₁ + N₂).factorial : ℝ) * (‖f‖ * ‖g‖) := by
      calc _ ≤ ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
              ‖slaterCoeff q (N₁ + N₂) σ •
                permAction γ (N₁ + N₂) σ (prodTensor γ N₁ N₂ f g)‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin (N₁ + N₂)), ‖f‖ * ‖g‖ := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              have hsc : ‖slaterCoeff q (N₁ + N₂) σ‖ = 1 := by
                rw [slaterCoeff_def, norm_pow]
                rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
              rw [norm_smul, hsc, one_mul, LinearIsometry.norm_map]
              have hop : ‖prodTensor γ N₁ N₂‖ ≤ 1 := by
                unfold prodTensor
                exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
              calc ‖prodTensor γ N₁ N₂ f g‖ ≤ ‖prodTensor γ N₁ N₂‖ * ‖f‖ * ‖g‖ :=
                    (prodTensor γ N₁ N₂).le_opNorm₂ f g
                _ ≤ 1 * ‖f‖ * ‖g‖ := mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hop (norm_nonneg f)) (norm_nonneg g)
                _ = ‖f‖ * ‖g‖ := by ring
        _ = ((N₁ + N₂).factorial : ℝ) * (‖f‖ * ‖g‖) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
    calc ‖c‖ * ‖∑ σ : Equiv.Perm (Fin (N₁ + N₂)), _‖
        ≤ ‖c‖ * (((N₁ + N₂).factorial : ℝ) * (‖f‖ * ‖g‖)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg c)
      _ = ‖c‖ * ((N₁ + N₂).factorial : ℝ) * ‖f‖ * ‖g‖ := by ring

/-- Definitional unfolding lemma for `rawQProd`. -/
theorem rawQProd_def (q : ℕ) (γ : ℝ) (N₁ N₂ : ℕ)
    (f : Lp ℂ 2 (cylNMeasure γ N₁)) (g : Lp ℂ 2 (cylNMeasure γ N₂)) :
    rawQProd q γ N₁ N₂ f g =
      ((Real.sqrt ((N₁.factorial * N₂.factorial * (N₁ + N₂).factorial : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
          slaterCoeff q (N₁ + N₂) σ • permAction γ (N₁ + N₂) σ (prodTensor γ N₁ N₂ f g) := by rfl

private lemma fin_append_comp_permCongr {N₁ N₂ : ℕ} (k₁ : Fin N₁ → ℕ) (k₂ : Fin N₂ → ℕ)
    (σ₁ : Equiv.Perm (Fin N₁)) (σ₂ : Equiv.Perm (Fin N₂)) :
    Fin.append k₁ k₂ ∘ ⇑(finSumFinEquiv.permCongr (Equiv.sumCongr σ₁ σ₂)) =
      Fin.append (k₁ ∘ ⇑σ₁) (k₂ ∘ ⇑σ₂) := by
  funext r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
  rcases s with i | j <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private def sortTuple {N : ℕ} (k : Fin N → ℕ) : OrdPartition N :=
  ⟨k ∘ ⇑(Tuple.sort k), Tuple.monotone_sort k⟩

private lemma rawQProd_cylSlaterRaw_eq (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) :
    let k := Fin.append mu₁.toFun mu₂.toFun
    let lam := sortTuple k
    rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁) (cylSlaterRaw q γ mu₂) =
      (slaterCoeff q (N₁ + N₂) (Tuple.sort k) * ((Real.sqrt (lam.occFact : ℝ) : ℝ) : ℂ) /
        ((Real.sqrt ((mu₁.occFact * mu₂.occFact : ℕ) : ℝ) : ℝ) : ℂ)) •
        cylSlaterRaw q γ lam := by
  intro k lam
  let c₀ : ℂ :=
    ((Real.sqrt ((N₁.factorial * N₂.factorial * (N₁ + N₂).factorial : ℕ) : ℝ) : ℝ) : ℂ)⁻¹
  let c₁ : ℂ := ((Real.sqrt ((mu₁.occFact : ℝ) * (N₁.factorial : ℝ)) : ℝ) : ℂ)⁻¹
  let c₂ : ℂ := ((Real.sqrt ((mu₂.occFact : ℝ) * (N₂.factorial : ℝ)) : ℝ) : ℂ)⁻¹
  have hraw : rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁) (cylSlaterRaw q γ mu₂) =
      (c₀ * c₁ * c₂) •
        ∑ σ₁ : Equiv.Perm (Fin N₁), ∑ σ₂ : Equiv.Perm (Fin N₂),
          ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
            (slaterCoeff q (N₁ + N₂) σ * slaterCoeff q N₁ σ₁ * slaterCoeff q N₂ σ₂) •
              cylProdOrbitalVec γ (Fin.append (mu₁.toFun ∘ ⇑σ₁) (mu₂.toFun ∘ ⇑σ₂) ∘ ⇑σ) := by
    rw [rawQProd_def, cylSlaterRaw_def, cylSlaterRaw_def, symmetrizedProd_def, symmetrizedProd_def]
    simp only [map_smul, smul_apply, map_sum, sum_apply, smul_smul,
      Finset.smul_sum, prodTensor_cylProdOrbitalVec, permAction_cylProdOrbitalVec]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Equiv.Perm (Fin N₁))))]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Equiv.Perm (Fin N₂))))]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; dsimp [c₀, c₁, c₂]; ring
  let τ : Equiv.Perm (Fin (N₁ + N₂)) := Tuple.sort k
  have hinner : ∀ (σ₁ : Equiv.Perm (Fin N₁)) (σ₂ : Equiv.Perm (Fin N₂)),
      (∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
        (slaterCoeff q (N₁ + N₂) σ * slaterCoeff q N₁ σ₁ * slaterCoeff q N₂ σ₂) •
          cylProdOrbitalVec γ (Fin.append (mu₁.toFun ∘ ⇑σ₁) (mu₂.toFun ∘ ⇑σ₂) ∘ ⇑σ)) =
      slaterCoeff q (N₁ + N₂) τ • ∑ ρ : Equiv.Perm (Fin (N₁ + N₂)),
        slaterCoeff q (N₁ + N₂) ρ • cylProdOrbitalVec γ (lam.toFun ∘ ⇑ρ) := by
    intro σ₁ σ₂
    let π := finSumFinEquiv.permCongr (Equiv.sumCongr σ₁ σ₂)
    have hπ : slaterCoeff q (N₁ + N₂) π = slaterCoeff q N₁ σ₁ * slaterCoeff q N₂ σ₂ := by
      simp only [slaterCoeff_def, π, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      push_cast; ring
    have hk_eq : Fin.append (mu₁.toFun ∘ ⇑σ₁) (mu₂.toFun ∘ ⇑σ₂) = k ∘ ⇑π :=
      (fin_append_comp_permCongr mu₁.toFun mu₂.toFun σ₁ σ₂).symm
    have hlam_k : k = lam.toFun ∘ ⇑τ⁻¹ := funext fun r ↦ by change k r = k (τ (τ⁻¹ r)); simp
    calc _ = ∑ σ : Equiv.Perm (Fin (N₁ + N₂)),
            slaterCoeff q (N₁ + N₂) (π * σ) • cylProdOrbitalVec γ (k ∘ ⇑(π * σ)) :=
          Finset.sum_congr rfl fun σ _ ↦ by
            rw [slaterCoeff_mul, hπ, hk_eq]; congr 1; ring
      _ = ∑ μ : Equiv.Perm (Fin (N₁ + N₂)),
            slaterCoeff q (N₁ + N₂) μ • cylProdOrbitalVec γ (k ∘ ⇑μ) :=
          Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ ↦ rfl
      _ = slaterCoeff q (N₁ + N₂) τ • ∑ ρ : Equiv.Perm (Fin (N₁ + N₂)),
            slaterCoeff q (N₁ + N₂) ρ • cylProdOrbitalVec γ (lam.toFun ∘ ⇑ρ) := by
          rw [Finset.smul_sum]
          refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun ρ ↦ ?_).symm
          rw [Equiv.coe_mulLeft, slaterCoeff_mul, smul_smul, hlam_k, Function.comp_assoc]
          congr 2; ext i; simp
  rw [hraw]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [cylSlaterRaw_def, symmetrizedProd_def, smul_smul]; congr 1
  have hsq1 : (Real.sqrt (N₁.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N₁))).ne'
  have hsq2 : (Real.sqrt (N₂.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N₂))).ne'
  have hsql : (Real.sqrt (lam.occFact : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr lam.occFact_pos)).ne'
  have hf1 : (N₁.factorial : ℂ) = (Real.sqrt (N₁.factorial : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg N₁.factorial)).symm
  have hf2 : (N₂.factorial : ℂ) = (Real.sqrt (N₂.factorial : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg N₂.factorial)).symm
  have hc₀ : c₀ = (Real.sqrt (N₁.factorial : ℝ) : ℂ)⁻¹ * (Real.sqrt (N₂.factorial : ℝ) : ℂ)⁻¹ *
      (Real.sqrt ((N₁ + N₂).factorial : ℝ) : ℂ)⁻¹ := by
    dsimp [c₀]; push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    push_cast; simp only [mul_inv]
  have hc₁ : c₁ = (Real.sqrt (mu₁.occFact : ℝ) : ℂ)⁻¹ * (Real.sqrt (N₁.factorial : ℝ) : ℂ)⁻¹ := by
    dsimp [c₁]; rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
  have hc₂ : c₂ = (Real.sqrt (mu₂.occFact : ℝ) : ℂ)⁻¹ * (Real.sqrt (N₂.factorial : ℝ) : ℂ)⁻¹ := by
    dsimp [c₂]; rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
  have hcol : ((Real.sqrt ((lam.occFact : ℝ) * ((N₁ + N₂).factorial : ℝ)) : ℝ) : ℂ)⁻¹ =
      (Real.sqrt (lam.occFact : ℝ) : ℂ)⁻¹ * (Real.sqrt ((N₁ + N₂).factorial : ℝ) : ℂ)⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
  have hsqo : ((Real.sqrt ((mu₁.occFact * mu₂.occFact : ℕ) : ℝ) : ℝ) : ℂ) =
      (Real.sqrt (mu₁.occFact : ℝ) : ℂ) * (Real.sqrt (mu₂.occFact : ℝ) : ℂ) := by
    push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg _)]; push_cast; rfl
  rw [hc₀, hc₁, hc₂, hcol, hsqo, hf1, hf2]
  field_simp [hsq1, hsq2, hsql]; rfl

/-- `rawQProd` maps any pair of raw cylinder Slater states into `cylSectorSubmodule`. -/
theorem rawQProd_cylSlaterRaw_mem (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂) :
    rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁) (cylSlaterRaw q γ mu₂) ∈
      cylSectorSubmodule q γ (N₁ + N₂) := by
  rw [rawQProd_cylSlaterRaw_eq]
  exact Submodule.smul_mem _ _ (cylSlaterRaw_mem_cylSectorSubmodule q γ _)

/-- On separated partitions `mu₁ < mu₂`, `rawQProd` acts on `cylSlaterRaw` by concatenation. -/
theorem rawQProd_cylSlaterRaw_of_lt (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < mu₂ j)
    (hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j := fun i j ↦ (hlt i j).le) :
    rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁) (cylSlaterRaw q γ mu₂) =
      cylSlaterRaw q γ (concatOrd mu₁ mu₂ hle) := by
  rw [rawQProd_cylSlaterRaw_eq]
  let c := concatOrd mu₁ mu₂ hle
  have happ : Fin.append mu₁.toFun mu₂.toFun = c.toFun := funext fun r ↦ by
    by_cases hr : r.1 < N₁
    · rw [concatOrd_apply_lt _ _ _ hr]; exact Fin.append_left mu₁.toFun mu₂.toFun ⟨r.1, hr⟩
    · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hr)]
      have hnat : r = Fin.natAdd N₁ ⟨r.1 - N₁, by omega⟩ := Fin.ext (by simp; omega)
      nth_rw 1 [hnat]; exact Fin.append_right mu₁.toFun mu₂.toFun _
  have hsort : Tuple.sort (Fin.append mu₁.toFun mu₂.toFun) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr (happ ▸ c.monotone)
  have hlam : sortTuple (Fin.append mu₁.toFun mu₂.toFun) = c :=
    OrdPartition.ext (by simp only [sortTuple, hsort]; exact happ)
  rw [hsort, hlam, show slaterCoeff q (N₁ + N₂) (Equiv.refl _) = 1 by simp [slaterCoeff_def],
    one_mul, concatOrd_occFact_eq mu₁ mu₂ hlt hle]
  have hne : ((Real.sqrt ((mu₁.occFact * mu₂.occFact : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (mul_pos mu₁.occFact_pos mu₂.occFact_pos))).ne'
  rw [div_self hne, one_smul]

/-- `rawQProd` preserves membership in the many-body symmetry/antisymmetry subspaces
`cylSectorSubmodule`. -/
theorem rawQProd_mem_cylSectorSubmodule (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    {u : Lp ℂ 2 (cylNMeasure γ N₁)} {v : Lp ℂ 2 (cylNMeasure γ N₂)}
    (hu : u ∈ cylSectorSubmodule q γ N₁) (hv : v ∈ cylSectorSubmodule q γ N₂) :
    rawQProd q γ N₁ N₂ u v ∈ cylSectorSubmodule q γ (N₁ + N₂) := by
  have hleft : ∀ mu₁ : SectorPart q N₁,
      rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁.1) v ∈ cylSectorSubmodule q γ (N₁ + N₂) := by
    intro mu₁
    let T := rawQProd q γ N₁ N₂ (cylSlaterRaw q γ mu₁.1)
    have hle : Submodule.span ℂ
        (Set.range fun mu₂ : SectorPart q N₂ ↦ cylSlaterRaw q γ mu₂.1) ≤
        (cylSectorSubmodule q γ (N₁ + N₂)).comap T.toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨mu₂, rfl⟩; exact rawQProd_cylSlaterRaw_mem q γ mu₁.1 mu₂.1
    exact Submodule.topologicalClosure_minimal _ hle
      ((isClosed_cylSectorSubmodule q γ (N₁ + N₂)).preimage T.continuous) hv
  let T := (rawQProd q γ N₁ N₂).flip v
  have hle : Submodule.span ℂ
      (Set.range fun mu₁ : SectorPart q N₁ ↦ cylSlaterRaw q γ mu₁.1) ≤
      (cylSectorSubmodule q γ (N₁ + N₂)).comap T.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨mu₁, rfl⟩; exact hleft mu₁
  exact Submodule.topologicalClosure_minimal _ hle
    ((isClosed_cylSectorSubmodule q γ (N₁ + N₂)).preimage T.continuous) hu

/-- Continuous bilinear `q`-symmetrized tensor product `⊗_q` on `CylSectorSpace`. -/
def cylSymmTensorProd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N₁ N₂ : ℕ) :
    CylSectorSpace q γ N₁ →L[ℂ] CylSectorSpace q γ N₂ →L[ℂ]
      CylSectorSpace q γ (N₁ + N₂) :=
  let R := rawQProd q γ N₁ N₂
  let B : CylSectorSpace q γ N₁ →ₗ[ℂ] CylSectorSpace q γ N₂ →ₗ[ℂ]
      CylSectorSpace q γ (N₁ + N₂) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟨R u.1 v.1, rawQProd_mem_cylSectorSubmodule q γ u.2 v.2⟩
          map_add' := fun v₁ v₂ ↦ Subtype.ext (by simp)
          map_smul' := fun c v ↦ Subtype.ext (by simp) }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ Subtype.ext (by simp)
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ Subtype.ext (by simp) }
  B.mkContinuous₂ ‖R‖ fun u v ↦ R.le_opNorm₂ u.1 v.1

/-- Underlying `L²` vector of `cylSymmTensorProd q γ N₁ N₂ u v`. -/
@[simp] theorem coe_cylSymmTensorProd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N₁ N₂ : ℕ)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂) :
    ((cylSymmTensorProd q γ N₁ N₂ u v : CylSectorSpace q γ (N₁ + N₂)) :
        Lp ℂ 2 (cylNMeasure γ (N₁ + N₂))) = rawQProd q γ N₁ N₂ u.1 v.1 := by rfl

/-- Definitional characterization of `cylSymmTensorProd`. -/
theorem cylSymmTensorProd_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N₁ N₂ : ℕ)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂) :
    cylSymmTensorProd q γ N₁ N₂ u v =
      ⟨rawQProd q γ N₁ N₂ u.1 v.1, rawQProd_mem_cylSectorSubmodule q γ u.2 v.2⟩ := by rfl

/-- Action of `⊗_q` on `cylSectorFromOrd` for strictly separated partitions `mu₁ < mu₂`. -/
theorem cylSymmTensorProd_fromOrd_of_lt (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < mu₂ j)
    (hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ mu₂ j := fun i j ↦ (hlt i j).le) :
    cylSymmTensorProd q γ N₁ N₂ (cylSectorFromOrd q γ mu₁) (cylSectorFromOrd q γ mu₂) =
      cylSectorFromOrd q γ (concatOrd mu₁ mu₂ hle) :=
  Subtype.ext (by
    rw [coe_cylSymmTensorProd, coe_cylSectorFromOrd, coe_cylSectorFromOrd, coe_cylSectorFromOrd]
    exact rawQProd_cylSlaterRaw_of_lt q γ mu₁ mu₂ hlt hle)

/-- Action of `⊗_q` on `cylSectorOrbital` for strictly separated sector partitions `mu₁ < mu₂`. -/
theorem cylSymmTensorProd_orbital_of_lt (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ}
    (mu₁ : SectorPart q N₁) (mu₂ : SectorPart q N₂)
    (hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i < mu₂.1 j)
    (hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁.1 i ≤ mu₂.1 j := fun i j ↦ (hlt i j).le) :
    cylSymmTensorProd q γ N₁ N₂ (cylSectorOrbital q γ N₁ mu₁) (cylSectorOrbital q γ N₂ mu₂) =
      cylSectorOrbital q γ (N₁ + N₂)
        ⟨concatOrd mu₁.1 mu₂.1 hle, fun hq ↦ concatOrd_strictMono hlt (mu₁.2 hq) (mu₂.2 hq)⟩ := by
  rw [← cylSectorFromOrd_of_sectorPart, ← cylSectorFromOrd_of_sectorPart,
    cylSymmTensorProd_fromOrd_of_lt q γ mu₁.1 mu₂.1 hlt hle]
  exact cylSectorFromOrd_of_sectorPart q γ
    ⟨concatOrd mu₁.1 mu₂.1 hle, fun hq ↦ concatOrd_strictMono hlt (mu₁.2 hq) (mu₂.2 hq)⟩

private def cylBasisMap (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ}
    (f : SectorPart q M → SectorPart q N) (hf : Function.Injective f) :
    CylSectorSpace q γ M →ₗᵢ[ℂ] CylSectorSpace q γ N :=
  ((orthonormal_iff_ite (v := fun a ↦ cylSectorOrbital q γ N (f a))).mpr fun a b ↦ by
    rw [orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N)]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, hf.ne hab]).orthogonalFamily.linearIsometry.comp
    (cylSectorBasis q γ M).repr.toLinearIsometry

private lemma cylBasisMap_apply_tsum {q M N : ℕ} {γ : ℝ} [Fact (0 < γ)]
    (f : SectorPart q M → SectorPart q N) (hf : Function.Injective f) (u : CylSectorSpace q γ M) :
    cylBasisMap q γ f hf u = ∑' lam : SectorPart q M,
      (cylSectorBasis q γ M).repr u lam • cylSectorOrbital q γ N (f lam) := by rfl

private lemma cylBasisMap_apply_orbital {q M N : ℕ} {γ : ℝ} [Fact (0 < γ)]
    (f : SectorPart q M → SectorPart q N) (hf : Function.Injective f) (lam : SectorPart q M) :
    cylBasisMap q γ f hf (cylSectorOrbital q γ M lam) = cylSectorOrbital q γ N (f lam) := by
  rw [cylBasisMap_apply_tsum, ← coe_cylSectorBasis q γ M]
  simp_rw [HilbertBasis.repr_self]
  rw [tsum_eq_single lam (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]
  rw [lp.coeFn_single, Pi.single_eq_same, one_smul]

private lemma cylSector_slm_eq_on {q M : ℕ} {γ : ℝ} [Fact (0 < γ)]
    {σ : ℂ →+* ℂ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L R : CylSectorSpace q γ M →SL[σ] F)
    (P : SectorPart q M → Prop) (u : CylSectorSpace q γ M)
    (hu : ∀ lam : SectorPart q M, ⟪cylSectorOrbital q γ M lam, u⟫_ℂ ≠ 0 → P lam)
    (h : ∀ lam : SectorPart q M, P lam →
      L (cylSectorOrbital q γ M lam) = R (cylSectorOrbital q γ M lam)) :
    L u = R u := by
  have hs := (cylSectorBasis q γ M).hasSum_repr u
  have heq : (fun lam ↦ L ((cylSectorBasis q γ M).repr u lam • cylSectorBasis q γ M lam)) =
      fun lam ↦ R ((cylSectorBasis q γ M).repr u lam • cylSectorBasis q γ M lam) := by
    funext lam
    by_cases hc : (cylSectorBasis q γ M).repr u lam = 0
    · simp [hc]
    · have hp := hu lam (by simpa [HilbertBasis.repr_apply_apply] using hc)
      simp only [map_smulₛₗ, coe_cylSectorBasis, h lam hp]
  exact (L.hasSum hs).unique (heq ▸ R.hasSum hs)

/-- Isometric orbital-shift operator on `CylSectorSpace q γ N` sending `Φ_λ` to `Φ_{λ + S}`. -/
def cylOrbitalShift (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (S N : ℕ) :
    CylSectorSpace q γ N →ₗᵢ[ℂ] CylSectorSpace q γ N :=
  cylBasisMap q γ (shiftSectorPart S) (shiftSectorPart_injective S)

/-- Hilbert-basis expansion formula for `cylOrbitalShift`. -/
theorem cylOrbitalShift_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (S N : ℕ)
    (u : CylSectorSpace q γ N) :
    cylOrbitalShift q γ S N u =
      ∑' lam : SectorPart q N,
        (cylSectorBasis q γ N).repr u lam • cylSectorOrbital q γ N (shiftSectorPart S lam) :=
  cylBasisMap_apply_tsum _ _ u

/-- Action of `cylOrbitalShift` on sector basis orbitals `Φ_λ`. -/
@[simp] theorem cylOrbitalShift_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (S N : ℕ)
    (lam : SectorPart q N) :
    cylOrbitalShift q γ S N (cylSectorOrbital q γ N lam) =
      cylSectorOrbital q γ N (shiftSectorPart S lam) :=
  cylBasisMap_apply_orbital _ _ lam

/-- Action of `cylOrbitalShift` on `cylSectorFromOrd`. -/
theorem cylOrbitalShift_fromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (S : ℕ) {N : ℕ}
    (lam : OrdPartition N) :
    cylOrbitalShift q γ S N (cylSectorFromOrd q γ lam) =
      cylSectorFromOrd q γ (shiftOrdPart S lam) := by
  by_cases h : Odd q → StrictMono lam
  · have h' : Odd q → StrictMono (shiftOrdPart S lam) := fun hq ↦ shiftOrdPart_strictMono S (h hq)
    let lamS : SectorPart q N := ⟨lam, h⟩
    let shS : SectorPart q N := ⟨shiftOrdPart S lam, h'⟩
    rw [show cylSectorFromOrd q γ lam = cylSectorOrbital q γ N lamS from
        cylSectorFromOrd_of_sectorPart q γ lamS,
      cylOrbitalShift_orbital,
      show cylSectorFromOrd q γ (shiftOrdPart S lam) = cylSectorOrbital q γ N shS from
        cylSectorFromOrd_of_sectorPart q γ shS]
    rfl
  · push Not at h
    have hnsm : ¬ StrictMono (shiftOrdPart S lam) := (shiftOrdPart_strictMono_iff S).not.mpr h.2
    rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ h.1 h.2, map_zero,
      cylSectorFromOrd_eq_zero_of_not_strictMono γ h.1 hnsm]

/-- Shifting orbitals by `0` is the identity on `CylSectorSpace`. -/
@[simp] theorem cylOrbitalShift_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (u : CylSectorSpace q γ N) : cylOrbitalShift q γ 0 N u = u :=
  cylSector_slm_eq_on (cylOrbitalShift q γ 0 N).toContinuousLinearMap
    (ContinuousLinearMap.id ℂ _) (fun _ ↦ True) u (fun _ _ ↦ trivial)
    fun lam _ ↦ by simp

/-- Composition law for orbital shifts on `CylSectorSpace`. -/
theorem cylOrbitalShift_add (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (S₁ S₂ : ℕ) {N : ℕ}
    (u : CylSectorSpace q γ N) :
    cylOrbitalShift q γ (S₁ + S₂) N u =
      cylOrbitalShift q γ S₁ N (cylOrbitalShift q γ S₂ N u) :=
  cylSector_slm_eq_on (cylOrbitalShift q γ (S₁ + S₂) N).toContinuousLinearMap
    ((cylOrbitalShift q γ S₁ N).toContinuousLinearMap.comp
      (cylOrbitalShift q γ S₂ N).toContinuousLinearMap)
    (fun _ ↦ True) u (fun _ _ ↦ trivial) fun lam _ ↦ by
      simp [shiftSectorPart_add]

/-- Isometric transport of `CylSectorSpace` along a particle-number equality `M = N`. -/
def cylSectorCast (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N) :
    CylSectorSpace q γ M →ₗᵢ[ℂ] CylSectorSpace q γ N :=
  cylBasisMap q γ (SectorPart.cast h) fun x y hab ↦ by
    subst h
    refine SectorPart.ext (OrdPartition.ext (funext fun i ↦ ?_))
    exact congrArg (fun p : SectorPart q M ↦ p.1 i) hab

/-- Hilbert-basis expansion formula for `cylSectorCast`. -/
theorem cylSectorCast_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N)
    (u : CylSectorSpace q γ M) :
    cylSectorCast q γ h u =
      ∑' lam : SectorPart q M,
        (cylSectorBasis q γ M).repr u lam • cylSectorOrbital q γ N (lam.cast h) :=
  cylBasisMap_apply_tsum _ _ u

/-- Action of `cylSectorCast` on sector basis orbitals. -/
@[simp] theorem cylSectorCast_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N)
    (lam : SectorPart q M) :
    cylSectorCast q γ h (cylSectorOrbital q γ M lam) = cylSectorOrbital q γ N (lam.cast h) :=
  cylBasisMap_apply_orbital _ _ lam

/-- Casting along `rfl` is the identity on `CylSectorSpace`. -/
@[simp] theorem cylSectorCast_refl (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (u : CylSectorSpace q γ N) : cylSectorCast q γ (rfl : N = N) u = u :=
  cylSector_slm_eq_on (cylSectorCast q γ rfl).toContinuousLinearMap
    (ContinuousLinearMap.id ℂ _) (fun _ ↦ True) u (fun _ _ ↦ trivial)
    fun lam _ ↦ by simp [show lam.cast rfl = lam by ext i; rfl]

/-- Action of `cylSectorCast` on `cylSectorFromOrd`. -/
theorem cylSectorCast_fromOrd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M N : ℕ} (h : M = N)
    (lam : OrdPartition M) :
    cylSectorCast q γ h (cylSectorFromOrd q γ lam) = cylSectorFromOrd q γ (lam.cast h) := by
  subst h; rw [cylSectorCast_refl]; congr 1

/-- Cylinder shift-concatenation product `u ⊙ v = u ⊗_q T_{b₁, N₁} v` (`eq:Slaterfact`),
shifting the orbitals of `v` by `q * N₁ + b₁.lastVal`. -/
def cylOdot (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁) :
    CylSectorSpace q γ N₁ →L[ℂ] CylSectorSpace q γ N₂ →L[ℂ]
      CylSectorSpace q γ (N₁ + N₂) :=
  let S := q * N₁ + b₁.lastVal
  let sh := (cylOrbitalShift q γ S N₂).toContinuousLinearMap
  let B : CylSectorSpace q γ N₁ →ₗ[ℂ] CylSectorSpace q γ N₂ →ₗ[ℂ]
      CylSectorSpace q γ (N₁ + N₂) :=
    { toFun := fun u ↦ ((cylSymmTensorProd q γ N₁ N₂ u).comp sh).toLinearMap
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simp }
  B.mkContinuous₂ ‖cylSymmTensorProd q γ N₁ N₂‖ fun u v ↦ by
    calc ‖cylSymmTensorProd q γ N₁ N₂ u (cylOrbitalShift q γ S N₂ v)‖
        ≤ ‖cylSymmTensorProd q γ N₁ N₂‖ * ‖u‖ * ‖cylOrbitalShift q γ S N₂ v‖ :=
          (cylSymmTensorProd q γ N₁ N₂).le_opNorm₂ u _
      _ = ‖cylSymmTensorProd q γ N₁ N₂‖ * ‖u‖ * ‖v‖ := by rw [LinearIsometry.norm_map]

/-- Definitional unfolding lemma for `cylOdot`. -/
theorem cylOdot_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂) :
    cylOdot q γ b₁ u v =
      cylSymmTensorProd q γ N₁ N₂ u (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v) := by rfl

/-- Evaluation of `cylOdot`. -/
@[simp] theorem cylOdot_apply (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N₁ N₂ : ℕ} (b₁ : OrdPartition N₁)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂) :
    cylOdot q γ b₁ u v =
      cylSymmTensorProd q γ N₁ N₂ u (cylOrbitalShift q γ (q * N₁ + b₁.lastVal) N₂ v) := by rfl

/-- Action of `⊙` on `cylSectorFromOrd` reproduces `partConcat` (`eq:productSlater`). -/
theorem cylOdot_fromOrd {q N₁ N₂ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (mu₁ : OrdPartition N₁) (mu₂ : OrdPartition N₂)
    (h₁ : mu₁ ⪯ rootPart q N₁ b₁) :
    cylOdot q γ b₁ (cylSectorFromOrd q γ mu₁) (cylSectorFromOrd q γ mu₂) =
      cylSectorFromOrd q γ (partConcat q b₁ mu₁ mu₂ h₁) := by
  let S := q * N₁ + b₁.lastVal
  have hlt : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i < shiftOrdPart S mu₂ j :=
    fun i j ↦ (domLE_rootPart_lt hq h₁ i).trans_le (Nat.le_add_right S (mu₂ j))
  have hle : ∀ i : Fin N₁, ∀ j : Fin N₂, mu₁ i ≤ shiftOrdPart S mu₂ j := fun i j ↦ (hlt i j).le
  have heq : concatOrd mu₁ (shiftOrdPart S mu₂) hle = partConcat q b₁ mu₁ mu₂ h₁ := by
    ext k; by_cases hk : k.1 < N₁
    · rw [concatOrd_apply_lt _ _ _ hk, partConcat_apply_lt _ _ _ _ _ hk]
    · rw [concatOrd_apply_ge _ _ _ (not_lt.mp hk), partConcat_apply_ge _ _ _ _ _ (not_lt.mp hk)]
      rfl
  rw [cylOdot_apply, cylOrbitalShift_fromOrd,
    cylSymmTensorProd_fromOrd_of_lt q γ mu₁ (shiftOrdPart S mu₂) hlt hle, heq]

private def concatShiftSector {q N₁ N₂ : ℕ} (S : ℕ) (mu : SectorPart q N₁)
    (nu : SectorPart q N₂) (hmu : ∀ i : Fin N₁, mu.1 i < S) : SectorPart q (N₁ + N₂) :=
  ⟨concatOrd mu.1 (shiftOrdPart S nu.1) (fun i _ ↦ (hmu i).le.trans (Nat.le_add_right S _)),
    fun hq ↦ concatOrd_strictMono (fun i _ ↦ (hmu i).trans_le (Nat.le_add_right S _))
      (mu.2 hq) (shiftOrdPart_strictMono S (nu.2 hq))⟩

private lemma cylOdot_orbital_lt {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)] (b₁ : OrdPartition N₁)
    (mu : SectorPart q N₁) (nu : SectorPart q N₂)
    (hmu : ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal) :
    cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu) (cylSectorOrbital q γ N₂ nu) =
      cylSectorOrbital q γ (N₁ + N₂) (concatShiftSector (q * N₁ + b₁.lastVal) mu nu hmu) := by
  rw [cylOdot_apply, cylOrbitalShift_orbital]
  exact cylSymmTensorProd_orbital_of_lt q γ mu (shiftSectorPart _ nu)
    (fun i _ ↦ (hmu i).trans_le (Nat.le_add_right _ _)) _

private lemma concatShiftSector_eq_iff {q N₁ N₂ : ℕ} (S : ℕ) (mu₁ mu₂ : SectorPart q N₁)
    (nu₁ nu₂ : SectorPart q N₂) (h₁ : ∀ i, mu₁.1 i < S) (h₂ : ∀ i, mu₂.1 i < S) :
    concatShiftSector S mu₁ nu₁ h₁ = concatShiftSector S mu₂ nu₂ h₂ ↔ mu₁ = mu₂ ∧ nu₁ = nu₂ := by
  refine ⟨fun h ↦ ⟨SectorPart.ext (OrdPartition.ext (funext fun i ↦ ?_)),
      SectorPart.ext (OrdPartition.ext (funext fun j ↦ ?_))⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩
  · have hi := congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1 (Fin.castAdd N₂ i)) h
    simpa [concatShiftSector, Fin.castAdd_lt] using hi
  · have hj := congrArg (fun x : SectorPart q (N₁ + N₂) ↦ x.1 (Fin.natAdd N₁ j)) h
    have hge : N₁ ≤ (Fin.natAdd N₁ j).1 := Nat.le_add_right N₁ j.1
    dsimp only [concatShiftSector] at hj
    rw [concatOrd_apply_ge _ _ _ hge, concatOrd_apply_ge _ _ _ hge,
      shiftOrdPart_apply, shiftOrdPart_apply] at hj
    have hj' : S + nu₁.1 j = S + nu₂.1 j := by
      simpa [show (⟨(Fin.natAdd N₁ j).1 - N₁, by omega⟩ : Fin N₂) = j from
        Fin.ext (by simp)] using hj
    exact Nat.add_left_cancel hj'

private lemma inner_cylOdot_basis {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)] (b₁ : OrdPartition N₁)
    (mu₁ mu₂ : SectorPart q N₁) (nu₁ nu₂ : SectorPart q N₂)
    (h₁ : ∀ i, mu₁.1 i < q * N₁ + b₁.lastVal) (h₂ : ∀ i, mu₂.1 i < q * N₁ + b₁.lastVal) :
    ⟪cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₁) (cylSectorOrbital q γ N₂ nu₁),
        cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₂) (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
      ⟪cylSectorOrbital q γ N₁ mu₁, cylSectorOrbital q γ N₁ mu₂⟫_ℂ *
        ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ := by
  rw [cylOdot_orbital_lt γ b₁ mu₁ nu₁ h₁, cylOdot_orbital_lt γ b₁ mu₂ nu₂ h₂,
    orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ (N₁ + N₂)),
    orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N₁),
    orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N₂)]
  by_cases hm : mu₁ = mu₂ <;> by_cases hn : nu₁ = nu₂ <;>
    simp [concatShiftSector_eq_iff, hm, hn]

/-- Inner product multiplicativity for `cylOdot` when the left arguments are supported strictly
below the orbital shift `q * N₁ + b₁.lastVal`. -/
theorem inner_cylOdot_eq_mul {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)] (b₁ : OrdPartition N₁)
    {u₁ u₂ : CylSectorSpace q γ N₁} (v₁ v₂ : CylSectorSpace q γ N₂)
    (hu₁ : ∀ mu : SectorPart q N₁,
      ⟪cylSectorOrbital q γ N₁ mu, u₁⟫_ℂ ≠ 0 → ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal)
    (hu₂ : ∀ mu : SectorPart q N₁,
      ⟪cylSectorOrbital q γ N₁ mu, u₂⟫_ℂ ≠ 0 → ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal) :
    ⟪cylOdot q γ b₁ u₁ v₁, cylOdot q γ b₁ u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  let P₁ : SectorPart q N₁ → Prop := fun mu ↦ ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal
  have h2 : ∀ (mu₂ : SectorPart q N₁) (nu₁ nu₂ : SectorPart q N₂), P₁ mu₂ →
      ⟪cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ nu₁),
          cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₂) (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
        ⟪u₁, cylSectorOrbital q γ N₁ mu₂⟫_ℂ *
          ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ := fun mu₂ nu₁ nu₂ hmu₂ ↦
    cylSector_slm_eq_on
      (((innerSL ℂ).flip (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₂)
        (cylSectorOrbital q γ N₂ nu₂))).comp
        ((cylOdot q γ b₁).flip (cylSectorOrbital q γ N₂ nu₁)))
      (((ContinuousLinearMap.lsmul ℂ ℂ).flip
        ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ).comp
        ((innerSL ℂ).flip (cylSectorOrbital q γ N₁ mu₂)))
      P₁ u₁ hu₁ fun mu₁ hmu₁ ↦ inner_cylOdot_basis γ b₁ mu₁ mu₂ nu₁ nu₂ hmu₁ hmu₂
  have h3 : ∀ (nu₁ nu₂ : SectorPart q N₂),
      ⟪cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ nu₁),
          cylOdot q γ b₁ u₂ (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
        ⟪u₁, u₂⟫_ℂ * ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ := by
    intro nu₁ nu₂
    have heq := cylSector_slm_eq_on
      ((innerSL ℂ (cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ nu₁))).comp
        ((cylOdot q γ b₁).flip (cylSectorOrbital q γ N₂ nu₂)))
      ((ContinuousLinearMap.lsmul ℂ ℂ
        ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ).comp
        (innerSL ℂ u₁))
      P₁ u₂ hu₂ fun mu₂ hmu₂ ↦ by
        change ⟪cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ nu₁),
            cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₂) (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
          ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ *
            ⟪u₁, cylSectorOrbital q γ N₁ mu₂⟫_ℂ
        rw [h2 mu₂ nu₁ nu₂ hmu₂, mul_comm]
    change ⟪cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ nu₁),
        cylOdot q γ b₁ u₂ (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
      ⟪cylSectorOrbital q γ N₂ nu₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ * ⟪u₁, u₂⟫_ℂ at heq
    rw [heq, mul_comm]
  have h4 : ∀ (nu₂ : SectorPart q N₂),
      ⟪cylOdot q γ b₁ u₁ v₁, cylOdot q γ b₁ u₂ (cylSectorOrbital q γ N₂ nu₂)⟫_ℂ =
        ⟪u₁, u₂⟫_ℂ * ⟪v₁, cylSectorOrbital q γ N₂ nu₂⟫_ℂ := fun nu₂ ↦
    cylSector_slm_eq_on
      (((innerSL ℂ).flip (cylOdot q γ b₁ u₂ (cylSectorOrbital q γ N₂ nu₂))).comp
        (cylOdot q γ b₁ u₁))
      ((ContinuousLinearMap.lsmul ℂ ℂ ⟪u₁, u₂⟫_ℂ).comp
        ((innerSL ℂ).flip (cylSectorOrbital q γ N₂ nu₂)))
      (fun _ ↦ True) v₁ (fun _ _ ↦ trivial) fun nu₁ _ ↦ h3 nu₁ nu₂
  have h5 := cylSector_slm_eq_on
    ((innerSL ℂ (cylOdot q γ b₁ u₁ v₁)).comp (cylOdot q γ b₁ u₂))
    ((ContinuousLinearMap.lsmul ℂ ℂ ⟪u₁, u₂⟫_ℂ).comp (innerSL ℂ v₁))
    (fun _ ↦ True) v₂ (fun _ _ ↦ trivial) fun nu₂ _ ↦ h4 nu₂
  exact h5

/-- Norm-square multiplicativity for `cylOdot` when `u` is supported strictly below
`q * N₁ + b₁.lastVal`. -/
theorem norm_sq_cylOdot_eq_mul {q N₁ N₂ : ℕ} (γ : ℝ) [Fact (0 < γ)] (b₁ : OrdPartition N₁)
    (u : CylSectorSpace q γ N₁) (v : CylSectorSpace q γ N₂)
    (hu : ∀ mu : SectorPart q N₁,
      ⟪cylSectorOrbital q γ N₁ mu, u⟫_ℂ ≠ 0 → ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal) :
    ‖cylOdot q γ b₁ u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_cylOdot_eq_mul γ b₁ v v hu hu)
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  simpa [sq] using h

/-- For `1 ≤ q`, every active orbital of `cylWavefn q γ b₁` lies strictly below
`q * N₁ + b₁.lastVal`. -/
theorem cylWavefn_orbital_lt {q N₁ : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (mu : SectorPart q N₁)
    (hne : ⟪cylSectorOrbital q γ N₁ mu, cylWavefn q γ b₁⟫_ℂ ≠ 0) :
    ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal := by
  rw [inner_cylSectorOrbital_cylWavefn] at hne
  have hdom : mu.1 ⪯ rootPart q N₁ b₁ := by
    by_contra hndom
    exact hne (cylCoeff_eq_zero_of_not_dom q γ hndom)
  exact domLE_rootPart_lt hq hdom

private lemma cylOdot_assoc_basis {q N₁ N₂ N₃ : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (mu₁ : SectorPart q N₁) (mu₂ : SectorPart q N₂) (mu₃ : SectorPart q N₃)
    (h₁ : ∀ i : Fin N₁, mu₁.1 i < q * N₁ + b₁.lastVal)
    (h₂ : ∀ j : Fin N₂, mu₂.1 j < q * N₂ + b₂.lastVal) :
    cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm
        (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₁)
          (cylOdot q γ b₂ (cylSectorOrbital q γ N₂ mu₂) (cylSectorOrbital q γ N₃ mu₃))) =
      cylOdot q γ (bConcat b₁ b₂)
        (cylOdot q γ b₁ (cylSectorOrbital q γ N₁ mu₁) (cylSectorOrbital q γ N₂ mu₂))
        (cylSectorOrbital q γ N₃ mu₃) := by
  let S₁ := q * N₁ + b₁.lastVal
  let S₂ := q * N₂ + b₂.lastVal
  have hS12 : q * (N₁ + N₂) + (bConcat b₁ b₂).lastVal = S₁ + S₂ := by
    rw [bConcat_lastVal, mul_add]; dsimp [S₁, S₂]; ring
  have h12 : ∀ r : Fin (N₁ + N₂), (concatShiftSector S₁ mu₁ mu₂ h₁).1 r <
      q * (N₁ + N₂) + (bConcat b₁ b₂).lastVal := fun r ↦ by
    rw [hS12]
    by_cases hr : r.1 < N₁
    · simp only [concatShiftSector, concatOrd_apply_lt _ _ _ hr]
      exact (h₁ ⟨r.1, hr⟩).trans_le (Nat.le_add_right S₁ S₂)
    · simp only [concatShiftSector, concatOrd_apply_ge _ _ _ (not_lt.mp hr), shiftOrdPart_apply]
      exact Nat.add_lt_add_left (h₂ ⟨r.1 - N₁, by omega⟩) S₁
  rw [cylOdot_orbital_lt γ b₂ mu₂ mu₃ h₂, cylOdot_orbital_lt γ b₁ mu₁ _ h₁, cylSectorCast_orbital,
    cylOdot_orbital_lt γ b₁ mu₁ mu₂ h₁, cylOdot_orbital_lt γ (bConcat b₁ b₂) _ mu₃ h12]
  congr 1; ext k; simp only [SectorPart.coe_cast, OrdPartition.cast_apply]
  by_cases hk1 : k.1 < N₁
  · have hkl : (Fin.cast (Nat.add_assoc N₁ N₂ N₃) k : Fin (N₁ + (N₂ + N₃))).1 < N₁ := by
      simpa using hk1
    have hkl' : k.1 < N₁ + N₂ := hk1.trans_le (Nat.le_add_right N₁ N₂)
    dsimp only [concatShiftSector]
    rw [concatOrd_apply_lt _ _ _ hkl, concatOrd_apply_lt _ _ _ hkl', concatOrd_apply_lt _ _ _ hk1]
    simp
  · by_cases hk2 : k.1 < N₁ + N₂
    · have hkn1 : N₁ ≤ (Fin.cast (Nat.add_assoc N₁ N₂ N₃) k : Fin (N₁ + (N₂ + N₃))).1 := by
        simpa using not_lt.mp hk1
      have hksub : (Fin.cast (Nat.add_assoc N₁ N₂ N₃) k).1 - N₁ < N₂ := by
        simp; omega
      dsimp only [concatShiftSector]
      rw [concatOrd_apply_ge _ _ _ hkn1, shiftOrdPart_apply, concatOrd_apply_lt _ _ _ hksub,
        concatOrd_apply_lt _ _ _ hk2, concatOrd_apply_ge _ _ _ (not_lt.mp hk1), shiftOrdPart_apply]
      dsimp only [S₁]; congr 1
    · have hkn1 : N₁ ≤ (Fin.cast (Nat.add_assoc N₁ N₂ N₃) k : Fin (N₁ + (N₂ + N₃))).1 := by
        simpa using not_lt.mp hk1
      have hkn2 : N₂ ≤ ((Fin.cast (Nat.add_assoc N₁ N₂ N₃) k).1 - N₁ : ℕ) := by
        simp; omega
      dsimp only [concatShiftSector]
      rw [concatOrd_apply_ge _ _ _ hkn1, shiftOrdPart_apply,
        concatOrd_apply_ge _ _ _ (k := ⟨(Fin.cast (Nat.add_assoc N₁ N₂ N₃) k).1 - N₁, by
          simp; omega⟩) hkn2,
        shiftOrdPart_apply, concatOrd_apply_ge _ _ _ (not_lt.mp hk2), shiftOrdPart_apply, hS12]
      have hidx : (⟨(Fin.cast (Nat.add_assoc N₁ N₂ N₃) k).1 - N₁ - N₂, by simp; omega⟩ : Fin N₃) =
          ⟨k.1 - (N₁ + N₂), by omega⟩ := Fin.ext (by simp; omega)
      rw [hidx]; dsimp only [S₁, S₂]; omega

/-- Associativity of `cylOdot` under `(u₁ ⊙ u₂) ⊙ u₃ = u₁ ⊙ (u₂ ⊙ u₃)` (up to `cylSectorCast`)
when `u₁` is supported strictly below `q * N₁ + b₁.lastVal` and `u₂` is supported strictly
below `q * N₂ + b₂.lastVal`. -/
theorem cylOdot_assoc {q N₁ N₂ N₃ : ℕ} (γ : ℝ) [Fact (0 < γ)]
    (b₁ : OrdPartition N₁) (b₂ : OrdPartition N₂)
    (u₁ : CylSectorSpace q γ N₁) (u₂ : CylSectorSpace q γ N₂) (u₃ : CylSectorSpace q γ N₃)
    (hu₁ : ∀ mu : SectorPart q N₁,
      ⟪cylSectorOrbital q γ N₁ mu, u₁⟫_ℂ ≠ 0 → ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal)
    (hu₂ : ∀ mu : SectorPart q N₂,
      ⟪cylSectorOrbital q γ N₂ mu, u₂⟫_ℂ ≠ 0 → ∀ j : Fin N₂, mu.1 j < q * N₂ + b₂.lastVal) :
    cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm
        (cylOdot q γ b₁ u₁ (cylOdot q γ b₂ u₂ u₃)) =
      cylOdot q γ (bConcat b₁ b₂) (cylOdot q γ b₁ u₁ u₂) u₃ := by
  let P₁ : SectorPart q N₁ → Prop := fun mu ↦ ∀ i : Fin N₁, mu.1 i < q * N₁ + b₁.lastVal
  let P₂ : SectorPart q N₂ → Prop := fun mu ↦ ∀ j : Fin N₂, mu.1 j < q * N₂ + b₂.lastVal
  have h2 : ∀ (mu₂ : SectorPart q N₂) (mu₃ : SectorPart q N₃), P₂ mu₂ →
      cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm
          (cylOdot q γ b₁ u₁
            (cylOdot q γ b₂ (cylSectorOrbital q γ N₂ mu₂) (cylSectorOrbital q γ N₃ mu₃))) =
        cylOdot q γ (bConcat b₁ b₂)
          (cylOdot q γ b₁ u₁ (cylSectorOrbital q γ N₂ mu₂)) (cylSectorOrbital q γ N₃ mu₃) :=
    fun mu₂ mu₃ hmu₂ ↦ cylSector_slm_eq_on
      ((cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm).toContinuousLinearMap.comp
        ((cylOdot q γ b₁).flip
          (cylOdot q γ b₂ (cylSectorOrbital q γ N₂ mu₂) (cylSectorOrbital q γ N₃ mu₃))))
      (((cylOdot q γ (bConcat b₁ b₂)).flip (cylSectorOrbital q γ N₃ mu₃)).comp
        ((cylOdot q γ b₁).flip (cylSectorOrbital q γ N₂ mu₂)))
      P₁ u₁ hu₁ fun mu₁ hmu₁ ↦ cylOdot_assoc_basis γ b₁ b₂ mu₁ mu₂ mu₃ hmu₁ hmu₂
  have h3 : ∀ mu₃ : SectorPart q N₃,
      cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm
          (cylOdot q γ b₁ u₁ (cylOdot q γ b₂ u₂ (cylSectorOrbital q γ N₃ mu₃))) =
        cylOdot q γ (bConcat b₁ b₂) (cylOdot q γ b₁ u₁ u₂) (cylSectorOrbital q γ N₃ mu₃) :=
    fun mu₃ ↦ cylSector_slm_eq_on
      (((cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm).toContinuousLinearMap.comp
        (cylOdot q γ b₁ u₁)).comp ((cylOdot q γ b₂).flip (cylSectorOrbital q γ N₃ mu₃)))
      (((cylOdot q γ (bConcat b₁ b₂)).flip (cylSectorOrbital q γ N₃ mu₃)).comp
        (cylOdot q γ b₁ u₁))
      P₂ u₂ hu₂ fun mu₂ hmu₂ ↦ h2 mu₂ mu₃ hmu₂
  exact cylSector_slm_eq_on
    (((cylSectorCast q γ (Nat.add_assoc N₁ N₂ N₃).symm).toContinuousLinearMap.comp
      (cylOdot q γ b₁ u₁)).comp (cylOdot q γ b₂ u₂))
    (cylOdot q γ (bConcat b₁ b₂) (cylOdot q γ b₁ u₁ u₂))
    (fun _ ↦ True) u₃ (fun _ _ ↦ trivial) fun mu₃ _ ↦ h3 mu₃

end CylinderOdotProduct

/-! ### 3. Irreducible Cylinder Wavefunction `cylIrredWavefn` and `eq:normirrep` Bounds -/

section IrreducibleCylinderWavefunction

/-- Finiteness of irreducible `SectorPart q N` dominated by `rootPart q N b`. -/
instance instFintypeSectorPartDomLEIrred (q N : ℕ) (b : OrdPartition N) :
    Fintype { lam : SectorPart q N // lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1 } :=
  Fintype.ofInjective
    (fun lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1 } ↦
      (⟨lam.1.1, lam.2⟩ : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam }))
    (fun _ _ h ↦ Subtype.ext (SectorPart.ext
      (congrArg (fun x : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧
        isIrreducible q b lam } ↦ x.1) h)))

/-- Irreducible cylinder wavefunction `Ψ̂_{b,N}` (`eq:irredexp`), summing over irreducible
partitions `λ ⪯ λ^{(q)}_N(b)`. -/
def cylIrredWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    CylSectorSpace q γ N :=
  ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
    cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1

/-- Definitional unfolding lemma for `cylIrredWavefn`. -/
theorem cylIrredWavefn_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (b : OrdPartition N) :
    cylIrredWavefn q γ b =
      ∑ lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam },
        cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1 := by rfl

/-- Restriction of `cylIrredWavefn q γ b` to the active sector basis `SectorPart q N`. -/
theorem cylIrredWavefn_eq_sum_sectorPart (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) :
    cylIrredWavefn q γ b =
      ∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1 },
        cylCoeff q γ b lam.1.1 • cylSectorOrbital q γ N lam.1 := by
  classical
  rw [cylIrredWavefn_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
      Odd q → StrictMono lam.1)]
  have hzero : ∑ lam ∈ Finset.univ.filter
      (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
        ¬ (Odd q → StrictMono lam.1)),
      cylCoeff q γ b lam.1 • cylSectorFromOrd q γ lam.1 = 0 :=
    Finset.sum_eq_zero fun lam hlam ↦ by
      have hn := (Finset.mem_filter.mp hlam).2
      push Not at hn
      rw [cylSectorFromOrd_eq_zero_of_not_strictMono γ hn.1 hn.2, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun lam hlam ↦ ⟨(⟨lam.1, (Finset.mem_filter.mp hlam).2⟩ :
        SectorPart q N), lam.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))
    (fun lam _ ↦ ⟨⟨lam.1.1, lam.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam.1.2⟩, rfl⟩)
    fun lam hlam ↦ by
      dsimp only
      let lamS : SectorPart q N := ⟨lam.1, (Finset.mem_filter.mp hlam).2⟩
      rw [cylSectorFromOrd_of_sectorPart q γ lamS]

/-- Inner product of `cylIrredWavefn q γ b` with any occupation-basis orbital `Φ_λ`. -/
theorem inner_cylSectorOrbital_cylIrredWavefn (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) (lam : SectorPart q N)
    [Decidable (lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1)] :
    ⟪cylSectorOrbital q γ N lam, cylIrredWavefn q γ b⟫_ℂ =
      if lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1 then cylCoeff q γ b lam.1 else 0 := by
  rw [cylIrredWavefn_eq_sum_sectorPart, inner_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨lam, h⟩]
    · rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), mul_one]
    · intro mu _ hne
      have hne' : lam ≠ mu.1 := fun h0 ↦ hne (Subtype.ext h0.symm)
      rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne'), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun mu _ ↦ ?_
    have hne : lam ≠ mu.1 := fun h0 ↦ h (h0 ▸ mu.2)
    rw [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), mul_zero]

/-- For `1 ≤ q`, every active orbital of `cylIrredWavefn q γ b` lies strictly below
`q * N + b.lastVal`. -/
theorem cylIrredWavefn_orbital_lt {q N : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition N) (mu : SectorPart q N)
    (hne : ⟪cylSectorOrbital q γ N mu, cylIrredWavefn q γ b⟫_ℂ ≠ 0) :
    ∀ i : Fin N, mu.1 i < q * N + b.lastVal := by
  classical
  rw [inner_cylSectorOrbital_cylIrredWavefn] at hne
  split_ifs at hne with h
  · exact domLE_rootPart_lt hq h.1
  · exact absurd rfl hne

private lemma norm_sq_cylCoeff_eq (q : ℕ) (γ : ℝ) {N : ℕ} (b lam : OrdPartition N) :
    ‖cylCoeff q γ b lam‖ ^ 2 =
      Real.exp (-(γ ^ 2) * (deltaWeight q b lam : ℝ)) * ‖wCoeff q b lam‖ ^ 2 /
        (lam.occFact : ℝ) := by
  rw [cylCoeff_def, cylGeomWeight_def, norm_div, norm_mul, div_pow, mul_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    ← Real.exp_nat_mul]
  congr 3; push_cast; ring

/-- Exact identity `‖Ψ̂_{b,N}‖² = irredCoeffSqSum q γ b` connecting Hilbert norm to
`IrreducibleEstimates`. -/
theorem norm_sq_cylIrredWavefn_eq_irredCoeffSqSum (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (b : OrdPartition N) : ‖cylIrredWavefn q γ b‖ ^ 2 = irredCoeffSqSum q γ b := by
  classical
  rw [cylIrredWavefn_eq_sum_sectorPart, norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum, map_sum]
  have horth := orthonormal_iff_ite.mp (orthonormal_cylSectorOrbital q γ N)
  have hL : ∀ mu : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b ∧ isIrreducible q b lam.1 },
      RCLike.re ⟪∑ lam : { lam : SectorPart q N // lam.1 ⪯ rootPart q N b ∧
          isIrreducible q b lam.1 }, cylCoeff q γ b lam.1.1 • cylSectorOrbital q γ N lam.1,
        cylCoeff q γ b mu.1.1 • cylSectorOrbital q γ N mu.1⟫_ℂ =
      ‖cylCoeff q γ b mu.1.1‖ ^ 2 := fun mu ↦ by
    rw [inner_smul_right, sum_inner, Finset.sum_eq_single mu]
    · rw [inner_smul_left, horth, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
        mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]; rfl
    · intro lam _ hne
      have hne' : lam.1 ≠ mu.1 := fun h ↦ hne (Subtype.ext h)
      rw [inner_smul_left, horth, ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), mul_zero]
    · simp
  simp_rw [hL, norm_sq_cylCoeff_eq, irredCoeffSqSum_def]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
      Odd q → StrictMono lam.1)]
  have hzero : ∑ lam ∈ Finset.univ.filter
      (fun lam : { lam : OrdPartition N // lam ⪯ rootPart q N b ∧ isIrreducible q b lam } ↦
        ¬ (Odd q → StrictMono lam.1)),
      Real.exp (-(γ ^ 2) * (deltaWeight q b lam.1 : ℝ)) * ‖wCoeff q b lam.1‖ ^ 2 /
        (lam.1.occFact : ℝ) = 0 :=
    Finset.sum_eq_zero fun lam hlam ↦ by
      have hn := (Finset.mem_filter.mp hlam).2
      push Not at hn
      rw [wCoeff_eq_zero_of_odd_not_strictMono hn.1 hn.2]
      simp
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun lam hlam ↦ ⟨⟨lam.1, (Finset.mem_filter.mp hlam).2⟩, lam.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h))
    (fun lam _ ↦ ⟨⟨lam.1.1, lam.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lam.1.2⟩, rfl⟩)
    fun _ _ ↦ rfl

/-- On length-`1` root partitions with `q ≥ 1`, `cylIrredWavefn q γ b` equals the root orbital
state `Φ_{λ^{(q)}_1(b)}`. -/
theorem cylIrredWavefn_length_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition 1) :
    cylIrredWavefn q γ b =
      cylSectorOrbital q γ 1 ⟨rootPart q 1 b, fun _ ↦ rootPart_strictMono hq b⟩ := by
  let r : { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam } :=
    ⟨rootPart q 1 b, domLE_refl _, fun s ⟨hs1, hsN, _⟩ ↦ by omega⟩
  have huniq : ∀ x : { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam },
      x = r := fun ⟨lam, hdom, _⟩ ↦ by
    refine Subtype.ext (OrdPartition.ext (funext fun i ↦ ?_))
    rw [Fin.eq_zero i]; change lam 0 = rootPart q 1 b 0
    simpa [OrdPartition.weight_def] using hdom.1
  have huniv : (Finset.univ :
      Finset { lam : OrdPartition 1 // lam ⪯ rootPart q 1 b ∧ isIrreducible q b lam }) = {r} := by
    ext x; simp [huniq x]
  rw [cylIrredWavefn_def, huniv, Finset.sum_singleton]
  dsimp [r]; rw [cylCoeff_rootPart hq, one_smul]
  exact cylSectorFromOrd_of_sectorPart q γ ⟨rootPart q 1 b, fun _ ↦ rootPart_strictMono hq b⟩

/-- On length-`1` root partitions with `q ≥ 1`, `‖Ψ̂_{b,1}‖² = 1`. -/
theorem norm_sq_cylIrredWavefn_length_one {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) [Fact (0 < γ)]
    (b : OrdPartition 1) : ‖cylIrredWavefn q γ b‖ ^ 2 = 1 := by
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum, irredCoeffSqSum_length_one hq]

/-- Exponential norm-square bound `eq:normirrep` (`eq:normseg`) for `cylIrredWavefn`. -/
theorem norm_sq_cylIrredWavefn_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤ Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ)) := by
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  exact sum_irred_norm_sq_coeff_le hq hN hγ b

/-- Exponential norm-square bound for `cylIrredWavefn` under `0 < C_q(γ)`. -/
theorem norm_sq_cylIrredWavefn_le_of_pos {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤ Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ)) := by
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  exact sum_irred_norm_sq_coeff_le_of_pos hq hN hγ b

/-- Second inequality of `eq:normseg`: `‖Ψ̂_{b,N}‖² ≤ exp(-q(N - 1) C_q(γ))` under `0 < C_q(γ)`. -/
theorem norm_sq_cylIrredWavefn_le_q_pred {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤ Real.exp (-cylDecayRate q γ * ((q * (N - 1) : ℕ) : ℝ)) := by
  refine (norm_sq_cylIrredWavefn_le_of_pos hq hN hγ b).trans (Real.exp_le_exp.mpr ?_)
  have hle : ((q * (N - 1) : ℕ) : ℝ) ≤ (irredSegLen q b : ℝ) :=
    Nat.cast_le.mpr (q_mul_pred_le_irredSegLen q b)
  nlinarith

/-- Sharpened `q ≥ 2` norm-square bound with `-(3/2)(N - 1)` decay slack for `cylIrredWavefn`. -/
theorem norm_sq_cylIrredWavefn_slack_le {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) {γ : ℝ} [Fact (0 < γ)]
    (hγ : 2 * (4 * (q : ℝ) + 1) ≤ γ ^ 2) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (3 / 2 : ℝ) * ((N : ℝ) - 1)) := by
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  exact sum_irred_norm_sq_coeff_slack_le hq hN hγ b

/-- Sharpened `q ≥ 2` norm-square bound with `-(3/2)(N - 1)` slack under `0 < C_q(γ)`. -/
theorem norm_sq_cylIrredWavefn_slack_le_of_pos {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) {γ : ℝ}
    [Fact (0 < γ)] (hγ : 0 < cylDecayRate q γ) (b : OrdPartition N) :
    ‖cylIrredWavefn q γ b‖ ^ 2 ≤
      Real.exp (-cylDecayRate q γ * (irredSegLen q b : ℝ) - (3 / 2 : ℝ) * ((N : ℝ) - 1)) := by
  rw [norm_sq_cylIrredWavefn_eq_irredCoeffSqSum]
  exact sum_irred_norm_sq_coeff_slack_le_of_pos hq hN hγ b

end IrreducibleCylinderWavefunction

/-! ### 4. Erratum Witness for Literal `T_{b^{(1)}, N_1}` Formula -/

section ErratumCounterexample

/-- Literal shift formula `j ↦ q(N₁ - 1) + |b₁| + λ₂(j)` written in `FQHS_as_MPS_Arxiv.tex`
lines 433--434 (which differs from the true orbital offset `q N₁ + b₁.lastVal`). -/
def literalShiftOrdPart (q N₁ : ℕ) (b₁ : OrdPartition N₁) {N₂ : ℕ} (lam₂ : OrdPartition N₂) :
    OrdPartition N₂ where
  toFun j := q * (N₁ - 1) + b₁.weight + lam₂ j
  monotone' _ _ hij := Nat.add_le_add_left (lam₂.monotone hij) _

/-- Definitional unfolding lemma for `literalShiftOrdPart`. -/
theorem literalShiftOrdPart_def (q N₁ : ℕ) (b₁ : OrdPartition N₁) {N₂ : ℕ}
    (lam₂ : OrdPartition N₂) :
    literalShiftOrdPart q N₁ b₁ lam₂ =
      ⟨fun j ↦ q * (N₁ - 1) + b₁.weight + lam₂ j,
        fun _ _ hij ↦ Nat.add_le_add_left (lam₂.monotone hij) _⟩ := by rfl

/-- Evaluation of `literalShiftOrdPart`. -/
@[simp] theorem literalShiftOrdPart_apply (q N₁ : ℕ) (b₁ : OrdPartition N₁) {N₂ : ℕ}
    (lam₂ : OrdPartition N₂) (j : Fin N₂) :
    literalShiftOrdPart q N₁ b₁ lam₂ j = q * (N₁ - 1) + b₁.weight + lam₂ j := by rfl

/-- Counterexample showing that the literal formula `q(N₁ - 1) + |b₁|` in `FQHS_as_MPS_Arxiv.tex`
(lines 433--434) overlaps `λ^{(1)}_{N₁}` (`q = 1, N₁ = 2, N₂ = 1, b₁ = (0, 2), b₂ = (0)`),
colliding at orbital `3` instead of the true root orbital `4 = q N₁ + b₁.lastVal`. -/
theorem literal_T_shift_overlap_counterexample :
    let b₁ : OrdPartition 2 := ⟨fun i ↦ if i.1 = 0 then 0 else 2, by decide⟩
    let b₂ : OrdPartition 1 := 0
    rootPart 1 2 b₁ (Fin.last 1) =
        literalShiftOrdPart 1 2 b₁ (rootPart 1 1 b₂) 0 ∧
      literalShiftOrdPart 1 2 b₁ (rootPart 1 1 b₂) 0 ≠
        rootPart 1 (2 + 1) (bConcat b₁ b₂) ⟨2, by decide⟩ := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [literalShiftOrdPart_apply, OrdPartition.weight_def, Fin.sum_univ_two]
  · simp [literalShiftOrdPart_apply, OrdPartition.weight_def, Fin.sum_univ_two, bConcat_apply_ge,
      OrdPartition.lastVal_of_pos]

end ErratumCounterexample

end Papers.arxiv_2601_12165

end
