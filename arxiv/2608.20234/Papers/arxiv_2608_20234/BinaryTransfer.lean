module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Gravel, "Algorithms, Complexity, and
   Entropy of the Bernard-Letac Fair-Sampling Construction", arXiv:2608.20234 (v2),
   https://arxiv.org/abs/2608.20234. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20234.Defs
public import Papers.arxiv_2608_20234.KummerAndFairness
public import Papers.arxiv_2608_20234.FairnessStopping
public import Papers.arxiv_2608_20234.Algorithms
public import Papers.arxiv_2608_20234.AvoidingPitfall
public import Papers.arxiv_2608_20234.PrimeTransfer
public import Papers.arxiv_2608_20234.PrimeTransferTables
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Transfer Automaton for the Binary First-Passage Kernel

Binary specialization (`p = 2`, `I = Fin 2`) of Section 4 (`\label{sec:transfer}`, L888–1295) of
`arXiv:2608.20234v2` (*Algorithms, Complexity, and Entropy of the Bernard--Letac Fair-Sampling
Construction* by Claude Gravel): bitwise `H_2`, kernel `κ` mod `2`, rank reduction, closed 7-state
transfer automaton (`cor:binary-table`, `tab:transfer`), involution (`rem:involution`), and
`O(T log T)` fair bit extraction (`alg:automaton`, `cor:P1-binary`), linked to `PrimeTransfer` and
`PrimeTransferTables`.

## Main declarations

- `mem_Hm_fin2_two_iff`, `mem_ContSet_fin2_two_iff`, `binaryPathCount`, `binaryKernel`,
  `binaryPathCount_eq_card`, `binaryPathCount_eq_card_lattice`, `binaryKernel_zero_left`,
  `binaryPathCount_eq_primePathCount`, `binaryKernel_eq_primeKernel`, `eq_rank_kernel`: binary
  `H_2` characterization, kernel `κ` (`def:kernel`), and rank reduction (`eq:rank-kernel`).
- `sectionOp`, `TransferState`, `evalState`, `swapCoords`, `lem_parity_bits`, `lem_doubling`,
  `lem_blocks`, `lem_aligned`, `lem_halfblock`, `lem_halfblock_mirror`, `lem_oddodd`,
  `transferDelta`, `acceptStates`, `automatonRun`, `automatonCompute`, `thm_transfer`: binary
  transfer theorem (`thm:transfer`) and Table 1 (`tab:transfer`).
- `binaryColVec`, `transferStateEquivPrime`, `cor_binary_table`, `rem_involution`: specialization
  to `PrimeTransferState 2 (Fin 2)` (`cor:binary-table`, `tab:transfer`) and `rem:involution`.
- `kernelBitWidth`, `automatonEval`, `cor_kernel_eval`, `algAutomatonWordRun`, `algAutomatonWord`,
  `algAutomatonWordSteps`, `algAutomatonFuel`, `algAutomatonOutcome`, `rem_truncation`,
  `cor_P1_binary`: `O(log max)` kernel evaluation (`cor:kernel-eval`), Algorithm 6
  (`alg:automaton`), `rem:truncation`, and `O(T log T)` fair bit extraction (`cor:P1-binary`).

## Source correspondence (`manuscript_arxiv_v2.tex`, v2)

- `\label{sec:transfer}`, `\label{def:kernel}` (L888–911), `\label{eq:rank-kernel}` (L935–938):
  `mem_Hm_fin2_two_iff`, `binaryPathCount`, `binaryKernel`, `binaryKernel_eq_primeKernel`,
  `eq_rank_kernel`.
- `\label{cor:binary-table}`, `\label{tab:transfer}` (L1178–1214), `\label{rem:involution}`
  (L1224–1227): `TransferState`, `evalState`, `transferDelta`, `acceptStates`, `binaryColVec`,
  `transferStateEquivPrime`, `cor_binary_table`, `rem_involution`.
- `\label{cor:kernel-eval}` (L1233–1236),
  `\label{rem:truncation}` (L1240–1290): `cor_kernel_eval`, `algAutomatonOutcome`,
  `rem_truncation`, `cor_P1_binary`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_20234

/-! ### Bitwise characterization of `H_2` on `Fin 2` -/

section BitwiseCharacterization

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
private lemma fin2Vec_add (a₁ b₁ a₂ b₂ : ℕ) :
    fin2Vec a₁ b₁ + fin2Vec a₂ b₂ = fin2Vec (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> simp
private lemma fin2Vec_sub (a₁ b₁ a₂ b₂ : ℕ) :
    fin2Vec a₁ b₁ - fin2Vec a₂ b₂ = fin2Vec (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> simp
private lemma fin2Vec_le_iff {a₁ b₁ a₂ b₂ : ℕ} :
    fin2Vec a₁ b₁ ≤ fin2Vec a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ :=
  ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩
private lemma fin2Vec_eq_iff {a₁ b₁ a₂ b₂ : ℕ} :
    fin2Vec a₁ b₁ = fin2Vec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· (0 : Fin 2)) h, by simpa using congrArg (· (1 : Fin 2)) h⟩,
   fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
private lemma fin2Vec_unitVec_zero : unitVec (0 : Fin 2) = fin2Vec 1 0 := by simp [fin2Vec_def]
private lemma fin2Vec_unitVec_one : unitVec (1 : Fin 2) = fin2Vec 0 1 := by simp [fin2Vec_def]

private lemma baseDigit_two_eq_ite (α n : ℕ) :
    baseDigit 2 α n = if n.testBit α then 1 else 0 := by
  rw [baseDigit_def, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ α) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases h : (n / 2 ^ α) % 2 <;> simp

private lemma sum_support_baseDigit_fin2 (α a b : ℕ) :
    ∑ i ∈ (fin2Vec a b).support, baseDigit 2 α (fin2Vec a b i) =
      baseDigit 2 α a + baseDigit 2 α b := by
  rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi], Fin.sum_univ_two]; simp

/-- Binary continuation region characterization: `fin2Vec a b ∈ ContSet (Fin 2) 2 ↔ a &&& b = 0`. -/
theorem mem_ContSet_fin2_two_iff (a b : ℕ) :
    fin2Vec a b ∈ ContSet (Fin 2) 2 ↔ a &&& b = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_ContSet, not_prime_dvd_multinomialCoeff_iff]
  simp_rw [sum_support_baseDigit_fin2, baseDigit_two_eq_ite]
  refine ⟨fun h ↦ Nat.zero_of_testBit_eq_false fun α ↦ ?_, fun h α ↦ ?_⟩
  · have hα := h α; rw [Nat.testBit_land]
    cases ha : a.testBit α <;> cases hb : b.testBit α <;> simp_all
  · have hα : (a &&& b).testBit α = false := by simp [h]
    rw [Nat.testBit_land] at hα; cases ha : a.testBit α <;> cases hb : b.testBit α <;> simp_all

/-- Stopping set characterization in binary: `fin2Vec a b ∈ Hm (Fin 2) 2 ↔ a &&& b ≠ 0`. -/
theorem mem_Hm_fin2_two_iff (a b : ℕ) : fin2Vec a b ∈ Hm (Fin 2) 2 ↔ a &&& b ≠ 0 := by
  simpa only [mem_ContSet, mem_Hm, not_not] using (mem_ContSet_fin2_two_iff a b).not

/-- Coordinatewise `ContSet (Fin 2) 2` characterization for arbitrary `x : Fin 2 →₀ ℕ`. -/
lemma mem_ContSet_fin2_two_iff' (x : Fin 2 →₀ ℕ) : x ∈ ContSet (Fin 2) 2 ↔ x 0 &&& x 1 = 0 := by
  (conv_lhs => rw [eq_fin2Vec x]); exact mem_ContSet_fin2_two_iff (x 0) (x 1)

/-- Coordinatewise `Hm (Fin 2) 2` characterization for arbitrary `x : Fin 2 →₀ ℕ`. -/
lemma mem_Hm_fin2_two_iff' (x : Fin 2 →₀ ℕ) : x ∈ Hm (Fin 2) 2 ↔ x 0 &&& x 1 ≠ 0 := by
  (conv_lhs => rw [eq_fin2Vec x]); exact mem_Hm_fin2_two_iff (x 0) (x 1)

/-- The origin `(0, 0)` lies in `ContSet (Fin 2) 2`. -/
lemma zero_mem_ContSet_fin2 : (0 : Fin 2 →₀ ℕ) ∈ ContSet (Fin 2) 2 := by
  rw [mem_ContSet_fin2_two_iff']; simp

end BitwiseCharacterization

/-! ### First-passage kernel (`def:kernel`) -/

section BinaryKernel

/-- Number `φ(v, z)` of monotone paths in `ℕ × ℕ` from `v` to `z` avoiding `H_2 \ {z}` when
`z ∈ H_2` (and `0` when `z ∉ H_2` or `¬ v ≤ z`). -/
noncomputable def binaryPathCount (v z : ℕ × ℕ) : ℕ := by
  classical exact if fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then
    dpAvoidingCount (Hm (Fin 2) 2) (fin2Vec z.1 z.2) (fin2Vec v.1 v.2) else 0

/-- Definitional unfolding of `binaryPathCount`. -/
lemma binaryPathCount_def (v z : ℕ × ℕ) :
    binaryPathCount v z = by
      classical exact if fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then
        dpAvoidingCount (Hm (Fin 2) 2) (fin2Vec z.1 z.2) (fin2Vec v.1 v.2) else 0 := by rfl

/-- First-passage kernel `κ(v, z) = φ(v, z) mod 2 ∈ ZMod 2` (`def:kernel`). -/
noncomputable def binaryKernel (v z : ℕ × ℕ) : ZMod 2 := (binaryPathCount v z : ZMod 2)
/-- Definitional unfolding of `binaryKernel`. -/
lemma binaryKernel_def (v z : ℕ × ℕ) : binaryKernel v z = (binaryPathCount v z : ZMod 2) := by rfl

/-- When `z ∉ H_2`, `binaryPathCount v z = 0`. -/
lemma binaryPathCount_of_not_mem {v z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∉ Hm (Fin 2) 2) :
    binaryPathCount v z = 0 := by classical simp only [binaryPathCount_def, hz, ↓reduceIte]
/-- When `¬ v ≤ z`, `binaryPathCount v z = 0`. -/
lemma binaryPathCount_of_not_le {v z : ℕ × ℕ} (hle : ¬ v ≤ z) : binaryPathCount v z = 0 := by
  classical rw [binaryPathCount_def]
  split_ifs <;> [exact dpAvoidingCount_of_not_le _ fun h ↦ hle (fin2Vec_le_iff.mp h); rfl]
/-- When `z ∈ H_2`, `binaryPathCount z z = 1`. -/
lemma binaryPathCount_self {z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) :
    binaryPathCount z z = 1 := by
  classical simp only [binaryPathCount_def, hz, ↓reduceIte, dpAvoidingCount_self]
/-- When `v ≠ z` and `v ∈ H_2`, `binaryPathCount v z = 0`. -/
lemma binaryPathCount_of_mem_ne {v z : ℕ × ℕ} (hne : v ≠ z)
    (hv : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2) : binaryPathCount v z = 0 := by
  classical rw [binaryPathCount_def]; split_ifs
  · by_cases hle : v ≤ z
    · exact dpAvoidingCount_of_mem (lt_of_le_of_ne (fin2Vec_le_iff.mpr hle) fun heq ↦
        hne (Prod.ext (fin2Vec_eq_iff.mp heq).1 (fin2Vec_eq_iff.mp heq).2)) hv
    · exact dpAvoidingCount_of_not_le _ fun h ↦ hle (fin2Vec_le_iff.mp h)
  · rfl
/-- When `z ∉ H_2`, `binaryKernel v z = 0`. -/
lemma binaryKernel_of_not_mem {v z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∉ Hm (Fin 2) 2) :
    binaryKernel v z = 0 := by rw [binaryKernel_def, binaryPathCount_of_not_mem hz]; rfl
/-- When `¬ v ≤ z`, `binaryKernel v z = 0`. -/
lemma binaryKernel_of_not_le {v z : ℕ × ℕ} (hle : ¬ v ≤ z) : binaryKernel v z = 0 := by
  rw [binaryKernel_def, binaryPathCount_of_not_le hle]; rfl
/-- When `z ∈ H_2`, `binaryKernel z z = 1`. -/
lemma binaryKernel_self {z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) :
    binaryKernel z z = 1 := by rw [binaryKernel_def, binaryPathCount_self hz]; rfl
/-- When `v ≠ z` and `v ∈ H_2`, `binaryKernel v z = 0`. -/
lemma binaryKernel_of_mem_ne {v z : ℕ × ℕ} (hne : v ≠ z)
    (hv : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2) : binaryKernel v z = 0 := by
  rw [binaryKernel_def, binaryPathCount_of_mem_ne hne hv]; rfl

/-- Combinatorial path-count identity for `binaryPathCount v z` using `List (Fin 2)` step words. -/
theorem binaryPathCount_eq_card {v z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2)
    (hle : v ≤ z) :
    binaryPathCount v z =
      Nat.card {u : List (Fin 2) //
        wordCounts u = fin2Vec (z.1 - v.1) (z.2 - v.2) ∧
        ∀ k < u.length,
          fin2Vec v.1 v.2 + wordCounts (u.take k) ∉ Hm (Fin 2) 2 \ {fin2Vec z.1 z.2}} := by
  classical simp only [binaryPathCount_def, hz, ↓reduceIte]
  rw [dpAvoidingCount_eq_card _ (fin2Vec_le_iff.mpr hle), fin2Vec_sub]

/-- Predicate for a monotone lattice path in `ℕ × ℕ` from `v` to `z` avoiding `H_2 \ {z}`. -/
def IsMonotoneAvoidingPath (v z : ℕ × ℕ) (n : ℕ) (p : Fin (n + 1) → ℕ × ℕ) : Prop :=
  p 0 = v ∧ p (Fin.last n) = z ∧
  (∀ k : Fin n, p k.succ = (p k.castSucc + (1, 0)) ∨ p k.succ = (p k.castSucc + (0, 1))) ∧
  (∀ k : Fin n, fin2Vec (p k.castSucc).1 (p k.castSucc).2 ∉ Hm (Fin 2) 2 \ {fin2Vec z.1 z.2})

private lemma wordCounts_take_succ (u : List (Fin 2)) {k : ℕ} (hk : k < u.length) :
    wordCounts (u.take (k + 1)) = wordCounts (u.take k) + unitVec u[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordCounts_append,
    wordCounts_cons, wordCounts_nil, add_zero]
private lemma fin2Vec_add_wordCounts (v : ℕ × ℕ) (w : List (Fin 2)) :
    fin2Vec (v.1 + (wordCounts w) 0) (v.2 + (wordCounts w) 1) = fin2Vec v.1 v.2 + wordCounts w := by
  rw [← fin2Vec_add, ← eq_fin2Vec]
private def pathWord {n : ℕ} (p : Fin (n + 1) → ℕ × ℕ) : List (Fin 2) :=
  List.ofFn fun k : Fin n ↦ if (p k.succ).1 = (p k.castSucc).1 + 1 then 0 else 1

private lemma trace_ofFn_eq {v : ℕ × ℕ} {n : ℕ} (p : Fin (n + 1) → ℕ × ℕ) (hp0 : p 0 = v)
    (hstep : ∀ k : Fin n, p k.succ = p k.castSucc + (1, 0) ∨ p k.succ = p k.castSucc + (0, 1)) :
    ∀ m (hm : m ≤ n), (v.1 + (wordCounts ((pathWord p).take m)) 0,
      v.2 + (wordCounts ((pathWord p).take m)) 1) = p ⟨m, Nat.lt_succ_of_le hm⟩ := by
  intro m hm; induction m with
  | zero => simpa using hp0.symm
  | succ m ih =>
    have hm' : m < n := hm
    let k : Fin n := ⟨m, hm'⟩
    have hts := wordCounts_take_succ (pathWord p) (by simpa [pathWord] using hm')
    have hget : (pathWord p)[m]'(by simpa [pathWord] using hm') =
        if (p k.succ).1 = (p k.castSucc).1 + 1 then 0 else 1 := by
      simp only [pathWord, List.getElem_ofFn]; rfl
    have hk : p k.castSucc = p ⟨m, Nat.lt_succ_of_le hm'.le⟩ := rfl
    rcases hstep k with hs | hs
    · have hval : (pathWord p)[m]'(by simpa [pathWord] using hm') = 0 := by rw [hget, hs]; simp
      change _ = p k.succ; rw [hs, hk, ← ih hm'.le]; ext <;> simp [hts, hval, add_assoc]
    · have hval : (pathWord p)[m]'(by simpa [pathWord] using hm') = 1 := by rw [hget, hs]; simp
      change _ = p k.succ; rw [hs, hk, ← ih hm'.le]; ext <;> simp [hts, hval, add_assoc]

/-- Monotone lattice paths in `ℕ × ℕ` from `v` to `z` avoiding `H_2 \ {z}` are counted by
`binaryPathCount v z`. -/
theorem binaryPathCount_eq_card_lattice {v z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2)
    (hle : v ≤ z) :
    binaryPathCount v z =
      Nat.card {p : Fin ((z.1 - v.1) + (z.2 - v.2) + 1) → ℕ × ℕ //
        IsMonotoneAvoidingPath v z ((z.1 - v.1) + (z.2 - v.2)) p} := by
  rcases hle with ⟨hv1, hv2⟩; rw [binaryPathCount_eq_card hz ⟨hv1, hv2⟩]
  set n := (z.1 - v.1) + (z.2 - v.2)
  have hlen_u : ∀ u : List (Fin 2), wordCounts u = fin2Vec (z.1 - v.1) (z.2 - v.2) →
      u.length = n := fun u hu ↦ by
    simpa [monWeight_wordCounts, monWeight_fin2Vec, n] using congrArg monWeight hu
  refine Nat.card_congr
    { toFun := fun ⟨u, hu, hav⟩ ↦
        ⟨fun k ↦ (v.1 + (wordCounts (u.take k.1)) 0, v.2 + (wordCounts (u.take k.1)) 1), by
          have hlu := hlen_u u hu; refine ⟨by simp, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
          · simp only [Fin.val_last, List.take_of_length_le hlu.le, hu, fin2Vec_apply_zero,
              fin2Vec_apply_one]; ext <;> dsimp <;> omega
          · have hts := wordCounts_take_succ u (by omega : k.1 < u.length)
            rcases fin2_cases u[k.1] with hc | hc <;> [left; right] <;>
              ext <;> simp [Fin.val_succ, Fin.val_castSucc, hts, hc] <;> omega
          · dsimp only; rw [Fin.val_castSucc, fin2Vec_add_wordCounts]; exact hav k.1 (by omega)⟩
      invFun := fun ⟨p, hp0, hpz, hstep, hav⟩ ↦ ⟨pathWord p, by
        have htr := trace_ofFn_eq p hp0 hstep
        have hlast := htr n le_rfl; rw [List.take_of_length_le (by simp [pathWord])] at hlast
        refine ⟨?_, fun k hk ↦ ?_⟩
        · rw [eq_fin2Vec (wordCounts _), fin2Vec_eq_iff]
          have h := Prod.ext_iff.mp (hlast.trans hpz); dsimp at h; exact ⟨by omega, by omega⟩
        · have hk' : k < n := by simpa [pathWord] using hk
          have htk := congrArg (fun q : ℕ × ℕ ↦ fin2Vec q.1 q.2) (htr k hk'.le)
          rw [fin2Vec_add_wordCounts] at htk; rw [htk]; exact hav ⟨k, hk'⟩⟩
      left_inv := fun ⟨u, hu, _⟩ ↦ by
        ext1; refine List.ext_getElem (by simp [pathWord, hlen_u u hu]) fun i hi₁ _ ↦ ?_
        have hts := wordCounts_take_succ u (by rw [hlen_u u hu]; simpa [pathWord] using hi₁)
        rcases fin2_cases u[i] with hc | hc <;> simp [pathWord, hts, hc, add_assoc]
      right_inv := fun ⟨p, hp⟩ ↦ by
        ext1; funext k; exact trace_ofFn_eq p hp.1 hp.2.2.1 k.1 (Nat.lt_succ_iff.mp k.isLt) }

/-- One-step recurrence for `binaryPathCount` when `v ∈ ContSet` and `z ∈ Hm`. -/
lemma binaryPathCount_step {v z : ℕ × ℕ} (hv : fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2)
    (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) :
    binaryPathCount v z = binaryPathCount (v.1 + 1, v.2) z + binaryPathCount (v.1, v.2 + 1) z := by
  classical
  have hvH : fin2Vec v.1 v.2 ∉ Hm (Fin 2) 2 :=
    fun h ↦ (mem_ContSet _ _ _).mp hv ((mem_Hm _ _ _).mp h)
  have hne : fin2Vec v.1 v.2 ≠ fin2Vec z.1 z.2 := fun h ↦ hvH (h ▸ hz)
  by_cases hle : v ≤ z
  · have hz_and : z.1 &&& z.2 ≠ 0 := (mem_Hm_fin2_two_iff z.1 z.2).mp hz
    have hsupp : (fin2Vec z.1 z.2).support = Finset.univ := Finset.eq_univ_of_forall fun i ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ by fin_cases i <;> simp_all
    simp only [binaryPathCount_def, hz, ↓reduceIte]
    rw [dpAvoidingCount_eq_sum_support _ (fin2Vec_le_iff.mpr hle)]
    simp only [hne, ↓reduceIte, hvH, hsupp, Fin.sum_univ_two,
      show fin2Vec v.1 v.2 + unitVec 0 = fin2Vec (v.1 + 1) v.2 by ext i; fin_cases i <;> simp,
      show fin2Vec v.1 v.2 + unitVec 1 = fin2Vec v.1 (v.2 + 1) by ext i; fin_cases i <;> simp]
    congr 1 <;> split_ifs with hle' <;> first | rfl | exact (dpAvoidingCount_of_not_le _ hle').symm
  · rw [binaryPathCount_of_not_le hle,
      binaryPathCount_of_not_le (v := (v.1 + 1, v.2)) fun h ↦ hle ⟨by have := h.1; omega, h.2⟩,
      binaryPathCount_of_not_le (v := (v.1, v.2 + 1)) fun h ↦ hle ⟨h.1, by have := h.2; omega⟩]

/-- At `v = (0, 0)` and `z ∈ H_2`, `binaryPathCount (0, 0) z = avoidingCount (Hm (Fin 2) 2) z`. -/
lemma binaryPathCount_zero_left {z : ℕ × ℕ} (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) :
    binaryPathCount (0, 0) z = avoidingCount (Hm (Fin 2) 2) (fin2Vec z.1 z.2) := by
  classical simp only [binaryPathCount_def, hz, ↓reduceIte,
    show fin2Vec 0 0 = (0 : Fin 2 →₀ ℕ) by simp [fin2Vec_def],
    dpAvoidingCount_zero_eq_avoidingCount]

/-- At `v = (0, 0)`, `binaryKernel (0, 0) z = 0` for every `z : ℕ × ℕ`. -/
theorem binaryKernel_zero_left (z : ℕ × ℕ) : binaryKernel (0, 0) z = 0 := by
  classical
  by_cases hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2
  · rw [binaryKernel_def, binaryPathCount_zero_left hz]
    have hmod := avoidingCount_modEq_multinomialCoeff_of_dvd (Hm (Fin 2) 2) 2
      (fun y hy ↦ (mem_Hm _ _ _).mp hy) (fin2Vec z.1 z.2)
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr ((hmod.dvd_iff dvd_rfl).mpr ((mem_Hm _ _ _).mp hz))
  · exact binaryKernel_of_not_mem hz

/-- Agreement between the binary path count `binaryPathCount` and `primePathCount 2`. -/
theorem binaryPathCount_eq_primePathCount (v z : ℕ × ℕ) :
    binaryPathCount v z = primePathCount 2 (fin2Vec v.1 v.2) (fin2Vec z.1 z.2) := by
  classical
  by_cases hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 <;>
    simp [binaryPathCount_def, primePathCount_def, hz]

/-- Agreement between the binary kernel `binaryKernel` and `primeKernel 2` (`cor:binary-table`). -/
theorem binaryKernel_eq_primeKernel (v z : ℕ × ℕ) :
    binaryKernel v z = primeKernel 2 (fin2Vec v.1 v.2) (fin2Vec z.1 z.2) := by
  rw [binaryKernel_def, primeKernel_def, binaryPathCount_eq_primePathCount]

end BinaryKernel

/-! ### Rank-to-kernel identity (`eq:rank-kernel`) -/

section ResidueAndRank

private lemma isAvoidingPath_take_not_mem {I : Type*} {E : Set (I →₀ ℕ)} {x : I →₀ ℕ} {w : List I}
    (hw : IsAvoidingPath E x w) {k : ℕ} (hk : k < w.length) : wordCounts (w.take k) ∉ E :=
  fun hkE ↦ ((isAvoidingPath_def E x w).mp hw).2 k hk ⟨hkE, fun hxeq ↦ by
    have hwt := congrArg monWeight hxeq; rw [monWeight_wordCounts, List.length_take_of_le hk.le,
      ← ((isAvoidingPath_def E x w).mp hw).1, monWeight_wordCounts] at hwt; omega⟩

/-- Rank reduction modulo `2` (`eq:rank-kernel`): on `Fin 2`, for any `w` with
`wordCounts w ∈ Hm (Fin 2) 2`, the avoiding rank modulo `2` equals the sum of `binaryKernel`
at branch points `S_{t-1} + ε^0` along steps with `w[t] = 1`. -/
theorem eq_rank_kernel (w : List (Fin 2)) (hw : wordCounts w ∈ Hm (Fin 2) 2) :
    (avoidingRank (Hm (Fin 2) 2) w : ZMod 2) =
      ∑ t : Fin w.length,
        if w[t.1] = 1 then
          binaryKernel ((wordCounts (w.take t.1)) 0 + 1, (wordCounts (w.take t.1)) 1)
            ((wordCounts w) 0, (wordCounts w) 1)
        else 0 := by
  classical
  have hnat : avoidingRank (Hm (Fin 2) 2) w = ∑ t : Fin w.length, if w[t.1] = 1 then
      binaryPathCount ((wordCounts (w.take t.1)) 0 + 1, (wordCounts (w.take t.1)) 1)
        ((wordCounts w) 0, (wordCounts w) 1) else 0 := by
    rw [avoidingRank_eq_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rcases fin2_cases w[t.1] with hwt | hwt
    · simp only [hwt, Fin.reduceEq, ↓reduceIte]
      exact Finset.sum_eq_zero fun b hb ↦ absurd (Finset.mem_filter.mp hb).2 (Fin.not_lt_zero b)
    · simp only [hwt, ↓reduceIte]
      by_cases h0 : 0 ∈ (wordCounts w - wordCounts (w.take t.1)).support
      · rw [show (wordCounts w - wordCounts (w.take t.1)).support.filter (· < (1 : Fin 2)) = {0}
            by ext b; fin_cases b <;> simp [h0], Finset.sum_singleton]
        simp only [binaryPathCount_def, ← eq_fin2Vec (wordCounts w), hw, ↓reduceIte,
          show wordCounts (w.take t.1) + unitVec 0 =
            fin2Vec ((wordCounts (w.take t.1)) 0 + 1) ((wordCounts (w.take t.1)) 1) by
            ext i; fin_cases i <;> simp]
      · rw [Finset.sum_eq_zero fun b hb ↦ by
            have := (Finset.mem_filter.mp hb).2; fin_cases b <;> simp_all,
          binaryPathCount_of_not_le fun hle ↦ h0 (Finsupp.mem_support_iff.mpr (by
            rw [Finsupp.tsub_apply]; have := hle.1; omega))]
  rw [hnat, Nat.cast_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp [binaryKernel_def]

end ResidueAndRank

/-! ### Section operator, symmetry, parity/block/section lemmas, and `thm:transfer` -/

section TransferAutomaton

/-- Section operator `(S_{dv, dz} K)(v, z) = K(2v + dv, 2z + dz)` on `ZMod 2`-valued kernels. -/
def sectionOp (dv dz : Fin 2 × Fin 2) (K : (ℕ × ℕ) → (ℕ × ℕ) → ZMod 2) (v z : ℕ × ℕ) :
    ZMod 2 :=
  K (2 * v.1 + dv.1.1, 2 * v.2 + dv.2.1) (2 * z.1 + dz.1.1, 2 * z.2 + dz.2.1)
/-- Definitional unfolding of `sectionOp`. -/
lemma sectionOp_def (dv dz : Fin 2 × Fin 2) (K : (ℕ × ℕ) → (ℕ × ℕ) → ZMod 2) (v z : ℕ × ℕ) :
    sectionOp dv dz K v z =
      K (2 * v.1 + dv.1.1, 2 * v.2 + dv.2.1) (2 * z.1 + dz.1.1, 2 * z.2 + dz.2.1) := by rfl

/-- The seven states `{K_0, ..., K_6}` of the binary transfer automaton (`thm:transfer`). -/
inductive TransferState : Type
  | k0 | k1 | k2 | k3 | k4 | k5 | k6
  deriving DecidableEq, Repr

instance instFintypeTransferState : Fintype TransferState where
  elems := {.k0, .k1, .k2, .k3, .k4, .k5, .k6}
  complete q := by cases q <;> decide

/-- Kernel evaluation `K_0, ..., K_6` associated with each `TransferState` (`cor:binary-table`,
L1178–1191). -/
noncomputable def evalState (q : TransferState) (v z : ℕ × ℕ) : ZMod 2 := by
  classical
  exact match q with
  | .k0 => binaryKernel v z
  | .k1 => 0
  | .k2 => if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then binaryKernel (v.1, v.2 + 1) z else 0
  | .k3 => if v = z ∧ fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then 1 else 0
  | .k4 => if v = z ∧ fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then 1 else 0
  | .k5 => if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then binaryKernel (v.1 + 1, v.2) z else 0
  | .k6 => if v = z then 1 else 0

@[simp] lemma evalState_k0 (v z : ℕ × ℕ) : evalState .k0 v z = binaryKernel v z := by rfl
@[simp] lemma evalState_k1 (v z : ℕ × ℕ) : evalState .k1 v z = 0 := by rfl
@[simp] lemma evalState_k2 (v z : ℕ × ℕ) : evalState .k2 v z = by
    classical exact if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then
      binaryKernel (v.1, v.2 + 1) z else 0 := by rfl
@[simp] lemma evalState_k3 (v z : ℕ × ℕ) : evalState .k3 v z = by
  classical exact if v = z ∧ fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then 1 else 0 := by rfl
@[simp] lemma evalState_k4 (v z : ℕ × ℕ) : evalState .k4 v z = by
  classical exact if v = z ∧ fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then 1 else 0 := by rfl
@[simp] lemma evalState_k5 (v z : ℕ × ℕ) : evalState .k5 v z = by
    classical exact if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then
      binaryKernel (v.1 + 1, v.2) z else 0 := by rfl
@[simp] lemma evalState_k6 (v z : ℕ × ℕ) : evalState .k6 v z = if v = z then 1 else 0 := by rfl

/-- Coordinate swap involution `((v_0, v_1), (z_0, z_1)) ↦ ((v_1, v_0), (z_1, z_0))`. -/
def swapCoords (p : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) := ((p.1.2, p.1.1), (p.2.2, p.2.1))
/-- Definitional unfolding of `swapCoords`. -/
lemma swapCoords_def (v z : ℕ × ℕ) : swapCoords (v, z) = ((v.2, v.1), (z.2, z.1)) := by rfl

private lemma mem_Hm_fin2_swap (a b : ℕ) :
    fin2Vec b a ∈ Hm (Fin 2) 2 ↔ fin2Vec a b ∈ Hm (Fin 2) 2 := by
  rw [mem_Hm_fin2_two_iff, mem_Hm_fin2_two_iff, Nat.land_comm]
private lemma mem_ContSet_fin2_swap (a b : ℕ) :
    fin2Vec b a ∈ ContSet (Fin 2) 2 ↔ fin2Vec a b ∈ ContSet (Fin 2) 2 := by
  rw [mem_ContSet_fin2_two_iff, mem_ContSet_fin2_two_iff, Nat.land_comm]
private lemma wordCounts_map_swap :
    ∀ u : List (Fin 2), wordCounts (u.map (1 - ·)) = fin2Vec ((wordCounts u) 1) ((wordCounts u) 0)
  | [] => by simp [fin2Vec_def]
  | a :: u => by
    rw [List.map_cons, wordCounts_cons, wordCounts_cons, wordCounts_map_swap u]
    fin_cases a <;> ext i <;> fin_cases i <;> simp [fin2Vec_def]
private lemma map_swap_involutive (u : List (Fin 2)) : (u.map (1 - ·)).map (1 - ·) = u := by
  rw [List.map_map]; convert List.map_id u using 2; ext z; fin_cases z <;> rfl
private lemma map_swap_avoiding {v z : ℕ × ℕ} {u : List (Fin 2)}
    (hu : wordCounts u = fin2Vec (z.1 - v.1) (z.2 - v.2))
    (hav : ∀ k < u.length,
      fin2Vec v.1 v.2 + wordCounts (u.take k) ∉ Hm (Fin 2) 2 \ {fin2Vec z.1 z.2}) :
    wordCounts (u.map (1 - ·)) = fin2Vec (z.2 - v.2) (z.1 - v.1) ∧
    ∀ k < (u.map (1 - ·)).length,
      fin2Vec v.2 v.1 + wordCounts ((u.map (1 - ·)).take k) ∉ Hm (Fin 2) 2 \ {fin2Vec z.2 z.1} := by
  refine ⟨by rw [wordCounts_map_swap, hu, fin2Vec_apply_one, fin2Vec_apply_zero], ?_⟩
  intro k hk hmem
  rw [List.length_map] at hk; rw [← List.map_take, wordCounts_map_swap, fin2Vec_add] at hmem
  refine hav k hk ?_; rw [← fin2Vec_add_wordCounts]
  refine ⟨(mem_Hm_fin2_swap _ _).mp hmem.1, fun heq ↦ hmem.2 ?_⟩
  rw [Set.mem_singleton_iff, fin2Vec_eq_iff] at heq ⊢; exact ⟨heq.2, heq.1⟩

/-- Coordinate-swap invariance of `binaryPathCount`. -/
lemma binaryPathCount_swap (v z : ℕ × ℕ) :
    binaryPathCount (v.2, v.1) (z.2, z.1) = binaryPathCount v z := by
  by_cases hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2
  · by_cases hle : v ≤ z
    · rw [binaryPathCount_eq_card ((mem_Hm_fin2_swap z.1 z.2).mpr hz) ⟨hle.2, hle.1⟩,
        binaryPathCount_eq_card hz hle]
      exact Nat.card_congr
        ⟨fun ⟨u, hu, hav⟩ ↦ ⟨u.map (1 - ·), map_swap_avoiding hu hav⟩,
         fun ⟨u, hu, hav⟩ ↦ ⟨u.map (1 - ·), map_swap_avoiding hu hav⟩,
         fun ⟨u, _⟩ ↦ Subtype.ext (map_swap_involutive u),
         fun ⟨u, _⟩ ↦ Subtype.ext (map_swap_involutive u)⟩
    · rw [binaryPathCount_of_not_le (fun h ↦ hle ⟨h.2, h.1⟩), binaryPathCount_of_not_le hle]
  · rw [binaryPathCount_of_not_mem (by rwa [mem_Hm_fin2_swap]), binaryPathCount_of_not_mem hz]

/-- Coordinate-swap invariance of `binaryKernel`. -/
lemma binaryKernel_swap (v z : ℕ × ℕ) : binaryKernel (v.2, v.1) (z.2, z.1) = binaryKernel v z := by
  rw [binaryKernel_def, binaryKernel_def, binaryPathCount_swap]

/-- Coordinate-swap identities on `evalState` (fixes `k0, k1, k3, k4, k6`, swaps `k2 ↔ k5`). -/
lemma evalState_swap (v z : ℕ × ℕ) :
    evalState .k2 (v.2, v.1) (z.2, z.1) = evalState .k5 v z ∧
    evalState .k5 (v.2, v.1) (z.2, z.1) = evalState .k2 v z := by
  classical simp only [evalState_k2, evalState_k5, mem_ContSet_fin2_swap]
  exact ⟨by split_ifs <;> [exact binaryKernel_swap (v.1 + 1, v.2) z; rfl],
         by split_ifs <;> [exact binaryKernel_swap (v.1, v.2 + 1) z; rfl]⟩

private lemma testBit_succ_eq_div_two (n k : ℕ) : n.testBit (k + 1) = (n / 2).testBit k := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul]
private lemma land_div_two (a b : ℕ) : (a &&& b) / 2 = (a / 2) &&& (b / 2) :=
  Nat.eq_of_testBit_eq fun α ↦ by simp only [← testBit_succ_eq_div_two, Nat.testBit_land]
private lemma land_mod_two (a b : ℕ) : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
  have h1 : ∀ n : ℕ, n % 2 = (n.testBit 0).toNat := fun n ↦ by
    rw [Nat.testBit_zero]; have : n % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases n % 2 <;> simp
  rw [h1 (a &&& b), h1 a, h1 b, Nat.testBit_land]; cases a.testBit 0 <;> cases b.testBit 0 <;> rfl

/-- Parity and bit-addition lemma (`lem:parity-bits`, binary): when `u_0 &&& u_1 = 0`, every bit
of `u_0 + u_1` is the sum of the bits of `u_0` and `u_1`, and parity follows coordinatewise. -/
theorem lem_parity_bits {u₀ u₁ : ℕ} (hu : u₀ &&& u₁ = 0) :
    (∀ α : ℕ, baseDigit 2 α (u₀ + u₁) = baseDigit 2 α u₀ + baseDigit 2 α u₁) ∧
    ((u₀ + u₁) % 2 = 0 ↔ u₀ % 2 = 0 ∧ u₁ % 2 = 0) ∧
    ((u₀ + u₁) % 2 = 1 ↔ (u₀ % 2 = 1 ∧ u₁ % 2 = 0) ∨ (u₀ % 2 = 0 ∧ u₁ % 2 = 1)) := by
  have hbase : ∀ a b : ℕ, a &&& b = 0 → a % 2 + b % 2 < 2 := fun a b hab ↦ by
    have hm : (a % 2) &&& (b % 2) = 0 := by rw [← land_mod_two, hab]
    have := Nat.mod_lt a (by omega : 0 < 2); have := Nat.mod_lt b (by omega : 0 < 2)
    interval_cases a % 2 <;> interval_cases b % 2 <;> simp_all
  have hbits : ∀ α a b : ℕ, a &&& b = 0 →
      baseDigit 2 α (a + b) = baseDigit 2 α a + baseDigit 2 α b := fun α ↦ by
    induction α with
    | zero => intro a b hab; simp only [baseDigit_def, pow_zero, Nat.div_one, Nat.add_mod,
        Nat.mod_eq_of_lt (hbase a b hab)]
    | succ α ih =>
      intro a b hab; have hs := hbase a b hab
      simpa only [baseDigit_def, pow_succ', ← Nat.div_div_eq_div_mul,
        show (a + b) / 2 = a / 2 + b / 2 by omega] using
          ih (a / 2) (b / 2) (by rw [← land_div_two, hab])
  have h0 := hbits 0 u₀ u₁ hu; simp only [baseDigit_def, pow_zero, Nat.div_one] at h0
  exact ⟨fun α ↦ hbits α u₀ u₁ hu, by omega, by omega⟩

private lemma land_two_mul_add (d₀ d₁ : Fin 2) (u₀ u₁ : ℕ) :
    (2 * u₀ + d₀.1) &&& (2 * u₁ + d₁.1) = 2 * (u₀ &&& u₁) + (d₀.1 &&& d₁.1) := by
  refine Nat.eq_of_testBit_eq fun α ↦ ?_; cases α with
  | zero => fin_cases d₀ <;> fin_cases d₁ <;> simp [Nat.testBit_zero, Nat.add_mod]
  | succ α =>
    have hlt : d₀.1 &&& d₁.1 < 2 := by fin_cases d₀ <;> fin_cases d₁ <;> decide
    have := d₀.isLt; have := d₁.isLt
    rw [Nat.testBit_land, testBit_succ_eq_div_two, testBit_succ_eq_div_two,
      testBit_succ_eq_div_two, show (2 * u₀ + d₀.1) / 2 = u₀ by omega,
      show (2 * u₁ + d₁.1) / 2 = u₁ by omega,
      show (2 * (u₀ &&& u₁) + (d₀.1 &&& d₁.1)) / 2 = u₀ &&& u₁ by omega, Nat.testBit_land]

/-- Doubling lemma (`lem:doubling`, binary): `(2u_0, 2u_1)`, `(2u_0+1, 2u_1)`, and
`(2u_0, 2u_1+1)` lie in `H_2` iff `u ∈ H_2`, whereas `(2u_0+1, 2u_1+1)` always lies in `H_2`. -/
theorem lem_doubling (u : ℕ × ℕ) :
    (fin2Vec (2 * u.1) (2 * u.2) ∈ Hm (Fin 2) 2 ↔ fin2Vec u.1 u.2 ∈ Hm (Fin 2) 2) ∧
    (fin2Vec (2 * u.1 + 1) (2 * u.2) ∈ Hm (Fin 2) 2 ↔ fin2Vec u.1 u.2 ∈ Hm (Fin 2) 2) ∧
    (fin2Vec (2 * u.1) (2 * u.2 + 1) ∈ Hm (Fin 2) 2 ↔ fin2Vec u.1 u.2 ∈ Hm (Fin 2) 2) ∧
    fin2Vec (2 * u.1 + 1) (2 * u.2 + 1) ∈ Hm (Fin 2) 2 := by
  have h00 := land_two_mul_add 0 0 u.1 u.2; have h10 := land_two_mul_add 1 0 u.1 u.2
  have h01 := land_two_mul_add 0 1 u.1 u.2; have h11 := land_two_mul_add 1 1 u.1 u.2
  simp only [Fin.val_zero, Fin.val_one, add_zero, show (0 : ℕ) &&& 0 = 0 from rfl,
    show (1 : ℕ) &&& 0 = 0 from rfl, show (0 : ℕ) &&& 1 = 0 from rfl,
    show (1 : ℕ) &&& 1 = 1 from rfl] at h00 h10 h01 h11
  simp only [mem_Hm_fin2_two_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma mem_ContSet_iff_not_mem_Hm (x : Fin 2 →₀ ℕ) :
    x ∈ ContSet (Fin 2) 2 ↔ x ∉ Hm (Fin 2) 2 := by rw [mem_ContSet, mem_Hm]

/-- Two-step block lemma (`lem:blocks`, binary): from `2u` with `u ∈ ContSet`, steps `(a, b)`
stay in `ContSet` halfway and reach `2(u + ε^a)` if `a = b`, or `(2u_0+1, 2u_1+1) ∈ H_2` else. -/
theorem lem_blocks {u : ℕ × ℕ} (hu : fin2Vec u.1 u.2 ∈ ContSet (Fin 2) 2) (a b : Fin 2) :
    fin2Vec (2 * u.1) (2 * u.2) + unitVec a ∈ ContSet (Fin 2) 2 ∧
    (a = b → fin2Vec (2 * u.1) (2 * u.2) + unitVec a + unitVec b =
      if a = 0 then fin2Vec (2 * (u.1 + 1)) (2 * u.2)
      else fin2Vec (2 * u.1) (2 * (u.2 + 1))) ∧
    (a ≠ b → fin2Vec (2 * u.1) (2 * u.2) + unitVec a + unitVec b =
      fin2Vec (2 * u.1 + 1) (2 * u.2 + 1) ∧
      fin2Vec (2 * u.1 + 1) (2 * u.2 + 1) ∈ Hm (Fin 2) 2) := by
  have hd := lem_doubling u
  have hu' : fin2Vec u.1 u.2 ∉ Hm (Fin 2) 2 := (mem_ContSet_iff_not_mem_Hm _).mp hu
  refine ⟨?_, fun hab ↦ ?_, fun hne ↦ ?_⟩
  · rw [mem_ContSet, ← mem_Hm]; rcases fin2_cases a with rfl | rfl <;>
      [rw [fin2Vec_unitVec_zero, fin2Vec_add]; rw [fin2Vec_unitVec_one, fin2Vec_add]] <;>
      [exact mt hd.2.1.mp hu'; exact mt hd.2.2.1.mp hu']
  · subst hab; rcases fin2_cases a with rfl | rfl <;>
      simp [fin2Vec_unitVec_zero, fin2Vec_unitVec_one, fin2Vec_add, fin2Vec_eq_iff] <;> omega
  · rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      first | exact absurd rfl hne |
        exact ⟨by simp [fin2Vec_unitVec_zero, fin2Vec_unitVec_one, fin2Vec_add], hd.2.2.2⟩

private lemma prod_le_strong_ind {z : ℕ × ℕ} {P : ℕ × ℕ → Prop}
    (hstep : ∀ v, v ≤ z → ((v.1 + 1, v.2) ≤ z → P (v.1 + 1, v.2)) →
      ((v.1, v.2 + 1) ≤ z → P (v.1, v.2 + 1)) → P v) : ∀ v, v ≤ z → P v := by
  suffices h : ∀ n v, (z.1 - v.1) + (z.2 - v.2) = n → v ≤ z → P v from fun v hv ↦ h _ v rfl hv
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro v _ hle; exact hstep v hle
    (fun h1 ↦ ih _ (by rcases hle with ⟨_, _⟩; rcases h1 with ⟨_, _⟩; omega) _ rfl h1)
    (fun h2 ↦ ih _ (by rcases hle with ⟨_, _⟩; rcases h2 with ⟨_, _⟩; omega) _ rfl h2)
private lemma binaryPathCount_eq_zero_of_preds_mem {v z : ℕ × ℕ} (hne : v ≠ z)
    (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) (h0 : 0 < z.1 → fin2Vec (z.1 - 1) z.2 ∈ Hm (Fin 2) 2)
    (h1 : 0 < z.2 → fin2Vec z.1 (z.2 - 1) ∈ Hm (Fin 2) 2) : binaryPathCount v z = 0 := by
  by_cases hle : v ≤ z
  · refine prod_le_strong_ind (z := z) (P := fun v ↦ v ≠ z → binaryPathCount v z = 0)
      (fun v _ ih1 ih2 hvne ↦ ?_) v hle hne
    by_cases hvH : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2
    · exact binaryPathCount_of_mem_ne hvne hvH
    · rw [binaryPathCount_step ((mem_ContSet_iff_not_mem_Hm _).mpr hvH) hz,
        if h : (v.1 + 1, v.2) ≤ z then ih1 h fun e ↦ hvH (by
          obtain ⟨e1, e2⟩ := Prod.mk.inj e; rw [show v.1 = z.1 - 1 by omega, e2]
          exact h0 (by omega))
        else binaryPathCount_of_not_le h,
        if h : (v.1, v.2 + 1) ≤ z then ih2 h fun e ↦ hvH (by
          obtain ⟨e1, e2⟩ := Prod.mk.inj e; rw [e1, show v.2 = z.2 - 1 by omega]
          exact h1 (by omega))
        else binaryPathCount_of_not_le h]
  · exact binaryPathCount_of_not_le hle
private lemma binaryPathCount_to_odd_even_zero (v z : ℕ × ℕ) (hv : v ≠ (2 * z.1 + 1, 2 * z.2)) :
    binaryPathCount v (2 * z.1 + 1, 2 * z.2) = 0 := by
  by_cases hz : fin2Vec (2 * z.1 + 1) (2 * z.2) ∈ Hm (Fin 2) 2
  · exact binaryPathCount_eq_zero_of_preds_mem hv hz
      (fun _ ↦ by
        rw [Nat.add_sub_cancel]; exact (lem_doubling z).1.mpr ((lem_doubling z).2.1.mp hz))
      (fun _ ↦ by
        rw [show 2 * z.2 - 1 = 2 * (z.2 - 1) + 1 by omega]
        exact (lem_doubling (z.1, z.2 - 1)).2.2.2)
  · exact binaryPathCount_of_not_mem hz
private lemma binaryPathCount_two_mul_step {v z : ℕ × ℕ}
    (hv : fin2Vec v.1 v.2 ∉ Hm (Fin 2) 2) (hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2) :
    binaryPathCount (2 * v.1, 2 * v.2) z = binaryPathCount (2 * (v.1 + 1), 2 * v.2) z +
      2 * binaryPathCount (2 * v.1 + 1, 2 * v.2 + 1) z +
      binaryPathCount (2 * v.1, 2 * (v.2 + 1)) z := by
  have hdv := lem_doubling v
  rw [binaryPathCount_step ((mem_ContSet_iff_not_mem_Hm _).mpr (mt hdv.1.mp hv)) hz]; dsimp only
  rw [binaryPathCount_step (v := (2 * v.1 + 1, 2 * v.2))
      ((mem_ContSet_iff_not_mem_Hm _).mpr (mt hdv.2.1.mp hv)) hz,
    binaryPathCount_step (v := (2 * v.1, 2 * v.2 + 1))
      ((mem_ContSet_iff_not_mem_Hm _).mpr (mt hdv.2.2.1.mp hv)) hz,
    show 2 * v.1 + 1 + 1 = 2 * (v.1 + 1) by omega,
    show 2 * v.2 + 1 + 1 = 2 * (v.2 + 1) by omega]; ring
private lemma binaryPathCount_aligned_even (v z : ℕ × ℕ) :
    binaryPathCount (2 * v.1, 2 * v.2) (2 * z.1, 2 * z.2) = binaryPathCount v z := by
  have hdz := (lem_doubling z).1
  by_cases hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2
  · by_cases hle : v ≤ z
    · refine prod_le_strong_ind (z := z) (P := fun v ↦
          binaryPathCount (2 * v.1, 2 * v.2) (2 * z.1, 2 * z.2) = binaryPathCount v z)
        (fun v _ ih1 ih2 ↦ ?_) v hle
      have hdv := lem_doubling v
      by_cases hv : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2
      · by_cases heq : v = z
        · subst heq; rw [binaryPathCount_self (hdz.mpr hz), binaryPathCount_self hz]
        · rw [binaryPathCount_of_mem_ne (fun h ↦ heq (by have := Prod.mk.inj h; ext <;> omega))
            (hdv.1.mpr hv), binaryPathCount_of_mem_ne heq hv]
      · have h11 : binaryPathCount (2 * v.1 + 1, 2 * v.2 + 1) (2 * z.1, 2 * z.2) = 0 :=
          binaryPathCount_of_mem_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega) hdv.2.2.2
        rw [binaryPathCount_two_mul_step hv (hdz.mpr hz), h11, mul_zero, add_zero,
          binaryPathCount_step ((mem_ContSet_iff_not_mem_Hm _).mpr hv) hz,
          if h : (v.1 + 1, v.2) ≤ z then ih1 h else (binaryPathCount_of_not_le
            fun ⟨a, b⟩ ↦ h ⟨by omega, by omega⟩).trans (binaryPathCount_of_not_le h).symm,
          if h : (v.1, v.2 + 1) ≤ z then ih2 h else (binaryPathCount_of_not_le
            fun ⟨a, b⟩ ↦ h ⟨by omega, by omega⟩).trans (binaryPathCount_of_not_le h).symm]
    · exact (binaryPathCount_of_not_le fun ⟨a, b⟩ ↦ hle ⟨by omega, by omega⟩).trans
        (binaryPathCount_of_not_le hle).symm
  · rw [binaryPathCount_of_not_mem (fun h ↦ hz (hdz.mp h)), binaryPathCount_of_not_mem hz]
private lemma binaryKernel_aligned_odd_odd (v z : ℕ × ℕ) :
    binaryKernel (2 * v.1, 2 * v.2) (2 * z.1 + 1, 2 * z.2 + 1) = 0 := by
  by_cases hle : v ≤ z
  · refine prod_le_strong_ind (z := z) (P := fun v ↦
        binaryKernel (2 * v.1, 2 * v.2) (2 * z.1 + 1, 2 * z.2 + 1) = 0)
      (fun v _ ih1 ih2 ↦ ?_) v hle
    by_cases hv : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2
    · exact binaryKernel_of_mem_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega)
        ((lem_doubling v).1.mpr hv)
    · rw [binaryKernel_def, binaryPathCount_two_mul_step hv (lem_doubling z).2.2.2]
      push_cast; simp only [← binaryKernel_def, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]
      rw [if h : (v.1 + 1, v.2) ≤ z then ih1 h else binaryKernel_of_not_le
          fun ⟨a, b⟩ ↦ h ⟨by omega, by omega⟩,
        if h : (v.1, v.2 + 1) ≤ z then ih2 h else binaryKernel_of_not_le
          fun ⟨a, b⟩ ↦ h ⟨by omega, by omega⟩, zero_add]
  · exact binaryKernel_of_not_le fun ⟨a, b⟩ ↦ hle ⟨by omega, by omega⟩

/-- Aligned-start section lemma (`lem:aligned`, binary). -/
theorem lem_aligned (v z : ℕ × ℕ) :
    (binaryPathCount (2 * v.1, 2 * v.2) (2 * z.1, 2 * z.2) = binaryPathCount v z) ∧
    (binaryPathCount (2 * v.1, 2 * v.2) (2 * z.1 + 1, 2 * z.2) = 0 ∧
      binaryPathCount (2 * v.1, 2 * v.2) (2 * z.1, 2 * z.2 + 1) = 0) ∧
    binaryKernel (2 * v.1, 2 * v.2) (2 * z.1 + 1, 2 * z.2 + 1) = 0 := by
  refine ⟨binaryPathCount_aligned_even v z,
    ⟨binaryPathCount_to_odd_even_zero _ z fun h ↦ by have := (Prod.mk.inj h).1; omega, ?_⟩,
    binaryKernel_aligned_odd_odd v z⟩
  rw [← binaryPathCount_swap]
  exact binaryPathCount_to_odd_even_zero _ (z.2, z.1) fun h ↦ by have := (Prod.mk.inj h).1; omega

private lemma pair_swap_eq_iff (v z : ℕ × ℕ) : (v.2, v.1) = (z.2, z.1) ↔ v = z :=
  ⟨fun e ↦ Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e),
   fun e ↦ Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)⟩
private lemma ite_one_zero_eq {P Q : Prop} {inst₁ : Decidable P} {inst₂ : Decidable Q}
    (h : P ↔ Q) : (if P then (1 : ZMod 2) else 0) = if Q then 1 else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all
private lemma ite_one_zero_eq_zero {P : Prop} {inst : Decidable P} (h : ¬ P) :
    (if P then (1 : ZMod 2) else 0) = 0 := by simp only [h, ↓reduceIte]

/-- Half-block section lemma (`lem:halfblock`, binary) for `w = (2v_0 + 1, 2v_1)`. -/
theorem lem_halfblock (v z : ℕ × ℕ) :
    (binaryKernel (2 * v.1 + 1, 2 * v.2) (2 * z.1, 2 * z.2) = by
      classical exact if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then
        binaryKernel (v.1 + 1, v.2) z else 0) ∧
    (binaryKernel (2 * v.1 + 1, 2 * v.2) (2 * z.1, 2 * z.2 + 1) = 0) ∧
    (binaryKernel (2 * v.1 + 1, 2 * v.2) (2 * z.1 + 1, 2 * z.2) = by
      classical exact if v = z ∧ fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then 1 else 0) ∧
    (binaryKernel (2 * v.1 + 1, 2 * v.2) (2 * z.1 + 1, 2 * z.2 + 1) = by
      classical exact if v = z ∧ fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then 1 else 0) := by
  classical
  have hdv := lem_doubling v; have hdz := lem_doubling z
  have hdv_C : fin2Vec (2 * v.1 + 1) (2 * v.2) ∈ ContSet (Fin 2) 2 ↔
      fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 := by
    rw [mem_ContSet_iff_not_mem_Hm, mem_ContSet_iff_not_mem_Hm, hdv.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hz : fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2
    · by_cases hv : fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2
      · simp only [hv, ↓reduceIte, binaryKernel_def]
        rw [binaryPathCount_step (hdv_C.mpr hv) (hdz.1.mpr hz),
          binaryPathCount_of_mem_ne (v := (2 * v.1 + 1, 2 * v.2 + 1)) (z := (2 * z.1, 2 * z.2))
            (fun h ↦ by have := (Prod.mk.inj h).1; omega) hdv.2.2.2,
          add_zero, show 2 * v.1 + 1 + 1 = 2 * (v.1 + 1) by omega, (lem_aligned (v.1 + 1, v.2) z).1]
      · simp only [hv, ↓reduceIte]
        exact binaryKernel_of_mem_ne (fun h ↦ by have := (Prod.mk.inj h).1; omega)
          (hdv.2.1.mpr (by rwa [mem_ContSet_iff_not_mem_Hm, not_not] at hv))
    · rw [binaryKernel_of_not_mem (mt hdz.1.mp hz)]
      split_ifs <;> [exact (binaryKernel_of_not_mem hz).symm; rfl]
  · rw [← binaryKernel_swap, binaryKernel_def, binaryPathCount_to_odd_even_zero _ (z.2, z.1)
      fun h ↦ by have := (Prod.mk.inj h).1; omega]; rfl
  · by_cases heq : v = z
    · subst heq; by_cases hz : fin2Vec v.1 v.2 ∈ Hm (Fin 2) 2 <;>
        [exact (binaryKernel_self (hdv.2.1.mpr hz)).trans (by simp [hz]);
         exact (binaryKernel_of_not_mem (mt hdv.2.1.mp hz)).trans (by simp [hz])]
    · rw [binaryKernel_def, binaryPathCount_to_odd_even_zero _ z
        fun h ↦ heq (by rcases Prod.mk.inj h with ⟨h1, h2⟩; ext <;> omega)]; simp [heq]
  · by_cases hv : fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2
    · have h0 : (binaryPathCount (2 * v.1 + 1 + 1, 2 * v.2)
          (2 * z.1 + 1, 2 * z.2 + 1) : ZMod 2) = 0 := by
        rw [show 2 * v.1 + 1 + 1 = 2 * (v.1 + 1) by omega]; exact (lem_aligned (v.1 + 1, v.2) z).2.2
      rw [binaryKernel_def, binaryPathCount_step (hdv_C.mpr hv) hdz.2.2.2,
        Nat.cast_add, h0, zero_add]
      by_cases heq : v = z
      · subst heq; simp only [hv, and_self, ↓reduceIte]
        rw [binaryPathCount_self (z := (2 * v.1 + 1, 2 * v.2 + 1)) hdz.2.2.2]; rfl
      · simp only [heq, false_and, ↓reduceIte]
        rw [binaryPathCount_of_mem_ne (fun h ↦ heq (by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; ext <;> omega)) hdv.2.2.2]; rfl
    · simp only [hv, and_false, ↓reduceIte]
      exact binaryKernel_of_mem_ne (fun h ↦ by have := (Prod.mk.inj h).2; omega)
        (hdv.2.1.mpr (by rwa [mem_ContSet_iff_not_mem_Hm, not_not] at hv))

/-- Mirror half-block section lemma (`lem:halfblock`, binary) for `w = (2v_0, 2v_1 + 1)`. -/
theorem lem_halfblock_mirror (v z : ℕ × ℕ) :
    (binaryKernel (2 * v.1, 2 * v.2 + 1) (2 * z.1, 2 * z.2) = by
      classical exact if fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then
        binaryKernel (v.1, v.2 + 1) z else 0) ∧
    (binaryKernel (2 * v.1, 2 * v.2 + 1) (2 * z.1 + 1, 2 * z.2) = 0) ∧
    (binaryKernel (2 * v.1, 2 * v.2 + 1) (2 * z.1, 2 * z.2 + 1) = by
      classical exact if v = z ∧ fin2Vec z.1 z.2 ∈ Hm (Fin 2) 2 then 1 else 0) ∧
    (binaryKernel (2 * v.1, 2 * v.2 + 1) (2 * z.1 + 1, 2 * z.2 + 1) = by
      classical exact if v = z ∧ fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2 then 1 else 0) := by
  classical have h := lem_halfblock (v.2, v.1) (z.2, z.1); dsimp only at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [← binaryKernel_swap (2 * v.1, 2 * v.2 + 1) (2 * z.1, 2 * z.2),
      h.1, mem_ContSet_fin2_swap, binaryKernel_swap (v.1, v.2 + 1) z];
    rw [← binaryKernel_swap (2 * v.1, 2 * v.2 + 1) (2 * z.1 + 1, 2 * z.2), h.2.1];
    (rw [← binaryKernel_swap (2 * v.1, 2 * v.2 + 1) (2 * z.1, 2 * z.2 + 1), h.2.2.1]
     exact ite_one_zero_eq (and_congr (pair_swap_eq_iff v z) (mem_Hm_fin2_swap z.1 z.2)));
    (rw [← binaryKernel_swap (2 * v.1, 2 * v.2 + 1) (2 * z.1 + 1, 2 * z.2 + 1), h.2.2.2]
     exact ite_one_zero_eq (and_congr (pair_swap_eq_iff v z) (mem_ContSet_fin2_swap v.1 v.2)))]

/-- Doubly-odd start lemma (`lem:oddodd`): for `w = (2v_0+1, 2v_1+1)`, `κ(w, ζ) = δ_{w=ζ}`. -/
theorem lem_oddodd (v ζ : ℕ × ℕ) :
    binaryKernel (2 * v.1 + 1, 2 * v.2 + 1) ζ =
      if (2 * v.1 + 1, 2 * v.2 + 1) = ζ then 1 else 0 := by
  have hw := (lem_doubling v).2.2.2
  split_ifs with heq <;> [exact heq ▸ binaryKernel_self hw; exact binaryKernel_of_mem_ne heq hw]

/-- Transition function `δ` of Table 1 (`tab:transfer`, L1193–1214). -/
def transferDelta (q : TransferState) (dv dz : Fin 2 × Fin 2) : TransferState :=
  match q, dv.1.1, dv.2.1, dz.1.1, dz.2.1 with
  | .k0, 0, 0, 0, 0 => .k0 | .k0, 0, 1, 0, 0 => .k2 | .k0, 0, 1, 0, 1 => .k3
  | .k0, 0, 1, 1, 1 => .k4 | .k0, 1, 0, 0, 0 => .k5 | .k0, 1, 0, 1, 0 => .k3
  | .k0, 1, 0, 1, 1 => .k4 | .k0, 1, 1, 1, 1 => .k6 | .k0, _, _, _, _ => .k1
  | .k1, _, _, _, _ => .k1
  | .k2, 0, 0, 0, 0 => .k2 | .k2, 0, 0, 1, 1 => .k4 | .k2, 0, 1, 0, 0 => .k2
  | .k2, 1, 0, 1, 1 => .k4 | .k2, _, _, _, _ => .k1
  | .k3, 1, 1, 1, 1 => .k6 | .k3, a, b, c, d => if a = c ∧ b = d then .k3 else .k1
  | .k4, 1, 1, 1, 1 => .k1 | .k4, a, b, c, d => if a = c ∧ b = d then .k4 else .k1
  | .k5, 0, 0, 0, 0 => .k5 | .k5, 0, 0, 1, 1 => .k4 | .k5, 0, 1, 1, 1 => .k4
  | .k5, 1, 0, 0, 0 => .k5 | .k5, _, _, _, _ => .k1
  | .k6, a, b, c, d => if a = c ∧ b = d then .k6 else .k1

/-- Accepting state set `{K_4, K_6}` of the transfer automaton (`thm:transfer`). -/
def acceptStates : Finset TransferState := {.k4, .k6}
/-- Computable accepting-state predicate (`true` iff `q ∈ acceptStates`). -/
def isAcceptState : TransferState → Bool | .k4 | .k6 => true | _ => false
/-- Membership characterization of `acceptStates`. -/
lemma mem_acceptStates_iff (q : TransferState) : q ∈ acceptStates ↔ q = .k4 ∨ q = .k6 := by
  simp [acceptStates]
private lemma isAcceptState_eq_true_iff (q : TransferState) :
    isAcceptState q = true ↔ q ∈ acceptStates := by cases q <;> simp [isAcceptState, acceptStates]

/-- Base-2 digit pair `(h_α(u_0), h_α(u_1))` in `Fin 2 × Fin 2` at bit position `α`. -/
def digitPair (α : ℕ) (u : ℕ × ℕ) : Fin 2 × Fin 2 :=
  (⟨(u.1 / 2 ^ α) % 2, Nat.mod_lt _ (by omega)⟩, ⟨(u.2 / 2 ^ α) % 2, Nat.mod_lt _ (by omega)⟩)
/-- Base-2 digit column `(h_α(v_0), h_α(v_1), h_α(z_0), h_α(z_1))` at position `α`. -/
def digitCol (α : ℕ) (v z : ℕ × ℕ) : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  (digitPair α v, digitPair α z)
/-- Transition run of the transfer automaton from `q` at bit `α` for `d` LSF digit columns. -/
def automatonRunSteps (q : TransferState) (v z : ℕ × ℕ) (α : ℕ) : ℕ → TransferState
  | 0 => q
  | d + 1 => automatonRunSteps
      (transferDelta q (digitCol α v z).1 (digitCol α v z).2) v z (α + 1) d
/-- Run of the transfer automaton from `K_0` over `D` LSF digit columns `α = 0, ..., D - 1`. -/
def automatonRun (D : ℕ) (v z : ℕ × ℕ) : TransferState := automatonRunSteps .k0 v z 0 D
/-- Output bit in `ZMod 2` produced by running the transfer automaton for `D` steps. -/
def automatonCompute (D : ℕ) (v z : ℕ × ℕ) : ZMod 2 :=
  if isAcceptState (automatonRun D v z) then 1 else 0

private lemma pair_two_mul_add_eq_iff (dv dz : Fin 2 × Fin 2) (v z : ℕ × ℕ) :
    (2 * v.1 + dv.1.1, 2 * v.2 + dv.2.1) = (2 * z.1 + dz.1.1, 2 * z.2 + dz.2.1) ↔
      v = z ∧ dv = dz := by
  rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  simp only [Prod.ext_iff, Fin.ext_iff]; omega
private lemma mem_Hm_two_mul_add_iff (d : Fin 2 × Fin 2) (u : ℕ × ℕ) :
    fin2Vec (2 * u.1 + d.1.1) (2 * u.2 + d.2.1) ∈ Hm (Fin 2) 2 ↔
      (d = (1, 1) ∨ fin2Vec u.1 u.2 ∈ Hm (Fin 2) 2) := by
  rcases d with ⟨d₁, d₂⟩
  rcases fin2_cases d₁ with rfl | rfl <;> rcases fin2_cases d₂ with rfl | rfl <;>
    simp [lem_doubling u]
private lemma mem_ContSet_two_mul_add_iff (d : Fin 2 × Fin 2) (u : ℕ × ℕ) :
    fin2Vec (2 * u.1 + d.1.1) (2 * u.2 + d.2.1) ∈ ContSet (Fin 2) 2 ↔
      (d ≠ (1, 1) ∧ fin2Vec u.1 u.2 ∈ ContSet (Fin 2) 2) := by
  rw [mem_ContSet_iff_not_mem_Hm, mem_Hm_two_mul_add_iff, mem_ContSet_iff_not_mem_Hm]; tauto
private lemma binaryKernel_oddodd_section (v z : ℕ × ℕ) (dz : Fin 2 × Fin 2) :
    binaryKernel (2 * v.1 + 1, 2 * v.2 + 1) (2 * z.1 + dz.1.1, 2 * z.2 + dz.2.1) =
      if v = z ∧ dz = (1, 1) then 1 else 0 := by
  rw [lem_oddodd]; exact ite_one_zero_eq
    ((pair_two_mul_add_eq_iff (1, 1) dz v z).trans (and_congr_right fun _ ↦ eq_comm))

private lemma sectionOp_k0 (dv dz : Fin 2 × Fin 2) :
    sectionOp dv dz (evalState .k0) = evalState (transferDelta .k0 dv dz) := by
  classical funext v z; rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
    rw [sectionOp_def, evalState_k0]
  all_goals first
    | (rw [show (2 * v.1 + (1 : Fin 2).1, 2 * v.2 + (1 : Fin 2).1) = (2 * v.1 + 1, 2 * v.2 + 1)
          from rfl, binaryKernel_oddodd_section]; simp [transferDelta, evalState_k1, evalState_k6])
    | simp only [Fin.val_zero, Fin.val_one, add_zero]
  exacts [congrArg (Nat.cast : ℕ → ZMod 2) (lem_aligned v z).1,
    by rw [binaryKernel_def, (lem_aligned v z).2.1.2]; rfl,
    by rw [binaryKernel_def, (lem_aligned v z).2.1.1]; rfl, (lem_aligned v z).2.2,
    (lem_halfblock_mirror v z).1, (lem_halfblock_mirror v z).2.2.1,
    (lem_halfblock_mirror v z).2.1, (lem_halfblock_mirror v z).2.2.2,
    (lem_halfblock v z).1, (lem_halfblock v z).2.1,
    (lem_halfblock v z).2.2.1, (lem_halfblock v z).2.2.2]

private lemma transferDelta_k5_mem (dv dz : Fin 2 × Fin 2) :
    transferDelta .k5 dv dz = .k1 ∨ transferDelta .k5 dv dz = .k4 ∨
      transferDelta .k5 dv dz = .k5 := by
  rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma sectionOp_k5 (dv dz : Fin 2 × Fin 2) :
    sectionOp dv dz (evalState .k5) = evalState (transferDelta .k5 dv dz) := by
  classical funext v z; rw [sectionOp_def, evalState_k5]; dsimp only
  rw [mem_ContSet_two_mul_add_iff]
  by_cases hv : fin2Vec v.1 v.2 ∈ ContSet (Fin 2) 2
  · rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · simp only [ne_eq, Prod.mk.injEq, Fin.reduceEq, and_self, not_false_eq_true, hv, ↓reduceIte]
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
        simp only [Fin.val_zero, Fin.val_one, add_zero, transferDelta, evalState_k5, evalState_k1,
          evalState_k4]
      exacts [(lem_halfblock v z).1, (lem_halfblock v z).2.1,
        by rw [(lem_halfblock v z).2.2.1]
           exact ite_one_zero_eq_zero fun ⟨h, hz⟩ ↦ (mem_ContSet_iff_not_mem_Hm _).mp hv (h ▸ hz),
        (lem_halfblock v z).2.2.2]
    · simp only [ne_eq, Prod.mk.injEq, Fin.reduceEq, false_and, not_false_eq_true, hv, and_self,
        ↓reduceIte, Fin.val_zero, Fin.val_one]; rw [binaryKernel_oddodd_section v z (c, d)]
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
        simp [transferDelta, evalState_k1, evalState_k4, hv]
    · simp only [ne_eq, Prod.mk.injEq, Fin.reduceEq, and_false, not_false_eq_true, hv, and_self,
        ↓reduceIte, Fin.val_zero, Fin.val_one, add_zero]
      rw [show 2 * v.1 + 1 + 1 = 2 * (v.1 + 1) by omega]
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
        simp only [Fin.val_zero, Fin.val_one, add_zero, transferDelta, evalState_k5, evalState_k1,
          hv, ↓reduceIte, binaryKernel_def] <;>
        [exact congrArg (Nat.cast : ℕ → ZMod 2) (lem_aligned (v.1 + 1, v.2) z).1;
         (rw [(lem_aligned (v.1 + 1, v.2) z).2.1.2]; rfl);
         (rw [(lem_aligned (v.1 + 1, v.2) z).2.1.1]; rfl);
         exact (lem_aligned (v.1 + 1, v.2) z).2.2]
    · simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;> rfl
  · simp only [hv, and_false, ↓reduceIte]
    rcases transferDelta_k5_mem dv dz with h | h | h <;> rw [h] <;>
      simp only [evalState_k1, evalState_k4, evalState_k5, hv, and_false, ↓reduceIte]

private lemma transferDelta_k2_eq_swap (dv dz : Fin 2 × Fin 2) :
    transferDelta .k2 dv dz =
      match transferDelta .k5 (dv.2, dv.1) (dz.2, dz.1) with | .k5 => .k2 | q => q := by
  rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl
private lemma transferDelta_k346 (dv dz : Fin 2 × Fin 2) :
    (transferDelta .k3 dv dz = if dv = dz then (if dz = (1, 1) then .k6 else .k3) else .k1) ∧
    (transferDelta .k4 dv dz = if dv = dz ∧ dz ≠ (1, 1) then .k4 else .k1) ∧
    (transferDelta .k6 dv dz = if dv = dz then .k6 else .k1) := by
  rcases dv with ⟨a, b⟩; rcases dz with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma thm_transfer_section (q : TransferState) (dv dz : Fin 2 × Fin 2) :
    sectionOp dv dz (evalState q) = evalState (transferDelta q dv dz) := by
  classical cases q
  · exact sectionOp_k0 dv dz
  · funext v z; rfl
  · funext v z
    have h1 := (evalState_swap (2 * v.2 + dv.2.1, 2 * v.1 + dv.1.1)
      (2 * z.2 + dz.2.1, 2 * z.1 + dz.1.1)).1
    have h2 := congrFun (congrFun (sectionOp_k5 (dv.2, dv.1) (dz.2, dz.1)) (v.2, v.1)) (z.2, z.1)
    rw [sectionOp_def] at h2 ⊢; rw [h1, h2, transferDelta_k2_eq_swap]
    rcases transferDelta_k5_mem (dv.2, dv.1) (dz.2, dz.1) with hq | hq | hq <;> rw [hq]
    · rfl
    · simp only [evalState_k4]
      exact ite_one_zero_eq (and_congr (pair_swap_eq_iff v z) (mem_ContSet_fin2_swap v.1 v.2))
    · exact (evalState_swap v z).2
  · funext v z; rw [(transferDelta_k346 dv dz).1, sectionOp_def, evalState_k3]; dsimp only
    by_cases hdvz : dv = dz
    · subst hdvz; by_cases hdz : dv = (1, 1) <;>
        [simp only [hdz, ↓reduceIte, evalState_k6]; simp only [hdz, ↓reduceIte, evalState_k3]] <;>
        exact ite_one_zero_eq (by rw [pair_two_mul_add_eq_iff, mem_Hm_two_mul_add_iff]; simp [hdz])
    · simp only [hdvz, ↓reduceIte, evalState_k1]
      exact ite_one_zero_eq_zero (fun h ↦ hdvz ((pair_two_mul_add_eq_iff dv dz v z).mp h.1).2)
  · funext v z; rw [(transferDelta_k346 dv dz).2.1, sectionOp_def, evalState_k4]; dsimp only
    by_cases hdvz : dv = dz
    · subst hdvz; by_cases hdz : dv = (1, 1)
      · simp only [hdz, ne_eq, not_true_eq_false, and_false, ↓reduceIte, evalState_k1]
        exact ite_one_zero_eq_zero (fun h ↦ (mem_ContSet_two_mul_add_iff dv v).mp h.2 |>.1 hdz)
      · simp only [hdz, ne_eq, not_false_eq_true, and_self, ↓reduceIte, evalState_k4]
        exact ite_one_zero_eq
          (by rw [pair_two_mul_add_eq_iff, mem_ContSet_two_mul_add_iff]; simp [hdz])
    · simp only [hdvz, false_and, ↓reduceIte, evalState_k1]
      exact ite_one_zero_eq_zero (fun h ↦ hdvz ((pair_two_mul_add_eq_iff dv dz v z).mp h.1).2)
  · exact sectionOp_k5 dv dz
  · funext v z; rw [(transferDelta_k346 dv dz).2.2, sectionOp_def, evalState_k6]
    simp only [pair_two_mul_add_eq_iff]; by_cases hdvz : dv = dz <;> simp [hdvz]

private lemma automatonRunSteps_shift (q : TransferState) (v z : ℕ × ℕ) (α : ℕ) :
    ∀ d : ℕ, automatonRunSteps q v z (α + 1) d =
      automatonRunSteps q (v.1 / 2, v.2 / 2) (z.1 / 2, z.2 / 2) α d
  | 0 => rfl
  | d + 1 => by
    simp only [automatonRunSteps, digitCol, digitPair, pow_succ', ← Nat.div_div_eq_div_mul]
    exact automatonRunSteps_shift _ _ _ _ d
private lemma evalState_invariant (q : TransferState) (v z : ℕ × ℕ) : ∀ d : ℕ,
    evalState (automatonRunSteps q v z 0 d) (v.1 / 2 ^ d, v.2 / 2 ^ d)
        (z.1 / 2 ^ d, z.2 / 2 ^ d) = evalState q v z
  | 0 => by simp [automatonRunSteps]
  | d + 1 => by
    rw [automatonRunSteps, automatonRunSteps_shift]; simp_rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [evalState_invariant _ _ _ d]
    have hs := congrFun (congrFun (thm_transfer_section q (digitPair 0 v) (digitPair 0 z))
      (v.1 / 2, v.2 / 2)) (z.1 / 2, z.2 / 2)
    have hdiv : ∀ n : ℕ, 2 * (n / 2) + (n / 2 ^ 0) % 2 = n := fun n ↦ by simp; omega
    simp only [sectionOp_def, digitPair, hdiv] at hs; exact hs.symm
private lemma evalState_zero_zero (q : TransferState) :
    evalState q (0, 0) (0, 0) = if isAcceptState q then 1 else 0 := by
  cases q <;> try rfl
  · simp [isAcceptState, binaryKernel_zero_left]
  · simp only [evalState_k2, isAcceptState, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> [exact binaryKernel_of_not_le (fun h ↦ by have := h.2; omega); rfl]
  · rw [evalState_k3, mem_Hm_fin2_two_iff]; simp [isAcceptState]
  · rw [evalState_k4, mem_ContSet_fin2_two_iff]; simp [isAcceptState]
  · simp only [evalState_k5, isAcceptState, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> [exact binaryKernel_of_not_le (fun h ↦ by have := h.1; omega); rfl]
private lemma automatonRunSteps_zero_left :
    ∀ (d : ℕ) (q : TransferState) (z : ℕ × ℕ) (α : ℕ), (q = .k0 ∨ q = .k1) →
      automatonRunSteps q (0, 0) z α d = .k0 ∨ automatonRunSteps q (0, 0) z α d = .k1
  | 0, _, _, _, hq => hq
  | d + 1, q, z, α, hq => by
    rw [automatonRunSteps, digitCol, show digitPair α (0, 0) = (0, 0) by simp [digitPair]]
    refine automatonRunSteps_zero_left d _ z (α + 1) ?_
    rcases hq with rfl | rfl
    · rcases digitPair α z with ⟨c, e⟩
      rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases e with rfl | rfl <;> decide
    · right; rfl

/-- Binary transfer theorem (`thm:transfer`, `cor:binary-table`, L964–972 & L1178–1191):
(a) `{K_0, ..., K_6}` is closed under all 16 sections `sectionOp dv dz` via `transferDelta`;
(b) for every `D` with `v.1, v.2, z.1, z.2 < 2 ^ D`, running `D` least-significant-first digit
columns from `K_0` computes `binaryKernel v z` and accepts iff `binaryKernel v z = 1`;
(c) every state self-loops on `(0, 0), (0, 0)` and `v = (0, 0)` always rejects. -/
theorem thm_transfer :
    (∀ q : TransferState, ∀ dv dz : Fin 2 × Fin 2,
      sectionOp dv dz (evalState q) = evalState (transferDelta q dv dz)) ∧
    (∀ (D : ℕ) (v z : ℕ × ℕ),
      v.1 < 2 ^ D → v.2 < 2 ^ D → z.1 < 2 ^ D → z.2 < 2 ^ D →
      automatonCompute D v z = binaryKernel v z ∧
      (automatonRun D v z ∈ acceptStates ↔ binaryKernel v z = 1)) ∧
    (∀ q : TransferState, transferDelta q (0, 0) (0, 0) = q) ∧
    (∀ (D : ℕ) (z : ℕ × ℕ),
      automatonRun D (0, 0) z ∉ acceptStates ∧ automatonCompute D (0, 0) z = 0) := by
  refine ⟨thm_transfer_section, fun D v z hv1 hv2 hz1 hz2 ↦ ?_, fun q ↦ by cases q <;> rfl,
    fun D z ↦ ?_⟩
  · have hev := evalState_invariant .k0 v z D
    rw [Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.div_eq_of_lt hz1, Nat.div_eq_of_lt hz2,
      ← automatonRun, evalState_zero_zero, evalState_k0] at hev
    refine ⟨hev, ?_⟩; rw [← isAcceptState_eq_true_iff, ← hev]
    cases isAcceptState (automatonRun D v z) <;> simp
  · have hnot : automatonRun D (0, 0) z ∉ acceptStates := by
      rw [automatonRun, mem_acceptStates_iff]
      rcases automatonRunSteps_zero_left D .k0 z 0 (Or.inl rfl) with h | h <;> rw [h] <;> decide
    exact ⟨hnot, by
      rw [automatonCompute, Bool.eq_false_iff.mpr (mt (isAcceptState_eq_true_iff _).mp hnot)]; rfl⟩

end TransferAutomaton

/-! ### Binary specialization (`cor:binary-table`, `tab:transfer`, `rem:involution`) -/

section BinarySpecialization

/-- Embed a binary digit pair `(d₀, d₁) : Fin 2 × Fin 2` as a digit column `Fin 2 → Fin 2`. -/
def binaryColVec (d : Fin 2 × Fin 2) : Fin 2 → Fin 2 := fun i ↦ if i = 0 then d.1 else d.2
/-- Definitional unfolding of `binaryColVec`. -/
lemma binaryColVec_def (d : Fin 2 × Fin 2) :
    binaryColVec d = fun i ↦ if i = 0 then d.1 else d.2 := by rfl
/-- Coordinate `0` of `binaryColVec d` is `d.1`. -/
@[simp, grind =] lemma binaryColVec_apply_zero (d : Fin 2 × Fin 2) :
    binaryColVec d 0 = d.1 := by rfl
/-- Coordinate `1` of `binaryColVec d` is `d.2`. -/
@[simp, grind =] lemma binaryColVec_apply_one (d : Fin 2 × Fin 2) :
    binaryColVec d 1 = d.2 := by rfl
/-- Embedding `binaryColVec d` into `Fin 2 →₀ ℕ` via `colVec` yields `fin2Vec d.1.1 d.2.1`. -/
@[simp] lemma colVec_binaryColVec (d : Fin 2 × Fin 2) :
    colVec (binaryColVec d) = fin2Vec d.1.1 d.2.1 := by
  ext i; fin_cases i <;> simp

/-- Canonical equivalence between `TransferState` and `PrimeTransferState 2 (Fin 2)`
(`cor:binary-table`). -/
def transferStateEquivPrime : TransferState ≃ PrimeTransferState 2 (Fin 2) where
  toFun
    | .k0 => .kappa | .k1 => .zero | .k2 => .carry 1 | .k3 => .deltaH
    | .k4 => .deltaC 1 | .k5 => .carry 0 | .k6 => .delta
  invFun
    | .kappa => .k0 | .zero => .k1 | .carry 0 => .k5 | .carry 1 => .k2
    | .deltaH => .k3 | .delta => .k6 | .deltaC _ => .k4
  left_inv q := by cases q <;> rfl
  right_inv q := by
    cases q with
    | carry i => fin_cases i <;> rfl
    | deltaC c => exact congrArg PrimeTransferState.deltaC (Subsingleton.elim 1 c)
    | _ => rfl

@[simp] lemma transferStateEquivPrime_k0 : transferStateEquivPrime .k0 = .kappa := by rfl
@[simp] lemma transferStateEquivPrime_k1 : transferStateEquivPrime .k1 = .zero := by rfl
@[simp] lemma transferStateEquivPrime_k2 : transferStateEquivPrime .k2 = .carry 1 := by rfl
@[simp] lemma transferStateEquivPrime_k3 : transferStateEquivPrime .k3 = .deltaH := by rfl
@[simp] lemma transferStateEquivPrime_k4 : transferStateEquivPrime .k4 = .deltaC 1 := by rfl
@[simp] lemma transferStateEquivPrime_k5 : transferStateEquivPrime .k5 = .carry 0 := by rfl
@[simp] lemma transferStateEquivPrime_k6 : transferStateEquivPrime .k6 = .delta := by rfl

private lemma evalState_inj {q₁ q₂ : TransferState}
    (h : ∀ v z : ℕ × ℕ, evalState q₁ v z = evalState q₂ v z) : q₁ = q₂ := by
  have h00 := h (0, 0) (0, 0); have h11 := h (1, 1) (1, 1)
  have h01 := h (0, 1) (1, 1); have h10 := h (1, 0) (1, 1)
  have hC00 : fin2Vec 0 0 ∈ ContSet (Fin 2) 2 := (mem_ContSet_fin2_two_iff 0 0).mpr rfl
  have hC01 : fin2Vec 0 1 ∈ ContSet (Fin 2) 2 := (mem_ContSet_fin2_two_iff 0 1).mpr rfl
  have hC10 : fin2Vec 1 0 ∈ ContSet (Fin 2) 2 := (mem_ContSet_fin2_two_iff 1 0).mpr rfl
  have hH11 : fin2Vec 1 1 ∈ Hm (Fin 2) 2 := (mem_Hm_fin2_two_iff 1 1).mpr (by decide)
  have hH00 : fin2Vec 0 0 ∉ Hm (Fin 2) 2 := (mem_ContSet_iff_not_mem_Hm _).mp hC00
  have hC11 : fin2Vec 1 1 ∉ ContSet (Fin 2) 2 := by rwa [mem_ContSet_iff_not_mem_Hm, not_not]
  have hk11 : binaryKernel (1, 1) (1, 1) = 1 := binaryKernel_self hH11
  have h01' : binaryKernel (0, 1) (1, 1) = 1 := by
    rw [binaryKernel_def, binaryPathCount_step hC01 hH11, binaryPathCount_self hH11,
      binaryPathCount_of_not_le (v := (0, 2)) (z := (1, 1)) (fun h ↦ by have := h.2; omega),
      add_zero]; rfl
  have hk01 : binaryKernel (0, 1) (0, 0) = 0 := binaryKernel_of_not_le (by rintro ⟨_, h⟩; omega)
  have hk10 : binaryKernel (1, 0) (0, 0) = 0 := binaryKernel_of_not_le (by rintro ⟨h, _⟩; omega)
  have hk02 : binaryKernel (0, 2) (1, 1) = 0 := binaryKernel_of_not_le (by rintro ⟨_, h⟩; omega)
  have h12 : (1 : ℕ) + 1 = 2 := rfl
  cases q₁ <;> cases q₂ <;> first | rfl |
    simp only [evalState_k0, evalState_k1, evalState_k2, evalState_k3, evalState_k4, evalState_k5,
      evalState_k6, zero_add, h12, binaryKernel_zero_left, hk11, hC00, hC01, hC10, hH11, hH00,
      hC11, h01', hk01, hk10, hk02, ↓reduceIte, and_true, and_false, Prod.mk.injEq,
      zero_ne_one, one_ne_zero] at h00 h11 h01 h10

/-- Specialization of the general prime transfer automaton to `p = 2` and `I = Fin 2`
(`cor:binary-table`, `tab:transfer`): state semantics, transition agreement, accepting outputs,
state count `7`, and explicit verification of all `7 × 16` entries of Table 1. -/
theorem cor_binary_table :
    (∀ (q : TransferState) (v z : ℕ × ℕ),
      evalState q v z =
        evalPrimeState (transferStateEquivPrime q) (fin2Vec v.1 v.2) (fin2Vec z.1 z.2)) ∧
    (∀ (q : TransferState) (dv dz : Fin 2 × Fin 2),
      transferStateEquivPrime (transferDelta q dv dz) =
        primeTransferDelta (transferStateEquivPrime q) (binaryColVec dv) (binaryColVec dz)) ∧
    (∀ q : TransferState,
      (q ∈ acceptStates ↔ primeAutomatonOutput (transferStateEquivPrime q) = 1) ∧
      evalState q (0, 0) (0, 0) = if q ∈ acceptStates then 1 else 0) ∧
    (Fintype.card TransferState = 7 ∧ Fintype.card (PrimeTransferState 2 (Fin 2)) = 7) ∧
    (let cols : List ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
      [((0, 0), (0, 0)), ((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1)),
       ((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 1)),
       ((1, 0), (0, 0)), ((1, 0), (0, 1)), ((1, 0), (1, 0)), ((1, 0), (1, 1)),
       ((1, 1), (0, 0)), ((1, 1), (0, 1)), ((1, 1), (1, 0)), ((1, 1), (1, 1))]
     let row (q : TransferState) := cols.map fun c ↦ transferDelta q c.1 c.2
     let prow (q : TransferState) :=
       cols.map fun c ↦ primeTransferDelta (transferStateEquivPrime q)
         (binaryColVec c.1) (binaryColVec c.2)
     row .k0 = [.k0, .k1, .k1, .k1, .k2, .k3, .k1, .k4, .k5, .k1, .k3, .k4, .k1, .k1, .k1, .k6] ∧
     row .k1 = [.k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1, .k1] ∧
     row .k2 = [.k2, .k1, .k1, .k4, .k2, .k1, .k1, .k1, .k1, .k1, .k1, .k4, .k1, .k1, .k1, .k1] ∧
     row .k3 = [.k3, .k1, .k1, .k1, .k1, .k3, .k1, .k1, .k1, .k1, .k3, .k1, .k1, .k1, .k1, .k6] ∧
     row .k4 = [.k4, .k1, .k1, .k1, .k1, .k4, .k1, .k1, .k1, .k1, .k4, .k1, .k1, .k1, .k1, .k1] ∧
     row .k5 = [.k5, .k1, .k1, .k4, .k1, .k1, .k1, .k4, .k5, .k1, .k1, .k1, .k1, .k1, .k1, .k1] ∧
     row .k6 = [.k6, .k1, .k1, .k1, .k1, .k6, .k1, .k1, .k1, .k1, .k6, .k1, .k1, .k1, .k1, .k6] ∧
     (∀ q : TransferState, prow q = (row q).map transferStateEquivPrime)) := by
  have h1 : ∀ (q : TransferState) (v z : ℕ × ℕ), evalState q v z =
      evalPrimeState (transferStateEquivPrime q) (fin2Vec v.1 v.2) (fin2Vec z.1 z.2) := by
    classical intro q v z
    cases q <;> simp only [transferStateEquivPrime_k0, transferStateEquivPrime_k1,
      transferStateEquivPrime_k2, transferStateEquivPrime_k3, transferStateEquivPrime_k4,
      transferStateEquivPrime_k5, transferStateEquivPrime_k6, evalState_k0, evalState_k1,
      evalState_k2, evalState_k3, evalState_k4, evalState_k5, evalState_k6, evalPrimeState_kappa,
      evalPrimeState_zero, evalPrimeState_carry, evalPrimeState_deltaH, evalPrimeState_deltaC,
      evalPrimeState_delta, carryKernel_def, certH_def, certC_def, certUniv_def, Units.val_one,
      Pi.smul_apply, smul_eq_mul, one_mul] <;> first
      | exact binaryKernel_eq_primeKernel v z | rfl
      | (rw [fin2Vec_unitVec_one, fin2Vec_add, binaryKernel_eq_primeKernel (v.1, v.2 + 1) z]
         split_ifs <;> rfl)
      | (rw [fin2Vec_unitVec_zero, fin2Vec_add, binaryKernel_eq_primeKernel (v.1 + 1, v.2) z]
         split_ifs <;> rfl)
      | exact ite_one_zero_eq (and_congr_left fun _ ↦ Prod.ext_iff.trans fin2Vec_eq_iff.symm)
      | exact ite_one_zero_eq (Prod.ext_iff.trans fin2Vec_eq_iff.symm)
  have h2 : ∀ (q : TransferState) (dv dz : Fin 2 × Fin 2),
      transferStateEquivPrime (transferDelta q dv dz) =
        primeTransferDelta (transferStateEquivPrime q) (binaryColVec dv) (binaryColVec dz) := by
    intro q dv dz
    let q' := transferStateEquivPrime.symm
      (primeTransferDelta (transferStateEquivPrime q) (binaryColVec dv) (binaryColVec dz))
    suffices h : transferDelta q dv dz = q' by
      rw [h]; exact transferStateEquivPrime.apply_symm_apply _
    refine evalState_inj fun v z ↦ ?_
    have hsec := congrFun (congrFun (thm_transfer_section q dv dz) v) z
    have hpsec := congrFun (congrFun (primeSectionOp_evalPrimeState
      (transferStateEquivPrime q) (binaryColVec dv) (binaryColVec dz))
      (fin2Vec v.1 v.2)) (fin2Vec z.1 z.2)
    have hvec (u : ℕ × ℕ) (d : Fin 2 × Fin 2) : 2 • fin2Vec u.1 u.2 + colVec (binaryColVec d) =
        fin2Vec (2 * u.1 + d.1.1) (2 * u.2 + d.2.1) := by ext i; fin_cases i <;> simp
    rw [sectionOp_def] at hsec; rw [primeSectionOp_def, hvec v dv, hvec z dz] at hpsec
    rw [← hsec, h1 q _ _, hpsec, h1 q' v z]; dsimp only [q']
    rw [transferStateEquivPrime.apply_symm_apply]
  have h3 : ∀ q : TransferState,
      (q ∈ acceptStates ↔ primeAutomatonOutput (transferStateEquivPrime q) = 1) ∧
      evalState q (0, 0) (0, 0) = if q ∈ acceptStates then 1 else 0 := fun q ↦ by
    have hout : primeAutomatonOutput (transferStateEquivPrime q) = evalState q (0, 0) (0, 0) := by
      rw [← evalPrimeState_zero_zero, show (0 : Fin 2 →₀ ℕ) = fin2Vec 0 0 by simp [fin2Vec_def]]
      exact (h1 q (0, 0) (0, 0)).symm
    have hev : evalState q (0, 0) (0, 0) = if q ∈ acceptStates then 1 else 0 := by
      rw [evalState_zero_zero q]
      by_cases hq : q ∈ acceptStates
      · simp [hq, (isAcceptState_eq_true_iff q).mpr hq]
      · simp [hq, Bool.eq_false_iff.mpr (mt (isAcceptState_eq_true_iff q).mp hq)]
    refine ⟨?_, hev⟩; rw [hout, hev]; by_cases hq : q ∈ acceptStates <;> simp [hq]
  refine ⟨h1, h2, h3, ⟨by decide, by simp [card_primeTransferState]⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun q ↦ ?_⟩⟩
  simp only [List.map_map]; exact List.map_congr_left fun c _ ↦ (h2 q c.1 c.2).symm

/-- Fixed-point-free involution on the `c(1, 1) = 2` orderings of the binary mixed block `(1, 1)`
(`rem:involution`), obtained by specializing `rotationAddAction` and `lem_rotation`. -/
theorem rem_involution :
    let e : Fin 2 →₀ ℕ := fin2Vec 1 1
    let σ := (rotationAddAction (p := 2) (monWeight_fin2Vec 1 1)).vadd (1 : ZMod 2)
    (∀ w, σ (σ w) = w) ∧ (∀ w, σ w ≠ w) ∧
    Nat.card {w : List (Fin 2) // wordCounts w = e} = 2 ∧ 2 ∣ multinomialCoeff e := by
  intro e σ
  have hrot := (lem_rotation (p := 2) (I := Fin 2)).2 e
    (fun i ↦ by fin_cases i <;> simp [e]) (monWeight_fin2Vec 1 1)
  let _ := rotationAddAction (p := 2) (monWeight_fin2Vec 1 1)
  refine ⟨fun w ↦ ?_, fun w ↦ hrot.2.1 1 one_ne_zero w, ?_, hrot.2.2⟩
  · change (1 : ZMod 2) +ᵥ ((1 : ZMod 2) +ᵥ w) = w
    rw [← add_vadd, show (1 : ZMod 2) + 1 = 0 by decide, zero_vadd]
  · rw [card_wordCounts_eq_multinomialCoeff, show e = fin2Vec 1 1 from rfl,
      multinomialCoeff_fin2Vec]; decide

end BinarySpecialization

/-! ### Algorithmic consequences (`cor:kernel-eval`, `alg:automaton`, `cor:P1-binary`) -/

section AlgorithmicConsequences

/-- Bit-column width `Nat.log 2 (max (max v_0 v_1) (max z_0 z_1)) + 1` in `cor:kernel-eval`. -/
def kernelBitWidth (v z : ℕ × ℕ) : ℕ := Nat.log 2 (max (max v.1 v.2) (max z.1 z.2)) + 1

/-- Definitional unfolding of `kernelBitWidth`. -/
lemma kernelBitWidth_def (v z : ℕ × ℕ) :
    kernelBitWidth v z = Nat.log 2 (max (max v.1 v.2) (max z.1 z.2)) + 1 := by rfl

/-- Single-pass automaton evaluation of `κ(v, z)` in `kernelBitWidth v z` steps. -/
def automatonEval (v z : ℕ × ℕ) : ZMod 2 := automatonCompute (kernelBitWidth v z) v z

/-- Single-pass `O(log max(v_0, v_1, z_0, z_1))` evaluation of `κ(v, z)` (`cor:kernel-eval`). -/
theorem cor_kernel_eval (v z : ℕ × ℕ) :
    automatonEval v z = binaryKernel v z ∧
    (automatonRun (kernelBitWidth v z) v z ∈ acceptStates ↔ binaryKernel v z = 1) ∧
    kernelBitWidth v z = Nat.log 2 (max (max v.1 v.2) (max z.1 z.2)) + 1 := by
  have hlt : max (max v.1 v.2) (max z.1 z.2) < 2 ^ kernelBitWidth v z :=
    Nat.lt_pow_succ_log_self (by omega) _
  have h := thm_transfer.2.1 (kernelBitWidth v z) v z (by omega) (by omega) (by omega) (by omega)
  exact ⟨h.1, h.2, rfl⟩

private def collectBranchesAux : (ℕ × ℕ) × List (ℕ × ℕ) → List (Fin 2) → (ℕ × ℕ) × List (ℕ × ℕ)
  | st, [] => st
  | (s, B), a :: w => collectBranchesAux
    (if a = 0 then (s.1 + 1, s.2) else (s.1, s.2 + 1), if a = 1 then B ++ [(s.1 + 1, s.2)] else B) w

/-- Branch points `B = [S_{t-1} + ε^0 : w[t] = 1]` collected along a binary word `w`. -/
def algBranchPoints (w : List (Fin 2)) : List (ℕ × ℕ) := (collectBranchesAux ((0, 0), []) w).2

private lemma collectBranchesAux_fst (s : ℕ × ℕ) (B : List (ℕ × ℕ)) :
    ∀ w : List (Fin 2),
      (collectBranchesAux (s, B) w).1 = (s.1 + (wordCounts w) 0, s.2 + (wordCounts w) 1)
  | [] => by simp [collectBranchesAux]
  | a :: _ => by
    rcases fin2_cases a with rfl | rfl <;>
      simp [collectBranchesAux, collectBranchesAux_fst, wordCounts_cons, add_assoc]
private lemma collectBranchesAux_length (s : ℕ × ℕ) (B : List (ℕ × ℕ)) :
    ∀ w : List (Fin 2), (collectBranchesAux (s, B) w).2.length ≤ B.length + w.length
  | [] => by simp [collectBranchesAux]
  | a :: w => by
    rcases fin2_cases a with rfl | rfl <;> simp only [collectBranchesAux, Fin.reduceEq, ↓reduceIte]
    · exact (collectBranchesAux_length _ _ w).trans (by simp)
    · exact (collectBranchesAux_length _ _ w).trans (by simp; omega)
private lemma collectBranchesAux_sum (f : (ℕ × ℕ) → ZMod 2) (s : ℕ × ℕ) (B : List (ℕ × ℕ)) :
    ∀ w : List (Fin 2), ((collectBranchesAux (s, B) w).2.map f).sum = (B.map f).sum +
      ∑ t : Fin w.length, if w[t.1] = 1 then
        f (s.1 + (wordCounts (w.take t.1)) 0 + 1, s.2 + (wordCounts (w.take t.1)) 1) else 0
  | [] => by simp [collectBranchesAux]
  | a :: w => by
    change _ = _ + ∑ t : Fin (w.length + 1), _; rw [Fin.sum_univ_succ]
    rcases fin2_cases a with rfl | rfl
    · simp only [collectBranchesAux, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.take_succ_cons, wordCounts_cons, Finsupp.coe_add,
        Pi.add_apply, unitVec_apply, ↓reduceIte, Fin.reduceEq, zero_add,
        collectBranchesAux_sum f (s.1 + 1, s.2) B w]
      exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
        by_cases h : w[t.1] = 1 <;> simp [h, add_assoc])
    · simp only [collectBranchesAux, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ, List.take_succ_cons, List.take_zero, wordCounts_nil,
        wordCounts_cons, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply,
        unitVec_apply, ↓reduceIte, Fin.reduceEq, zero_add, List.map_append, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_assoc,
        collectBranchesAux_sum f (s.1, s.2 + 1) (B ++ [(s.1 + 1, s.2)]) w]
private lemma collectBranchesAux_append (st : (ℕ × ℕ) × List (ℕ × ℕ)) (u v : List (Fin 2)) :
    collectBranchesAux st (u ++ v) = collectBranchesAux (collectBranchesAux st u) v := by
  induction u generalizing st with | nil => rfl | cons _ _ ih => rcases st with ⟨s, B⟩; exact ih _
private lemma collectBranchesAux_step (ω : ℕ → Fin 2) (t : ℕ) :
    (collectBranchesAux ((0, 0), []) (prefixWord (t + 1) ω)).1 =
      (let s := (collectBranchesAux ((0, 0), []) (prefixWord t ω)).1
       if ω t = 0 then (s.1 + 1, s.2) else (s.1, s.2 + 1)) ∧
    (collectBranchesAux ((0, 0), []) (prefixWord (t + 1) ω)).2 =
      (let st := collectBranchesAux ((0, 0), []) (prefixWord t ω)
       if ω t = 1 then st.2 ++ [(st.1.1 + 1, st.1.2)] else st.2) := by
  rw [show prefixWord (t + 1) ω = prefixWord t ω ++ [ω t] by
    rw [prefixWord_def, prefixWord_def, List.ofFn_succ', List.concat_eq_append]; rfl,
    collectBranchesAux_append]; exact ⟨rfl, rfl⟩
private def algAutomatonEmit (s : ℕ × ℕ) (B : List (ℕ × ℕ)) : Fin 2 × ℕ :=
  let D := Nat.log 2 (max s.1 s.2)
  (⟨((B.map fun v ↦ automatonCompute (D + 1) v s).sum).val, ZMod.val_lt _⟩, B.length * (D + 1))

/-- Word-level runner of Algorithm 6 (`alg:automaton`) returning `(outcome, automatonSteps)`. -/
def algAutomatonWordRun (w : List (Fin 2)) : Fin 2 × ℕ :=
  let res := collectBranchesAux ((0, 0), []) w; algAutomatonEmit res.1 res.2
/-- Output bit in `Fin 2` produced by `algAutomatonWordRun`. -/
def algAutomatonWord (w : List (Fin 2)) : Fin 2 := (algAutomatonWordRun w).1
/-- Number of automaton column steps executed by `algAutomatonWordRun`. -/
def algAutomatonWordSteps (w : List (Fin 2)) : ℕ := (algAutomatonWordRun w).2

private def algAutomatonFuelAux (ω : ℕ → Fin 2) :
    ℕ → ℕ → (ℕ × ℕ) → List (ℕ × ℕ) → Fin 2 × ℕ
  | 0, _, _, _ => (0, 0)
  | fuel + 1, t, s, B =>
    let B' := if ω t = 1 then B ++ [(s.1 + 1, s.2)] else B
    let s' := if ω t = 0 then (s.1 + 1, s.2) else (s.1, s.2 + 1)
    if s'.1 &&& s'.2 ≠ 0 then let r := algAutomatonEmit s' B'; (r.1, (t + 1) + r.2)
    else algAutomatonFuelAux ω fuel (t + 1) s' B'

/-- Fuel-bounded executable runner of Algorithm 6 (`alg:automaton`) on draw stream `ω`, returning
`(outcome, T + |B| * (D + 1))`. -/
def algAutomatonFuel (fuel : ℕ) (ω : ℕ → Fin 2) : Fin 2 × ℕ :=
  algAutomatonFuelAux ω fuel 0 (0, 0) []
/-- Outcome in `Fin 2` produced by Algorithm 6 (`alg:automaton`) at `hittingTime (Hm (Fin 2) 2)`. -/
noncomputable def algAutomatonOutcome (ω : ℕ → Fin 2) : Fin 2 := by
  classical exact if htop : hittingTime (Hm (Fin 2) 2) ω = ⊤ then 0
    else (algAutomatonFuel ((hittingTime (Hm (Fin 2) 2) ω).untop htop) ω).1
/-- Definitional unfolding of `algAutomatonOutcome`. -/
lemma algAutomatonOutcome_def (ω : ℕ → Fin 2) :
    algAutomatonOutcome ω = by
      classical exact if htop : hittingTime (Hm (Fin 2) 2) ω = ⊤ then 0
        else (algAutomatonFuel ((hittingTime (Hm (Fin 2) 2) ω).untop htop) ω).1 := by rfl

private lemma two_pow_sub_one_land_of_lt {D y : ℕ} (hy : y < 2 ^ D) : (2 ^ D - 1) &&& y = y := by
  rw [Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
private lemma automatonRunSteps_k1 (v z : ℕ × ℕ) (α : ℕ) :
    ∀ d : ℕ, automatonRunSteps .k1 v z α d = .k1
  | 0 => rfl | d + 1 => automatonRunSteps_k1 v z (α + 1) d

/-- Truncation exactness (`rem:truncation`, L1287–1290): along any `H_2`-avoiding path `w`,
running `D + 1 = Nat.log 2 (max S.1 S.2) + 1` columns computes `binaryKernel v S` for every
branch point `v = S_{t-1} + ε^0` (`w[t] = 1`), including the overflow boundary
`v.1 = S.1 + 1 = 2 ^ (D + 1)`. -/
theorem rem_truncation {w : List (Fin 2)} (hw : IsAvoidingPath (Hm (Fin 2) 2) (wordCounts w) w)
    {t : Fin w.length} (ht : w[t.1] = 1) :
    let S : ℕ × ℕ := ((wordCounts w) 0, (wordCounts w) 1)
    let v : ℕ × ℕ := ((wordCounts (w.take t.1)) 0 + 1, (wordCounts (w.take t.1)) 1)
    automatonCompute (Nat.log 2 (max S.1 S.2) + 1) v S = binaryKernel v S := by
  intro S v; set D := Nat.log 2 (max S.1 S.2)
  have hS_lt : max S.1 S.2 < 2 ^ (D + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hwc_le : wordCounts (w.take (t.1 + 1)) ≤ wordCounts w := fun i ↦ by
    conv_rhs => rw [← List.take_append_drop (t.1 + 1) w, wordCounts_append]
    exact Nat.le_add_right _ _
  have hu1 : wordCounts (w.take (t.1 + 1)) = wordCounts (w.take t.1) + unitVec 1 := by
    rw [wordCounts_take_succ w t.isLt, ht]
  have hc0 : (wordCounts (w.take t.1)) 0 ≤ S.1 := by simpa [hu1, S] using hwc_le 0
  have hv2_lt : v.2 < 2 ^ (D + 1) := by
    have h := hwc_le 1; simp [hu1] at h; dsimp only [v, S] at *; omega
  by_cases hv1_lt : v.1 < 2 ^ (D + 1)
  · exact (thm_transfer.2.1 (D + 1) v S hv1_lt hv2_lt
      ((le_max_left _ _).trans_lt hS_lt) ((le_max_right _ _).trans_lt hS_lt)).1
  have hS1_lt : S.1 < 2 ^ (D + 1) := (le_max_left _ _).trans_lt hS_lt
  obtain ⟨hv1_eq, hS1_eq, hwc0⟩ : v.1 = 2 ^ (D + 1) ∧ S.1 = 2 ^ (D + 1) - 1 ∧
      (wordCounts (w.take t.1)) 0 = 2 ^ (D + 1) - 1 := by dsimp only [v, S] at *; omega
  have hv2_zero : v.2 = 0 := (two_pow_sub_one_land_of_lt hv2_lt).symm.trans (hwc0 ▸
    not_ne_iff.mp ((mem_Hm_fin2_two_iff' _).not.mp (isAvoidingPath_take_not_mem hw t.isLt)))
  have ht_last : t.1 + 1 = w.length := by
    by_contra hne; refine isAvoidingPath_take_not_mem hw (k := t.1 + 1) (by omega) ?_
    simp only [mem_Hm_fin2_two_iff', hu1, Finsupp.coe_add, Pi.add_apply, unitVec_apply,
      Fin.reduceEq, ↓reduceIte, add_zero, hwc0, show (wordCounts (w.take t.1)) 1 = 0 from hv2_zero,
      two_pow_sub_one_land_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero D) (by omega))]; omega
  have hS2_eq : S.2 = 1 := by
    have h1 := congrArg (· (1 : Fin 2)) ((List.take_of_length_le ht_last.symm.le (l := w)) ▸ hu1)
    simpa [S, show (wordCounts (w.take t.1)) 1 = 0 from hv2_zero] using h1
  have hrun : automatonRun (D + 1) v S = .k1 := by
    have hdp := Nat.two_pow_pos D
    rw [automatonRun, automatonRunSteps, digitCol,
      show digitPair 0 v = (0, 0) by simp [digitPair, hv1_eq, hv2_zero, pow_succ'],
      show digitPair 0 S = (1, 1) by simp [digitPair, hS1_eq, hS2_eq, pow_succ']; omega,
      show transferDelta .k0 (0, 0) (1, 1) = .k1 by decide,
      automatonRunSteps_shift, automatonRunSteps_k1]
  simp [automatonCompute, hrun, isAcceptState,
    binaryKernel_of_not_le (v := v) (z := S) (fun hle ↦ by have := hle.1; omega)]

/-- Exact agreement between `algAutomatonWord` and `avoidingRank % 2` (`eq:rank-kernel`). -/
lemma algAutomatonWord_eq_residue {w : List (Fin 2)}
    (hw : IsAvoidingPath (Hm (Fin 2) 2) (wordCounts w) w) (hwH : wordCounts w ∈ Hm (Fin 2) 2) :
    (algAutomatonWord w).1 = avoidingRank (Hm (Fin 2) 2) w % 2 := by
  let S : ℕ × ℕ := ((wordCounts w) 0, (wordCounts w) 1)
  have hsum : (((collectBranchesAux ((0, 0), []) w).2.map
      fun v ↦ automatonCompute (Nat.log 2 (max S.1 S.2) + 1) v S).sum) =
        (avoidingRank (Hm (Fin 2) 2) w : ZMod 2) := by
    rw [collectBranchesAux_sum, List.map_nil, List.sum_nil, zero_add, eq_rank_kernel w hwH]
    exact Finset.sum_congr rfl fun t _ ↦ by
      split_ifs with ht <;> [simpa [S] using rem_truncation hw ht; rfl]
  simpa [algAutomatonWord, algAutomatonWordRun, algAutomatonEmit, collectBranchesAux_fst, S,
    ZMod.val_natCast] using congrArg ZMod.val hsum

private lemma algAutomatonFuelAux_spec (ω : ℕ → Fin 2) {t : ℕ}
    (ht : hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ)) (ht1 : 1 ≤ t) :
    ∀ (m fuel k : ℕ), k + m + 1 = t → m + 1 ≤ fuel →
      algAutomatonFuelAux ω fuel k (collectBranchesAux ((0, 0), []) (prefixWord k ω)).1
          (collectBranchesAux ((0, 0), []) (prefixWord k ω)).2 =
        (algAutomatonWord (prefixWord t ω), t + algAutomatonWordSteps (prefixWord t ω))
  | m, fuel, k, hkm, hfuel => by
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    rw [show f + (m + 1) = (f + m) + 1 by omega, algAutomatonFuelAux.eq_2]; dsimp only
    obtain ⟨hs1, hs2⟩ := collectBranchesAux_step ω k; dsimp only at hs1 hs2; rw [← hs1, ← hs2]
    have hspec := (hittingTime_eq_coe_iff (Hm (Fin 2) 2) ω ht1).mp ht
    have hand : (collectBranchesAux ((0, 0), []) (prefixWord (k + 1) ω)).1.1 &&&
        (collectBranchesAux ((0, 0), []) (prefixWord (k + 1) ω)).1.2 ≠ 0 ↔
        walkState (k + 1) ω ∈ Hm (Fin 2) 2 := by
      rw [mem_Hm_fin2_two_iff', collectBranchesAux_fst, zero_add, zero_add, wordCounts_prefixWord]
    cases m with
    | zero =>
      rw [show k + 1 = t by omega] at hand ⊢
      split_ifs with h <;> [rfl; exact absurd (hand.mpr hspec.1) h]
    | succ m' =>
      split_ifs with h <;> [exact absurd (hand.mp h) (hspec.2 (k + 1) (by omega) (by omega));
        exact algAutomatonFuelAux_spec ω ht ht1 m' (f + (m' + 1)) (k + 1) (by omega) (by omega)]

/-- For any `fuel ≥ t` when `hittingTime (Hm (Fin 2) 2) ω = t`, `algAutomatonFuel` halts at `t`
and returns `(algAutomatonWord (prefixWord t ω), t + algAutomatonWordSteps (prefixWord t ω))`. -/
lemma algAutomatonFuel_eq_of_hittingTime_le {ω : ℕ → Fin 2} {t fuel : ℕ}
    (ht : hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ)) (ht1 : 1 ≤ t) (hfuel : t ≤ fuel) :
    algAutomatonFuel fuel ω =
      (algAutomatonWord (prefixWord t ω), t + algAutomatonWordSteps (prefixWord t ω)) := by
  have hp0 : prefixWord 0 ω = [] := by rw [prefixWord_def]; simp
  simpa [algAutomatonFuel, hp0, collectBranchesAux] using
    algAutomatonFuelAux_spec ω ht ht1 (t - 1) fuel 0 (by omega) (by omega)

/-- Exact pathwise agreement between `algAutomatonOutcome` and `residueOutcome 2`. -/
theorem algAutomatonOutcome_eq_residueOutcome (ω : ℕ → Fin 2) :
    algAutomatonOutcome ω = residueOutcome 2 (by omega) ω := by
  classical ext; rw [algAutomatonOutcome_def, residueOutcome_def]
  by_cases htop : hittingTime (Hm (Fin 2) 2) ω = ⊤
  · simp [htop]
  simp only [htop, ↓reduceDIte]
  set t := (hittingTime (Hm (Fin 2) 2) ω).untop htop
  have ht_eq : hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ) := (WithTop.coe_untop _ htop).symm
  have ht1 : 1 ≤ t := WithTop.coe_le_coe.mp ((WithTop.coe_untop _ htop) ▸ one_le_hittingTime _ ω)
  obtain ⟨_, _⟩ := avoidingPath_of_hittingTime_coe (m := 2) le_rfl ht_eq ht1
  rw [algAutomatonFuel_eq_of_hittingTime_le ht_eq ht1 le_rfl]
  exact algAutomatonWord_eq_residue (by rwa [wordCounts_prefixWord])
    (by rwa [wordCounts_prefixWord])

/-- Binary transfer-automaton fair bit extraction (`cor:P1-binary`, `alg:automaton`,
`prop:per-step` comparison). -/
theorem cor_P1_binary :
    (∀ ω : ℕ → Fin 2, algAutomatonOutcome ω = residueOutcome 2 (by omega) ω) ∧
    (∀ j : Fin 2,
      MeasurableSet[(isStoppingTime_hittingTime (I := Fin 2) (Hm (Fin 2) 2)).measurableSpace]
        {ω | algAutomatonOutcome ω = j}) ∧
    (∀ π : PMF (Fin 2), IsNonDegenerate π → ∀ j : Fin 2,
      sourceMeasure π {ω | algAutomatonOutcome ω = j} = (2 : ℝ≥0∞)⁻¹) ∧
    (∀ (ω : ℕ → Fin 2) {t : ℕ}, hittingTime (Hm (Fin 2) 2) ω = (t : WithTop ℕ) → 1 ≤ t →
      let B := algBranchPoints (prefixWord t ω)
      let D := Nat.log 2 (max (walkState t ω 0) (walkState t ω 1))
      B.length ≤ t ∧ D + 1 ≤ Nat.log 2 t + 1 ∧
      (algAutomatonFuel t ω).2 = t + B.length * (D + 1) ∧
      (algAutomatonFuel t ω).2 ≤ t + t * (Nat.log 2 t + 1)) ∧
    (∀ x : Fin 2 →₀ ℕ,
      Nat.card {v : Fin 2 →₀ ℕ // v ≤ x} = (x 0 + 1) * (x 1 + 1) ∧
      4 * Nat.card {v : Fin 2 →₀ ℕ // v ≤ x} ≤ (monWeight x + 2) ^ 2) ∧
    (∀ k : ℕ, Nat.card {v : Fin 2 →₀ ℕ // v ≤ fin2Vec k k} = (k + 1) ^ 2) := by
  have hres := lem_residue (I := Fin 2) (m := 2) (by omega)
  have hsets : ∀ j : Fin 2, {ω : ℕ → Fin 2 | algAutomatonOutcome ω = j} =
      {ω : ℕ → Fin 2 | residueOutcome 2 (by omega) ω = j} := fun j ↦
    Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, algAutomatonOutcome_eq_residueOutcome]
  have hcard : ∀ y : Fin 2 →₀ ℕ, Nat.card {v : Fin 2 →₀ ℕ // v ≤ y} = (y 0 + 1) * (y 1 + 1) :=
    fun y ↦ by rw [card_box_eq, Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi], Fin.prod_univ_two]
  refine ⟨algAutomatonOutcome_eq_residueOutcome, fun j ↦ (hsets j) ▸ hres.1 j,
    fun π hπ j ↦ (hsets j) ▸ hres.2 π hπ j, fun ω t ht ht1 ↦ ?_, fun x ↦ ?_, fun k ↦ ?_⟩
  · have hB : (algBranchPoints (prefixWord t ω)).length ≤ t := by
      simpa [algBranchPoints] using collectBranchesAux_length (0, 0) [] (prefixWord t ω)
    have hwt := monWeight_walkState t ω
    rw [eq_fin2Vec (walkState t ω), monWeight_fin2Vec] at hwt
    have hD : Nat.log 2 (max (walkState t ω 0) (walkState t ω 1)) + 1 ≤ Nat.log 2 t + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hs : (algAutomatonFuel t ω).2 = t + (algBranchPoints (prefixWord t ω)).length *
        (Nat.log 2 (max (walkState t ω 0) (walkState t ω 1)) + 1) := by
      rw [algAutomatonFuel_eq_of_hittingTime_le ht ht1 le_rfl]
      simp [algAutomatonWordSteps, algAutomatonWordRun, algAutomatonEmit, algBranchPoints,
        collectBranchesAux_fst, wordCounts_prefixWord]
    exact ⟨hB, hD, hs, hs ▸ Nat.add_le_add_left (Nat.mul_le_mul hB hD) t⟩
  · have hwt : monWeight x = x 0 + x 1 := by conv_lhs => rw [eq_fin2Vec x, monWeight_fin2Vec]
    refine ⟨hcard x, ?_⟩; rw [hcard x, hwt]; zify; nlinarith [sq_nonneg ((x 0 : ℤ) - x 1)]
  · simp [hcard, sq]

end AlgorithmicConsequences

end Papers.arxiv_2608_20234
