module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.Entropy
public import Papers.arxiv_2610_34273.SpectralProfile

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3: Shifted Tripling of the Symmetric Spectral Profile

This module formalizes Definition 4.6 (`def:middle-polynomial-block`), Lemma 4.7
(`lem:tripling-degeneration`), and Lemma 4.8 (`lem:tripling`) of Huanyi Zhou, *Asymptotic Rank of
Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

local instance instFactTwoOfThreeTripling {n : ℕ} [Fact (3 ≤ n)] : Fact (2 ≤ n) :=
  ⟨by have : 3 ≤ n := Fact.out; omega⟩

private theorem polyMulArray_entry_eq (F : Type*) [CommSemiring F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j)
    (idx : ∀ d : Fin n, Fin ((polyMulArray F a ha).dims d)) :
    (polyMulArray F a ha).entry idx =
      let hn2 : 2 ≤ n := Fact.out
      if (idx ⟨n - 1, by omega⟩).1 = ∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1
      then 1 else 0 := rfl

private def alignedSectorIdx {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d))
    (h : Fin M)
    (hsec :
      let hk2 : 2 ≤ k := Fact.out
      let u : Fin k := ⟨k - 2, by omega⟩
      let v : Fin k := ⟨k - 1, by omega⟩
      PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims u) h ≤ (idx u).1 ∧
      (idx u).1 < PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims u) h + (A h).dims u ∧
      PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims v) h ≤ (idx v).1 ∧
      (idx v).1 < PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims v) h + (A h).dims v)
    (d : Fin k) : Fin ((A h).dims d) :=
  let hk2 : 2 ≤ k := Fact.out
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  let locIdx : ∀ d' : Fin k,
      Fin (if d' = u then (A h).dims u else if d' = v then (A h).dims v else shared d') :=
    fun d' ↦
      if hdu : d' = u then
        Fin.cast (ifPos hdu).symm
          ⟨(idx u).1 - PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims u) h,
            Nat.sub_lt_left_of_lt_add hsec.1 hsec.2.1⟩
      else if hdv : d' = v then
        Fin.cast ((ifNeg hdu).trans (ifPos hdv)).symm
          ⟨(idx v).1 - PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims v) h,
            Nat.sub_lt_left_of_lt_add hsec.2.2.1 hsec.2.2.2⟩
      else
        Fin.cast (by
          have hlt : d'.1 < k - 2 := by
            have := d'.2
            have h1 : d'.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
            have h2 : d'.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
            omega
          exact (alignedPartialSum_dims_shared hM shared hshared A halign hlt).trans
            ((ifNeg hdu).trans (ifNeg hdv)).symm) (idx d')
  Fin.cast (by
    split_ifs with hdu hdv
    · subst hdu; rfl
    · subst hdv; rfl
    · have hlt : d.1 < k - 2 := by
        have := d.2
        have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
        have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
        omega
      exact (halign h d hlt).symm) (locIdx d)

private theorem alignedSectorIdx_u {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d))
    (h : Fin M) (hsec) :
    (alignedSectorIdx hM shared hshared A halign idx h hsec
        ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩).1 =
      (idx ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩).1 -
        PaperLib.TensorArray.sectorOffset
          (fun r ↦ (A r).dims ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩) h := by
  dsimp only [alignedSectorIdx]
  rw [Fin.val_cast, difPos rfl, Fin.val_cast]

private theorem alignedSectorIdx_v {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d))
    (h : Fin M) (hsec) :
    (alignedSectorIdx hM shared hshared A halign idx h hsec
        ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩).1 =
      (idx ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩).1 -
        PaperLib.TensorArray.sectorOffset
          (fun r ↦ (A r).dims ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩) h := by
  have hk2 : 2 ≤ k := Fact.out
  have hv_ne_u : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ :=
    fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega
  dsimp only [alignedSectorIdx]
  rw [Fin.val_cast, difNeg hv_ne_u, difPos rfl, Fin.val_cast]

private theorem alignedSectorIdx_shared_sum {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d))
    (h : Fin M) (hsec) :
    (∑ j : Fin (k - 2),
        (alignedSectorIdx hM shared hshared A halign idx h hsec
          ⟨j.1, by have : 2 ≤ k := Fact.out; omega⟩).1) =
      ∑ j : Fin (k - 2), (idx ⟨j.1, by have : 2 ≤ k := Fact.out; omega⟩).1 := by
  have hk2 : 2 ≤ k := Fact.out
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdu : (⟨j.1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ :=
    fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega
  have hdv : (⟨j.1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ :=
    fun heq ↦ by have := congrArg Fin.val heq; dsimp only at this; omega
  dsimp only [alignedSectorIdx]
  rw [Fin.val_cast, difNeg hdu, difNeg hdv, Fin.val_cast]

private theorem alignedPartialSum_entry_eq {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d)) :
    let hk2 : 2 ≤ k := Fact.out
    let u : Fin k := ⟨k - 2, by omega⟩
    let v : Fin k := ⟨k - 1, by omega⟩
    (alignedPartialSum hM shared hshared A halign).entry idx =
      ∑ h : Fin M,
        if hsec :
            PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims u) h ≤ (idx u).1 ∧
            (idx u).1 < PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims u) h +
              (A h).dims u ∧
            PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims v) h ≤ (idx v).1 ∧
            (idx v).1 < PaperLib.TensorArray.sectorOffset (fun r ↦ (A r).dims v) h +
              (A h).dims v then
          (A h).entry (alignedSectorIdx hM shared hshared A halign idx h hsec)
        else 0 := rfl

/-! ### Section 4.3: Shifted Tripling (`def:middle-polynomial-block` – `lem:tripling`) -/

/-- **Definition 4.6 (`def:middle-polynomial-block`)**: the aligned middle polynomial block
`B_n(a_1, ..., a_{n-2}, h)` in dimensions `(a_1, ..., a_{n-2}, h + S, h)` where
`S = ∑_{j < n - 2} (a_j - 1)`. -/
@[expose] def middlePolyBlock (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h) :
    TensorArray n F where
  dims d :=
    if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩
    else if d.1 = n - 2 then h + ∑ j : Fin (n - 2), (a_sh j - 1)
    else h
  dims_pos d := by
    split_ifs with hd
    · exact ha_sh ⟨d.1, hd⟩
    · omega
    · exact hh
  entry idx :=
    let hn3 : 3 ≤ n := Fact.out
    let S := ∑ j : Fin (n - 2), (a_sh j - 1)
    if (idx ⟨n - 2, by omega⟩).1 + (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) =
        S + (idx ⟨n - 1, by omega⟩).1 then 1 else 0

private theorem middlePolyBlock_entry (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h)
    (idx : ∀ d : Fin n, Fin ((middlePolyBlock F a_sh ha_sh h hh).dims d)) :
    (middlePolyBlock F a_sh ha_sh h hh).entry idx =
      let hn3 : 3 ≤ n := Fact.out
      if (idx ⟨n - 2, by omega⟩).1 + (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) =
          (∑ j : Fin (n - 2), (a_sh j - 1)) + (idx ⟨n - 1, by omega⟩).1 then 1 else 0 := rfl

theorem middlePolyBlock_isNonzero (F : Type*) [CommSemiring F] [Nontrivial F]
    {n : ℕ} [Fact (3 ≤ n)] (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j)
    {h : ℕ} (hh : 0 < h) :
    (middlePolyBlock F a_sh ha_sh h hh).IsNonzero := by
  have hn3 : 3 ≤ n := Fact.out
  set S := ∑ j : Fin (n - 2), (a_sh j - 1)
  rw [PaperLib.TensorArray.isNonzero_iff]
  let idx₀ : ∀ d : Fin n, Fin ((middlePolyBlock F a_sh ha_sh h hh).dims d) := fun d ↦
    if hd : d.1 < n - 2 then ⟨0, by simp [middlePolyBlock, hd, ha_sh ⟨d.1, hd⟩]⟩
    else if hd2 : d.1 = n - 2 then ⟨S, by simp [middlePolyBlock, hd2]; omega⟩
    else ⟨0, by simp [middlePolyBlock, hd, hd2, hh]⟩
  refine ⟨idx₀, ?_⟩
  rw [middlePolyBlock_entry]
  dsimp only
  have hu0 : (idx₀ ⟨n - 2, by omega⟩).1 = S := by
    have h1 : ¬ (n - 2) < n - 2 := lt_irrefl _
    dsimp [idx₀]; rw [difNeg h1, difPos rfl]
  have hv0 : (idx₀ ⟨n - 1, by omega⟩).1 = 0 := by
    have h2 : ¬ (n - 1) < n - 2 := by omega
    have h3 : n - 1 ≠ n - 2 := by omega
    dsimp [idx₀]; rw [difNeg h2, difNeg h3]
  have hsh0 : ∑ j : Fin (n - 2), (idx₀ ⟨j.1, by omega⟩).1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by dsimp [idx₀]; rw [difPos j.2]
  rw [hu0, hv0, hsh0, add_zero, ifPos rfl]
  exact one_ne_zero

private def triplingExtendLast {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (x : ℕ) (j : Fin (n - 1)) : ℕ :=
  if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x

private theorem triplingExtendLast_pos {n : ℕ} {a_sh : Fin (n - 2) → ℕ}
    (ha_sh : ∀ j, 0 < a_sh j) {x : ℕ} (hx : 0 < x) (j : Fin (n - 1)) :
    0 < triplingExtendLast a_sh x j := by
  dsimp [triplingExtendLast]
  split_ifs with hj
  · exact ha_sh ⟨j.1, hj⟩
  · exact hx

private theorem polyMulOutDim_triplingExtendLast {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) {x : ℕ} (hx : 0 < x) :
    polyMulOutDim (triplingExtendLast a_sh x) = (∑ j : Fin (n - 2), (a_sh j - 1)) + x := by
  have hn3 : 3 ≤ n := Fact.out
  rw [polyMulOutDim_eq]
  dsimp [triplingExtendLast]
  have hn1 : (n - 2) + 1 = n - 1 := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
  rw [← e.sum_comp, Fin.sum_univ_castSucc]
  have h1 : ∑ j : Fin (n - 2),
      ((if hj : (e j.castSucc).1 < n - 2 then a_sh ⟨(e j.castSucc).1, hj⟩ else x) - 1) =
      ∑ j : Fin (n - 2), (a_sh j - 1) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [e, j.2]
  have h2 : (if hj : (e (Fin.last (n - 2))).1 < n - 2 then
      a_sh ⟨(e (Fin.last (n - 2))).1, hj⟩ else x) - 1 = x - 1 := by simp [e]
  rw [h1, h2]; omega

private theorem sum_in_triplingExtendLast (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {x : ℕ} (hx : 0 < x)
    (bidx : ∀ d : Fin n,
      Fin ((polyMulArray F (triplingExtendLast a_sh x) (triplingExtendLast_pos ha_sh hx)).dims d)) :
    (∑ j : Fin (n - 1), (bidx ⟨j.1, by have : 3 ≤ n := Fact.out; omega⟩).1) =
      (bidx ⟨n - 2, by have : 3 ≤ n := Fact.out; omega⟩).1 +
        ∑ j : Fin (n - 2), (bidx ⟨j.1, by have : 3 ≤ n := Fact.out; omega⟩).1 := by
  have hn3 : 3 ≤ n := Fact.out
  have hn1 : (n - 2) + 1 = n - 1 := by omega
  let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
  rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
  rfl

private def triplingWeight (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h)
    (d : Fin n)
    (x : Fin ((polyMulArray F
      (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
      (triplingExtendLast_pos ha_sh (by omega))).dims d)) : ℤ :=
  let hn3 : 3 ≤ n := Fact.out
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  if d = u then (if h ≤ x.1 ∧ x.1 < 2 * h + S_deg then 1 else 0)
  else if d = v then (if h + S_deg ≤ x.1 ∧ x.1 < 2 * h + S_deg then -1 else 0)
  else 0

private theorem triplingWeight_sum (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h)
    (idx : ∀ d : Fin n, Fin ((polyMulArray F
      (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
      (triplingExtendLast_pos ha_sh (by omega))).dims d)) :
    let hn3 : 3 ≤ n := Fact.out
    let w := triplingWeight F a_sh ha_sh h hh
    ∑ d : Fin n, w d (idx d) =
      w ⟨n - 2, by omega⟩ (idx ⟨n - 2, by omega⟩) +
        w ⟨n - 1, by omega⟩ (idx ⟨n - 1, by omega⟩) := by
  have hn3 : 3 ≤ n := Fact.out
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq ↦ by have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) _
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hrest : ∑ d ∈ (Finset.univ.erase u).erase v,
      triplingWeight F a_sh ha_sh h hh d (idx d) = 0 :=
    Finset.sum_eq_zero fun d hd ↦ by
      have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
      have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
      simp [triplingWeight, u, v, hdu', hdv']
  rw [hrest, add_zero]

private theorem tripling_sh_bound (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h)
    (idx : ∀ d : Fin n, Fin ((polyMulArray F
      (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
      (triplingExtendLast_pos ha_sh (by omega))).dims d)) :
    (∑ j : Fin (n - 2), (idx ⟨j.1, by have : 3 ≤ n := Fact.out; omega⟩).1) ≤
      ∑ j : Fin (n - 2), (a_sh j - 1) := by
  have hn3 : 3 ≤ n := Fact.out
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj1 : j.1 < n - 1 := by omega
  have hdim_j : (polyMulArray F
      (triplingExtendLast a_sh (3 * h + ∑ i : Fin (n - 2), (a_sh i - 1)))
      (triplingExtendLast_pos ha_sh (by omega))).dims ⟨j.1, by omega⟩ = a_sh j := by
    simp [triplingExtendLast, hj1, j.2]
  have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hdim_j
  omega

private theorem tripling_weight_degeneratesTo (F : Type*) [Field F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let srcArr := polyMulArray F (triplingExtendLast a_sh (3 * h + S_deg))
      (triplingExtendLast_pos ha_sh (by omega))
    let w := triplingWeight F a_sh ha_sh h hh
    (PaperLib.TensorSemiring.ofArray
      (TensorArray.mk srcArr.dims srcArr.dims_pos
        fun idx ↦ if ∑ d : Fin n, w d (idx d) = 0 then srcArr.entry idx else 0)).DegeneratesTo
      (PaperLib.TensorSemiring.ofArray srcArr) := by
  have hn3 : 3 ≤ n := Fact.out
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  set srcArr := polyMulArray F (triplingExtendLast a_sh (3 * h + S_deg))
    (triplingExtendLast_pos ha_sh (by omega))
  let w := triplingWeight F a_sh ha_sh h hh
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq ↦ by have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  refine PaperLib.TensorSemiring.degeneratesTo_of_weights srcArr w 0 ?_
  intro idx hnz
  have hsw := triplingWeight_sum F a_sh ha_sh h hh idx
  dsimp only at hsw
  rw [hsw]
  rw [polyMulArray_entry_eq] at hnz
  dsimp only at hnz
  have hv_eq : (idx v).1 = (idx u).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
    rw [← sum_in_triplingExtendLast F a_sh ha_sh (by omega) idx]
    by_contra hne; rw [ifNeg hne] at hnz; exact hnz rfl
  have ht_le : (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ≤ S_deg :=
    tripling_sh_bound F a_sh ha_sh h hh idx
  have hwu : w u (idx u) = if h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg then 1 else 0 := ifPos rfl
  have hwv : w v (idx v) =
      if h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg then -1 else 0 :=
    (ifNeg huv.symm).trans (ifPos rfl)
  change (0 : ℤ) ≤ w u (idx u) + w v (idx v)
  rw [hwu, hwv]
  by_cases hv_mid : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
  · have hu_mid : h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg := ⟨by omega, by omega⟩
    rw [ifPos hu_mid, ifPos hv_mid]; omega
  · rw [ifNeg hv_mid]; split_ifs <;> omega

private def triplingShared {n : ℕ} (a_sh : Fin (n - 2) → ℕ) (d : Fin n) : ℕ :=
  if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩ else 1

private theorem triplingShared_pos {n : ℕ} {a_sh : Fin (n - 2) → ℕ}
    (ha_sh : ∀ j, 0 < a_sh j) (d : Fin n) :
    0 < triplingShared a_sh d := by
  dsimp [triplingShared]
  split_ifs with hd
  · exact ha_sh ⟨d.1, hd⟩
  · exact Nat.one_pos

private def triplingBlocks (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h) :
    Fin 3 → TensorArray n F :=
  ![polyMulArray F (triplingExtendLast a_sh h) (triplingExtendLast_pos ha_sh hh),
    middlePolyBlock F a_sh ha_sh h hh,
    polyMulArray F (triplingExtendLast a_sh h) (triplingExtendLast_pos ha_sh hh)]

private theorem triplingBlocks_align (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h)
    (r : Fin 3) (d : Fin n) (hd : d.1 < n - 2) :
    (triplingBlocks F a_sh ha_sh h hh r).dims d = triplingShared a_sh d := by
  have hn3 : 3 ≤ n := Fact.out
  have hd1 : d.1 < n - 1 := by omega
  fin_cases r <;> simp [triplingBlocks, middlePolyBlock,
    triplingExtendLast, triplingShared, hd, hd1]

private theorem tripling_dims_eq (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h) :
    (polyMulArray F (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
      (triplingExtendLast_pos ha_sh (by omega))).dims =
    (alignedPartialSum (by decide : 0 < 3) (triplingShared a_sh) (triplingShared_pos ha_sh)
      (triplingBlocks F a_sh ha_sh h hh) (triplingBlocks_align F a_sh ha_sh h hh)).dims := by
  have hn3 : 3 ≤ n := Fact.out
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  funext d
  by_cases hdu : d = u
  · subst hdu
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    rw [alignedPartialSum_dims_u (by decide : 0 < 3), Fin.sum_univ_three]
    simp [triplingBlocks, middlePolyBlock, triplingExtendLast, hu1, u]
    omega
  · by_cases hdv : d = v
    · subst hdv
      have hv2 : ¬ (n - 1) < n - 2 := by omega
      have hvu : n - 1 ≠ n - 2 := by omega
      rw [alignedPartialSum_dims_v (by decide : 0 < 3), Fin.sum_univ_three]
      simp [triplingBlocks, middlePolyBlock,
        polyMulOutDim_triplingExtendLast a_sh
          (by omega : 0 < 3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)),
        polyMulOutDim_triplingExtendLast a_sh hh, v, hv2, hvu]
      omega
    · have hlt2 : d.1 < n - 2 := by
        have := d.2
        have h1 : d.1 ≠ n - 2 := fun h' ↦ hdu (Fin.ext h')
        have h2 : d.1 ≠ n - 1 := fun h' ↦ hdv (Fin.ext h')
        omega
      have hlt1 : d.1 < n - 1 := by omega
      rw [alignedPartialSum_dims_shared (by decide : 0 < 3) _ _ _ _ hlt2]
      simp [triplingExtendLast, triplingShared, hlt1, hlt2]

private theorem tripling_offsets (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h) :
    let hn3 : 3 ≤ n := Fact.out
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let blocks := triplingBlocks F a_sh ha_sh h hh
    (blocks 0).dims u = h ∧
    (blocks 1).dims u = h + S_deg ∧
    (blocks 2).dims u = h ∧
    (blocks 0).dims v = h + S_deg ∧
    (blocks 1).dims v = h ∧
    (blocks 2).dims v = h + S_deg ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 0 = 0 ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 1 = h ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 2 = 2 * h + S_deg ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 0 = 0 ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 1 = h + S_deg ∧
    PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 2 = 2 * h + S_deg := by
  have hn3 : 3 ≤ n := Fact.out
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  let blocks := triplingBlocks F a_sh ha_sh h hh
  dsimp only
  have hbu0 : (blocks 0).dims u = h := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    simp [blocks, triplingBlocks, triplingExtendLast, hu1, u]
  have hbu1 : (blocks 1).dims u = h + S_deg := by
    simp [blocks, triplingBlocks, middlePolyBlock, u, S_deg]
  have hbv0 : (blocks 0).dims v = h + S_deg := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    simp [blocks, triplingBlocks, hv1, polyMulOutDim_triplingExtendLast a_sh hh,
      S_deg, add_comm]
  have hbv1 : (blocks 1).dims v = h := by
    have hv2 : ¬ v.1 < n - 2 := by dsimp [v]; omega
    have hvu : v.1 ≠ n - 2 := by dsimp [v]; omega
    simp [blocks, triplingBlocks, middlePolyBlock, hv2, hvu]
  have hou1 : PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 1 = h := by
    simpa [hbu0] using PaperLib.TensorArray.sectorOffset_add_one
      (fun r ↦ (blocks r).dims u) (0 : Fin 3) (by decide)
  have hou2 : PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 2 = 2 * h + S_deg := by
    have h2 := PaperLib.TensorArray.sectorOffset_add_one
      (fun r ↦ (blocks r).dims u) (1 : Fin 3) (by decide)
    change PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims u) 2 = _ at h2
    rw [h2, hou1, hbu1]; omega
  have hov1 : PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 1 = h + S_deg := by
    simpa [hbv0] using PaperLib.TensorArray.sectorOffset_add_one
      (fun r ↦ (blocks r).dims v) (0 : Fin 3) (by decide)
  have hov2 : PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 2 = 2 * h + S_deg := by
    have h2 := PaperLib.TensorArray.sectorOffset_add_one
      (fun r ↦ (blocks r).dims v) (1 : Fin 3) (by decide)
    change PaperLib.TensorArray.sectorOffset (fun r ↦ (blocks r).dims v) 2 = _ at h2
    rw [h2, hov1, hbv1]; omega
  exact ⟨hbu0, hbu1, hbu0, hbv0, hbv1, hbv0,
    PaperLib.TensorArray.sectorOffset_zero _, hou1, hou2,
    PaperLib.TensorArray.sectorOffset_zero _, hov1, hov2⟩

private theorem tripling_block_entries (F : Type*) [CommSemiring F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) (h : ℕ) (hh : 0 < h) :
    let hn3 : 3 ≤ n := Fact.out
    let u : Fin n := ⟨n - 2, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let blocks := triplingBlocks F a_sh ha_sh h hh
    (∀ bidx : ∀ d : Fin n, Fin ((blocks 0).dims d),
      (blocks 0).entry bidx =
        if (bidx v).1 = (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1
        then 1 else 0) ∧
    (∀ bidx : ∀ d : Fin n, Fin ((blocks 1).dims d),
      (blocks 1).entry bidx =
        if (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1 = S_deg + (bidx v).1
        then 1 else 0) ∧
    (∀ bidx : ∀ d : Fin n, Fin ((blocks 2).dims d),
      (blocks 2).entry bidx =
        if (bidx v).1 = (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1
        then 1 else 0) := by
  have hn3 : 3 ≤ n := Fact.out
  dsimp only
  refine ⟨fun bidx ↦ ?_, fun bidx ↦ ?_, fun bidx ↦ ?_⟩
  · let p0 : ∀ d : Fin n,
        Fin ((polyMulArray F (triplingExtendLast a_sh h)
          (triplingExtendLast_pos ha_sh hh)).dims d) := fun d ↦ Fin.cast rfl (bidx d)
    change (polyMulArray F (triplingExtendLast a_sh h)
      (triplingExtendLast_pos ha_sh hh)).entry p0 = _
    rw [polyMulArray_entry_eq]; dsimp only
    rw [sum_in_triplingExtendLast F a_sh ha_sh hh p0]; rfl
  · let p1 : ∀ d : Fin n, Fin ((middlePolyBlock F a_sh ha_sh h hh).dims d) :=
      fun d ↦ Fin.cast rfl (bidx d)
    change (middlePolyBlock F a_sh ha_sh h hh).entry p1 = _
    rw [middlePolyBlock_entry]; rfl
  · let p2 : ∀ d : Fin n,
        Fin ((polyMulArray F (triplingExtendLast a_sh h)
          (triplingExtendLast_pos ha_sh hh)).dims d) := fun d ↦ Fin.cast rfl (bidx d)
    change (polyMulArray F (triplingExtendLast a_sh h)
      (triplingExtendLast_pos ha_sh hh)).entry p2 = _
    rw [polyMulArray_entry_eq]; dsimp only
    rw [sum_in_triplingExtendLast F a_sh ha_sh hh p2]; rfl

private theorem nat_mid_eq_iff {iu iv sh h S : ℕ} (hu : h ≤ iu) (hv : h + S ≤ iv) :
    (iu - h + sh = S + (iv - (h + S))) ↔ (iv = iu + sh) := by omega

private theorem nat_last_eq_iff {iu iv sh c : ℕ} (hu : c ≤ iu) (hv : c ≤ iv) :
    (iv - c = iu - c + sh) ↔ (iv = iu + sh) := by omega

private theorem tripling_degeneratesTo (F : Type*) [Field F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    DegeneratesTo
      (ofArray (alignedPartialSum (by decide : 0 < 3) (triplingShared a_sh)
        (triplingShared_pos ha_sh) (triplingBlocks F a_sh ha_sh h hh)
        (triplingBlocks_align F a_sh ha_sh h hh)))
      (polyMulTensor F (triplingExtendLast a_sh (3 * h + ∑ j : Fin (n - 2), (a_sh j - 1)))
        (triplingExtendLast_pos ha_sh (by omega))) := by
  have hn3 : 3 ≤ n := Fact.out
  set u : Fin n := ⟨n - 2, by omega⟩
  set v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := fun heq ↦ by have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  set blocks := triplingBlocks F a_sh ha_sh h hh
  set srcArr := polyMulArray F (triplingExtendLast a_sh (3 * h + S_deg))
    (triplingExtendLast_pos ha_sh (by omega))
  set tgtArr := alignedPartialSum (by decide : 0 < 3) (triplingShared a_sh)
    (triplingShared_pos ha_sh) blocks (triplingBlocks_align F a_sh ha_sh h hh)
  let w := triplingWeight F a_sh ha_sh h hh
  have hdims_eq : srcArr.dims = tgtArr.dims := tripling_dims_eq F a_sh ha_sh h hh
  obtain ⟨hbu0, hbu1, hbu2, hbv0, hbv1, hbv2,
    hoff_u0, hoff_u1, hoff_u2, hoff_v0, hoff_v1, hoff_v2⟩ :=
    tripling_offsets F a_sh ha_sh h hh
  obtain ⟨hblk0_entry, hblk1_entry, hblk2_entry⟩ := tripling_block_entries F a_sh ha_sh h hh
  have hkept_perm : (TensorArray.mk srcArr.dims srcArr.dims_pos
      fun idx ↦ if ∑ d : Fin n, w d (idx d) = 0 then srcArr.entry idx else 0).CoordPermEquiv
      tgtArr := by
    refine ⟨fun d ↦ finCongr (congrFun hdims_eq.symm d), fun idx ↦ ?_⟩
    set sidx : ∀ d : Fin n, Fin (srcArr.dims d) :=
      fun d ↦ Fin.cast (congrFun hdims_eq.symm d) (idx d)
    change tgtArr.entry idx = (if ∑ d : Fin n, w d (sidx d) = 0 then srcArr.entry sidx else 0)
    have htgt_e := alignedPartialSum_entry_eq (by decide : 0 < 3) (triplingShared a_sh)
      (triplingShared_pos ha_sh) blocks (triplingBlocks_align F a_sh ha_sh h hh) idx
    dsimp only at htgt_e
    rw [htgt_e, Fin.sum_univ_three]
    clear htgt_e
    let secCond (r : Fin 3) : Prop :=
      PaperLib.TensorArray.sectorOffset (fun k ↦ (blocks k).dims u) r ≤ (idx u).1 ∧
      (idx u).1 < PaperLib.TensorArray.sectorOffset (fun k ↦ (blocks k).dims u) r +
        (blocks r).dims u ∧
      PaperLib.TensorArray.sectorOffset (fun k ↦ (blocks k).dims v) r ≤ (idx v).1 ∧
      (idx v).1 < PaperLib.TensorArray.sectorOffset (fun k ↦ (blocks k).dims v) r +
        (blocks r).dims v
    have hsec0_iff : secCond 0 ↔ (idx u).1 < h ∧ (idx v).1 < h + S_deg := by
      dsimp only [secCond]; rw [hoff_u0, hoff_v0, hbu0, hbv0]; omega
    have hsec1_iff : secCond 1 ↔
        (h ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg) ∧
        (h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg) := by
      dsimp only [secCond]; rw [hoff_u1, hoff_v1, hbu1, hbv1]; omega
    have hsec2_iff : secCond 2 ↔
        (2 * h + S_deg ≤ (idx u).1 ∧ (idx u).1 < 2 * h + S_deg + h) ∧
        (2 * h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg + (h + S_deg)) := by
      dsimp only [secCond]; rw [hoff_u2, hoff_v2, hbu2, hbv2]; omega
    have hsrc_entry : srcArr.entry sidx =
        if (sidx v).1 =
          (sidx u).1 + ∑ j : Fin (n - 2), (sidx ⟨j.1, by omega⟩).1 then 1 else 0 := by
      let ps : ∀ d : Fin n,
          Fin ((polyMulArray F (triplingExtendLast a_sh (3 * h + S_deg))
            (triplingExtendLast_pos ha_sh (by omega))).dims d) :=
        fun d ↦ Fin.cast rfl (sidx d)
      change (polyMulArray F (triplingExtendLast a_sh (3 * h + S_deg))
        (triplingExtendLast_pos ha_sh (by omega))).entry ps = _
      rw [polyMulArray_entry_eq]
      dsimp only
      rw [sum_in_triplingExtendLast F a_sh ha_sh (by omega) ps]
      rfl
    have hsw := triplingWeight_sum F a_sh ha_sh h hh sidx
    dsimp only at hsw
    have hw_u_eq :
        triplingWeight F a_sh ha_sh h hh ⟨n - 2, by omega⟩ (sidx ⟨n - 2, by omega⟩) =
          if h ≤ (sidx u).1 ∧ (sidx u).1 < 2 * h + S_deg then 1 else 0 :=
      ifPos rfl
    have hw_v_eq :
        triplingWeight F a_sh ha_sh h hh ⟨n - 1, by omega⟩ (sidx ⟨n - 1, by omega⟩) =
          if h + S_deg ≤ (sidx v).1 ∧ (sidx v).1 < 2 * h + S_deg then -1 else 0 :=
      (ifNeg huv.symm).trans (ifPos rfl)
    rw [hsw, hw_u_eq, hw_v_eq]
    clear hsw hw_u_eq hw_v_eq
    have hsu_val : (sidx u).1 = (idx u).1 := rfl
    have hsv_val : (sidx v).1 = (idx v).1 := rfl
    have hs_sh : (∑ j : Fin (n - 2), (sidx ⟨j.1, by omega⟩).1) =
        ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := rfl
    have ht_idx : (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ≤ S_deg :=
      hs_sh ▸ tripling_sh_bound F a_sh ha_sh h hh sidx
    by_cases hu0 : (idx u).1 < h
    · have hnot_s1 : ¬ secCond 1 := fun h' ↦ not_le.mpr hu0 (hsec1_iff.mp h').1.1
      have hnot_s2 : ¬ secCond 2 := fun h' ↦ by
        have := (hsec2_iff.mp h').1.1; omega
      have hnot_wm : ¬ (h ≤ (sidx u).1 ∧ (sidx u).1 < 2 * h + S_deg) :=
        fun h' ↦ not_le.mpr hu0 (hsu_val ▸ h'.1)
      rw [difNeg hnot_s1, difNeg hnot_s2, add_zero, add_zero, ifNeg hnot_wm]
      by_cases hv0 : (idx v).1 < h + S_deg
      · have hnot_wv : ¬ (h + S_deg ≤ (sidx v).1 ∧ (sidx v).1 < 2 * h + S_deg) :=
          fun h' ↦ not_le.mpr hv0 (hsv_val ▸ h'.1)
        rw [difPos (hsec0_iff.mpr ⟨hu0, hv0⟩), ifNeg hnot_wv, add_zero, ifPos rfl,
          hblk0_entry, hsrc_entry,
          alignedSectorIdx_v, alignedSectorIdx_u, alignedSectorIdx_shared_sum,
          hoff_v0, hoff_u0, Nat.sub_zero, Nat.sub_zero, hsu_val, hsv_val, hs_sh]
      · have hnot_s0 : ¬ secCond 0 := fun h' ↦ hv0 (hsec0_iff.mp h').2
        rw [difNeg hnot_s0]
        have hent0 : srcArr.entry sidx = 0 := by
          rw [hsrc_entry, ifNeg]
          rw [hsu_val, hsv_val, hs_sh]
          intro heq
          exact hv0 (by omega)
        rw [hent0, ite_self]
    · have hge_h : h ≤ (idx u).1 := not_lt.mp hu0
      by_cases hu1 : (idx u).1 < 2 * h + S_deg
      · have hnot_s0 : ¬ secCond 0 := fun h' ↦ hu0 (hsec0_iff.mp h').1
        have hnot_s2 : ¬ secCond 2 := fun h' ↦ not_le.mpr hu1 (hsec2_iff.mp h').1.1
        have hwm : h ≤ (sidx u).1 ∧ (sidx u).1 < 2 * h + S_deg := by
          rw [hsu_val]; exact ⟨hge_h, hu1⟩
        rw [difNeg hnot_s0, difNeg hnot_s2, zero_add, add_zero, ifPos hwm]
        by_cases hv1 : h + S_deg ≤ (idx v).1 ∧ (idx v).1 < 2 * h + S_deg
        · have hwv : h + S_deg ≤ (sidx v).1 ∧ (sidx v).1 < 2 * h + S_deg := by
            rwa [hsv_val]
          rw [difPos (hsec1_iff.mpr ⟨⟨hge_h, hu1⟩, hv1⟩), ifPos hwv, ifPos (by decide),
            hblk1_entry, hsrc_entry,
            alignedSectorIdx_u, alignedSectorIdx_v, alignedSectorIdx_shared_sum,
            hoff_u1, hoff_v1, hsu_val, hsv_val, hs_sh]
          have hiff := nat_mid_eq_iff (sh := ∑ j' : Fin (n - 2), (idx ⟨j'.1, by omega⟩).1)
            hge_h hv1.1
          by_cases hc : (idx v).1 = (idx u).1 + ∑ j' : Fin (n - 2), (idx ⟨j'.1, by omega⟩).1
          · rw [ifPos (hiff.mpr hc), ifPos hc]
          · rw [ifNeg (mt hiff.mp hc), ifNeg hc]
        · have hnot_wv : ¬ (h + S_deg ≤ (sidx v).1 ∧ (sidx v).1 < 2 * h + S_deg) := by
            rwa [hsv_val]
          have hnot_s1 : ¬ secCond 1 := fun h' ↦ hv1 (hsec1_iff.mp h').2
          rw [difNeg hnot_s1, ifNeg hnot_wv, ifNeg (by decide)]
      · have hge_2h : 2 * h + S_deg ≤ (idx u).1 := not_lt.mp hu1
        have hu2_lt : (idx u).1 < 2 * h + S_deg + h := by
          have htdim : tgtArr.dims u = h + (h + S_deg) + h := by
            rw [show tgtArr.dims u = ∑ r : Fin 3, (blocks r).dims u from
              alignedPartialSum_dims_u (by decide : 0 < 3) _ _ _ _,
              Fin.sum_univ_three, hbu0, hbu1, hbu2]
          have hlt := (idx u).2.trans_eq htdim
          omega
        have hnot_s0 : ¬ secCond 0 := fun h' ↦ hu0 (hsec0_iff.mp h').1
        have hnot_s1 : ¬ secCond 1 := fun h' ↦ hu1 (hsec1_iff.mp h').1.2
        have hnot_wm : ¬ (h ≤ (sidx u).1 ∧ (sidx u).1 < 2 * h + S_deg) :=
          fun h' ↦ hu1 (hsu_val ▸ h'.2)
        rw [difNeg hnot_s0, difNeg hnot_s1, zero_add, zero_add, ifNeg hnot_wm]
        by_cases hv2 : 2 * h + S_deg ≤ (idx v).1
        · have hv2_lt : (idx v).1 < 2 * h + S_deg + (h + S_deg) := by
            have htdim : tgtArr.dims v = (h + S_deg) + h + (h + S_deg) := by
              rw [show tgtArr.dims v = ∑ r : Fin 3, (blocks r).dims v from
                alignedPartialSum_dims_v (by decide : 0 < 3) _ _ _ _,
                Fin.sum_univ_three, hbv0, hbv1, hbv2]
            have hlt := (idx v).2.trans_eq htdim
            omega
          have hnot_wv : ¬ (h + S_deg ≤ (sidx v).1 ∧ (sidx v).1 < 2 * h + S_deg) :=
            fun h' ↦ not_lt.mpr hv2 (hsv_val ▸ h'.2)
          rw [difPos (hsec2_iff.mpr ⟨⟨hge_2h, hu2_lt⟩, ⟨hv2, hv2_lt⟩⟩), ifNeg hnot_wv, add_zero,
            ifPos rfl, hblk2_entry, hsrc_entry,
            alignedSectorIdx_v, alignedSectorIdx_u, alignedSectorIdx_shared_sum,
            hoff_v2, hoff_u2, hsu_val, hsv_val, hs_sh]
          have hiff := nat_last_eq_iff (sh := ∑ j' : Fin (n - 2), (idx ⟨j'.1, by omega⟩).1)
            hge_2h hv2
          by_cases hc : (idx v).1 = (idx u).1 + ∑ j' : Fin (n - 2), (idx ⟨j'.1, by omega⟩).1
          · rw [ifPos (hiff.mpr hc), ifPos hc]
          · rw [ifNeg (mt hiff.mp hc), ifNeg hc]
        · have hnot_s2 : ¬ secCond 2 := fun h' ↦ hv2 (hsec2_iff.mp h').2.1
          rw [difNeg hnot_s2]
          have hent0 : srcArr.entry sidx = 0 := by
            rw [hsrc_entry, ifNeg]
            rw [hsu_val, hsv_val, hs_sh]
            intro heq
            exact hv2 (by omega)
          rw [hent0, ite_self]
  have hdeg_wt := tripling_weight_degeneratesTo F a_sh ha_sh hh
  dsimp only at hdeg_wt
  have hkept_eq := PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv hkept_perm
  rw [polyMulTensor_eq_ofArray]
  rwa [hkept_eq] at hdeg_wt

private theorem middlePolyBlock_isomorphic (F : Type*) [Field F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by have : 3 ≤ n := Fact.out; omega⟩
    let v : Fin n := ⟨n - 1, by have : 3 ≤ n := Fact.out; omega⟩
    TensorIsomorphic (ofArray (middlePolyBlock F a_sh ha_sh h hh))
      (permuteLegs (Equiv.swap u v)
        (polyMulTensor F (triplingExtendLast a_sh h) (triplingExtendLast_pos ha_sh hh))) := by
  have hn3 : 3 ≤ n := Fact.out
  set u : Fin n := ⟨n - 2, by omega⟩
  set v : Fin n := ⟨n - 1, by omega⟩
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  set C_arr := polyMulArray F (triplingExtendLast a_sh h) (triplingExtendLast_pos ha_sh hh)
  set B_arr := middlePolyBlock F a_sh ha_sh h hh
  rw [polyMulTensor_eq_ofArray]
  have hperm : permuteLegs (Equiv.swap u v) (ofArray C_arr) =
      ofArray (C_arr.permuteLegs (Equiv.swap u v)) :=
    PaperLib.TensorSemiring.permuteLegs_ofArray (Equiv.swap u v) C_arr
  change TensorIsomorphic (ofArray B_arr) (permuteLegs (Equiv.swap u v) (ofArray C_arr))
  rw [hperm]
  refine PaperLib.TensorSemiring.Isomorphic.of_array ?_
  refine (PaperLib.TensorArray.CoordPermEquiv.isomorphic ?_).symm
  set revC := C_arr.permuteLegs (Equiv.swap u v)
  have hdims_B_rev : B_arr.dims = revC.dims := by
    funext d
    by_cases hdu : d = u
    · subst hdu
      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
      simp [B_arr, revC, C_arr, middlePolyBlock,
        hv1, u, polyMulOutDim_triplingExtendLast a_sh hh, add_comm]
    · by_cases hdv : d = v
      · subst hdv
        have hu1 : u.1 < n - 1 := by dsimp [u]; omega
        have hv2 : ¬ (n - 1) < n - 2 := by omega
        have hvu : n - 1 ≠ n - 2 := by omega
        simp [B_arr, revC, C_arr, middlePolyBlock,
          triplingExtendLast, hu1, u, v, hv2, hvu]
      · have hlt2 : d.1 < n - 2 := by
          have := d.2
          have h1 : d.1 ≠ n - 2 := fun h' ↦ hdu (Fin.ext h')
          have h2 : d.1 ≠ n - 1 := fun h' ↦ hdv (Fin.ext h')
          omega
        have hlt1 : d.1 < n - 1 := by omega
        simp [B_arr, revC, Equiv.swap_apply_of_ne_of_ne hdu hdv,
          C_arr, middlePolyBlock, triplingExtendLast, hlt1, hlt2]
  let σ_B : ∀ d : Fin n, Fin (revC.dims d) ≃ Fin (B_arr.dims d) := fun d ↦
    (finCongr (congrFun hdims_B_rev.symm d)).trans
      (if d.1 < n - 2 then Fin.revPerm else Equiv.refl _)
  refine ⟨σ_B, fun idx ↦ ?_⟩
  have hc_dim : ∀ d : Fin n,
      revC.dims (Equiv.swap u v d) =
        (polyMulArray F (triplingExtendLast a_sh h)
          (triplingExtendLast_pos ha_sh hh)).dims d := by
    intro d
    change C_arr.dims ((Equiv.swap u v).symm (Equiv.swap u v d)) = C_arr.dims d
    rw [(Equiv.swap u v).symm_apply_apply]
  let cidx : ∀ d : Fin n,
      Fin ((polyMulArray F (triplingExtendLast a_sh h)
        (triplingExtendLast_pos ha_sh hh)).dims d) :=
    fun d ↦ Fin.cast (hc_dim d) (idx (Equiv.swap u v d))
  have hcidx_val : ∀ d : Fin n, (cidx d).1 = (idx (Equiv.swap u v d)).1 := fun _ ↦ rfl
  have hrev_eq : revC.entry idx =
      (polyMulArray F (triplingExtendLast a_sh h) (triplingExtendLast_pos ha_sh hh)).entry cidx :=
    rfl
  have hB_eq : B_arr.entry (fun d ↦ σ_B d (idx d)) =
      (middlePolyBlock F a_sh ha_sh h hh).entry (fun d ↦ σ_B d (idx d)) := rfl
  rw [hrev_eq, hB_eq, polyMulArray_entry_eq, middlePolyBlock_entry]
  dsimp only
  rw [sum_in_triplingExtendLast F a_sh ha_sh hh cidx]
  have hl_v : (cidx ⟨n - 1, by omega⟩).1 = (idx u).1 := by
    rw [hcidx_val]
    change (idx (Equiv.swap u v v)).1 = (idx u).1
    rw [Equiv.swap_apply_right]
  have hl_u : (cidx u).1 = (idx v).1 := by
    rw [hcidx_val, Equiv.swap_apply_left]
  have hl_sh : (∑ j : Fin (n - 2), (cidx ⟨j.1, by omega⟩).1) =
      ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdu' : (⟨j.1, by omega⟩ : Fin n) ≠ u :=
      fun h' ↦ by have := congrArg Fin.val h'; dsimp [u] at this; omega
    have hdv' : (⟨j.1, by omega⟩ : Fin n) ≠ v :=
      fun h' ↦ by have := congrArg Fin.val h'; dsimp [v] at this; omega
    rw [hcidx_val, Equiv.swap_apply_of_ne_of_ne hdu' hdv']
  rw [hl_v, hl_u, hl_sh]
  have hr_u : (σ_B ⟨n - 2, by omega⟩ (idx ⟨n - 2, by omega⟩)).1 = (idx u).1 := by
    dsimp [σ_B, u]; simp
  have hr_v : (σ_B ⟨n - 1, by omega⟩ (idx ⟨n - 1, by omega⟩)).1 = (idx v).1 := by
    have hnot : ¬ (n - 1) < n - 2 := by omega
    dsimp [σ_B, v]; simp [hnot]
  have hr_sh : (∑ j : Fin (n - 2), (σ_B ⟨j.1, by omega⟩ (idx ⟨j.1, by omega⟩)).1) =
      S_deg - ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 := by
    have hterm : ∀ j : Fin (n - 2),
        (σ_B ⟨j.1, by omega⟩ (idx ⟨j.1, by omega⟩)).1 + (idx ⟨j.1, by omega⟩).1 =
          a_sh j - 1 := by
      intro j
      dsimp [σ_B]
      rw [ifPos j.2]
      have hdim_j : B_arr.dims ⟨j.1, by omega⟩ = a_sh j := by simp [B_arr, middlePolyBlock, j.2]
      simp only [Fin.revPerm_apply, Fin.val_rev, hdim_j, finCongr_apply, Fin.val_cast]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
        (idx ⟨j.1, by omega⟩).2.trans_eq ((congrFun hdims_B_rev ⟨j.1, by omega⟩).symm.trans hdim_j)
      omega
    have hadd : (∑ j : Fin (n - 2), (σ_B ⟨j.1, by omega⟩ (idx ⟨j.1, by omega⟩)).1) +
        (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) = S_deg := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    omega
  have hsum_le_S : (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ≤ S_deg := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdim_j : B_arr.dims ⟨j.1, by omega⟩ = a_sh j := by simp [B_arr, middlePolyBlock, j.2]
    have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j :=
      (idx ⟨j.1, by omega⟩).2.trans_eq ((congrFun hdims_B_rev ⟨j.1, by omega⟩).symm.trans hdim_j)
    omega
  rw [hr_u, hr_v, hr_sh]
  have hiff : ((idx u).1 = (idx v).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) ↔
      ((idx u).1 + (S_deg - ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) = S_deg + (idx v).1) :=
    by omega
  by_cases hc : (idx u).1 = (idx v).1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
  · rw [ifPos hc, ifPos (hiff.mp hc)]
  · rw [ifNeg hc, ifNeg (mt hiff.mpr hc)]

/-- **Lemma 4.7 (`lem:tripling-degeneration`)**: three-sector polynomial degeneration
`C ⊞_e B_n(a_1, ..., a_{n-2}, h) ⊞_e C ⊴ 𝒞_n(a_1, ..., a_{n-2}, 3h + S)` and local isomorphism
`B_n(a_1, ..., a_{n-2}, h) ≅ σ C` where `σ` swaps legs `n - 2` and `n - 1`. -/
theorem lem_tripling_degeneration (F : Type*) [Field F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {h : ℕ} (hh : 0 < h) :
    let u : Fin n := ⟨n - 2, by have : 3 ≤ n := Fact.out; omega⟩
    let v : Fin n := ⟨n - 1, by have : 3 ≤ n := Fact.out; omega⟩
    let S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
    let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
      fun j ↦ if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x
    let hext (x : ℕ) (hx : 0 < x) : ∀ j, 0 < extendLast x j :=
      fun j ↦ by
        dsimp [extendLast]
        split_ifs with hj
        · exact ha_sh ⟨j.1, hj⟩
        · exact hx
    let shared : Fin n → ℕ := fun d ↦ if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩ else 1
    let hshared : ∀ d, 0 < shared d :=
      fun d ↦ by
        dsimp [shared]
        split_ifs with hd
        · exact ha_sh ⟨d.1, hd⟩
        · exact Nat.one_pos
    let C_arr := polyMulArray F (extendLast h) (hext h hh)
    let B_arr := middlePolyBlock F a_sh ha_sh h hh
    let blocks : Fin 3 → TensorArray n F := ![C_arr, B_arr, C_arr]
    have halign : ∀ (r : Fin 3) (d : Fin n), d.1 < n - 2 → (blocks r).dims d = shared d := by
      intro r d hd; have hd1 : d.1 < n - 1 := by have : 3 ≤ n := Fact.out; omega
      fin_cases r <;> simp [blocks, C_arr, B_arr, middlePolyBlock, extendLast,
        shared, hd, hd1]
    DegeneratesTo
      (ofArray (alignedPartialSum (by decide : 0 < 3) shared hshared blocks halign))
      (polyMulTensor F (extendLast (3 * h + S_deg))
        (hext (3 * h + S_deg) (by omega))) ∧
    TensorIsomorphic (ofArray B_arr)
      (permuteLegs (Equiv.swap u v) (polyMulTensor F (extendLast h) (hext h hh))) :=
  ⟨tripling_degeneratesTo F a_sh ha_sh hh, middlePolyBlock_isomorphic F a_sh ha_sh hh⟩

/-- **Lemma 4.8 (`lem:tripling`)**: shifted tripling inequality for the symmetric spectral profile
`P_φ` in every input coordinate `j : Fin (n - 1)`. -/
theorem lem_tripling {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] (a : Fin (n - 1) → ℕ) (ha : ∀ k, 0 < a k)
    (j : Fin (n - 1)) :
    let S_other : ℕ := ∑ k ∈ Finset.univ.erase j, (a k - 1)
    3 * symmetricSpectralProfile φ a ha ≤
      symmetricSpectralProfile φ (Function.update a j (3 * a j + S_other))
        (fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; have := ha k; omega
          · rw [Function.update_of_ne hk]; exact ha k) := by
  have hn3 : 3 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  dsimp only
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic φ
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a' : Fin (n - 1) → ℕ := a ∘ σ
  have ha' : ∀ k, 0 < a' k := fun k ↦ ha (σ k)
  set h := a' j_last
  have hh : 0 < h := ha' j_last
  let a_sh : Fin (n - 2) → ℕ := fun i ↦ a' ⟨i.1, by omega⟩
  have ha_sh : ∀ i, 0 < a_sh i := fun i ↦ ha' ⟨i.1, by omega⟩
  set S_deg : ℕ := ∑ i : Fin (n - 2), (a_sh i - 1)
  let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
    fun k ↦ if hk : k.1 < n - 2 then a_sh ⟨k.1, hk⟩ else x
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < extendLast x k :=
    fun _ hx k ↦ by
      dsimp [extendLast]
      split_ifs with hk
      · exact ha_sh ⟨k.1, hk⟩
      · exact hx
  have ha'_eq : extendLast h = a' := by
    funext k; dsimp [extendLast, a_sh, h]
    split_ifs with hk
    · rfl
    · congr 1; ext; have := k.2; dsimp [j_last]; omega
  obtain ⟨hdeg, hiso⟩ := lem_tripling_degeneration F a_sh ha_sh hh
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := by intro h'; have := congrArg Fin.val h'; dsimp [u, v] at this; omega
  let shared : Fin n → ℕ := fun d ↦ if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩ else 1
  have hshared : ∀ d, 0 < shared d :=
    fun d ↦ by
      dsimp [shared]
      split_ifs with hd
      · exact ha_sh ⟨d.1, hd⟩
      · exact Nat.one_pos
  let C_arr := polyMulArray F (extendLast h) (hext h hh)
  let B_arr := middlePolyBlock F a_sh ha_sh h hh
  let blocks : Fin 3 → TensorArray n F := ![C_arr, B_arr, C_arr]
  have hblocks_nz : ∀ r : Fin 3, (blocks r).IsNonzero := by
    intro r; fin_cases r
    · dsimp [blocks, C_arr]; exact polyMulArray_isNonzero F (extendLast h) (hext h hh)
    · dsimp [blocks, B_arr]; exact middlePolyBlock_isNonzero F a_sh ha_sh hh
    · dsimp [blocks, C_arr]; exact polyMulArray_isNonzero F (extendLast h) (hext h hh)
  have halign : ∀ (r : Fin 3) (d : Fin n), d.1 < n - 2 → (blocks r).dims d = shared d := by
    intro r d hd; have hd1 : d.1 < n - 1 := by omega
    fin_cases r <;> simp [blocks, C_arr, B_arr, middlePolyBlock, extendLast,
      shared, hd, hd1]
  let θ : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hθ_nn : ∀ r : Fin 3, 0 ≤ θ r := fun _ ↦ by dsimp [θ]; positivity
  have hθ_sum : ∑ r : Fin 3, θ r = 1 := by rw [Fin.sum_univ_three]; dsimp [θ]; norm_num
  have hH_3 : shannonEntropy θ = Real.log 3 := by
    rw [shannonEntropy_eq]
    dsimp [θ]
    rw [Fin.sum_univ_three, Real.log_div one_ne_zero (by norm_num), Real.log_one]
    ring
  -- For every π ∈ Perm (Fin n), φ_π(ofArray B_arr) = φ_π(swap u v • C) = φ_{π * swap u v}(C)!
  have hB_eval : ∀ π : Equiv.Perm (Fin n),
      permuteSpectralPoint φ π (ofArray B_arr) =
        permuteSpectralPoint φ (π * Equiv.swap u v) (polyMulTensor F (extendLast h) (hext h hh))
          := by
    intro π
    have h1 := (permuteSpectralPoint φ π).apply_mono hiso.le
    have h2 := (permuteSpectralPoint φ π).apply_mono hiso.symm.le
    have heq := le_antisymm h1 h2
    rw [heq]
    change φ (PaperLib.TensorSemiring.permuteLegs π
        (PaperLib.TensorSemiring.permuteLegs (Equiv.swap u v)
          (polyMulTensor F (extendLast h) (hext h hh)))) =
      φ (PaperLib.TensorSemiring.permuteLegs (π * Equiv.swap u v)
        (polyMulTensor F (extendLast h) (hext h hh)))
    rw [PaperLib.TensorSemiring.permuteLegs_comp]
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      (3 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
        (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (2 / 3 : ℝ) *
        (permuteSpectralPoint φ (π * Equiv.swap u v)
          (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ) ≤
      permuteSpectralPoint φ π
        (polyMulTensor F (extendLast (3 * h + S_deg)) (hext (3 * h + S_deg) (by omega))) := by
    intro π
    have hent := cor_entropy F (by decide : 0 < 3) shared hshared blocks hblocks_nz halign
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    dsimp only at hent
    rw [hH_3, mul_comm _ (Real.log 3), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
      Fin.prod_univ_three] at hent
    have hd := hdeg.spectralPoint_le (permuteSpectralPoint φ π)
    have hprod3 : (permuteSpectralPoint φ π (ofArray (blocks 0))) ^ (θ 0) *
        (permuteSpectralPoint φ π (ofArray (blocks 1))) ^ (θ 1) *
        (permuteSpectralPoint φ π (ofArray (blocks 2))) ^ (θ 2) =
        (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v)
            (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ) := by
      change (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ) *
          (permuteSpectralPoint φ π (ofArray B_arr)) ^ (1 / 3 : ℝ) *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ) = _
      rw [hB_eval π]
      set x := permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))
      set y := permuteSpectralPoint φ (π * Equiv.swap u v)
        (polyMulTensor F (extendLast h) (hext h hh))
      have hx_nn : 0 ≤ x := (permuteSpectralPoint φ π).apply_nonneg _
      have hmul_x : x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x ^ (2 / 3 : ℝ) := by
        have hx1 : (1 : ℝ) ≤ x := by
          simpa only [(permuteSpectralPoint φ π).map_one] using
            (permuteSpectralPoint φ π).apply_mono
              (PaperLib.TensorSemiring.one_le_of_ne_zero (polyMulTensor_ne_zero F _ _))
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx1)]
        norm_num
      calc x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)
          = (x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) * y ^ (1 / 3 : ℝ) := by ring
        _ = x ^ (2 / 3 : ℝ) * y ^ (1 / 3 : ℝ) := by rw [hmul_x]
    rw [hprod3, ← mul_assoc] at hent
    exact hent.trans hd
  have ht_pos : 0 < avgSpectralEdgeWeight φ := avgSpectralEdgeWeight_pos φ
  have hnf_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ)
  have hinv_pos : 0 < inv_nt := by dsimp [inv_nt]; positivity
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v)
            (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ)) ^ inv_nt ≤
      symmetricSpectralProfile φ (extendLast (3 * h + S_deg)) (hext (3 * h +
        S_deg) (by omega)) := by
    rw [symmetricSpectralProfile_eq]
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ ↦ ?_)
      (Finset.prod_le_prod₀ (fun π _ ↦ ?_) (fun π _ ↦ hper_π π)) hinv_pos.le
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _))
        (Real.rpow_nonneg ((permuteSpectralPoint φ _).apply_nonneg _) _)
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _))
        (Real.rpow_nonneg ((permuteSpectralPoint φ _).apply_nonneg _) _)
  -- Reindex ∏_π φ_{π * swap u v}(C) = ∏_π φ_π(C), so the product simplifies to 3 * P_φ(extendLast
  -- h)!
  have hprod_swap :
      (∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ (π * Equiv.swap u v)
          (polyMulTensor F (extendLast h) (hext h hh))) =
      ∏ π : Equiv.Perm (Fin n),
        permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh)) :=
    Equiv.prod_comp (Equiv.mulRight (Equiv.swap u v))
      (fun π ↦ permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh)))
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))) ^ (2 / 3 : ℝ) *
          (permuteSpectralPoint φ (π * Equiv.swap u v)
            (polyMulTensor F (extendLast h) (hext h hh))) ^ (1 / 3 : ℝ)) ^ inv_nt =
      3 * symmetricSpectralProfile φ (extendLast h) (hext h hh) := by
    set P_prod := ∏ π : Equiv.Perm (Fin n),
      permuteSpectralPoint φ π (polyMulTensor F (extendLast h) (hext h hh))
    have hP_pos : 0 < P_prod := Finset.prod_pos fun π _ ↦ lt_of_lt_of_le zero_lt_one (by
      simpa using (permuteSpectralPoint φ π).apply_mono
        (PaperLib.TensorSemiring.one_le_of_ne_zero (polyMulTensor_ne_zero F _ _)))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ ↦ (permuteSpectralPoint φ _).apply_nonneg _) _,
      hprod_swap]
    change ((∏ π : Equiv.Perm (Fin n),
        (3 : ℝ) ^ spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
        P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ)) ^ inv_nt = _
    have hcomb : P_prod ^ (2 / 3 : ℝ) * P_prod ^ (1 / 3 : ℝ) = P_prod := by
      rw [← Real.rpow_add hP_pos]
      norm_num
    rw [mul_assoc, hcomb, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3),
      sum_perm_spectralEdgeWeight φ huv,
      Real.mul_rpow (by positivity) hP_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    rfl
  rw [hLHS_eq] at hprod_le
  -- Finally identify S_deg = ∑ k ∈ univ.erase j, (a k - 1) and apply symmetry via σ!
  have hS_eq : S_deg = ∑ k ∈ Finset.univ.erase j, (a k - 1) := by
    dsimp [S_deg, a_sh, a']
    let shIn : Fin (n - 2) ↪ Fin (n - 1) := ⟨fun i ↦ σ ⟨i.1, by omega⟩,
      fun i₁ i₂ h' ↦ Fin.ext (by simpa using congrArg Fin.val (σ.injective h'))⟩
    have hmap_eq : Finset.univ.map shIn = Finset.univ.erase j := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, shIn, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨fun heq ↦ ?_, trivial⟩
        have h1 := σ.injective (heq.trans (Equiv.swap_apply_right j j_last).symm)
        have hv := congrArg Fin.val h1; dsimp [j_last] at hv; omega
      · rintro ⟨hx_ne, _⟩
        have hσx_ne : σ.symm x ≠ j_last := by
          intro h1
          have h2 := congrArg σ h1
          rw [σ.apply_symm_apply] at h2
          dsimp [σ] at h2
          rw [Equiv.swap_apply_right] at h2
          exact hx_ne h2
        have hlt : (σ.symm x).1 < n - 2 := by
          have := (σ.symm x).2
          have hne_v : (σ.symm x).1 ≠ n - 2 := fun h' ↦ hσx_ne (Fin.ext h')
          omega
        refine ⟨⟨(σ.symm x).1, hlt⟩, ?_⟩
        change σ ⟨(σ.symm x).1, by omega⟩ = x
        have hcast : (⟨(σ.symm x).1, by omega⟩ : Fin (n - 1)) = σ.symm x := Fin.ext rfl
        rw [hcast, σ.apply_symm_apply]
    rw [← hmap_eq, Finset.sum_map]
    rfl
  have hh_eq : h = a j := by dsimp [h, a', σ]; rw [Equiv.swap_apply_right]
  have hext_upd : extendLast (3 * h + S_deg) =
      (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1))) ∘ σ := by
    funext k
    dsimp [extendLast, a_sh, a', Function.comp_apply]
    by_cases hk : k.1 < n - 2
    · rw [ifPos hk]
      have hk_ne : k ≠ j_last := fun h' ↦ by
        have hv := congrArg Fin.val h'
        dsimp [j_last] at hv
        omega
      have hσk_ne : σ k ≠ j :=
        fun h' ↦ hk_ne (σ.injective (h'.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne]
    · rw [ifNeg hk]
      have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self, hh_eq, hS_eq]
  have hprof_congr : ∀ {x₁ x₂ : Fin (n - 1) → ℕ} (_hx : x₁ = x₂) (hx₁) (hx₂),
      symmetricSpectralProfile φ x₁ hx₁ = symmetricSpectralProfile φ x₂ hx₂ := by
    rintro x₁ _ rfl _ _; rfl
  have hprof_lhs : symmetricSpectralProfile φ (extendLast h) (hext h hh) =
      symmetricSpectralProfile φ a ha :=
    (hprof_congr ha'_eq _ _).trans (hsym_prof a ha σ)
  have ha_upd : ∀ k,
      0 < Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1)) k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; have := ha k; omega
    · rw [Function.update_of_ne hk]; exact ha k
  have hprof_rhs :
      symmetricSpectralProfile φ (extendLast (3 * h + S_deg)) (hext (3 * h + S_deg) (by omega)) =
      symmetricSpectralProfile φ
        (Function.update a j (3 * a j + ∑ k ∈ Finset.univ.erase j, (a k - 1))) ha_upd :=
    (hprof_congr hext_upd _ _).trans (hsym_prof _ ha_upd σ)
  rw [hprof_lhs, hprof_rhs] at hprod_le
  exact hprod_le


end Papers.arxiv_2610_34273
