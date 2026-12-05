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
# Section 4.2 (Part 2): Discrete Concavity of the Symmetric Spectral Profile

This module formalizes Lemma 4.4 (`lem:concavity-degeneration`) and Lemma 4.5 (`lem:concavity`) of
Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

local instance instFactTwoOfThreeConcavity {n : ℕ} [Fact (3 ≤ n)] : Fact (2 ≤ n) :=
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

private theorem bsMatrix_inl (R : Type*) [CommRing R] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (r : Fin (d + 2)) :
    binarySplitMatrix R d row (finSumFinEquiv (.inl r)) =
      let p := finProdFinEquiv.symm row
      if r.1 ≤ d then (if p.2.1 = 0 ∧ p.1.1 = r.1 then 1 else 0)
      else (if p.2.1 = 1 ∧ p.1.1 = d then 1 else 0) :=
  binarySplitMatrix_inl R d row r

private theorem bsMatrix_inr (R : Type*) [CommRing R] (d : ℕ)
    (row : Fin ((d + 1) * 2)) (j : Fin d) :
    binarySplitMatrix R d row (finSumFinEquiv (.inr j)) =
      let p := finProdFinEquiv.symm row
      if p.2.1 = 1 ∧ p.1.1 = j.1 then 1
      else if p.2.1 = 0 ∧ p.1.1 = j.1 + 1 then -1
      else 0 :=
  binarySplitMatrix_inr R d row j

private theorem bsInvMatrix_inl (R : Type*) [CommRing R] (d : ℕ)
    (r : Fin (d + 2)) (col : Fin ((d + 1) * 2)) :
    binarySplitInvMatrix R d (finSumFinEquiv (.inl r)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 0 then (if r.1 = p.1.1 then 1 else 0)
      else (if r.1 = p.1.1 + 1 then 1 else 0) :=
  binarySplitInvMatrix_inl R d r col

private theorem bsInvMatrix_inr (R : Type*) [CommRing R] (d : ℕ)
    (j : Fin d) (col : Fin ((d + 1) * 2)) :
    binarySplitInvMatrix R d (finSumFinEquiv (.inr j)) col =
      let p := finProdFinEquiv.symm col
      if p.2.1 = 1 ∧ j.1 = p.1.1 then 1 else 0 :=
  binarySplitInvMatrix_inr R d j col

/-- **Lemma 4.4 (`lem:concavity-degeneration`)**: two-block polynomial degeneration
`𝒞_n(a_1, ..., a_{n-2}, b + 1) ⊞_e 𝒞_n(a_1, ..., a_{n-2}, b - 1) ⊴`
`𝒞_n(a_1, ..., a_{n-2}, b) ⊗_K E^{(2)}_{n-1, n}` for `b ≥ 2`. -/
theorem lem_concavity_degeneration (F : Type*) [Field F] {n : ℕ} [Fact (3 ≤ n)]
    (a_sh : Fin (n - 2) → ℕ) (ha_sh : ∀ j, 0 < a_sh j) {b : ℕ} (hb : 2 ≤ b) :
    let u : Fin n := ⟨n - 2, by have : 3 ≤ n := Fact.out; omega⟩
    let v : Fin n := ⟨n - 1, by have : 3 ≤ n := Fact.out; omega⟩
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
    let blocks : Fin 2 → TensorArray n F :=
      ![polyMulArray F (extendLast (b + 1)) (hext (b + 1) (by omega)),
        polyMulArray F (extendLast (b - 1)) (hext (b - 1) (by omega))]
    have halign : ∀ (h : Fin 2) (d : Fin n), d.1 < n - 2 → (blocks h).dims d = shared d := by
      intro h d hd
      have hd1 : d.1 < n - 1 := by omega
      fin_cases h <;> simp [blocks, extendLast, shared, hd, hd1]
    DegeneratesTo
      (ofArray (alignedPartialSum zero_lt_two shared hshared blocks halign))
      (polyMulTensor F (extendLast b) (hext b (by omega)) * edgeTensor F n u v 2) := by
  have hn3 : 3 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  set u : Fin n := ⟨n - 2, by omega⟩
  set v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
    fun j ↦ if hj : j.1 < n - 2 then a_sh ⟨j.1, hj⟩ else x
  let hext (x : ℕ) (hx : 0 < x) : ∀ j, 0 < extendLast x j :=
    fun j ↦ by
      dsimp [extendLast]
      split_ifs with hj
      · exact ha_sh ⟨j.1, hj⟩
      · exact hx
  let shared : Fin n → ℕ := fun d ↦ if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩ else 1
  have hshared : ∀ d, 0 < shared d :=
    fun d ↦ by
      dsimp [shared]
      split_ifs with hd
      · exact ha_sh ⟨d.1, hd⟩
      · exact Nat.one_pos
  let blocks : Fin 2 → TensorArray n F :=
    ![polyMulArray F (extendLast (b + 1)) (hext (b + 1) (by omega)),
      polyMulArray F (extendLast (b - 1)) (hext (b - 1) (by omega))]
  have halign : ∀ (h : Fin 2) (d : Fin n), d.1 < n - 2 → (blocks h).dims d = shared d := by
    intro h d hd
    have hd1 : d.1 < n - 1 := by omega
    fin_cases h <;> simp [blocks, extendLast, shared, hd, hd1]
  set S_deg : ℕ := ∑ j : Fin (n - 2), (a_sh j - 1)
  have hout_x : ∀ x : ℕ, 0 < x → polyMulOutDim (extendLast x) = S_deg + x := by
    intro x hx
    rw [polyMulOutDim_eq]
    dsimp [extendLast, S_deg]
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
  -- Apply invertible basis change B_{b - 1}ᵀ on leg u and C_{S_deg + b - 1} on leg v!
  set d_in : ℕ := b - 1
  set d_out : ℕ := S_deg + b - 1
  have hd_in : 1 ≤ d_in := by dsimp [d_in]; omega
  have hd_out : 1 ≤ d_out := by dsimp [d_out]; omega
  obtain ⟨hBC_in, hCB_in, -, -, -⟩ := lem_binary_splitting F hd_in
  obtain ⟨hBC_out, hCB_out, -, -, -⟩ := lem_binary_splitting F hd_out
  set srcArr := (polyMulArray F (extendLast b) (hext b (by omega))).kroneckerMul
    (subsetGhzArray n {u, v} 2 zero_lt_two)
  have hsrc_eq : ofArray srcArr =
      polyMulTensor F (extendLast b) (hext b (by omega)) * edgeTensor F n u v 2 := by
    rw [polyMulTensor_eq_ofArray, edgeTensor_pos F n u v zero_lt_two,
      ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
  -- Target dimensions of transformed array T_iso match alignedPartialSum!
  set tgtArr := alignedPartialSum zero_lt_two shared hshared blocks halign
  have hdim_u_src : srcArr.dims u = (d_in + 1) * 2 := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    simp [srcArr, extendLast, hu1, u, d_in]
    omega
  have hdim_u_tgt : tgtArr.dims u = (d_in + 2) + d_in := by
    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
    rw [show tgtArr.dims u = ∑ h : Fin 2, (blocks h).dims u from
      alignedPartialSum_dims_u zero_lt_two shared hshared blocks halign, Fin.sum_univ_two]
    simp [blocks, extendLast, hu1, u, d_in]
    omega
  have hdim_v_src : srcArr.dims v = (d_out + 1) * 2 := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    have hmem : v ∈ ({u, v} : Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp [srcArr, hv1, hmem, hout_x b (by omega), d_out]
    omega
  have hdim_v_tgt : tgtArr.dims v = (d_out + 2) + d_out := by
    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
    rw [show tgtArr.dims v = ∑ h : Fin 2, (blocks h).dims v from
      alignedPartialSum_dims_v zero_lt_two shared hshared blocks halign, Fin.sum_univ_two]
    simp [blocks, hv1, hout_x (b + 1) (by omega), hout_x (b - 1) (by omega), d_out]
    omega
  have hdim_sh_src : ∀ d : Fin n, d ≠ u → d ≠ v → srcArr.dims d = tgtArr.dims d := by
    intro d hdu hdv
    have hlt2 : d.1 < n - 2 := by
      have := d.2
      have h1 : d.1 ≠ n - 2 := fun h' ↦ hdu (Fin.ext h')
      have h2 : d.1 ≠ n - 1 := fun h' ↦ hdv (Fin.ext h')
      omega
    have hlt1 : d.1 < n - 1 := by omega
    rw [show tgtArr.dims d = shared d from
      alignedPartialSum_dims_shared zero_lt_two shared hshared blocks halign hlt2]
    simp [srcArr, extendLast, shared, hdu, hdv, hlt1, hlt2]
  -- Define invertible local maps L and Linv transforming srcArr to T_iso (on tgtArr.dims)!
  let L : ∀ d : Fin n, Matrix (Fin (tgtArr.dims d)) (Fin (srcArr.dims d)) F := fun d ↦
    if hdu : d = u then
      (binarySplitMatrix F d_in).transpose.submatrix
        (finCongr (hdu ▸ hdim_u_tgt)) (finCongr (hdu ▸ hdim_u_src))
    else if hdv : d = v then
      (binarySplitInvMatrix F d_out).submatrix
        (finCongr (hdv ▸ hdim_v_tgt)) (finCongr (hdv ▸ hdim_v_src))
    else
      (1 : Matrix (Fin (tgtArr.dims d)) (Fin (tgtArr.dims d)) F).submatrix
        (Equiv.refl _) (finCongr (hdim_sh_src d hdu hdv))
  let Linv : ∀ d : Fin n, Matrix (Fin (srcArr.dims d)) (Fin (tgtArr.dims d)) F := fun d ↦
    if hdu : d = u then
      (binarySplitInvMatrix F d_in).transpose.submatrix
        (finCongr (hdu ▸ hdim_u_src)) (finCongr (hdu ▸ hdim_u_tgt))
    else if hdv : d = v then
      (binarySplitMatrix F d_out).submatrix
        (finCongr (hdv ▸ hdim_v_src)) (finCongr (hdv ▸ hdim_v_tgt))
    else
      (1 : Matrix (Fin (tgtArr.dims d)) (Fin (tgtArr.dims d)) F).submatrix
        (finCongr (hdim_sh_src d hdu hdv)) (Equiv.refl _)
  set T_iso := PaperLib.TensorArray.applyLocal srcArr tgtArr.dims_pos L
  have hiso : T_iso.Isomorphic srcArr := by
    have hsub_mul : ∀ {a₁ a₂ b₁ b₂ : ℕ}
        (M₁ : Matrix (Fin a₂) (Fin b₂) F) (M₂ : Matrix (Fin b₂) (Fin a₂) F)
        (_hM : M₁ * M₂ = 1) (ea : Fin a₁ ≃ Fin a₂) (eb : Fin b₁ ≃ Fin b₂),
        M₁.submatrix ea eb * M₂.submatrix eb ea = 1 := by
      intro a₁ a₂ b₁ b₂ M₁ M₂ hM ea eb
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.submatrix_apply]
      rw [eb.sum_comp (fun x ↦ M₁ (ea r) x * M₂ x (ea c)), ← Matrix.mul_apply, hM,
        Matrix.one_apply]
      simp [ea.injective.eq_iff]
    refine ⟨L, Linv, fun d ↦ ?_, fun d ↦ ?_, rfl⟩
    · by_cases hdu : d = u
      · subst hdu
        dsimp only [L, Linv]
        rw [difPos rfl, difPos rfl]
        exact hsub_mul _ _ (by rw [← Matrix.transpose_mul, hCB_in, Matrix.transpose_one]) _ _
      · by_cases hdv : d = v
        · subst hdv
          dsimp only [L, Linv]
          rw [difNeg hdu, difPos rfl, difNeg hdu, difPos rfl]
          exact hsub_mul _ _ hCB_out _ _
        · dsimp only [L, Linv]
          rw [difNeg hdu, difNeg hdv, difNeg hdu, difNeg hdv]
          exact hsub_mul _ _ (Matrix.mul_one 1) _ _
    · by_cases hdu : d = u
      · subst hdu
        dsimp only [L, Linv]
        rw [difPos rfl, difPos rfl]
        exact hsub_mul _ _ (by rw [← Matrix.transpose_mul, hBC_in, Matrix.transpose_one]) _ _
      · by_cases hdv : d = v
        · subst hdv
          dsimp only [L, Linv]
          rw [difNeg hdu, difPos rfl, difNeg hdu, difPos rfl]
          exact hsub_mul _ _ hBC_out _ _
        · dsimp only [L, Linv]
          rw [difNeg hdu, difNeg hdv, difNeg hdu, difNeg hdv]
          exact hsub_mul _ _ (Matrix.mul_one 1) _ _
  -- Evaluate T_iso.entry idx explicitly!
  have hT_iso_entry : ∀ idx : ∀ d : Fin n, Fin (tgtArr.dims d),
      let t_sh : ℕ := ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1
      let u_sum := finSumFinEquiv.symm (Fin.cast hdim_u_tgt (idx u))
      let v_sum := finSumFinEquiv.symm (Fin.cast hdim_v_tgt (idx v))
      T_iso.entry idx =
        match u_sum, v_sum with
        | .inl i, .inl r => if r.1 = i.1 + t_sh then 1 else 0
        | .inr _, .inl _ => 0
        | .inr j, .inr r => if r.1 = j.1 + t_sh then 1 else 0
        | .inl i, .inr r =>
          if i.1 = d_in + 1 ∧ t_sh < S_deg ∧ r.1 = d_in + t_sh then 1 else 0 := by
    intro idx t_sh u_sum v_sum
    dsimp only [T_iso]
    rw [PaperLib.TensorArray.applyLocal_entry]
    -- Isolate supported indices p_src of srcArr:
    -- On shared leg d < n - 2: srcArr has dim a_sh d * 1, and L d fixes (idx d, 0)!
    -- On legs u, v: (i_u, α) and (r_v, β) must have α = β and r_v = i_u + t_sh!
    have ht_le_S : t_sh ≤ S_deg := by
      dsimp [t_sh, S_deg]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_dim : tgtArr.dims ⟨j.1, by omega⟩ = a_sh j := by
        rw [show tgtArr.dims ⟨j.1, by omega⟩ = shared ⟨j.1, by omega⟩ from
          alignedPartialSum_dims_shared zero_lt_two shared hshared blocks halign j.2]
        simp [shared, j.2]
      have hlt : (idx ⟨j.1, by omega⟩).1 < a_sh j := (idx ⟨j.1, by omega⟩).2.trans_eq hj_dim
      omega
    -- Embed (i_u : Fin (d_in + 1)) × (α : Fin 2) into ∀ d, Fin (srcArr.dims d)!
    let srcOf : Fin (d_in + 1) × Fin 2 → ∀ d : Fin n, Fin (srcArr.dims d) := fun ⟨i_u, α⟩ d ↦
      if hdu : d = u then
        Fin.cast (hdu ▸ hdim_u_src).symm (finProdFinEquiv (i_u, α))
      else if hdv : d = v then
        Fin.cast (hdv ▸ hdim_v_src).symm
          (finProdFinEquiv (⟨i_u.1 + t_sh, by dsimp [d_out]; have := i_u.2; omega⟩, α))
      else
        Fin.cast (hdim_sh_src d hdu hdv).symm (idx d)
    have hsrcOf_inj : Function.Injective srcOf := by
      intro ⟨i₁, α₁⟩ ⟨i₂, α₂⟩ heq
      have hu_eq := congrFun heq u
      simp only [srcOf, ↓reduceDIte, Fin.cast_inj] at hu_eq
      exact finProdFinEquiv.injective hu_eq
    have hvan : ∀ p_src : ∀ d, Fin (srcArr.dims d),
        p_src ∉ Finset.univ.map ⟨srcOf, hsrcOf_inj⟩ →
        srcArr.entry p_src * ∏ d : Fin n, L d (idx d) (p_src d) = 0 := by
      intro p_src hp_not
      -- First check shared legs: if ∃ d ∉ {u, v}, (p_src d).1 ≠ (idx d).1, then L d = 0!
      by_cases hsh_eq : ∀ d : Fin n, d ≠ u → d ≠ v → (p_src d).1 = (idx d).1
      · -- Otherwise srcArr.entry p_src = 0 because either GHZ α ≠ β or polyMul sum fails!
        have hentry0 : srcArr.entry p_src = 0 := by
          refine (PaperLib.TensorArray.kroneckerMul_entry _ _ p_src).trans ?_
          set pP : ∀ d, Fin ((polyMulArray F (extendLast b) (hext b (by omega))).dims d) :=
            fun d ↦ (finProdFinEquiv.symm (p_src d)).1
          set pG : ∀ d, Fin ((subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims d) :=
            fun d ↦ (finProdFinEquiv.symm (p_src d)).2
          by_cases hghz : (pG v).1 = (pG u).1
          · by_cases hpoly : (pP v).1 = ∑ j : Fin (n - 1), (pP ⟨j.1, by omega⟩).1
            · -- Contradicts hp_not! Construct (i_u, α) so srcOf (i_u, α) = p_src!
              exfalso
              let pu := finProdFinEquiv.symm (Fin.cast hdim_u_src (p_src u))
              have hsum_sh : ∑ j : Fin (n - 1), (pP ⟨j.1, by omega⟩).1 = pu.1.1 + t_sh := by
                have hn1 : (n - 2) + 1 = n - 1 := by omega
                let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
                rw [← e.sum_comp, Fin.sum_univ_castSucc]
                have h1 : ∑ j : Fin (n - 2), (pP ⟨(e j.castSucc).1, by omega⟩).1 = t_sh := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hd_ne_u : (⟨j.1, by omega⟩ : Fin n) ≠ u :=
                    fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega
                  have hd_ne_v : (⟨j.1, by omega⟩ : Fin n) ≠ v :=
                    fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega
                  have hdimG1 : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims
                      ⟨j.1, by omega⟩ = 1 := by simp [hd_ne_u, hd_ne_v]
                  have hps := hsh_eq ⟨j.1, by omega⟩ hd_ne_u hd_ne_v
                  dsimp [pP, e]
                  have hdiv : (finProdFinEquiv.symm (p_src ⟨j.1, by omega⟩)).1.1 =
                      (p_src ⟨j.1, by omega⟩).1 /
                        (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims ⟨j.1, by omega⟩ :=
                    rfl
                  exact hdiv.trans (by rw [hdimG1, Nat.div_one, hps])
                have h2 : (pP ⟨(e (Fin.last (n - 2))).1, by omega⟩).1 = pu.1.1 := by
                  have hcast_eq : ∀ {m₁ m₂ a₁ a₂ : ℕ} (_hm : m₁ = m₂) (_ha : a₁ = a₂)
                      (hp : m₁ * a₁ = m₂ * a₂) (x : Fin (m₁ * a₁)),
                      (finProdFinEquiv.symm (Fin.cast hp x)).1.1 =
                        (finProdFinEquiv.symm x).1.1 := by
                    rintro m₁ _ a₁ _ rfl rfl _ x; rfl
                  have hm : (polyMulArray F (extendLast b) (hext b (by omega))).dims u =
                    d_in + 1 := by
                    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
                    simp [extendLast, hu1, hu2, d_in]; omega
                  have ha : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims u = 2 := by
                    simp
                  exact (hcast_eq hm ha hdim_u_src (p_src u)).symm
                rw [h1, h2, add_comm]
              apply hp_not
              refine Finset.mem_map.mpr ⟨pu, Finset.mem_univ _, funext fun d ↦ ?_⟩
              by_cases hdu : d = u
              · subst hdu
                dsimp only [Function.Embedding.coeFn_mk, srcOf, pu]
                rw [difPos rfl, Equiv.apply_symm_apply]
                ext; simp
              · by_cases hdv : d = v
                · subst hdv
                  dsimp [srcOf]
                  rw [difNeg hdu, difPos rfl]
                  apply (Fin.castOrderIso hdim_v_src).toEquiv.injective
                  apply finProdFinEquiv.symm.injective
                  have hcast_p : ∀ {m₁ m₂ a₁ a₂ : ℕ} (_hm : m₁ = m₂) (_ha : a₁ = a₂)
                      (hp : m₁ * a₁ = m₂ * a₂) (x : Fin (m₁ * a₁)),
                      (finProdFinEquiv.symm (Fin.cast hp x)).1.1 =
                        (finProdFinEquiv.symm x).1.1 ∧
                      (finProdFinEquiv.symm (Fin.cast hp x)).2.1 =
                        (finProdFinEquiv.symm x).2.1 := by
                    rintro m₁ _ a₁ _ rfl rfl _ x; exact ⟨rfl, rfl⟩
                  have hmv : (polyMulArray F (extendLast b) (hext b (by omega))).dims v =
                      d_out + 1 := by
                    have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
                    simp [hv1, hout_x b (by omega), d_out]; omega
                  have hav : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims v = 2 := by
                    simp
                  have hmu : (polyMulArray F (extendLast b) (hext b (by omega))).dims u =
                      d_in + 1 := by
                    have hu1 : u.1 < n - 1 := by dsimp [u]; omega
                    have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
                    simp [extendLast, hu1, hu2, d_in]; omega
                  have hau : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims u = 2 := by
                    simp
                  obtain ⟨hv1_eq, hv2_eq⟩ := hcast_p hmv hav hdim_v_src (p_src v)
                  obtain ⟨_, hu2_eq⟩ := hcast_p hmu hau hdim_u_src (p_src u)
                  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.cast_cast,
                    Fin.cast_eq_self, Equiv.symm_apply_apply]
                  ext
                  · exact (hsum_sh.symm.trans hpoly.symm).trans hv1_eq.symm
                  · exact (hu2_eq.trans hghz.symm).trans hv2_eq.symm
                · ext; simp [srcOf, hdu, hdv, hsh_eq d hdu hdv]
            · rw [polyMulArray_entry, ifNeg hpoly, zero_mul]
          · rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u {v}) zero_lt_two,
              ifNeg (fun hall ↦ hghz (hall v (Finset.mem_insert_of_mem
                (Finset.mem_singleton_self v)))), mul_zero]
        rw [hentry0, zero_mul]
      · push Not at hsh_eq
        obtain ⟨d, hdu, hdv, hd_ne⟩ := hsh_eq
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ d) ?_)
        dsimp only [L]
        rw [difNeg hdu, difNeg hdv]
        simp [Fin.ext_iff, hd_ne.symm]
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun p _ hp ↦ hvan p hp), Finset.sum_map]
    -- On every srcOf (i_u, α), srcArr.entry = 1 and ∏_{d ∉ {u, v}} L d = 1!
    have hterm : ∀ x : Fin (d_in + 1) × Fin 2,
        srcArr.entry (srcOf x) * ∏ d : Fin n, L d (idx d) (srcOf x d) =
          binarySplitMatrix F d_in (finProdFinEquiv x) (Fin.cast hdim_u_tgt (idx u)) *
            binarySplitInvMatrix F d_out (Fin.cast hdim_v_tgt (idx v))
              (finProdFinEquiv (⟨x.1.1 + t_sh, by dsimp [d_out]; have := x.1.2; omega⟩, x.2)) := by
      rintro ⟨i_u, α⟩
      have hent1 : srcArr.entry (srcOf (i_u, α)) = 1 := by
        refine (PaperLib.TensorArray.kroneckerMul_entry _ _ (srcOf (i_u, α))).trans ?_
        have hcast_p : ∀ {m₁ m₂ a₁ a₂ : ℕ} (_hm : m₁ = m₂) (_ha : a₁ = a₂)
            (hp : m₂ * a₂ = m₁ * a₁) (y : Fin m₂) (z : Fin a₂),
            (finProdFinEquiv.symm (Fin.cast hp (finProdFinEquiv (y, z)))).1.1 = y.1 ∧
            (finProdFinEquiv.symm (Fin.cast hp (finProdFinEquiv (y, z)))).2.1 =
              z.1 := by
          rintro m₁ _ a₁ _ rfl rfl _ y z; simp
        have hmu : (polyMulArray F (extendLast b) (hext b (by omega))).dims u = d_in + 1 := by
          have hu1 : u.1 < n - 1 := by dsimp [u]; omega
          have hu2 : ¬ u.1 < n - 2 := by dsimp [u]; omega
          simp [extendLast, hu1, hu2, d_in]; omega
        have hau : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims u = 2 := by
          simp
        have hmv : (polyMulArray F (extendLast b) (hext b (by omega))).dims v = d_out + 1 := by
          have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
          simp [hv1, hout_x b (by omega), d_out]; omega
        have hav : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims v = 2 := by
          simp
        obtain ⟨hu1_v, hu2_v⟩ := hcast_p hmu hau hdim_u_src.symm i_u α
        obtain ⟨hv1_v, hv2_v⟩ := hcast_p hmv hav hdim_v_src.symm
          ⟨i_u.1 + t_sh, by dsimp [d_out]; have := i_u.2; omega⟩ α
        have hG1 : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).entry
            (fun d ↦ (finProdFinEquiv.symm (srcOf (i_u, α) d)).2) = 1 := by
          rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u {v}) zero_lt_two, ifPos]
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hdv'
          · rfl
          · rw [Finset.mem_singleton.mp hdv']
            dsimp [srcOf]; rw [difNeg huv.symm, difPos rfl, difPos rfl]
            exact hv2_v.trans hu2_v.symm
        rw [hG1, mul_one, polyMulArray_entry, ifPos]
        -- Check (pP v).1 = i_u.1 + t_sh = ∑ j : Fin (n - 1), (pP j).1!
        have hpPv : (finProdFinEquiv.symm (srcOf (i_u, α) v)).1.1 =
            i_u.1 + t_sh := by
          dsimp [srcOf]; rw [difNeg huv.symm, difPos rfl]
          exact hv1_v
        change (finProdFinEquiv.symm (srcOf (i_u, α) v)).1.1 = _
        rw [hpPv]
        have hn1 : (n - 2) + 1 = n - 1 := by omega
        let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
        rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
        congr 1
        · refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
          have hdu' : (⟨j.1, by omega⟩ : Fin n) ≠ u :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [u] at this; omega
          have hdv' : (⟨j.1, by omega⟩ : Fin n) ≠ v :=
            fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega
          have hdimG1 : (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims ⟨j.1, by omega⟩ = 1 :=
            by simp [hdu', hdv']
          dsimp [e, srcOf]
          rw [difNeg hdu', difNeg hdv']
          set x_sh := Fin.cast (hdim_sh_src ⟨j.1, by omega⟩ hdu' hdv').symm (idx ⟨j.1, by omega⟩)
          have hdiv : (finProdFinEquiv.symm x_sh).1.1 =
              x_sh.1 / (subsetGhzArray (F := F) n {u, v} 2 zero_lt_two).dims ⟨j.1, by omega⟩ :=
            rfl
          exact hdiv.trans (by rw [hdimG1, Nat.div_one]; rfl)
        · change _ = (finProdFinEquiv.symm (srcOf (i_u, α) u)).1.1
          dsimp [srcOf]; rw [difPos rfl]
          exact hu1_v.symm
      rw [hent1, one_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hLu : L u (idx u) (srcOf (i_u, α) u) =
          binarySplitMatrix F d_in (finProdFinEquiv (i_u, α)) (Fin.cast hdim_u_tgt (idx u)) := by
        dsimp only [L, srcOf]
        rw [difPos rfl, difPos rfl]
        simp
      have hLv : L v (idx v) (srcOf (i_u, α) v) =
          binarySplitInvMatrix F d_out (Fin.cast hdim_v_tgt (idx v))
            (finProdFinEquiv (⟨i_u.1 + t_sh, by dsimp [d_out]; have := i_u.2; omega⟩, α)) := by
        dsimp only [L, srcOf]
        rw [difNeg huv.symm, difPos rfl, difNeg huv.symm, difPos rfl]
        simp
      have hLrest : ∏ d ∈ (Finset.univ.erase u).erase v, L d (idx d) (srcOf (i_u, α) d) = 1 := by
        refine Finset.prod_eq_one fun d hd ↦ ?_
        have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
        have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
        dsimp only [L, srcOf]
        rw [difNeg hdu', difNeg hdv', difNeg hdu', difNeg hdv']
        simp [Matrix.one_apply]
      rw [hLu, hLv, hLrest, mul_one]
    simp_rw [Function.Embedding.coeFn_mk, hterm]
    rw [Fintype.sum_prod_type]
    -- Now evaluate the 4 cases of (u_sum, v_sum) directly!
    have hu_eq : finSumFinEquiv u_sum = Fin.cast hdim_u_tgt (idx u) :=
      finSumFinEquiv.apply_symm_apply _
    have hv_eq : finSumFinEquiv v_sum = Fin.cast hdim_v_tgt (idx v) :=
      finSumFinEquiv.apply_symm_apply _
    rw [← hu_eq, ← hv_eq]
    rcases u_sum with i | j <;> rcases v_sum with r | r <;> dsimp only
    · -- Case 1: (.inl i, .inl r)
      by_cases hi_le : i.1 ≤ d_in
      · -- B_{d_in} supported ONLY at (i, 0)!
        rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
        · rw [Fin.sum_univ_two, bsMatrix_inl, bsInvMatrix_inl, bsMatrix_inl, bsInvMatrix_inl]
          dsimp only
          simp only [Equiv.symm_apply_apply,
            ifPos hi_le, Fin.val_zero, Fin.val_one, true_and, and_self, ↓reduceIte,
            one_ne_zero, false_and, one_mul, zero_mul, add_zero]
        · intro i' _ hi_ne
          rw [Fin.sum_univ_two, bsMatrix_inl, bsMatrix_inl]
          dsimp only
          have hne : i'.1 ≠ i.1 := Fin.val_ne_of_ne hi_ne
          simp [hi_le, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- i.1 = d_in + 1: B_{d_in} supported ONLY at (d_in, 1)!
        have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
        rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
        · rw [Fin.sum_univ_two, bsMatrix_inl, bsInvMatrix_inl, bsMatrix_inl, bsInvMatrix_inl]
          dsimp only
          simp only [Equiv.symm_apply_apply,
            ifNeg hi_le, Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero, false_and,
            ↓reduceIte, and_self, zero_mul, one_mul, zero_add]
          have h1 : (r.1 = d_in + t_sh + 1) ↔ (r.1 = i.1 + t_sh) := by omega
          by_cases hc : r.1 = d_in + t_sh + 1
          · rw [ifPos hc, ifPos (h1.mp hc)]
          · rw [ifNeg hc, ifNeg (mt h1.mpr hc)]
        · intro i' _ hi_ne
          rw [Fin.sum_univ_two, bsMatrix_inl, bsMatrix_inl]
          dsimp only
          have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
          simp [hi_le, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- Case 2: (.inl i, .inr r)
      by_cases hi_le : i.1 ≤ d_in
      · -- B_{d_in} supported at (i, 0), where α = 0 makes C_{d_out} (inr r, (_, 0)) = 0!
        have hnot : ¬ (i.1 = d_in + 1 ∧ t_sh < S_deg ∧ r.1 = d_in + t_sh) := by omega
        rw [ifNeg hnot]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        rw [Fin.sum_univ_two, bsMatrix_inl, bsInvMatrix_inr, bsMatrix_inl, bsInvMatrix_inr]
        dsimp only
        simp [hi_le]
      · -- i.1 = d_in + 1: B_{d_in} supported ONLY at (d_in, 1)!
        have hi_eq : i.1 = d_in + 1 := by have := i.2; omega
        rw [Finset.sum_eq_single ⟨d_in, by omega⟩]
        · rw [Fin.sum_univ_two, bsMatrix_inl, bsInvMatrix_inr, bsMatrix_inl, bsInvMatrix_inr]
          dsimp only
          simp only [Equiv.symm_apply_apply,
            ifNeg hi_le, Fin.val_zero, Fin.val_one, zero_ne_one, false_and, ↓reduceIte,
            and_self, zero_mul, one_mul, zero_add, true_and]
          have hr_lt : r.1 < d_out := r.2
          have hiff : (r.1 = d_in + t_sh) ↔
              (i.1 = d_in + 1 ∧ t_sh < S_deg ∧ r.1 = d_in + t_sh) := by
            dsimp [d_in, d_out] at hr_lt hi_eq ⊢
            constructor <;> intro h <;> omega
          by_cases hc : r.1 = d_in + t_sh
          · rw [ifPos hc, ifPos (hiff.mp hc)]
          · rw [ifNeg hc, ifNeg (mt hiff.mpr hc)]
        · intro i' _ hi_ne
          rw [Fin.sum_univ_two, bsMatrix_inl, bsMatrix_inl]
          dsimp only
          have hne : i'.1 ≠ d_in := Fin.val_ne_of_ne hi_ne
          simp [hi_le, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    · -- Case 3: (.inr j, .inl r) -> +1 at (j, 1) (gives [r = j + t_sh + 1]) and -1 at (j + 1, 0)
      -- (gives -[r = j + 1 + t_sh]), canceling to 0!!
      have hsplit : ∀ i' : Fin (d_in + 1),
          ∑ α : Fin 2,
            binarySplitMatrix F d_in (finProdFinEquiv (i', α)) (finSumFinEquiv (.inr j)) *
              binarySplitInvMatrix F d_out (finSumFinEquiv (.inl r))
                (finProdFinEquiv (⟨i'.1 + t_sh, by dsimp [d_out]; have := i'.2; omega⟩, α)) =
          (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : F) else 0) +
          (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : F) else 0) := by
        intro i'
        rw [Fin.sum_univ_two, bsMatrix_inr, bsInvMatrix_inl, bsMatrix_inr, bsInvMatrix_inl]
        dsimp only
        simp only [Equiv.symm_apply_apply,
          Fin.val_zero, Fin.val_one, zero_ne_one, false_and, ↓reduceIte, true_and, one_ne_zero]
        by_cases h1 : i'.1 = j.1 + 1 <;> by_cases h2 : i'.1 = j.1 <;>
          by_cases h3 : r.1 = j.1 + 1 + t_sh
        all_goals
          try (exfalso; omega)
        · rw [ifPos (show r.1 = i'.1 + t_sh by omega)]; simp [h1, h3]
        · rw [ifNeg (show r.1 ≠ i'.1 + t_sh by omega)]; simp [h1, h3]
        · rw [ifPos (show r.1 = i'.1 + t_sh + 1 by omega)]; simp [h2, h3]
        · rw [ifNeg (show r.1 ≠ i'.1 + t_sh + 1 by omega)]; simp [h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs1 : ∑ i' : Fin (d_in + 1),
          (if i'.1 = j.1 + 1 ∧ r.1 = j.1 + 1 + t_sh then (-1 : F) else 0) =
          if r.1 = j.1 + 1 + t_sh then -1 else 0 := by
        rw [Finset.sum_eq_single ⟨j.1 + 1, by have := j.2; omega⟩]
        · simp
        · intro i' _ hi; simp [Fin.val_ne_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : ∑ i' : Fin (d_in + 1),
          (if i'.1 = j.1 ∧ r.1 = j.1 + 1 + t_sh then (1 : F) else 0) =
          if r.1 = j.1 + 1 + t_sh then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
        · simp
        · intro i' _ hi; simp [Fin.val_ne_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]; split_ifs <;> ring
    · -- Case 4: (.inr j, .inr r) -> C_{d_out} (inr r, (_, 0)) = 0, so only (j, 1) contributes!
      rw [Finset.sum_eq_single ⟨j.1, by have := j.2; omega⟩]
      · rw [Fin.sum_univ_two, bsMatrix_inr, bsInvMatrix_inr, bsMatrix_inr, bsInvMatrix_inr]
        dsimp only
        simp
      · intro i' _ hi_ne
        rw [Fin.sum_univ_two, bsMatrix_inr, bsInvMatrix_inr, bsMatrix_inr, bsInvMatrix_inr]
        dsimp only
        have hne : i'.1 ≠ j.1 := Fin.val_ne_of_ne hi_ne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Now apply degeneratesTo_of_weights on T_iso with w u (inr _) = -1 and w v (inr _) = +1!
  let uSum : Fin (tgtArr.dims u) → Fin (d_in + 2) ⊕ Fin d_in :=
    fun x ↦ finSumFinEquiv.symm (Fin.cast hdim_u_tgt x)
  let vSum : Fin (tgtArr.dims v) → Fin (d_out + 2) ⊕ Fin d_out :=
    fun x ↦ finSumFinEquiv.symm (Fin.cast hdim_v_tgt x)
  let w : ∀ d : Fin n, Fin (T_iso.dims d) → ℤ := fun d x ↦
    if hdu : d = u then
      match uSum (Fin.cast (congrArg tgtArr.dims hdu) x) with
      | .inl _ => 0
      | .inr _ => -1
    else if hdv : d = v then
      match vSum (Fin.cast (congrArg tgtArr.dims hdv) x) with
      | .inl _ => 0
      | .inr _ => 1
    else 0
  have hsum_w : ∀ idx : ∀ d : Fin n, Fin (T_iso.dims d),
      ∑ d : Fin n, w d (idx d) = w u (idx u) + w v (idx v) := by
    intro idx
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ d ∈ (Finset.univ.erase u).erase v, w d (idx d) = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by
        have hdv' : d ≠ v := Finset.ne_of_mem_erase hd
        have hdu' : d ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
        simp [w, hdu', hdv']
    rw [hrest, add_zero]
  have hw_u : ∀ x : Fin (tgtArr.dims u),
      w u x = match uSum x with | .inl _ => 0 | .inr _ => -1 :=
    fun _ ↦ difPos rfl
  have hw_v : ∀ x : Fin (tgtArr.dims v),
      w v x = match vSum x with | .inl _ => 0 | .inr _ => 1 :=
    fun _ ↦ (difNeg huv.symm).trans (difPos rfl)
  have hmin : ∀ idx : ∀ d, Fin (T_iso.dims d), T_iso.entry idx ≠ 0 →
      (0 : ℤ) ≤ ∑ d : Fin n, w d (idx d) := by
    intro idx hnz
    rw [hsum_w, hw_u (idx u), hw_v (idx v)]
    have hent := hT_iso_entry idx
    change T_iso.entry idx =
      match uSum (idx u), vSum (idx v) with
      | .inl i, .inl r => if r.1 = i.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, _⟩).1 then 1 else 0
      | .inr _, .inl _ => 0
      | .inr j, .inr r => if r.1 = j.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, _⟩).1 then 1 else 0
      | .inl i, .inr r =>
        if i.1 = d_in + 1 ∧ (∑ j : Fin (n - 2), (idx ⟨j.1, _⟩).1) < S_deg ∧
            r.1 = d_in + ∑ j : Fin (n - 2), (idx ⟨j.1, _⟩).1 then 1 else 0 at hent
    rcases hu_s : uSum (idx u) with i | j <;>
      rcases hv_s : vSum (idx v) with r | r <;> dsimp only
    · omega
    · omega
    · rw [hu_s, hv_s] at hent; exact absurd hent hnz
    · omega
  have hdeg_wt := PaperLib.TensorSemiring.degeneratesTo_of_weights T_iso w 0 hmin
  -- Show the weight-0 array represents the same tensor as tgtArr!
  have hkept_eq : ofArray (TensorArray.mk T_iso.dims T_iso.dims_pos
      fun idx ↦ if ∑ d : Fin n, w d (idx d) = 0 then T_iso.entry idx else 0) =
      ofArray tgtArr := by
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
      ⟨fun d ↦ finCongr (rfl : tgtArr.dims d = T_iso.dims d), fun idx ↦ ?_⟩
    symm
    set tidx : ∀ d : Fin n, Fin (T_iso.dims d) :=
      fun d ↦ Fin.cast (rfl : tgtArr.dims d = T_iso.dims d) (idx d)
    change (if ∑ d : Fin n, w d (tidx d) = 0 then T_iso.entry tidx else 0) = tgtArr.entry idx
    have hwu_t : w u (tidx u) = match uSum (idx u) with | .inl _ => 0 | .inr _ => -1 :=
      hw_u (idx u)
    have hwv_t : w v (tidx v) = match vSum (idx v) with | .inl _ => 0 | .inr _ => 1 :=
      hw_v (idx v)
    rw [hsum_w tidx, hwu_t, hwv_t]
    have hent : T_iso.entry tidx =
        match uSum (idx u), vSum (idx v) with
        | .inl i, .inl r => if r.1 = i.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then 1 else 0
        | .inr _, .inl _ => 0
        | .inr j, .inr r => if r.1 = j.1 + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then 1 else 0
        | .inl i, .inr r =>
          if i.1 = d_in + 1 ∧ (∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1) < S_deg ∧
              r.1 = d_in + ∑ j : Fin (n - 2), (idx ⟨j.1, by omega⟩).1 then 1 else 0 :=
      hT_iso_entry idx
    -- Compare with tgtArr.entry idx without unfolding tgtArr.dims!
    have htgt_e := alignedPartialSum_entry_eq zero_lt_two shared hshared blocks halign idx
    dsimp only at htgt_e
    rw [htgt_e, Fin.sum_univ_two]
    have hoff0_u : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 = 0 :=
      PaperLib.TensorArray.sectorOffset_zero _
    have hoff0_v : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 = 0 :=
      PaperLib.TensorArray.sectorOffset_zero _
    have hbu0 : (blocks 0).dims u = d_in + 2 := by
      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
      simp [blocks, extendLast, hu1, u, d_in]; omega
    have hbv0 : (blocks 0).dims v = d_out + 2 := by
      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
      simp [blocks, hv1, hout_x (b + 1) (by omega), d_out]; omega
    have hoff1_u : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 = d_in + 2 := by
      simpa [hbu0] using PaperLib.TensorArray.sectorOffset_add_one
        (fun h ↦ (blocks h).dims u) (0 : Fin 2) (by decide)
    have hoff1_v : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 = d_out + 2 := by
      simpa [hbv0] using PaperLib.TensorArray.sectorOffset_add_one
        (fun h ↦ (blocks h).dims v) (0 : Fin 2) (by decide)
    have hbu1 : (blocks 1).dims u = d_in := by
      have hu1 : u.1 < n - 1 := by dsimp [u]; omega
      simp [blocks, extendLast, hu1, u, d_in]
    have hbv1 : (blocks 1).dims v = d_out := by
      have hv1 : ¬ v.1 < n - 1 := by dsimp [v]; omega
      simp [blocks, hv1, hout_x (b - 1) (by omega), d_out]; omega
    -- Also helper: for any block h ∈ {0, 1}, sum over j : Fin (n - 1) of block coordinate equals
    -- (u_loc) + ∑_{j < n - 2} (idx j).1!
    have hsum_in_loc : ∀ {x : ℕ} {hx : 0 < x}
        (bidx : ∀ d : Fin n, Fin ((polyMulArray F (extendLast x) (hext x hx)).dims d)),
        (∑ j : Fin (n - 1), (bidx ⟨j.1, by omega⟩).1) =
          (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1 := by
      intro x hx bidx
      have hn1 : (n - 2) + 1 = n - 1 := by omega
      let e : Fin ((n - 2) + 1) ≃ Fin (n - 1) := finCongr hn1
      rw [← e.sum_comp, Fin.sum_univ_castSucc, add_comm]
      rfl
    have hblk0_entry : ∀ bidx : ∀ d : Fin n, Fin ((blocks 0).dims d),
        (blocks 0).entry bidx =
          if (bidx v).1 =
            (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1 then 1 else 0 := by
      intro bidx
      let p0 : ∀ d : Fin n, Fin ((polyMulArray F (extendLast (b + 1))
        (hext (b + 1) (by omega))).dims d) := fun d ↦ Fin.cast rfl (bidx d)
      change (polyMulArray F (extendLast (b + 1)) (hext (b + 1) (by omega))).entry p0 = _
      rw [polyMulArray_entry_eq]
      dsimp only
      rw [hsum_in_loc (hx := by omega) p0]
      rfl
    have hblk1_entry : ∀ bidx : ∀ d : Fin n, Fin ((blocks 1).dims d),
        (blocks 1).entry bidx =
          if (bidx v).1 =
            (bidx u).1 + ∑ j : Fin (n - 2), (bidx ⟨j.1, by omega⟩).1 then 1 else 0 := by
      intro bidx
      let p1 : ∀ d : Fin n, Fin ((polyMulArray F (extendLast (b - 1))
        (hext (b - 1) (by omega))).dims d) := fun d ↦ Fin.cast rfl (bidx d)
      change (polyMulArray F (extendLast (b - 1)) (hext (b - 1) (by omega))).entry p1 = _
      rw [polyMulArray_entry_eq]
      dsimp only
      rw [hsum_in_loc (hx := by omega) p1]
      rfl
    rcases hu_s : uSum (idx u) with i | j <;>
      rcases hv_s : vSum (idx v) with r | r <;> dsimp only
    · -- (.inl i, .inl r): w = 0 + 0 = 0, sector 0!
      have hi_val : (idx u).1 = i.1 := by
        have := congrArg finSumFinEquiv hu_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      have hr_val : (idx v).1 = r.1 := by
        have := congrArg finSumFinEquiv hv_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      rw [ifPos (by norm_num), hent, hu_s, hv_s]
      have hsec0 : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 +
            (blocks 0).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 +
            (blocks 0).dims v := by
        rw [hoff0_u, hoff0_v, hbu0, hbv0, hi_val, hr_val]
        exact ⟨Nat.zero_le _, by have := i.2; omega, Nat.zero_le _, by have := r.2; omega⟩
      have hnot_sec1 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 ≤
        (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 +
            (blocks 1).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 +
            (blocks 1).dims v) := by
        rw [hoff1_u, hi_val]; have := i.2; omega
      rw [difPos hsec0, difNeg hnot_sec1, add_zero, hblk0_entry,
        alignedSectorIdx_v, alignedSectorIdx_u, alignedSectorIdx_shared_sum,
        hoff0_v, hoff0_u, Nat.sub_zero, Nat.sub_zero, hr_val, hi_val]
    · -- (.inl i, .inr r): w = 0 + 1 = 1 ≠ 0, and cross-sector in tgtArr = 0!
      have hi_val : (idx u).1 = i.1 := by
        have := congrArg finSumFinEquiv hu_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      have hr_val : (idx v).1 = (d_out + 2) + r.1 := by
        have := congrArg finSumFinEquiv hv_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      rw [ifNeg (by norm_num)]
      have hnot0 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 +
            (blocks 0).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 +
            (blocks 0).dims v) := by
        rw [hoff0_v, hbv0, hr_val]; omega
      have hnot1 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 +
            (blocks 1).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 +
            (blocks 1).dims v) := by
        rw [hoff1_u, hi_val]; have := i.2; omega
      rw [difNeg hnot0, difNeg hnot1, add_zero]
    · -- (.inr j, .inl r): w = -1 + 0 = -1 ≠ 0, and cross-sector in tgtArr = 0!
      have hj_val : (idx u).1 = (d_in + 2) + j.1 := by
        have := congrArg finSumFinEquiv hu_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      have hr_val : (idx v).1 = r.1 := by
        have := congrArg finSumFinEquiv hv_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      rw [ifNeg (by norm_num)]
      have hnot0 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 +
            (blocks 0).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 +
            (blocks 0).dims v) := by
        rw [hoff0_u, hbu0, hj_val]; omega
      have hnot1 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 +
            (blocks 1).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 +
            (blocks 1).dims v) := by
        rw [hoff1_v, hr_val]; have := r.2; omega
      rw [difNeg hnot0, difNeg hnot1, add_zero]
    · -- (.inr j, .inr r): w = -1 + 1 = 0, sector 1!
      have hj_val : (idx u).1 = (d_in + 2) + j.1 := by
        have := congrArg finSumFinEquiv hu_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      have hr_val : (idx v).1 = (d_out + 2) + r.1 := by
        have := congrArg finSumFinEquiv hv_s
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Fin.val this
      rw [ifPos (by norm_num), hent, hu_s, hv_s]
      have hnot0 : ¬ (PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 0 +
            (blocks 0).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 0 +
            (blocks 0).dims v) := by
        rw [hoff0_u, hbu0, hj_val]; omega
      have hsec1 : PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 ≤ (idx u).1 ∧
          (idx u).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims u) 1 +
            (blocks 1).dims u ∧
          PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset (fun h ↦ (blocks h).dims v) 1 +
            (blocks 1).dims v := by
        rw [hoff1_u, hoff1_v, hbu1, hbv1, hj_val, hr_val]
        exact ⟨by omega, by have := j.2; omega, by omega, by have := r.2; omega⟩
      rw [difNeg hnot0, difPos hsec1, zero_add, hblk1_entry,
        alignedSectorIdx_v, alignedSectorIdx_u, alignedSectorIdx_shared_sum,
        hoff1_v, hoff1_u, hr_val, hj_val, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hdeg_wt' : DegeneratesTo (ofArray tgtArr) (ofArray T_iso) := hkept_eq ▸ hdeg_wt
  have hiso_le : ofArray T_iso ≤ ofArray srcArr :=
    (PaperLib.TensorSemiring.Isomorphic.of_array hiso).le
  rw [hsrc_eq] at hiso_le
  exact hdeg_wt'.trans (PaperLib.TensorSemiring.DegeneratesTo.of_le hiso_le)

/-- **Lemma 4.5 (`lem:concavity`)**: discrete concavity of the symmetric spectral profile `P_φ` in
every input coordinate `j : Fin (n - 1)` when `2 ≤ a j`. -/
theorem lem_concavity {n : ℕ} {F : Type*} [Field F]
    (φ : TensorSpectrum n F) [Fact (3 ≤ n)] (a : Fin (n - 1) → ℕ) (ha : ∀ k, 0 < a k)
    (j : Fin (n - 1)) (haj : 2 ≤ a j) :
    symmetricSpectralProfile φ (Function.update a j (a j + 1))
        (fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact ha k) +
      symmetricSpectralProfile φ (Function.update a j (a j - 1))
        (fun k ↦ by
          by_cases hk : k = j
          · subst hk; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hk]; exact ha k) ≤
      2 * symmetricSpectralProfile φ a ha := by
  have hn3 : 3 ≤ n := Fact.out
  obtain ⟨hpos_prof, hsym_prof, _, _⟩ := lem_profile_basic φ
  -- First prove for the last input coordinate j_last = ⟨n - 2, _⟩, then deduce arbitrary j by
  -- symmetry!
  let j_last : Fin (n - 1) := ⟨n - 2, by omega⟩
  let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j j_last
  let a' : Fin (n - 1) → ℕ := a ∘ σ
  have ha' : ∀ k, 0 < a' k := fun k ↦ ha (σ k)
  have hb2 : 2 ≤ a' j_last := by dsimp [a', σ]; rw [Equiv.swap_apply_right]; exact haj
  set b := a' j_last
  let a_sh : Fin (n - 2) → ℕ := fun i ↦ a' ⟨i.1, by omega⟩
  have ha_sh : ∀ i, 0 < a_sh i := fun i ↦ ha' ⟨i.1, by omega⟩
  let extendLast (x : ℕ) : Fin (n - 1) → ℕ :=
    fun k ↦ if hk : k.1 < n - 2 then a_sh ⟨k.1, hk⟩ else x
  have hext : ∀ x : ℕ, 0 < x → ∀ k, 0 < extendLast x k :=
    fun _ hx k ↦ by
      dsimp [extendLast]
      split_ifs with hk
      · exact ha_sh ⟨k.1, hk⟩
      · exact hx
  have ha'_eq : extendLast b = a' := by
    funext k; dsimp [extendLast, a_sh, b]
    split_ifs with hk
    · rfl
    · congr 1; ext; have := k.2; dsimp [j_last]; omega
  -- Apply lem_concavity_degeneration + cor_entropy with θ = (A / (A + B), B / (A + B))!
  set A_val := symmetricSpectralProfile φ (extendLast (b + 1)) (hext (b + 1) (by omega))
  set B_val := symmetricSpectralProfile φ (extendLast (b - 1)) (hext (b - 1) (by omega))
  have hA_pos : 0 < A_val := hpos_prof _ _
  have hB_pos : 0 < B_val := hpos_prof _ _
  set θ₀ : ℝ := A_val / (A_val + B_val)
  let θ : Fin 2 → ℝ := ![θ₀, 1 - θ₀]
  have hθ_nn : ∀ i : Fin 2, 0 ≤ θ i := by
    intro i; fin_cases i
    · dsimp [θ, θ₀]; positivity
    · dsimp [θ, θ₀]
      have : A_val ≤ A_val + B_val := by linarith
      linarith [(div_le_one (by linarith : 0 < A_val + B_val)).mpr this]
  have hθ_sum : ∑ i : Fin 2, θ i = 1 := by simp [Fin.sum_univ_two, θ]
  have hdeg := lem_concavity_degeneration F a_sh ha_sh hb2
  let u : Fin n := ⟨n - 2, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  let shared : Fin n → ℕ := fun d ↦ if hd : d.1 < n - 2 then a_sh ⟨d.1, hd⟩ else 1
  have hshared : ∀ d, 0 < shared d :=
    fun d ↦ by
      dsimp [shared]
      split_ifs with hd
      · exact ha_sh ⟨d.1, hd⟩
      · exact Nat.one_pos
  let blocks : Fin 2 → TensorArray n F :=
    ![polyMulArray F (extendLast (b + 1)) (hext (b + 1) (by omega)),
      polyMulArray F (extendLast (b - 1)) (hext (b - 1) (by omega))]
  have hblocks_nz : ∀ i : Fin 2, (blocks i).IsNonzero := by
    intro i; fin_cases i
    · dsimp [blocks]; exact polyMulArray_isNonzero F _ (hext (b + 1) (by omega))
    · dsimp [blocks]; exact polyMulArray_isNonzero F _ (hext (b - 1) (by omega))
  have halign : ∀ (i : Fin 2) (d : Fin n), d.1 < n - 2 → (blocks i).dims d = shared d := by
    intro i d hd; have hd1 : d.1 < n - 1 := by omega
    fin_cases i <;> simp [blocks, extendLast, shared, hd, hd1]
  -- For every π ∈ Perm (Fin n), combine cor_entropy and hdeg.spectralPoint_le!
  have hper_π : ∀ π : Equiv.Perm (Fin n),
      Real.exp (spectralEdgeWeight (permuteSpectralPoint φ π) u v * shannonEntropy θ) *
        (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b + 1)) (hext (b +
          1) (by omega)))) ^ θ₀ *
        (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b - 1)) (hext (b -
          1) (by omega)))) ^ (1 - θ₀) ≤
      (2 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
        permuteSpectralPoint φ π (polyMulTensor F (extendLast b) (hext b (by omega))) := by
    intro π
    have hent := cor_entropy F zero_lt_two shared hshared blocks hblocks_nz halign
      (permuteSpectralPoint φ π) θ hθ_nn hθ_sum
    dsimp only at hent
    rw [Fin.prod_univ_two] at hent
    have h1 := hdeg.spectralPoint_le (permuteSpectralPoint φ π)
    rw [(permuteSpectralPoint φ π).map_mul,
      ((lem_edge_weights (permuteSpectralPoint φ π)).1 huv).2.2 (by decide : 1 ≤ 2),
      Nat.cast_ofNat, mul_comm _ ((2 : ℝ) ^ _)] at h1
    simpa [blocks, polyMulTensor_eq_ofArray, θ, mul_assoc] using hent.trans h1
  -- Multiply over π ∈ Perm (Fin n) and raise to 1 / (n! * t_φ)!
  have ht_pos : 0 < avgSpectralEdgeWeight φ := avgSpectralEdgeWeight_pos φ
  have hnf_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  set inv_nt : ℝ := 1 / ((Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ)
  have hinv_pos : 0 < inv_nt := by dsimp [inv_nt]; positivity
  have hprod_le :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (spectralEdgeWeight (permuteSpectralPoint φ π) u v * shannonEntropy θ) *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b + 1)) (hext (b +
            1) (by omega)))) ^ θ₀ *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b - 1)) (hext (b -
            1) (by omega)))) ^ (1 - θ₀)) ^ inv_nt ≤
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
          permuteSpectralPoint φ π
            (polyMulTensor F (extendLast b) (hext b (by omega)))) ^ inv_nt := by
    refine Real.rpow_le_rpow (Finset.prod_nonneg fun π _ ↦ ?_)
      (Finset.prod_le_prod₀ (fun π _ ↦ ?_) (fun π _ ↦ hper_π π)) hinv_pos.le
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _))
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _)
    · refine mul_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _))
        (Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg _) _)
  -- Simplify RHS to 2 * P_φ(extendLast b) and LHS to exp(H(θ)) * A_val^θ₀ * B_val^(1 - θ₀) = A_val
  -- + B_val!
  have hRHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        (2 : ℝ) ^ (spectralEdgeWeight (permuteSpectralPoint φ π) u v) *
          permuteSpectralPoint φ π (polyMulTensor F (extendLast b) (hext b (by omega)))) ^ inv_nt =
      2 * symmetricSpectralProfile φ (extendLast b) (hext b (by omega)) := by
    rw [Finset.prod_mul_distrib,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _),
      ← Real.rpow_sum_of_pos zero_lt_two, sum_perm_spectralEdgeWeight φ huv,
      ← Real.rpow_mul zero_le_two, mul_one_div_cancel (mul_pos hnf_pos ht_pos).ne', Real.rpow_one]
    rfl
  have hLHS_eq :
      (∏ π : Equiv.Perm (Fin n),
        Real.exp (spectralEdgeWeight (permuteSpectralPoint φ π) u v * shannonEntropy θ) *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b + 1)) (hext (b +
            1) (by omega)))) ^ θ₀ *
          (permuteSpectralPoint φ π (polyMulTensor F (extendLast (b - 1)) (hext (b -
            1) (by omega)))) ^ (1 - θ₀)) ^ inv_nt =
      Real.exp (shannonEntropy θ) * A_val ^ θ₀ * B_val ^ (1 - θ₀) := by
    have hrpow_nn : ∀ t : ℝ, ∀ u_t : TensorSemiring n F,
        0 ≤ ∏ π : Equiv.Perm (Fin n), ((permuteSpectralPoint φ π) u_t) ^ t :=
      fun t u_t ↦ Finset.prod_nonneg fun π _ ↦
        Real.rpow_nonneg ((permuteSpectralPoint φ π).apply_nonneg u_t) t
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) (hrpow_nn _ _))
        (hrpow_nn _ _),
      Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) (hrpow_nn _ _),
      ← Real.exp_sum, ← Finset.sum_mul, sum_perm_spectralEdgeWeight φ huv,
      ← Real.exp_mul,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _) _,
      Real.finsetProd_rpow Finset.univ _
        (fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _) _,
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _),
      ← Real.rpow_mul (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _),
      mul_comm θ₀ inv_nt, mul_comm (1 - θ₀) inv_nt,
      Real.rpow_mul (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _),
      Real.rpow_mul (Finset.prod_nonneg fun π _ ↦ (permuteSpectralPoint φ π).apply_nonneg _)]
    have hexp_simp : (Nat.factorial n : ℝ) * avgSpectralEdgeWeight φ * shannonEntropy θ * inv_nt =
        shannonEntropy θ := by
      dsimp [inv_nt]; field_simp [hnf_pos.ne', ht_pos.ne']
    rw [hexp_simp]
    rfl
  -- Compute Real.exp (shannonEntropy θ) * A_val ^ θ₀ * B_val ^ (1 - θ₀) = A_val + B_val!
  have hopt_θ : Real.exp (shannonEntropy θ) * A_val ^ θ₀ * B_val ^ (1 - θ₀) = A_val + B_val := by
    have h1mθ : 1 - θ₀ = B_val / (A_val + B_val) := by
      dsimp [θ₀]; field_simp [(add_pos hA_pos hB_pos).ne']; ring
    have hθ_pos : 0 < θ₀ := div_pos hA_pos (add_pos hA_pos hB_pos)
    have h1mθ_pos : 0 < 1 - θ₀ := by rw [h1mθ]; exact div_pos hB_pos (add_pos hA_pos hB_pos)
    rw [shannonEntropy_eq]
    dsimp [θ]
    rw [Fin.sum_univ_two]
    dsimp
    rw [Real.rpow_def_of_pos hA_pos, Real.rpow_def_of_pos hB_pos, ← Real.exp_add, ← Real.exp_add]
    have harg : (-(θ₀ * Real.log θ₀ + (1 - θ₀) * Real.log (1 - θ₀)) +
        Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀)) =
        Real.log (A_val + B_val) := by
      have hl1 : Real.log A_val - Real.log θ₀ = Real.log (A_val + B_val) := by
        dsimp [θ₀]
        rw [Real.log_div hA_pos.ne' (add_pos hA_pos hB_pos).ne']
        ring
      have hl2 : Real.log B_val - Real.log (1 - θ₀) = Real.log (A_val + B_val) := by
        rw [h1mθ, Real.log_div hB_pos.ne' (add_pos hA_pos hB_pos).ne']
        ring
      calc -(θ₀ * Real.log θ₀ + (1 - θ₀) * Real.log (1 - θ₀)) +
            Real.log A_val * θ₀ + Real.log B_val * (1 - θ₀)
          = θ₀ * (Real.log A_val - Real.log θ₀) +
              (1 - θ₀) * (Real.log B_val - Real.log (1 - θ₀)) := by ring
        _ = θ₀ * Real.log (A_val + B_val) + (1 - θ₀) * Real.log (A_val + B_val) := by
            rw [hl1, hl2]
        _ = Real.log (A_val + B_val) := by ring
    rw [harg, Real.exp_log (add_pos hA_pos hB_pos)]
  rw [hLHS_eq, hopt_θ, hRHS_eq] at hprod_le
  -- Finally relate extendLast (b ± 1) and extendLast b back to Function.update a j (a j ± 1) and a
  -- via σ!
  have hupd_eq : ∀ x : ℕ, (hq : 0 < x) →
      extendLast x = (Function.update a j x) ∘ σ := by
    intro x _
    funext k
    dsimp [extendLast, a_sh, a', Function.comp_apply]
    by_cases hk : k.1 < n - 2
    · rw [ifPos hk]
      have hk_ne : k ≠ j_last := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp [j_last] at hv
        omega
      have hσk_ne : σ k ≠ j :=
        fun h ↦ hk_ne (σ.injective (h.trans (Equiv.swap_apply_right j j_last).symm))
      rw [Function.update_of_ne hσk_ne]
    · rw [ifNeg hk]
      have hk_eq : k = j_last := Fin.ext (by have := k.2; dsimp [j_last]; omega)
      subst hk_eq
      dsimp [σ]
      rw [Equiv.swap_apply_right, Function.update_self]
  have hprof_congr : ∀ {x₁ x₂ : Fin (n - 1) → ℕ} (_hx : x₁ = x₂) (hx₁) (hx₂),
      symmetricSpectralProfile φ x₁ hx₁ = symmetricSpectralProfile φ x₂ hx₂ := by
    rintro x₁ _ rfl _ _; rfl
  have ha_plus : ∀ k, 0 < Function.update a j (a j + 1) k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact ha k
  have ha_minus : ∀ k, 0 < Function.update a j (a j - 1) k := fun k ↦ by
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact ha k
  have hprof_plus : A_val = symmetricSpectralProfile φ (Function.update a j (a j + 1)) ha_plus := by
    have hb_eq : b = a j := by dsimp [b, a', σ]; rw [Equiv.swap_apply_right]
    have he := hupd_eq (b + 1) (by omega)
    exact (hprof_congr (by rw [he, hb_eq]) _ _).trans
      (hsym_prof (Function.update a j (a j + 1)) ha_plus σ)
  have hprof_minus :
      B_val = symmetricSpectralProfile φ (Function.update a j (a j - 1)) ha_minus := by
    have hb_eq : b = a j := by dsimp [b, a', σ]; rw [Equiv.swap_apply_right]
    have he := hupd_eq (b - 1) (by omega)
    exact (hprof_congr (by rw [he, hb_eq]) _ _).trans
      (hsym_prof (Function.update a j (a j - 1)) ha_minus σ)
  have hprof_mid : symmetricSpectralProfile φ (extendLast b) (hext b (by omega)) =
      symmetricSpectralProfile φ a ha :=
    (hprof_congr ha'_eq _ _).trans (hsym_prof a ha σ)
  change symmetricSpectralProfile φ (Function.update a j (a j + 1)) ha_plus +
      symmetricSpectralProfile φ (Function.update a j (a j - 1)) ha_minus ≤
      2 * symmetricSpectralProfile φ a ha
  linarith


end Papers.arxiv_2610_34273
