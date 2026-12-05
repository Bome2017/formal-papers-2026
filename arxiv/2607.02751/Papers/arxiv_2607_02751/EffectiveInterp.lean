module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.EffectiveBound
public import Papers.arxiv_2607_02751.ModularAlgorithm

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Linear Kernels, Rational Interpolation, and Candidate Reconstruction

This file supplies computable linear algebra and rational interpolation for **Proposition 10.1(d)**
of `arXiv:2607.02751`:
1. Signed-integer code helper `signedIntCode` over any `EffectiveField F`;
2. Certified computable nullspace basis `effKernelBasis` for arbitrary `r × n` linear systems over
   any `EffectiveField F`;
3. Decidable constructive rational interpolation `effRatInterp` over any characteristic-zero
   `EffectiveField K`;
4. Computable candidate reconstruction `effReconstructCandidate` and exact right-division
   certification `effCertifySkewFactor`.

## Main definitions

- `Papers.arxiv_2607_02751.signedIntVal`, `signedIntOfInt`, `signedIntCode`.
- `Papers.arxiv_2607_02751.effKernelBasis`, `effRatInterp`, `effReconstructCandidate`,
  `effCertifySkewFactor`.

## Main results

- `Papers.arxiv_2607_02751.effKernelBasis_mem_ker`, `effKernelBasis_spans`,
  `comp_effKernelBasis`.
- `Papers.arxiv_2607_02751.effRatInterp_sound`, `effRatInterp_complete`, `comp_effRatInterp`.
- `Papers.arxiv_2607_02751.skewVal_effReconstructCandidate`, `comp_effReconstructCandidate`,
  `effCertifySkewFactor_iff`, `comp_effCertifySkewFactor`.
-/

public section

open scoped Polynomial NumberField
open TauCeti

namespace Papers.arxiv_2607_02751

section EffectiveLinearAndInterp

/-! ### Signed-Integer Codes over Any `EffectiveField` -/

/-- Decoding of a signed pair `(neg?, n)` to `ℤ`. -/
def signedIntVal (s : Bool × ℕ) : ℤ :=
  if s.1 then -(s.2 : ℤ) else (s.2 : ℤ)

/-- Encoding of `z : ℤ` as a signed pair `(neg?, n)`. -/
def signedIntOfInt (z : ℤ) : Bool × ℕ :=
  (decide (z < 0), z.natAbs)

theorem signedIntVal_ofInt (z : ℤ) : signedIntVal (signedIntOfInt z) = z := by
  unfold signedIntVal signedIntOfInt
  by_cases hz : z < 0
  · simp only [decide_eq_true_eq, hz, ↓reduceIte]
    rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hz), neg_neg]
  · simp only [decide_eq_true_eq, hz, ↓reduceIte]
    exact Int.natAbs_of_nonneg (not_lt.mp hz)

/-- Computable signed-integer embedding `Bool × ℕ → E.Code`. -/
def signedIntCode {F : Type*} [Field F] (E : EffectiveField F) (s : Bool × ℕ) : E.Code :=
  cond s.1 (E.neg (natCode E s.2)) (natCode E s.2)

theorem val_signedIntCode {F : Type*} [Field F] (E : EffectiveField F) (s : Bool × ℕ) :
    E.val (signedIntCode E s) = (signedIntVal s : F) := by
  cases hs : s.1
  · simp [signedIntCode, signedIntVal, hs, val_natCode]
  · simp [signedIntCode, signedIntVal, hs, E.val_neg, val_natCode]

theorem comp_signedIntCode {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable (Bool × ℕ) E.Code _ E.prim (signedIntCode E) := by
  let _ : Primcodable E.Code := E.prim
  exact Computable.cond Computable.fst
    (E.comp_neg.comp ((comp_natCode E).comp Computable.snd))
    ((comp_natCode E).comp Computable.snd)

/-! ### Certified Computable Nullspace Basis (`effKernelBasis`) -/

/-- Apply an `r × n` matrix `M : List (List E.Code)` to a column vector `v : List E.Code`. -/
def matApply {F : Type*} [Field F] (E : EffectiveField F) (n : ℕ)
    (M : List (List E.Code)) (v : List E.Code) : List E.Code :=
  M.map fun row =>
    E.sumList ((List.range n).map fun j => E.mul (row.getD j E.zero) (v.getD j E.zero))

/-- `(i, c)` entry of the matrix product `L * M` (summing over `r < M.length`). -/
def matMulEntry {F : Type*} [Field F] (E : EffectiveField F)
    (M L : List (List E.Code)) (i c : ℕ) : E.Code :=
  E.sumList ((List.range M.length).map fun r =>
    E.mul ((L.getD i []).getD r E.zero) ((M.getD r []).getD c E.zero))

/-- Boolean check that a list of natural numbers has no duplicate entries. -/
def listNoDupBool (l : List ℕ) : Bool :=
  (List.range l.length).all fun i =>
    (List.range l.length).all fun j => (i == j) || !(l.getD i 0 == l.getD j 0)

private theorem listNoDupBool_iff (l : List ℕ) :
    listNoDupBool l = true ↔
      ∀ i < l.length, ∀ j < l.length, l.getD i 0 = l.getD j 0 → i = j := by
  simp only [listNoDupBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · intro h i hi j hj heq
    exact (h i hi j hj).resolve_right (not_not.mpr heq)
  · intro h i hi j hj
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr fun heq => hij (h i hi j hj heq)

/-- Certificate check for a nullspace basis `vs` of an `r × n` matrix `M` over `E`:
`(pivs, frees, L, vs)` partitions `{0, …, n - 1}` into pivot and free columns such that
`(L * M)_{i, pivs[j]} = δ_{i,j}`, `M * v_k = 0`, and `(v_k)_{frees[j]} = δ_{k,j}`. -/
def kernelBasisCheck {F : Type*} [Field F] (E : EffectiveField F)
    (inp : ℕ × List (List E.Code))
    (w : List ℕ × List ℕ × List (List E.Code) × List (List E.Code)) : Bool :=
  let n := inp.1
  let M := inp.2
  let pivs := w.1
  let frees := w.2.1
  let L := w.2.2.1
  let vs := w.2.2.2
  (pivs.length + frees.length == n) &&
  pivs.all (fun p => decide (p < n)) &&
  frees.all (fun f => decide (f < n)) &&
  (List.range n).all (fun c => pivs.any (· == c) || frees.any (· == c)) &&
  listNoDupBool pivs &&
  listNoDupBool frees &&
  pivs.all (fun p => !(frees.any (· == p))) &&
  (L.length == pivs.length) &&
  (List.range pivs.length).all (fun i =>
    (List.range pivs.length).all (fun j =>
      E.eqb (matMulEntry E M L i (pivs.getD j 0)) (cond (i == j) E.one E.zero))) &&
  (vs.length == frees.length) &&
  (List.range frees.length).all (fun k =>
    (matApply E n M (vs.getD k [])).all E.isZero &&
    (List.range frees.length).all (fun j =>
      E.eqb ((vs.getD k []).getD (frees.getD j 0) E.zero) (cond (k == j) E.one E.zero)))

private theorem list_sum_map_range_eq_finset {α : Type*} [AddCommMonoid α]
    (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    rfl

private theorem linearIndependent_insert_of_not_mem_span {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {n : ℕ} (col : Fin n → V) {S : Finset (Fin n)} {c : Fin n}
    (hcS : c ∉ S) (hli : LinearIndependent F (fun x : ↥S => col x))
    (hnot : col c ∉ Submodule.span F (col '' (S : Set (Fin n)))) :
    LinearIndependent F (fun x : ↥(insert c S) => col x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hsplit : ∑ x : ↥(insert c S), g x • col x =
      g ⟨c, Finset.mem_insert_self c S⟩ • col c +
        ∑ x : ↥S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • col x := by
    let e : Option ↥S ≃ ↥(insert c S) :=
      { toFun := fun o => o.elim ⟨c, Finset.mem_insert_self c S⟩
          fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        invFun := fun y => if h : y.1 = c then none
          else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left h⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x =>
            have hne : x.1 ≠ c := fun h => hcS (h ▸ x.2)
            simp [hne]
        right_inv := fun y => by
          by_cases h : y.1 = c
          · simp only [h, ↓reduceDIte, Option.elim_none]
            exact Subtype.ext h.symm
          · simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_option]
    rfl
  rw [hsplit] at hsum
  have hgc0 : g ⟨c, Finset.mem_insert_self c S⟩ = 0 := by
    by_contra hne
    have hmem : col c ∈ Submodule.span F (col '' (S : Set (Fin n))) := by
      have h1 : col c = ∑ x : ↥S,
          (-(g ⟨c, Finset.mem_insert_self c S⟩)⁻¹ *
            g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • col x := by
        have heq : g ⟨c, Finset.mem_insert_self c S⟩ • col c =
            -(∑ x : ↥S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • col x) :=
          eq_neg_of_add_eq_zero_left hsum
        calc col c = (g ⟨c, Finset.mem_insert_self c S⟩)⁻¹ •
              (g ⟨c, Finset.mem_insert_self c S⟩ • col c) := by rw [inv_smul_smul₀ hne]
          _ = (g ⟨c, Finset.mem_insert_self c S⟩)⁻¹ •
                (-(∑ x : ↥S, g ⟨x.1, Finset.mem_insert_of_mem x.2⟩ • col x)) := by rw [heq]
          _ = ∑ x : ↥S, (-(g ⟨c, Finset.mem_insert_self c S⟩)⁻¹ *
                g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) • col x := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, neg_mul, neg_smul]
      rw [h1]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
    exact hnot hmem
  rw [hgc0, zero_smul, zero_add] at hsum
  have hrest := Fintype.linearIndependent_iff.mp hli
    (fun x : ↥S => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩) hsum
  intro x
  by_cases hx : x.1 = c
  · have hxeq : x = ⟨c, Finset.mem_insert_self c S⟩ := Subtype.ext hx
    rw [hxeq, hgc0]
  · exact hrest ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

private theorem exists_maximal_linIndep_cols {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} (col : Fin n → V) :
    ∃ S : Finset (Fin n),
      LinearIndependent F (fun x : ↥S => col x) ∧
      ∀ c : Fin n, col c ∈ Submodule.span F (col '' (S : Set (Fin n))) := by
  classical
  let good : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S => LinearIndependent F (fun x : ↥S => col x)
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    linearIndependent_empty_type⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image good Finset.card hne
  have hS_li : LinearIndependent F (fun x : ↥S => col x) := (Finset.mem_filter.mp hS_mem).2
  refine ⟨S, hS_li, fun c => ?_⟩
  by_cases hcS : c ∈ S
  · exact Submodule.subset_span ⟨c, hcS, rfl⟩
  · by_contra hnot
    have hins : insert c S ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      linearIndependent_insert_of_not_mem_span col hcS hS_li hnot⟩
    have hle := hS_max (insert c S) hins
    rw [Finset.card_insert_of_notMem hcS] at hle
    omega

private theorem kernelBasisCheck_dom {F : Type*} [Field F] (E : EffectiveField F)
    (inp : ℕ × List (List E.Code)) :
    ∃ w, kernelBasisCheck E inp w = true := by
  classical
  rcases inp with ⟨n, M⟩
  let col : Fin n → (Fin M.length → F) := fun c i => E.val ((M.getD i.1 []).getD c.1 E.zero)
  obtain ⟨S, hS_li, hS_span⟩ := exists_maximal_linIndep_cols (F := F) col
  let pivsFin : List (Fin n) := S.toList
  let freesFin : List (Fin n) := (Finset.univ \ S).toList
  let pivs : List ℕ := pivsFin.map Fin.val
  let frees : List ℕ := freesFin.map Fin.val
  have hp_nodup : pivsFin.Nodup := Finset.nodup_toList S
  have hf_nodup : freesFin.Nodup := Finset.nodup_toList _
  have hp_len : pivs.length = S.card := by simp [pivs, pivsFin]
  have hf_len : frees.length = (Finset.univ \ S).card := by simp [frees, freesFin]
  have hcard_sum : pivs.length + frees.length = n := by
    rw [hp_len, hf_len, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    omega
  have hpiv_idx : ∀ j : Fin pivs.length, j.1 < pivsFin.length := fun j => by
    have := j.2; simp only [pivs, List.length_map] at this; exact this
  have hfree_idx : ∀ k : Fin frees.length, k.1 < freesFin.length := fun k => by
    have := k.2; simp only [frees, List.length_map] at this; exact this
  let pivAt : Fin pivs.length → Fin n := fun j => pivsFin[j.1]'(hpiv_idx j)
  let freeAt : Fin frees.length → Fin n := fun k => freesFin[k.1]'(hfree_idx k)
  have hpiv_mem : ∀ j : Fin pivs.length, pivAt j ∈ S := fun j =>
    Finset.mem_toList.mp (List.getElem_mem (hpiv_idx j))
  have hpiv_inj : Function.Injective pivAt := fun j1 j2 heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hp_nodup).mp heq)
  have hfree_inj : Function.Injective freeAt := fun k1 k2 heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hf_nodup).mp heq)
  have hli_piv : LinearIndependent F (fun j : Fin pivs.length => col (pivAt j)) :=
    hS_li.comp (fun j => ⟨pivAt j, hpiv_mem j⟩) fun j1 j2 heq =>
      hpiv_inj (congrArg Subtype.val heq)
  let U : (Fin pivs.length → F) →ₗ[F] (Fin M.length → F) :=
    { toFun := fun w => ∑ j : Fin pivs.length, w j • col (pivAt j)
      map_add' := fun w1 w2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a w => by simp [Finset.smul_sum, smul_smul] }
  have hU_ker : LinearMap.ker U = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff'.mp hli_piv |> fun h => by
      intro x y hxy
      have hsub : U (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h0 : ∀ j, (x - y) j = 0 := fun j =>
        h Finset.univ (x - y) (by simpa [U] using hsub) j (Finset.mem_univ j)
      ext j; exact sub_eq_zero.mp (h0 j))
  obtain ⟨G, hGU⟩ := LinearMap.exists_leftInverse_of_injective U hU_ker
  let L : List (List E.Code) := (List.range pivs.length).map fun i =>
    (List.range M.length).map fun rowIdx =>
      if hi : i < pivs.length then
        if hr : rowIdx < M.length then E.rep (G (Pi.single ⟨rowIdx, hr⟩ 1) ⟨i, hi⟩)
        else E.zero
      else E.zero
  have hfree_comb : ∀ k : Fin frees.length,
      ∃ w : Fin pivs.length → F, ∑ j : Fin pivs.length, w j • col (pivAt j) = col (freeAt k) := by
    intro k
    have hmem : col (freeAt k) ∈ Submodule.span F (Set.range (col ∘ pivAt)) := by
      have hsub : col '' (S : Set (Fin n)) ⊆ Set.range (col ∘ pivAt) := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hs)
        exact ⟨⟨idx, by simpa [pivs, pivsFin] using hidx⟩, by simp [pivAt, pivsFin, hget]⟩
      exact Submodule.span_mono hsub (hS_span (freeAt k))
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
  choose wFree hwFree using hfree_comb
  let vVec : Fin frees.length → Fin n → F := fun k c =>
    if c = freeAt k then 1
    else if h : ∃ j : Fin pivs.length, pivAt j = c then -(wFree k h.choose) else 0
  let vs : List (List E.Code) := (List.range frees.length).map fun k =>
    (List.range n).map fun c =>
      if hk : k < frees.length then
        if hc : c < n then E.rep (vVec ⟨k, hk⟩ ⟨c, hc⟩) else E.zero
      else E.zero
  refine ⟨(pivs, frees, L, vs), ?_⟩
  unfold kernelBasisCheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcard_sum, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, by simp [L]⟩, ?_⟩,
    by simp [vs]⟩, ?_⟩
  · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨c, _, rfl⟩; exact c.2
  · intro f hf; rw [List.mem_map] at hf; rcases hf with ⟨c, _, rfl⟩; exact c.2
  · intro c hc
    have hcn := List.mem_range.mp hc
    by_cases hmem : (⟨c, hcn⟩ : Fin n) ∈ S
    · left; exact ⟨c, List.mem_map.mpr ⟨⟨c, hcn⟩, Finset.mem_toList.mpr hmem, rfl⟩, rfl⟩
    · right
      exact ⟨c, List.mem_map.mpr ⟨⟨c, hcn⟩, Finset.mem_toList.mpr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩), rfl⟩, rfl⟩
  · rw [listNoDupBool_iff]
    intro i hi j hj heq
    rw [list_getD_of_lt _ _ hi, list_getD_of_lt _ _ hj] at heq
    simp only [pivs, List.getElem_map] at heq
    exact (List.Nodup.getElem_inj_iff hp_nodup).mp (Fin.ext heq)
  · rw [listNoDupBool_iff]
    intro i hi j hj heq
    rw [list_getD_of_lt _ _ hi, list_getD_of_lt _ _ hj] at heq
    simp only [frees, List.getElem_map] at heq
    exact (List.Nodup.getElem_inj_iff hf_nodup).mp (Fin.ext heq)
  · intro p hp
    rw [List.any_eq_false]
    intro f hf
    rw [beq_iff_eq]
    rw [List.mem_map] at hp hf
    rcases hp with ⟨cp, hcp, rfl⟩; rcases hf with ⟨cf, hcf, rfl⟩
    intro heq
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hcf)).2
      (Fin.ext heq.symm ▸ Finset.mem_toList.mp hcp)
  · intro i hi j hj
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    rw [E.eqb_iff, matMulEntry, E.val_sumList, List.map_map, list_sum_map_range_eq_finset]
    have hpj : pivs.getD j 0 = (pivAt ⟨j, hj'⟩).1 := by
      rw [list_getD_of_lt _ _ hj']; simp [pivs, pivAt]
    have hLi : L.getD i [] = (List.range M.length).map fun rowIdx =>
        if hi : i < pivs.length then
          if hr : rowIdx < M.length then E.rep (G (Pi.single ⟨rowIdx, hr⟩ 1) ⟨i, hi⟩)
          else E.zero
        else E.zero := by
      rw [list_getD_of_lt _ _ (by simp [L, hi'])]; simp [L]
    have hterm : ∀ rowIdx : Fin M.length,
        E.val (E.mul ((L.getD i []).getD rowIdx.1 E.zero)
          ((M.getD rowIdx.1 []).getD (pivs.getD j 0) E.zero)) =
        G (Pi.single rowIdx 1) ⟨i, hi'⟩ * col (pivAt ⟨j, hj'⟩) rowIdx := fun rowIdx => by
      rw [E.val_mul, hpj, hLi, list_getD_of_lt _ _ (by simp [rowIdx.2]), List.getElem_map,
        List.getElem_range]
      simp only [hi', rowIdx.2, ↓reduceDIte, E.val_rep, col]
    simp only [Function.comp_apply, hterm]
    have hG_col : ∑ rowIdx : Fin M.length, G (Pi.single rowIdx 1) ⟨i, hi'⟩ *
        col (pivAt ⟨j, hj'⟩) rowIdx = G (col (pivAt ⟨j, hj'⟩)) ⟨i, hi'⟩ := by
      have hdecomp : col (pivAt ⟨j, hj'⟩) =
          ∑ rowIdx : Fin M.length, col (pivAt ⟨j, hj'⟩) rowIdx • Pi.single rowIdx (1 : F) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecomp, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hG_col]
    have hU_single : col (pivAt ⟨j, hj'⟩) = U (Pi.single ⟨j, hj'⟩ 1) := by
      simp [U, Pi.single_apply]
    rw [hU_single]
    have hGU_apply := congrArg (fun f : (Fin pivs.length → F) →ₗ[F] (Fin pivs.length → F) =>
      f (Pi.single ⟨j, hj'⟩ 1) ⟨i, hi'⟩) hGU
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Pi.single_apply] at hGU_apply
    rw [hGU_apply]
    by_cases hij : i = j
    · subst hij; simp [E.val_one]
    · have hne : (⟨i, hi'⟩ : Fin pivs.length) ≠ ⟨j, hj'⟩ := fun h => hij (congrArg Fin.val h)
      simp [hne, beq_false_of_ne hij, E.val_zero]
  · intro k hk
    have hk' := List.mem_range.mp hk
    have hvsk : vs.getD k [] = (List.range n).map fun c =>
        if hk : k < frees.length then
          if hc : c < n then E.rep (vVec ⟨k, hk⟩ ⟨c, hc⟩) else E.zero
        else E.zero := by
      rw [list_getD_of_lt _ _ (by simp [vs, hk'])]; simp [vs]
    have hv_entry : ∀ c : Fin n,
        E.val ((vs.getD k []).getD c.1 E.zero) = vVec ⟨k, hk'⟩ c := fun c => by
      rw [hvsk, list_getD_of_lt _ _ (by simp [c.2]), List.getElem_map, List.getElem_range]
      simp only [hk', c.2, ↓reduceDIte, E.val_rep]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [matApply, List.mem_map] at hx
      rcases hx with ⟨row, hrow, rfl⟩
      obtain ⟨rowIdx, hrowIdx, rfl⟩ := List.getElem_of_mem hrow
      rw [E.isZero_iff, E.val_sumList, List.map_map, list_sum_map_range_eq_finset]
      have hterm : ∀ c : Fin n,
          E.val (E.mul (M[rowIdx].getD c.1 E.zero) ((vs.getD k []).getD c.1 E.zero)) =
          vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ := fun c => by
        rw [E.val_mul, hv_entry c, mul_comm]
        simp only [col, list_getD_of_lt _ _ hrowIdx]
      simp only [Function.comp_apply, hterm]
      have hsplit : ∑ c : Fin n, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ =
          ∑ c ∈ S, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ +
            ∑ c ∈ Finset.univ \ S, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      rw [hsplit]
      have hfk_notS : freeAt ⟨k, hk'⟩ ∉ S :=
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem (hfree_idx ⟨k, hk'⟩)))).2
      have hsum_free : ∑ c ∈ Finset.univ \ S, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ =
          col (freeAt ⟨k, hk'⟩) ⟨rowIdx, hrowIdx⟩ := by
        rw [Finset.sum_eq_single (freeAt ⟨k, hk'⟩)]
        · simp [vVec]
        · intro c hc hne
          have hcnotS : c ∉ S := (Finset.mem_sdiff.mp hc).2
          have hno : ¬ ∃ j : Fin pivs.length, pivAt j = c :=
            fun ⟨j, hj⟩ => hcnotS (hj ▸ hpiv_mem j)
          simp [vVec, hne, hno]
        · intro h
          exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfk_notS⟩) h
      have hsum_piv : ∑ c ∈ S, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ =
          -col (freeAt ⟨k, hk'⟩) ⟨rowIdx, hrowIdx⟩ := by
        have hbij : ∑ c ∈ S, vVec ⟨k, hk'⟩ c * col c ⟨rowIdx, hrowIdx⟩ =
            ∑ j : Fin pivs.length, vVec ⟨k, hk'⟩ (pivAt j) * col (pivAt j) ⟨rowIdx, hrowIdx⟩ := by
          symm
          refine Finset.sum_nbij pivAt (fun j _ => hpiv_mem j)
            (fun j1 _ j2 _ h => hpiv_inj h) ?_ (fun _ _ => rfl)
          intro c hc
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hc)
          exact ⟨⟨idx, by simpa [pivs, pivsFin] using hidx⟩, Finset.mem_univ _,
            by simp [pivAt, pivsFin, hget]⟩
        rw [hbij]
        have hterm_piv : ∀ j : Fin pivs.length,
            vVec ⟨k, hk'⟩ (pivAt j) * col (pivAt j) ⟨rowIdx, hrowIdx⟩ =
            -(wFree ⟨k, hk'⟩ j * col (pivAt j) ⟨rowIdx, hrowIdx⟩) := fun j => by
          have hne : pivAt j ≠ freeAt ⟨k, hk'⟩ := fun h => hfk_notS (h ▸ hpiv_mem j)
          have hex : ∃ j' : Fin pivs.length, pivAt j' = pivAt j := ⟨j, rfl⟩
          have hch : hex.choose = j := hpiv_inj hex.choose_spec
          simp [vVec, hne, hex, hch]
        simp only [hterm_piv, Finset.sum_neg_distrib]
        congr 1
        have hrow_eval := congrFun (hwFree ⟨k, hk'⟩) ⟨rowIdx, hrowIdx⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hrow_eval
      rw [hsum_piv, hsum_free, neg_add_cancel]
    · intro j hj
      have hj' := List.mem_range.mp hj
      have hfj : frees.getD j 0 = (freeAt ⟨j, hj'⟩).1 := by
        rw [list_getD_of_lt _ _ hj']; simp [frees, freeAt]
      rw [E.eqb_iff, hfj, hv_entry (freeAt ⟨j, hj'⟩)]
      have hfj_notS : freeAt ⟨j, hj'⟩ ∉ S :=
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem (hfree_idx ⟨j, hj'⟩)))).2
      have hno : ¬ ∃ p : Fin pivs.length, pivAt p = freeAt ⟨j, hj'⟩ :=
        fun ⟨p, hp⟩ => hfj_notS (hp ▸ hpiv_mem p)
      by_cases hkj : k = j
      · subst hkj; simp [vVec, E.val_one]
      · have hne : freeAt ⟨j, hj'⟩ ≠ freeAt ⟨k, hk'⟩ :=
          fun h => hkj (congrArg Fin.val (hfree_inj h)).symm
        simp [vVec, hne, hno, beq_false_of_ne hkj, E.val_zero]

/-- Certified computable nullspace basis of an `r × n` linear system `M x = 0` over an
`EffectiveField F`. -/
noncomputable def effKernelBasis {F : Type*} [Field F] (E : EffectiveField F)
    (n : ℕ) (M : List (List E.Code)) : List (List E.Code) :=
  let _ : Primcodable E.Code := E.prim
  (searchWitness (kernelBasisCheck E) (kernelBasisCheck_dom E) (n, M)).2.2.2

theorem effKernelBasis_mem_ker {F : Type*} [Field F] (E : EffectiveField F)
    (n : ℕ) (M : List (List E.Code)) (v : List E.Code) (hv : v ∈ effKernelBasis E n M)
    (i : ℕ) (hi : i < M.length) :
    ∑ c : Fin n, E.val ((M.getD i []).getD c.1 E.zero) * E.val (v.getD c.1 E.zero) = 0 := by
  let _ : Primcodable E.Code := E.prim
  set w := searchWitness (kernelBasisCheck E) (kernelBasisCheck_dom E) (n, M)
  have hsp : kernelBasisCheck E (n, M) w = true :=
    searchWitness_spec (kernelBasisCheck E) (kernelBasisCheck_dom E) (n, M)
  unfold kernelBasisCheck at hsp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
  change v ∈ w.2.2.2 at hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hk_len : k < w.2.1.length := by
    have := hsp.1.2; change w.2.2.2.length = w.2.1.length at this; omega
  have hker_k := (hsp.2 k (List.mem_range.mpr hk_len)).1
  have hget_k : w.2.2.2.getD k [] = w.2.2.2[k] := list_getD_of_lt _ _ hk
  rw [hget_k] at hker_k
  have hrow_mem : E.sumList ((List.range n).map fun j =>
      E.mul (M[i].getD j E.zero) (w.2.2.2[k].getD j E.zero)) ∈
      matApply E n M w.2.2.2[k] :=
    List.mem_map.mpr ⟨M[i], List.getElem_mem hi, rfl⟩
  have hz := (E.isZero_iff _).mp (hker_k _ hrow_mem)
  rw [E.val_sumList, List.map_map, list_sum_map_range_eq_finset] at hz
  rw [list_getD_of_lt _ _ hi]
  simpa [E.val_mul] using hz

theorem effKernelBasis_spans {F : Type*} [Field F] (E : EffectiveField F)
    (n : ℕ) (M : List (List E.Code)) (x : Fin n → F)
    (hx : ∀ i < M.length, ∑ c : Fin n, E.val ((M.getD i []).getD c.1 E.zero) * x c = 0) :
    ∃ cs : Fin (effKernelBasis E n M).length → F,
      ∀ c : Fin n, x c = ∑ k : Fin (effKernelBasis E n M).length,
        cs k * E.val (((effKernelBasis E n M).getD k.1 []).getD c.1 E.zero) := by
  let _ : Primcodable E.Code := E.prim
  set w := searchWitness (kernelBasisCheck E) (kernelBasisCheck_dom E) (n, M)
  have hsp : kernelBasisCheck E (n, M) w = true :=
    searchWitness_spec (kernelBasisCheck E) (kernelBasisCheck_dom E) (n, M)
  have hsp' := hsp
  unfold kernelBasisCheck at hsp'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hsp'
  rcases hsp' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hp_lt⟩, hf_lt⟩, hcov⟩, hp_nd⟩, _⟩, _⟩, _⟩, hLM⟩, hvs_len⟩, hvs_sp⟩
  set pivs := w.1
  set frees := w.2.1
  set L := w.2.2.1
  set vs := w.2.2.2
  have hp_inj : ∀ i < pivs.length, ∀ j < pivs.length, pivs.getD i 0 = pivs.getD j 0 → i = j :=
    (listNoDupBool_iff pivs).mp hp_nd
  have hf_lt_get : ∀ k : Fin vs.length, frees.getD k.1 0 < n := fun k => by
    have hk : k.1 < frees.length := by omega
    rw [list_getD_of_lt _ _ hk]; exact hf_lt _ (List.getElem_mem hk)
  let cs : Fin vs.length → F := fun k => x ⟨frees.getD k.1 0, hf_lt_get k⟩
  refine ⟨cs, fun c => ?_⟩
  let y : Fin n → F := fun t =>
    x t - ∑ k : Fin vs.length, cs k * E.val ((vs.getD k.1 []).getD t.1 E.zero)
  have hy_ker : ∀ i < M.length, ∑ t : Fin n, E.val ((M.getD i []).getD t.1 E.zero) * y t = 0 := by
    intro i hi
    have hmul_sub : ∀ t : Fin n, E.val ((M.getD i []).getD t.1 E.zero) * y t =
        E.val ((M.getD i []).getD t.1 E.zero) * x t -
          ∑ k : Fin vs.length, cs k *
            (E.val ((M.getD i []).getD t.1 E.zero) *
              E.val ((vs.getD k.1 []).getD t.1 E.zero)) := fun t => by
      simp only [y, mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [hmul_sub, Finset.sum_sub_distrib, hx i hi, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, effKernelBasis_mem_ker E n M (vs.getD k.1 [])
      (by change vs.getD k.1 [] ∈ vs; rw [list_getD_of_lt _ _ k.2]; exact List.getElem_mem k.2)
      i hi, mul_zero]
  have hy_free : ∀ j : Fin frees.length,
      y ⟨frees.getD j.1 0, by rw [list_getD_of_lt _ _ j.2]; exact hf_lt _ (List.getElem_mem j.2)⟩ =
        0 := by
    intro j
    dsimp only [y]
    have hjv : j.1 < vs.length := by omega
    have hsum_single : ∑ k : Fin vs.length,
        cs k * E.val ((vs.getD k.1 []).getD (frees.getD j.1 0) E.zero) =
        x ⟨frees.getD j.1 0,
          by rw [list_getD_of_lt _ _ j.2]; exact hf_lt _ (List.getElem_mem j.2)⟩ := by
      rw [Finset.sum_eq_single ⟨j.1, hjv⟩]
      · have h1 := (hvs_sp j.1 (List.mem_range.mpr j.2)).2 j.1 (List.mem_range.mpr j.2)
        rw [E.eqb_iff] at h1
        simp only [beq_self_eq_true, Bool.cond_true, E.val_one] at h1
        dsimp only [cs]
        rw [h1, mul_one]
      · intro k _ hkj
        have hkne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
        have hkf : k.1 < frees.length := by omega
        have h0 := (hvs_sp k.1 (List.mem_range.mpr hkf)).2 j.1 (List.mem_range.mpr j.2)
        rw [E.eqb_iff, beq_false_of_ne hkne, Bool.cond_false, E.val_zero] at h0
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_single, sub_self]
  have hy_piv : ∀ i : Fin pivs.length,
      y ⟨pivs.getD i.1 0, by rw [list_getD_of_lt _ _ i.2]; exact hp_lt _ (List.getElem_mem i.2)⟩ =
        0 := by
    intro i
    have hLMy : ∑ t : Fin n, E.val (matMulEntry E M L i.1 t.1) * y t = 0 := by
      have hterm : ∀ t : Fin n, E.val (matMulEntry E M L i.1 t.1) * y t =
          ∑ r : Fin M.length, E.val ((L.getD i.1 []).getD r.1 E.zero) *
            (E.val ((M.getD r.1 []).getD t.1 E.zero) * y t) := fun t => by
        rw [matMulEntry, E.val_sumList, List.map_map, list_sum_map_range_eq_finset, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [Function.comp_apply, E.val_mul, mul_assoc]
      simp only [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, hy_ker r.1 r.2, mul_zero]
    have hfree_zero : ∀ t : Fin n, t.1 ∉ pivs → y t = 0 := fun t ht => by
      rcases hcov t.1 (List.mem_range.mpr t.2) with ⟨p, hp, rfl⟩ | ⟨f, hf, rfl⟩
      · exact absurd hp ht
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hf
        have ht_val : t.1 = frees.getD j 0 := by rw [list_getD_of_lt _ _ hj, hget]
        have ht_eq : t = ⟨frees.getD j 0,
            by rw [list_getD_of_lt _ _ hj]; exact hf_lt _ (List.getElem_mem hj)⟩ := Fin.ext ht_val
        rw [ht_eq]; exact hy_free ⟨j, hj⟩
    let pivFin : Fin pivs.length → Fin n := fun j =>
      ⟨pivs.getD j.1 0, by rw [list_getD_of_lt _ _ j.2]; exact hp_lt _ (List.getElem_mem j.2)⟩
    let pivSet : Finset (Fin n) := Finset.univ.filter fun t : Fin n => t.1 ∈ pivs
    have hsum_sub : ∑ t : Fin n, E.val (matMulEntry E M L i.1 t.1) * y t =
        ∑ t ∈ pivSet, E.val (matMulEntry E M L i.1 t.1) * y t := by
      symm
      refine Finset.sum_subset (Finset.subset_univ pivSet) fun t _ ht => ?_
      have hnot : t.1 ∉ pivs := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
      rw [hfree_zero t hnot, mul_zero]
    have hsum_piv : ∑ t ∈ pivSet, E.val (matMulEntry E M L i.1 t.1) * y t =
        ∑ j : Fin pivs.length, E.val (matMulEntry E M L i.1 (pivs.getD j.1 0)) * y (pivFin j) := by
      symm
      refine Finset.sum_nbij pivFin
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change pivs.getD j.1 0 ∈ pivs
          rw [list_getD_of_lt _ _ j.2]; exact List.getElem_mem j.2⟩)
        (fun j1 _ j2 _ h => Fin.ext (hp_inj j1.1 j1.2 j2.1 j2.2 (congrArg Fin.val h))) ?_
        (fun _ _ => rfl)
      intro t ht
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem (Finset.mem_filter.mp ht).2
      have hteq : pivFin ⟨j, hj⟩ = t := Fin.ext (by
        change pivs.getD j 0 = t.1; rw [list_getD_of_lt _ _ hj, hget])
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, hteq⟩
    rw [hsum_sub, hsum_piv] at hLMy
    have hsingle : ∑ j : Fin pivs.length,
        E.val (matMulEntry E M L i.1 (pivs.getD j.1 0)) * y (pivFin j) = y (pivFin i) := by
      rw [Finset.sum_eq_single i]
      · have h1 :=
          (E.eqb_iff _ _).mp (hLM i.1 (List.mem_range.mpr i.2) i.1 (List.mem_range.mpr i.2))
        simp only [beq_self_eq_true, Bool.cond_true, E.val_one] at h1
        rw [h1, one_mul]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm
        have h0 :=
          (E.eqb_iff _ _).mp (hLM i.1 (List.mem_range.mpr i.2) j.1 (List.mem_range.mpr j.2))
        rw [beq_false_of_ne hne, Bool.cond_false, E.val_zero] at h0
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsingle] at hLMy
    exact hLMy
  have hyc : y c = 0 := by
    rcases hcov c.1 (List.mem_range.mpr c.2) with ⟨p, hp, rfl⟩ | ⟨f, hf, rfl⟩
    · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
      have hc_val : c.1 = pivs.getD i 0 := by rw [list_getD_of_lt _ _ hi, hget]
      have hceq : c = ⟨pivs.getD i 0,
          by rw [list_getD_of_lt _ _ hi]; exact hp_lt _ (List.getElem_mem hi)⟩ := Fin.ext hc_val
      rw [hceq]; exact hy_piv ⟨i, hi⟩
    · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hf
      have hc_val : c.1 = frees.getD j 0 := by rw [list_getD_of_lt _ _ hj, hget]
      have hceq : c = ⟨frees.getD j 0,
          by rw [list_getD_of_lt _ _ hj]; exact hf_lt _ (List.getElem_mem hj)⟩ := Fin.ext hc_val
      rw [hceq]; exact hy_free ⟨j, hj⟩
  exact sub_eq_zero.mp hyc

private theorem comp_listNoDupBool : Computable listNoDupBool := by
  have hinner : Computable₂ fun (l : List ℕ) (i : ℕ) =>
      (List.range l.length).all fun j => (i == j) || !(l.getD i 0 == l.getD j 0) :=
    computable_list_all (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp
      Computable.fst))
      (Primrec.or.to_comp.comp
        (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp
          ((Primrec.list_getD 0).to_comp.comp (Computable.fst.comp Computable.fst)
            (Computable.snd.comp Computable.fst))
          ((Primrec.list_getD 0).to_comp.comp (Computable.fst.comp Computable.fst)
            Computable.snd)))).to₂
  exact computable_list_all (Primrec.list_range.to_comp.comp Primrec.list_length.to_comp) hinner

private theorem comp_matApply_aux {C : Type} [Primcodable C] (zC : C)
    (mulC : C → C → C) (hmul : Computable₂ mulC)
    (sumC : List C → C) (hsum : Computable sumC) :
    Computable fun t : ℕ × List (List C) × List C =>
      t.2.1.map fun row =>
        sumC ((List.range t.1).map fun j => mulC (row.getD j zC) (t.2.2.getD j zC)) := by
  have hn : Computable fun p : (ℕ × List (List C) × List C) × List C => p.1.1 :=
    Computable.fst.comp Computable.fst
  have hv : Computable fun p : (ℕ × List (List C) × List C) × List C => p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hrow : Computable fun p : (ℕ × List (List C) × List C) × List C => p.2 := Computable.snd
  have hdot : Computable fun p : (ℕ × List (List C) × List C) × List C =>
      sumC ((List.range p.1.1).map fun j => mulC (p.2.getD j zC) (p.1.2.2.getD j zC)) :=
    hsum.comp (computable_list_map (Primrec.list_range.to_comp.comp hn)
      (hmul.comp
        ((Primrec.list_getD zC).to_comp.comp (hrow.comp Computable.fst) Computable.snd)
        ((Primrec.list_getD zC).to_comp.comp (hv.comp Computable.fst) Computable.snd)).to₂)
  exact computable_list_map (Computable.fst.comp Computable.snd) hdot.to₂

private theorem comp_matMulEntry_aux {C : Type} [Primcodable C] (zC : C)
    (mulC : C → C → C) (hmul : Computable₂ mulC)
    (sumC : List C → C) (hsum : Computable sumC) :
    Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ =>
      sumC ((List.range t.1.1.length).map fun r =>
        mulC ((t.1.2.getD t.2.1 []).getD r zC) ((t.1.1.getD r []).getD t.2.2 zC)) := by
  have hM : Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ => t.1.1 :=
    Computable.fst.comp Computable.fst
  have hL : Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ => t.1.2 :=
    Computable.snd.comp Computable.fst
  have hi : Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ => t.2.1 :=
    Computable.fst.comp Computable.snd
  have hc : Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ => t.2.2 :=
    Computable.snd.comp Computable.snd
  have hLi := (Primrec.list_getD ([] : List C)).to_comp.comp hL hi
  exact hsum.comp (computable_list_map
    (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hM))
    (hmul.comp
      ((Primrec.list_getD zC).to_comp.comp (hLi.comp Computable.fst) Computable.snd)
      ((Primrec.list_getD zC).to_comp.comp
        ((Primrec.list_getD ([] : List C)).to_comp.comp (hM.comp Computable.fst) Computable.snd)
        (hc.comp Computable.fst))).to₂)

private theorem comp_kernelBasisCheck_aux {C : Type} [Primcodable C]
    (zC oC : C) (eqbC : C → C → Bool) (heqb : Computable₂ eqbC)
    (isZC : C → Bool) (hisZ : Computable isZC)
    (mApply : ℕ → List (List C) → List C → List C)
    (hmApply : Computable fun t : ℕ × List (List C) × List C => mApply t.1 t.2.1 t.2.2)
    (mEntry : List (List C) → List (List C) → ℕ → ℕ → C)
    (hmEntry : Computable fun t : (List (List C) × List (List C)) × ℕ × ℕ =>
      mEntry t.1.1 t.1.2 t.2.1 t.2.2) :
    Computable₂ fun (inp : ℕ × List (List C))
        (w : List ℕ × List ℕ × List (List C) × List (List C)) =>
      (w.1.length + w.2.1.length == inp.1) &&
      w.1.all (fun p => decide (p < inp.1)) &&
      w.2.1.all (fun f => decide (f < inp.1)) &&
      (List.range inp.1).all (fun c => w.1.any (· == c) || w.2.1.any (· == c)) &&
      listNoDupBool w.1 &&
      listNoDupBool w.2.1 &&
      w.1.all (fun p => !(w.2.1.any (· == p))) &&
      (w.2.2.1.length == w.1.length) &&
      (List.range w.1.length).all (fun i =>
        (List.range w.1.length).all (fun j =>
          eqbC (mEntry inp.2 w.2.2.1 i (w.1.getD j 0)) (cond (i == j) oC zC))) &&
      (w.2.2.2.length == w.2.1.length) &&
      (List.range w.2.1.length).all (fun k =>
        (mApply inp.1 inp.2 (w.2.2.2.getD k [])).all isZC &&
        (List.range w.2.1.length).all (fun j =>
          eqbC ((w.2.2.2.getD k []).getD (w.2.1.getD j 0) zC) (cond (k == j) oC zC))) := by
  let α := (ℕ × List (List C)) × (List ℕ × List ℕ × List (List C) × List (List C))
  have hn : Computable fun t : α => t.1.1 := Computable.fst.comp Computable.fst
  have hM : Computable fun t : α => t.1.2 := Computable.snd.comp Computable.fst
  have hp : Computable fun t : α => t.2.1 := Computable.fst.comp Computable.snd
  have hf : Computable fun t : α => t.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hL : Computable fun t : α => t.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hvs : Computable fun t : α => t.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc1 := Primrec.beq.to_comp.comp
    (Primrec.nat_add.to_comp.comp (Primrec.list_length.to_comp.comp hp)
      (Primrec.list_length.to_comp.comp hf)) hn
  have hc2 := computable_list_all hp
    (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst)).to₂
  have hc3 := computable_list_all hf
    (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst)).to₂
  have hc4 := computable_list_all (Primrec.list_range.to_comp.comp hn)
    (Primrec.or.to_comp.comp
      (computable_list_any (hp.comp Computable.fst)
        (Primrec.beq.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)
      (computable_list_any (hf.comp Computable.fst)
        (Primrec.beq.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)).to₂
  have hc5 := comp_listNoDupBool.comp hp
  have hc6 := comp_listNoDupBool.comp hf
  have hc7 := computable_list_all hp
    (Primrec.not.to_comp.comp (computable_list_any (hf.comp Computable.fst)
      (Primrec.beq.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)).to₂
  have hc8 := Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hL)
    (Primrec.list_length.to_comp.comp hp)
  have hc9 : Computable fun t : α =>
      (List.range t.2.1.length).all fun i =>
        (List.range t.2.1.length).all fun j =>
          eqbC (mEntry t.1.2 t.2.2.2.1 i (t.2.1.getD j 0)) (cond (i == j) oC zC) :=
    computable_list_all (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hp))
      (computable_list_all (Primrec.list_range.to_comp.comp
          (Primrec.list_length.to_comp.comp (hp.comp Computable.fst)))
        (heqb.comp
          (hmEntry.comp (Computable.pair
            (Computable.pair (hM.comp (Computable.fst.comp Computable.fst))
              (hL.comp (Computable.fst.comp Computable.fst)))
            (Computable.pair (Computable.snd.comp Computable.fst)
              ((Primrec.list_getD 0).to_comp.comp
                (hp.comp (Computable.fst.comp Computable.fst)) Computable.snd))))
          (Computable.cond
            (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
            (Computable.const oC) (Computable.const zC))).to₂).to₂
  have hc10 := Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hvs)
    (Primrec.list_length.to_comp.comp hf)
  have hc11 : Computable fun t : α =>
      (List.range t.2.2.1.length).all fun k =>
        (mApply t.1.1 t.1.2 (t.2.2.2.2.getD k [])).all isZC &&
        (List.range t.2.2.1.length).all fun j =>
          eqbC ((t.2.2.2.2.getD k []).getD (t.2.2.1.getD j 0) zC) (cond (k == j) oC zC) :=
    computable_list_all (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp hf))
      (Primrec.and.to_comp.comp
        (computable_list_all
          (hmApply.comp (Computable.pair (hn.comp Computable.fst)
            (Computable.pair (hM.comp Computable.fst)
              ((Primrec.list_getD ([] : List C)).to_comp.comp
                (hvs.comp Computable.fst) Computable.snd))))
          (hisZ.comp Computable.snd).to₂)
        (computable_list_all
          (Primrec.list_range.to_comp.comp
            (Primrec.list_length.to_comp.comp (hf.comp Computable.fst)))
          (heqb.comp
            ((Primrec.list_getD zC).to_comp.comp
              ((Primrec.list_getD ([] : List C)).to_comp.comp
                (hvs.comp (Computable.fst.comp Computable.fst))
                (Computable.snd.comp Computable.fst))
              ((Primrec.list_getD 0).to_comp.comp
                (hf.comp (Computable.fst.comp Computable.fst)) Computable.snd))
            (Computable.cond
              (Primrec.beq.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
              (Computable.const oC) (Computable.const zC))).to₂)).to₂
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp
            (Primrec.and.to_comp.comp
              (Primrec.and.to_comp.comp
                (Primrec.and.to_comp.comp
                  (Primrec.and.to_comp.comp
                    (Primrec.and.to_comp.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9) hc10) hc11

theorem comp_effKernelBasis {F : Type*} [Field F] (E : EffectiveField F) :
    @Computable₂ ℕ (List (List E.Code)) (List (List E.Code))
      _ (@Primcodable.list _ (@Primcodable.list _ E.prim))
      (@Primcodable.list _ (@Primcodable.list _ E.prim))
      (effKernelBasis E) := by
  let _ : Primcodable E.Code := E.prim
  have hmApply : Computable fun t : ℕ × List (List E.Code) × List E.Code =>
      matApply E t.1 t.2.1 t.2.2 :=
    @comp_matApply_aux E.Code E.prim E.zero E.mul E.comp_mul E.sumList E.comp_sumList
  have hmEntry : Computable fun t : (List (List E.Code) × List (List E.Code)) × ℕ × ℕ =>
      matMulEntry E t.1.1 t.1.2 t.2.1 t.2.2 :=
    @comp_matMulEntry_aux E.Code E.prim E.zero E.mul E.comp_mul E.sumList E.comp_sumList
  have hchk : Computable₂ (kernelBasisCheck E) :=
    @comp_kernelBasisCheck_aux E.Code E.prim E.zero E.one E.eqb E.comp_eqb E.isZero E.comp_isZero
      (matApply E) hmApply (matMulEntry E) hmEntry
  exact Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (computable_searchWitness hchk (hdom := kernelBasisCheck_dom E))))

/-! ### Decidable Constructive Rational Interpolation (`effRatInterp`) -/

/-- Homogeneous `pts.length × (2 * (B + 1))` linear system encoding `P(a_i) - v_i * Q(a_i) = 0`. -/
def ratInterpMatrix {F : Type*} [Field F] (E : EffectiveField F) (B : ℕ)
    (pts vals : List E.Code) : List (List E.Code) :=
  (List.range pts.length).map fun i =>
    let a := pts.getD i E.zero
    let v := vals.getD i E.zero
    ((List.range (B + 1)).map fun j => E.pow a j) ++
      ((List.range (B + 1)).map fun j => E.neg (E.mul v (E.pow a j)))

/-- Linear combination `∑_j (k : F)^j * vs[j]` of length `n`. -/
def combVec {F : Type*} [Field F] (E : EffectiveField F) (n : ℕ)
    (vs : List (List E.Code)) (k : ℕ) : List E.Code :=
  (List.range n).map fun c =>
    E.sumList ((List.range vs.length).map fun j =>
      E.mul (E.pow (natCode E k) j) ((vs.getD j []).getD c E.zero))

/-- Check that `Q(a_i) ≠ 0` for all `i < pts.length` where `Q = v.drop (B + 1)`. -/
def ratInterpDenomsNonzero {F : Type*} [Field F] (E : EffectiveField F) (B : ℕ)
    (pts : List E.Code) (v : List E.Code) : Bool :=
  (List.range pts.length).all fun i =>
    !(E.isZero (polyEval E (v.drop (B + 1)) (pts.getD i E.zero)))

/-- Decidable constructive rational interpolator over any characteristic-zero `EffectiveField K`
(**Proposition 10.1(d)**): returns `some (Pc, Qc)` with `deg P, deg Q ≤ B` and
`P(a_i) / Q(a_i) = v_i` (`Q(a_i) ≠ 0`) for all `i < pts.length` whenever such `(P, Q)` exist,
and `none` otherwise. -/
noncomputable def effRatInterp {K : Type*} [Field K] (E : EffectiveField K) (B : ℕ)
    (pts vals : List E.Code) : Option (List E.Code × List E.Code) :=
  let vs := effKernelBasis E (2 * (B + 1)) (ratInterpMatrix E B pts vals)
  let cands := (List.range (pts.length * vs.length + 1)).map (combVec E (2 * (B + 1)) vs)
  (cands.find? (ratInterpDenomsNonzero E B pts)).map fun v => (v.take (B + 1), v.drop (B + 1))

private theorem natDegree_polyVal_of_length_le {F : Type*} [Field F] (E : EffectiveField F)
    {l : List E.Code} {B : ℕ} (hl : l.length ≤ B + 1) :
    (polyVal E l).natDegree ≤ B := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [polyVal_coeff, list_getD_of_le _ _ (by omega), E.val_zero]

private theorem ratInterpMatrix_row_dot {F : Type*} [Field F] (E : EffectiveField F)
    (B : ℕ) (pts vals : List E.Code) {i : ℕ} (hi : i < pts.length) (v : List E.Code) :
    ∑ c : Fin (2 * (B + 1)),
      E.val (((ratInterpMatrix E B pts vals).getD i []).getD c.1 E.zero) *
        E.val (v.getD c.1 E.zero) =
    (polyVal E (v.take (B + 1))).eval (E.val (pts.getD i E.zero)) -
      E.val (vals.getD i E.zero) *
        (polyVal E ((v.drop (B + 1)).take (B + 1))).eval (E.val (pts.getD i E.zero)) := by
  have hrow : (ratInterpMatrix E B pts vals).getD i [] =
      ((List.range (B + 1)).map fun j => E.pow (pts.getD i E.zero) j) ++
        ((List.range (B + 1)).map fun j =>
          E.neg (E.mul (vals.getD i E.zero) (E.pow (pts.getD i E.zero) j))) := by
    rw [list_getD_of_lt _ _ (by simp [ratInterpMatrix, hi])]
    simp [ratInterpMatrix]
  rw [hrow]
  have hsum2 : ∀ f : ℕ → F,
      (∑ c : Fin (2 * (B + 1)), f c.1) =
        (∑ j : Fin (B + 1), f j.1) + ∑ j : Fin (B + 1), f (B + 1 + j.1) := fun f => by
    rw [← list_sum_map_range_eq_finset (2 * (B + 1)) f,
      ← list_sum_map_range_eq_finset (B + 1) f,
      ← list_sum_map_range_eq_finset (B + 1) (fun j => f (B + 1 + j)),
      show 2 * (B + 1) = (B + 1) + (B + 1) by omega,
      List.range_add, List.map_append, List.sum_append, List.map_map]
    rfl
  rw [hsum2 fun c =>
    E.val ((((List.range (B + 1)).map fun j => E.pow (pts.getD i E.zero) j) ++
      ((List.range (B + 1)).map fun j =>
        E.neg (E.mul (vals.getD i E.zero) (E.pow (pts.getD i E.zero) j)))).getD c E.zero) *
      E.val (v.getD c E.zero)]
  have heval_take : ∀ (l : List E.Code) (a : F),
      (polyVal E (l.take (B + 1))).eval a =
        ∑ j : Fin (B + 1), a ^ j.1 * E.val (l.getD j.1 E.zero) := fun l a => by
    rw [Polynomial.eval_eq_sum_range' (n := B + 1)
      (lt_of_le_of_lt (natDegree_polyVal_of_length_le E (by simp)) (Nat.lt_succ_self B)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [polyVal_coeff, mul_comm]
    congr 1
    by_cases hjl : j.1 < l.length
    · rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_take, list_getD_of_lt _ _ hjl]
    · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hjl)]
  rw [heval_take v, heval_take (v.drop (B + 1)), Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : j.1 < ((List.range (B + 1)).map fun k => E.pow (pts.getD i E.zero) k).length := by
      simp [j.2]
    rw [list_getD_of_lt _ _ (Nat.lt_of_lt_of_le hlt (by simp)), List.getElem_append_left hlt,
      List.getElem_map, List.getElem_range, E.val_pow]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hlen1 :
        ((List.range (B + 1)).map fun k => E.pow (pts.getD i E.zero) k).length = B + 1 := by
      simp
    have hlt : B + 1 + j.1 <
        (((List.range (B + 1)).map fun k => E.pow (pts.getD i E.zero) k) ++
          ((List.range (B + 1)).map fun k =>
            E.neg (E.mul (vals.getD i E.zero) (E.pow (pts.getD i E.zero) k)))).length := by
      simp; omega
    rw [list_getD_of_lt _ _ hlt, List.getElem_append_right (by omega), List.getElem_map,
      List.getElem_range]
    simp only [hlen1, show B + 1 + j.1 - (B + 1) = j.1 by omega, E.val_neg, E.val_mul, E.val_pow]
    have hdrop : (v.drop (B + 1)).getD j.1 E.zero = v.getD (B + 1 + j.1) E.zero := by
      by_cases hjv : B + 1 + j.1 < v.length
      · rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_drop, list_getD_of_lt _ _ hjv]
      · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hjv)]
    rw [hdrop]; ring

theorem effRatInterp_sound {K : Type*} [Field K] (E : EffectiveField K) (B : ℕ)
    (pts vals : List E.Code) {Pc Qc : List E.Code}
    (hres : effRatInterp E B pts vals = some (Pc, Qc)) :
    (polyVal E Pc).natDegree ≤ B ∧
    (polyVal E Qc).natDegree ≤ B ∧
    ∀ i < pts.length,
      (polyVal E Qc).eval (E.val (pts.getD i E.zero)) ≠ 0 ∧
      (polyVal E Pc).eval (E.val (pts.getD i E.zero)) /
        (polyVal E Qc).eval (E.val (pts.getD i E.zero)) = E.val (vals.getD i E.zero) := by
  unfold effRatInterp at hres
  rw [Option.map_eq_some_iff] at hres
  rcases hres with ⟨v, hv_find, hpair⟩
  have hPc : v.take (B + 1) = Pc := (Prod.mk.inj hpair).1
  have hQc : v.drop (B + 1) = Qc := (Prod.mk.inj hpair).2
  subst hPc; subst hQc
  have hv_mem := List.mem_of_find?_eq_some hv_find
  have hv_ok := List.find?_some hv_find
  rw [List.mem_map] at hv_mem
  rcases hv_mem with ⟨k, _, rfl⟩
  set vs := effKernelBasis E (2 * (B + 1)) (ratInterpMatrix E B pts vals)
  set v := combVec E (2 * (B + 1)) vs k
  have hv_len : v.length = 2 * (B + 1) := by simp [v, combVec]
  have htake_drop : (v.drop (B + 1)).take (B + 1) = v.drop (B + 1) :=
    List.take_of_length_le (by simp [hv_len]; omega)
  refine ⟨natDegree_polyVal_of_length_le E (by simp),
    natDegree_polyVal_of_length_le E (by simp [hv_len]; omega), fun i hi => ?_⟩
  have hQne : (polyVal E (v.drop (B + 1))).eval (E.val (pts.getD i E.zero)) ≠ 0 := by
    rw [ratInterpDenomsNonzero, List.all_eq_true] at hv_ok
    have hi_ok := hv_ok i (List.mem_range.mpr hi)
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, E.isZero_iff, polyVal_eval] at hi_ok
    exact hi_ok
  refine ⟨hQne, ?_⟩
  have hker : ∑ c : Fin (2 * (B + 1)),
      E.val (((ratInterpMatrix E B pts vals).getD i []).getD c.1 E.zero) *
        E.val (v.getD c.1 E.zero) = 0 := by
    have hv_entry : ∀ c : Fin (2 * (B + 1)),
        E.val (v.getD c.1 E.zero) =
          ∑ j : Fin vs.length, (k : K) ^ j.1 * E.val ((vs.getD j.1 []).getD c.1 E.zero) := by
      intro c
      rw [list_getD_of_lt _ _ (by simp [v, combVec, c.2])]
      simp only [v, combVec, List.getElem_map, List.getElem_range, E.val_sumList, List.map_map,
        list_sum_map_range_eq_finset, Function.comp_apply, E.val_mul, E.val_pow, val_natCode]
    simp only [hv_entry, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmul_c : ∀ c : Fin (2 * (B + 1)),
        E.val (((ratInterpMatrix E B pts vals).getD i []).getD c.1 E.zero) *
          ((k : K) ^ j.1 * E.val ((vs.getD j.1 []).getD c.1 E.zero)) =
        (k : K) ^ j.1 * (E.val (((ratInterpMatrix E B pts vals).getD i []).getD c.1 E.zero) *
          E.val ((vs.getD j.1 []).getD c.1 E.zero)) := fun _ => by ring
    simp only [hmul_c, ← Finset.mul_sum]
    have hmem_j : vs.getD j.1 [] ∈ vs := by
      rw [list_getD_of_lt _ _ j.2]; exact List.getElem_mem j.2
    rw [effKernelBasis_mem_ker E (2 * (B + 1)) (ratInterpMatrix E B pts vals) _ hmem_j i
      (by simp [ratInterpMatrix, hi]), mul_zero]
  rw [ratInterpMatrix_row_dot E B pts vals hi v, htake_drop] at hker
  rw [div_eq_iff hQne]
  exact sub_eq_zero.mp hker

private theorem exists_nat_avoiding_poly_family {K : Type*} [Field K] [CharZero K]
    {r d : ℕ} (c : Fin r → Fin d → K) (hne : ∀ i : Fin r, ∃ j : Fin d, c i j ≠ 0) :
    ∃ k ∈ List.range (r * d + 1), ∀ i : Fin r, ∑ j : Fin d, c i j * (k : K) ^ j.1 ≠ 0 := by
  classical
  let polyI : Fin r → K[X] := fun i => ∑ j : Fin d, Polynomial.C (c i j) * Polynomial.X ^ j.1
  have hpolyI_ne : ∀ i : Fin r, polyI i ≠ 0 := fun i hz => by
    obtain ⟨j, hj⟩ := hne i
    have hc := congrArg (Polynomial.lcoeff K j.1) hz
    rw [map_zero, map_sum, Finset.sum_eq_single j] at hc
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one] at hc
      exact hj hc
    · intro j' _ hj'
      have hne' : j.1 ≠ j'.1 := fun h => hj' (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  let bigP : K[X] := ∏ i : Fin r, polyI i
  have hbigP_ne : bigP ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hpolyI_ne i
  have hbigP_deg : bigP.natDegree ≤ r * d := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin r)) polyI
    have h2 : ∑ i : Fin r, (polyI i).natDegree ≤ ∑ _i : Fin r, d := by
      refine Finset.sum_le_sum fun i _ => le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j _ => le_trans (Polynomial.natDegree_C_mul_le _ _) ?_⟩
      rw [Polynomial.natDegree_X_pow]; exact le_of_lt j.2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact le_trans h1 h2
  have hk_ex : ∃ k ∈ List.range (r * d + 1), bigP.eval (k : K) ≠ 0 := by
    by_contra hall
    push Not at hall
    let ptsSet : Finset K := (Finset.range (r * d + 1)).image (Nat.cast : ℕ → K)
    have hsub : ptsSet ⊆ bigP.roots.toFinset := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hbigP_ne]
      exact hall k (List.mem_range.mpr (Finset.mem_range.mp hk))
    have hcard_pts : ptsSet.card = r * d + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hcard_le : ptsSet.card ≤ bigP.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' bigP))
    omega
  obtain ⟨k, hk_mem, hk_ne⟩ := hk_ex
  refine ⟨k, hk_mem, fun i hz => hk_ne ?_⟩
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hev : (polyI i).eval (k : K) = ∑ j : Fin d, c i j * (k : K) ^ j.1 := by
    rw [show (polyI i).eval (k : K) = Polynomial.evalRingHom (k : K) (polyI i) from rfl,
      show polyI i = ∑ j : Fin d, Polynomial.C (c i j) * Polynomial.X ^ j.1 from rfl, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  rw [hev, hz]

private theorem exists_combVec_denomsNonzero {K : Type*} [Field K] [CharZero K]
    (E : EffectiveField K) (B : ℕ) (pts : List E.Code) (vs : List (List E.Code))
    (hnonzero : ∀ i : Fin pts.length, ∃ j : Fin vs.length,
      (polyVal E ((vs.getD j.1 []).drop (B + 1) |>.take (B + 1))).eval
        (E.val (pts.getD i.1 E.zero)) ≠ 0) :
    ∃ k ∈ List.range (pts.length * vs.length + 1),
      ratInterpDenomsNonzero E B pts (combVec E (2 * (B + 1)) vs k) = true := by
  let qEval : Fin pts.length → Fin vs.length → K := fun i j =>
    (polyVal E ((vs.getD j.1 []).drop (B + 1) |>.take (B + 1))).eval (E.val (pts.getD i.1 E.zero))
  obtain ⟨k, hk_mem, hk_ne⟩ := exists_nat_avoiding_poly_family qEval hnonzero
  refine ⟨k, hk_mem, ?_⟩
  rw [ratInterpDenomsNonzero, List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, E.isZero_iff, polyVal_eval]
  have hcomb_eval : (polyVal E ((combVec E (2 * (B + 1)) vs k).drop (B + 1))).eval
      (E.val (pts.getD i E.zero)) = ∑ j : Fin vs.length, qEval ⟨i, hi'⟩ j * (k : K) ^ j.1 := by
    rw [Polynomial.eval_eq_sum_range' (n := B + 1)
      (lt_of_le_of_lt (natDegree_polyVal_of_length_le E (by simp [combVec]; omega))
        (Nat.lt_succ_self B)), ← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ r : Fin (B + 1),
        (polyVal E ((combVec E (2 * (B + 1)) vs k).drop (B + 1))).coeff r.1 *
          (E.val (pts.getD i E.zero)) ^ r.1 =
        ∑ j : Fin vs.length, (k : K) ^ j.1 *
          (E.val (((vs.getD j.1 []).drop (B + 1) |>.take (B + 1)).getD r.1 E.zero) *
            (E.val (pts.getD i E.zero)) ^ r.1) := fun r => by
      rw [polyVal_coeff, list_getD_of_lt _ _ (by simp [combVec]; omega), List.getElem_drop]
      simp only [combVec, List.getElem_map, List.getElem_range, E.val_sumList, List.map_map,
        list_sum_map_range_eq_finset, Function.comp_apply, E.val_mul, E.val_pow, val_natCode,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      set vj := vs.getD j.1 []
      have hget : ((vj.drop (B + 1)).take (B + 1)).getD r.1 E.zero =
          vj.getD (B + 1 + r.1) E.zero := by
        by_cases hlt : B + 1 + r.1 < vj.length
        · rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
            list_getD_of_lt _ _ hlt]
        · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hlt)]
      rw [hget, mul_assoc]
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_comm]
    congr 1
    dsimp only [qEval]
    rw [Polynomial.eval_eq_sum_range' (n := B + 1)
      (lt_of_le_of_lt (natDegree_polyVal_of_length_le E (by simp)) (Nat.lt_succ_self B)),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => by rw [polyVal_coeff]
  rw [hcomb_eval]
  exact hk_ne ⟨i, hi'⟩

theorem effRatInterp_complete {K : Type*} [Field K] [CharZero K] (E : EffectiveField K) (B : ℕ)
    (pts vals : List E.Code)
    (hex : ∃ P Q : K[X], P.natDegree ≤ B ∧ Q.natDegree ≤ B ∧
      ∀ i < pts.length, Q.eval (E.val (pts.getD i E.zero)) ≠ 0 ∧
        P.eval (E.val (pts.getD i E.zero)) / Q.eval (E.val (pts.getD i E.zero)) =
          E.val (vals.getD i E.zero)) :
    ∃ Pc Qc : List E.Code, effRatInterp E B pts vals = some (Pc, Qc) := by
  rcases hex with ⟨P, Q, hPB, hQB, hPQ⟩
  set vs := effKernelBasis E (2 * (B + 1)) (ratInterpMatrix E B pts vals)
  let x : Fin (2 * (B + 1)) → K := fun c =>
    if c.1 < B + 1 then P.coeff c.1 else Q.coeff (c.1 - (B + 1))
  have hx_ker : ∀ i < (ratInterpMatrix E B pts vals).length,
      ∑ c : Fin (2 * (B + 1)),
        E.val (((ratInterpMatrix E B pts vals).getD i []).getD c.1 E.zero) * x c = 0 := by
    intro i hi
    have hi' : i < pts.length := by simpa [ratInterpMatrix] using hi
    let xc : List E.Code := (List.range (2 * (B + 1))).map fun c =>
      if hc : c < 2 * (B + 1) then E.rep (x ⟨c, hc⟩) else E.zero
    have hxc_val : ∀ c : Fin (2 * (B + 1)), E.val (xc.getD c.1 E.zero) = x c := fun c => by
      rw [list_getD_of_lt _ _ (by simp [xc, c.2])]; simp [xc, c.2, E.val_rep]
    have hdot := ratInterpMatrix_row_dot E B pts vals hi' xc
    simp only [hxc_val] at hdot
    rw [hdot]
    have hP_eq : polyVal E (xc.take (B + 1)) = P := by
      ext j; rw [polyVal_coeff]
      by_cases hj : j < B + 1
      · rw [list_getD_of_lt _ _ (by simp [xc]; omega), List.getElem_take, List.getElem_map,
          List.getElem_range]
        simp only [show j < 2 * (B + 1) by omega, ↓reduceDIte, E.val_rep, x, hj, ↓reduceIte]
      · rw [list_getD_of_le _ _ (by simp [xc]; omega), E.val_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hQ_eq : polyVal E ((xc.drop (B + 1)).take (B + 1)) = Q := by
      ext j; rw [polyVal_coeff]
      by_cases hj : j < B + 1
      · rw [list_getD_of_lt _ _ (by simp [xc]; omega), List.getElem_take, List.getElem_drop,
          List.getElem_map, List.getElem_range]
        simp only [show B + 1 + j < 2 * (B + 1) by omega, ↓reduceDIte, E.val_rep, x,
          show ¬ B + 1 + j < B + 1 by omega, ↓reduceIte, show B + 1 + j - (B + 1) = j by omega]
      · rw [list_getD_of_le _ _ (by simp [xc]; omega), E.val_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    rw [hP_eq, hQ_eq]
    have ⟨hQ0, hdiv⟩ := hPQ i hi'
    rw [(div_eq_iff hQ0).mp hdiv, sub_self]
  obtain ⟨cs, hcs⟩ := effKernelBasis_spans E (2 * (B + 1)) (ratInterpMatrix E B pts vals) x hx_ker
  have hnonzero : ∀ i : Fin pts.length, ∃ j : Fin vs.length,
      (polyVal E ((vs.getD j.1 []).drop (B + 1) |>.take (B + 1))).eval
        (E.val (pts.getD i.1 E.zero)) ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hQa : Q.eval (E.val (pts.getD i.1 E.zero)) =
        ∑ j : Fin vs.length, cs j *
          (polyVal E ((vs.getD j.1 []).drop (B + 1) |>.take (B + 1))).eval
            (E.val (pts.getD i.1 E.zero)) := by
      rw [Polynomial.eval_eq_sum_range' (n := B + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
      have hcoeff_eq : ∀ r : Fin (B + 1),
          Q.coeff r.1 * (E.val (pts.getD i.1 E.zero)) ^ r.1 =
          ∑ j : Fin vs.length, cs j *
            (E.val (((vs.getD j.1 []).drop (B + 1) |>.take (B + 1)).getD r.1 E.zero) *
              (E.val (pts.getD i.1 E.zero)) ^ r.1) := fun r => by
        have hxr := hcs ⟨B + 1 + r.1, by omega⟩
        simp only [x, show ¬ B + 1 + r.1 < B + 1 by omega, ↓reduceIte,
          show B + 1 + r.1 - (B + 1) = r.1 by omega] at hxr
        rw [hxr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        set vj := vs.getD j.1 []
        have hget_eq : ((vj.drop (B + 1)).take (B + 1)).getD r.1 E.zero =
            vj.getD (B + 1 + r.1) E.zero := by
          by_cases hlt : B + 1 + r.1 < vj.length
          · rw [list_getD_of_lt _ _ (by simp; omega), List.getElem_take, List.getElem_drop,
              list_getD_of_lt _ _ hlt]
          · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hlt)]
        rw [hget_eq, mul_assoc]
      simp only [hcoeff_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Polynomial.eval_eq_sum_range' (n := B + 1)
        (lt_of_le_of_lt (natDegree_polyVal_of_length_le E (by simp)) (Nat.lt_succ_self B)),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => by rw [polyVal_coeff]
    have hQ0 : Q.eval (E.val (pts.getD i.1 E.zero)) = 0 := by
      rw [hQa]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, mul_zero]
    exact (hPQ i.1 i.2).1 hQ0
  obtain ⟨k, hk_mem, hk_ok⟩ := exists_combVec_denomsNonzero E B pts vs hnonzero
  have hfind_isSome :
      (((List.range (pts.length * vs.length + 1)).map (combVec E (2 * (B + 1)) vs)).find?
        (ratInterpDenomsNonzero E B pts)).isSome = true :=
    List.find?_isSome.mpr ⟨combVec E (2 * (B + 1)) vs k,
      List.mem_map.mpr ⟨k, hk_mem, rfl⟩, hk_ok⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfind_isSome
  exact ⟨v.take (B + 1), v.drop (B + 1), by simp [effRatInterp, vs, hv]⟩

private theorem comp_ratInterpMatrix_aux {C : Type} [Primcodable C]
    (zC : C) (negC : C → C) (hneg : Computable negC)
    (mulC : C → C → C) (hmul : Computable₂ mulC)
    (powC : C → ℕ → C) (hpow : Computable₂ powC) :
    Computable fun t : ℕ × List C × List C =>
      (List.range t.2.1.length).map fun i =>
        ((List.range (t.1 + 1)).map fun j => powC (t.2.1.getD i zC) j) ++
          ((List.range (t.1 + 1)).map fun j =>
            negC (mulC (t.2.2.getD i zC) (powC (t.2.1.getD i zC) j))) := by
  let α := ℕ × List C × List C
  have hB : Computable fun t : α => t.1 := Computable.fst
  have hpts : Computable fun t : α => t.2.1 := Computable.fst.comp Computable.snd
  have hvals : Computable fun t : α => t.2.2 := Computable.snd.comp Computable.snd
  have ha : Computable fun p : α × ℕ => p.1.2.1.getD p.2 zC :=
    (Primrec.list_getD zC).to_comp.comp (hpts.comp Computable.fst) Computable.snd
  have hv : Computable fun p : α × ℕ => p.1.2.2.getD p.2 zC :=
    (Primrec.list_getD zC).to_comp.comp (hvals.comp Computable.fst) Computable.snd
  have hB1 : Computable fun p : α × ℕ => List.range (p.1.1 + 1) :=
    Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp (hB.comp Computable.fst))
  have hleft := computable_list_map hB1 (hpow.comp (ha.comp Computable.fst) Computable.snd).to₂
  have hright := computable_list_map hB1
    (hneg.comp (hmul.comp (hv.comp Computable.fst)
      (hpow.comp (ha.comp Computable.fst) Computable.snd))).to₂
  exact computable_list_map (Primrec.list_range.to_comp.comp
    (Primrec.list_length.to_comp.comp hpts)) (Primrec.list_append.to_comp.comp hleft hright).to₂

private theorem comp_combVec_aux {C : Type} [Primcodable C]
    (zC : C) (mulC : C → C → C) (hmul : Computable₂ mulC)
    (powC : C → ℕ → C) (hpow : Computable₂ powC)
    (sumC : List C → C) (hsum : Computable sumC)
    (nCode : ℕ → C) (hnCode : Computable nCode) :
    Computable fun t : (ℕ × List (List C)) × ℕ =>
      (List.range t.1.1).map fun c =>
        sumC ((List.range t.1.2.length).map fun j =>
          mulC (powC (nCode t.2) j) ((t.1.2.getD j []).getD c zC)) := by
  let α := (ℕ × List (List C)) × ℕ
  have hn : Computable fun t : α => t.1.1 := Computable.fst.comp Computable.fst
  have hvs : Computable fun t : α => t.1.2 := Computable.snd.comp Computable.fst
  have hk : Computable fun t : α => t.2 := Computable.snd
  have hcell : Computable fun p : α × ℕ =>
      sumC ((List.range p.1.1.2.length).map fun j =>
        mulC (powC (nCode p.1.2) j) ((p.1.1.2.getD j []).getD p.2 zC)) :=
    hsum.comp (computable_list_map
      (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp (hvs.comp Computable.fst)))
      (hmul.comp
        (hpow.comp (hnCode.comp (hk.comp (Computable.fst.comp Computable.fst))) Computable.snd)
        ((Primrec.list_getD zC).to_comp.comp
          ((Primrec.list_getD ([] : List C)).to_comp.comp
            (hvs.comp (Computable.fst.comp Computable.fst)) Computable.snd)
          (Computable.snd.comp Computable.fst))).to₂)
  exact computable_list_map (Primrec.list_range.to_comp.comp hn) hcell.to₂

private theorem comp_list_find?_aux {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a => (f a).find? (p a) := by
  have hstep : Computable₂ fun (a : α) (sb : β × Option β) =>
      cond (p a sb.1) (some sb.1) sb.2 :=
    Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr hf (Computable.const (none : Option β)) hstep).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldr_cons, List.find?_cons]
    cases hpb : p a b
    · simpa [hpb] using ih
    · simp

private theorem comp_effRatInterp_aux {C : Type} [Primcodable C] (zC : C)
    (isZC : C → Bool) (hisZ : Computable isZC)
    (pEval : List C → C → C) (hpEval : Computable₂ pEval)
    (kerFn : ℕ → List (List C) → List (List C)) (hker : Computable₂ kerFn)
    (matFn : ℕ → List C → List C → List (List C))
    (hmat : Computable fun t : ℕ × List C × List C => matFn t.1 t.2.1 t.2.2)
    (combFn : ℕ → List (List C) → ℕ → List C)
    (hcomb : Computable fun p : (ℕ × List (List C)) × ℕ => combFn p.1.1 p.1.2 p.2) :
    Computable fun t : ℕ × List C × List C =>
      let vs := kerFn (2 * (t.1 + 1)) (matFn t.1 t.2.1 t.2.2)
      let cands := (List.range (t.2.1.length * vs.length + 1)).map (combFn (2 * (t.1 + 1)) vs)
      (cands.find? fun v => (List.range t.2.1.length).all fun i =>
        !(isZC (pEval (v.drop (t.1 + 1)) (t.2.1.getD i zC)))).map fun v =>
          (v.take (t.1 + 1), v.drop (t.1 + 1)) := by
  let α := ℕ × List C × List C
  have hB : Computable fun t : α => t.1 := Computable.fst
  have hpts : Computable fun t : α => t.2.1 := Computable.fst.comp Computable.snd
  have h2B : Computable fun t : α => 2 * (t.1 + 1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Primrec.succ.to_comp.comp hB)
  have hvs := hker.comp h2B hmat
  have hcands : Computable fun t : α =>
      (List.range (t.2.1.length *
        (kerFn (2 * (t.1 + 1)) (matFn t.1 t.2.1 t.2.2)).length + 1)).map
        (combFn (2 * (t.1 + 1)) (kerFn (2 * (t.1 + 1)) (matFn t.1 t.2.1 t.2.2))) :=
    computable_list_map
      (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Primrec.list_length.to_comp.comp hpts)
          (Primrec.list_length.to_comp.comp hvs))))
      (hcomb.comp (Computable.pair (Computable.pair (h2B.comp Computable.fst)
        (hvs.comp Computable.fst)) Computable.snd)).to₂
  have hpred : Computable₂ fun (t : α) (v : List C) =>
      (List.range t.2.1.length).all fun i =>
        !(isZC (pEval (v.drop (t.1 + 1)) (t.2.1.getD i zC))) :=
    computable_list_all
      (Primrec.list_range.to_comp.comp (Primrec.list_length.to_comp.comp
        (hpts.comp Computable.fst)))
      (Primrec.not.to_comp.comp (hisZ.comp
        (hpEval.comp
          (computable_list_drop.comp
            (Primrec.succ.to_comp.comp (hB.comp (Computable.fst.comp Computable.fst)))
            (Computable.snd.comp Computable.fst))
          ((Primrec.list_getD zC).to_comp.comp
            (hpts.comp (Computable.fst.comp Computable.fst)) Computable.snd)))).to₂
  have hfind := comp_list_find?_aux hcands hpred
  exact (Computable.option_casesOn hfind (Computable.const none)
    (Primrec.option_some.to_comp.comp (Computable.pair
      (computable_list_take.comp (Primrec.succ.to_comp.comp (hB.comp Computable.fst))
        Computable.snd)
      (computable_list_drop.comp (Primrec.succ.to_comp.comp (hB.comp Computable.fst))
        Computable.snd))).to₂).of_eq fun t => by
    dsimp only
    cases ((List.range (t.2.1.length *
        (kerFn (2 * (t.1 + 1)) (matFn t.1 t.2.1 t.2.2)).length + 1)).map
        (combFn (2 * (t.1 + 1)) (kerFn (2 * (t.1 + 1)) (matFn t.1 t.2.1 t.2.2)))).find?
        (fun v => (List.range t.2.1.length).all fun i =>
          !(isZC (pEval (v.drop (t.1 + 1)) (t.2.1.getD i zC)))) <;> rfl

theorem comp_effRatInterp {K : Type*} [Field K] (E : EffectiveField K) :
    @Computable (ℕ × List E.Code × List E.Code) (Option (List E.Code × List E.Code))
      (@Primcodable.prod _ _ _ (@Primcodable.prod _ _
        (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)))
      (@Primcodable.option _ (@Primcodable.prod _ _
        (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim)))
      (fun t => effRatInterp E t.1 t.2.1 t.2.2) := by
  let _ : Primcodable E.Code := E.prim
  have hmat : Computable fun t : ℕ × List E.Code × List E.Code =>
      ratInterpMatrix E t.1 t.2.1 t.2.2 :=
    @comp_ratInterpMatrix_aux E.Code E.prim E.zero E.neg E.comp_neg E.mul E.comp_mul
      E.pow E.comp_pow
  have hcomb : Computable fun p : (ℕ × List (List E.Code)) × ℕ => combVec E p.1.1 p.1.2 p.2 :=
    @comp_combVec_aux E.Code E.prim E.zero E.mul E.comp_mul E.pow E.comp_pow
      E.sumList E.comp_sumList (natCode E) (comp_natCode E)
  exact @comp_effRatInterp_aux E.Code E.prim E.zero E.isZero E.comp_isZero
    (polyEval E) (comp_polyEval E) (effKernelBasis E) (comp_effKernelBasis E)
    (ratInterpMatrix E) hmat (combVec E) hcomb

/-! ### Candidate Reconstruction & Exact Right-Division Certification -/

/-- Computable candidate reconstruction `h_hat = x^e + ∑_{ℓ < e} (∑_{j < m} c_{ℓ,j}(T) t^j) x^ℓ`
in `(effectiveRatFunc E)[x; σ]` from interpolated rational-function codes `(P_{ℓ,j}, Q_{ℓ,j})`. -/
noncomputable def effReconstructCandidate {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) (e : ℕ)
    (coeffs : List (List (List E.Code × List E.Code))) : List (effectiveRatFunc E).Code :=
  let ER := effectiveRatFunc E
  let tCode : ER.Code := effectiveRatFunc_mk E (polyX E, polyOne E)
  ((List.range e).map fun ℓ =>
    ER.sumList ((List.range m).map fun j =>
      let pq := (coeffs.getD ℓ []).getD j (polyZero E, polyOne E)
      let cT := centralBaseToRatFuncCode E hm (ratFuncToCentralCode E hm (effectiveRatFunc_mk E pq))
      ER.mul cT (ER.pow tCode j))) ++ [ER.one]

theorem skewVal_effReconstructCandidate {K : Type*} [Field K] (E : EffectiveField K)
    {ω : K} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (e : ℕ)
    (coeffs : List (List (List E.Code × List E.Code))) :
    skewVal (effectiveRatFunc E) (dilationAutOverBase hω hm)
        (effReconstructCandidate E hm e coeffs) =
      reconstructCandidate hω hm e fun ℓ j =>
        (effectiveRatFunc E).val (effectiveRatFunc_mk E
          ((coeffs.getD ℓ.1 []).getD j.1 (polyZero E, polyOne E))) := by
  let ER := effectiveRatFunc E
  have ht : ER.val (effectiveRatFunc_mk E (polyX E, polyOne E)) = RatFunc.X := by
    rw [effectiveRatFunc_mk_val, polyVal_X, polyVal_one, map_one, div_one, RatFunc.algebraMap_X]
  ext n
  rw [skewVal_coeff, coeff_reconstructCandidate]
  unfold effReconstructCandidate
  by_cases hn : n < e
  · simp only [hn, ↓reduceDIte]
    rw [list_getD_of_lt _ _ (by simp; omega),
      List.getElem_append_left (by simp [hn]), List.getElem_map, List.getElem_range,
      ER.val_sumList, List.map_map, list_sum_map_range_eq_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Function.comp_apply, ER.val_mul, ER.val_pow, ht, centralBaseToRatFuncCode_val,
      ratFuncToCentralCode_val]
    rfl
  · by_cases hne : n = e
    · subst hne
      simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [list_getD_of_lt _ _ (by simp), List.getElem_append_right (by simp)]
      simpa using ER.val_one
    · simp only [hn, hne, ↓reduceDIte, ↓reduceIte]
      rw [list_getD_of_le _ _ (by simp; omega), ER.val_zero]

theorem comp_effReconstructCandidate {K : Type*} [Field K] (E : EffectiveField K)
    {m : ℕ} (hm : 0 < m) :
    @Computable₂ ℕ (List (List (List E.Code × List E.Code))) (List (effectiveRatFunc E).Code)
      _ (@Primcodable.list _ (@Primcodable.list _ (@Primcodable.prod _ _
          (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))))
      (@Primcodable.list _ (effectiveRatFunc E).prim)
      (effReconstructCandidate E hm) := by
  let _ : Primcodable E.Code := E.prim
  let _ : Primcodable (effectiveRatFunc E).Code := (effectiveRatFunc E).prim
  let _ : Primcodable (effectiveCentralBase E hm).Code := (effectiveCentralBase E hm).prim
  let ER := effectiveRatFunc E
  let tCode : ER.Code := effectiveRatFunc_mk E (polyX E, polyOne E)
  have hterm : Computable fun p : ((ℕ × List (List (List E.Code × List E.Code))) × ℕ) × ℕ =>
      ER.mul (centralBaseToRatFuncCode E hm (ratFuncToCentralCode E hm
        (effectiveRatFunc_mk E ((p.1.1.2.getD p.1.2 []).getD p.2 (polyZero E, polyOne E)))))
        (ER.pow tCode p.2) :=
    ER.comp_mul.comp
      ((comp_centralBaseToRatFuncCode E hm).comp ((comp_ratFuncToCentralCode E hm).comp
        ((comp_effectiveRatFunc_mk E).comp
          ((Primrec.list_getD (polyZero E, polyOne E)).to_comp.comp
            ((Primrec.list_getD ([] : List (List E.Code × List E.Code))).to_comp.comp
              (Computable.snd.comp (Computable.fst.comp Computable.fst))
              (Computable.snd.comp Computable.fst))
            Computable.snd))))
      (ER.comp_pow.comp (Computable.const tCode) Computable.snd)
  have hrow := computable_list_map (Primrec.list_range.to_comp.comp Computable.fst)
    (ER.comp_sumList.comp (computable_list_map (Computable.const (List.range m)) hterm.to₂)).to₂
  exact Primrec.list_append.to_comp.comp hrow (Computable.const [ER.one])

/-- Exact right-division certification predicate in any effective skew polynomial ring `L[x; σ]`:
checks that `h` is monic of degree `e` and right-divides `f`. -/
noncomputable def effCertifySkewFactor {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut E σ)
    (e : ℕ) (f h : List E.Code) : Bool :=
  polyIsMonic E h && (polyDeg E h == e) && polyIsZero E (skewRdivRrem E A f h).2

private theorem polyIsZero_iff_skewVal_zero {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsZero E p = true ↔ skewVal E σ p = 0 := by
  rw [polyIsZero_iff]
  constructor
  · intro h; ext i; rw [skewVal_coeff, OreExtension.coeff_zero, ← polyVal_coeff, h]; simp
  · intro h; ext i; rw [polyVal_coeff, Polynomial.coeff_zero, ← skewVal_coeff (σ := σ), h]; simp

private theorem polyDeg_eq_skew_degX {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyDeg E p = degX (skewVal E σ p) := by
  rw [polyDeg_eq_natDegree]
  apply le_antisymm
  · by_cases h0 : polyVal E p = 0
    · simp [h0]
    · have hne : (polyVal E p).coeff (polyVal E p).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [polyVal_coeff, ← skewVal_coeff (σ := σ)] at hne
      exact le_degX_of_coeff_ne_zero hne
  · rw [degX_le_iff]; intro n hn; rw [skewVal_coeff, ← polyVal_coeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn

private theorem polyIsMonic_iff_skew_isMonic {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : EffectiveField L} {σ : L ≃ₐ[F] L} (p : List E.Code) :
    polyIsMonic E p = true ↔ IsMonic (skewVal E σ p) := by
  rw [polyIsMonic_iff]
  constructor
  · intro hM
    rw [isMonic_iff, ← coeff_degX, ← polyDeg_eq_skew_degX (σ := σ), polyDeg_eq_natDegree,
      skewVal_coeff, ← polyVal_coeff, Polynomial.coeff_natDegree, hM.leadingCoeff]
  · intro hM
    rw [Polynomial.Monic, Polynomial.leadingCoeff, ← polyDeg_eq_natDegree,
      polyDeg_eq_skew_degX (σ := σ), polyVal_coeff, ← skewVal_coeff (σ := σ), coeff_degX,
      hM.lcX_eq_one]

theorem effCertifySkewFactor_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut E σ)
    (e : ℕ) (f h : List E.Code) :
    effCertifySkewFactor E A e f h = true ↔
      IsMonic (skewVal E σ h) ∧ degX (skewVal E σ h) = e ∧
        IsRightDvd (skewVal E σ h) (skewVal E σ f) := by
  simp only [effCertifySkewFactor, Bool.and_eq_true, beq_iff_eq,
    polyIsMonic_iff_skew_isMonic (σ := σ), polyDeg_eq_skew_degX (σ := σ),
    polyIsZero_iff_skewVal_zero (σ := σ)]
  constructor
  · rintro ⟨⟨hM, hdeg⟩, hrem⟩
    rw [(skewRdivRrem_eq A hM.ne_zero).2, rrem_eq_zero_iff_isRightDvd _ hM.ne_zero] at hrem
    exact ⟨hM, hdeg, hrem⟩
  · rintro ⟨hM, hdeg, hdvd⟩
    refine ⟨⟨hM, hdeg⟩, ?_⟩
    rw [(skewRdivRrem_eq A hM.ne_zero).2, rrem_eq_zero_iff_isRightDvd _ hM.ne_zero]
    exact hdvd

theorem comp_effCertifySkewFactor {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : EffectiveField L) {σ : L ≃ₐ[F] L} (A : EffectiveSkewAut E σ) :
    @Computable (ℕ × List E.Code × List E.Code) Bool
      (@Primcodable.prod _ _ _ (@Primcodable.prod _ _
        (@Primcodable.list _ E.prim) (@Primcodable.list _ E.prim))) _
      (fun t => effCertifySkewFactor E A t.1 t.2.1 t.2.2) := by
  let _ : Primcodable E.Code := E.prim
  have he : Computable fun t : ℕ × List E.Code × List E.Code => t.1 := Computable.fst
  have hf : Computable fun t : ℕ × List E.Code × List E.Code => t.2.1 :=
    Computable.fst.comp Computable.snd
  have hh : Computable fun t : ℕ × List E.Code × List E.Code => t.2.2 :=
    Computable.snd.comp Computable.snd
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      ((comp_polyIsMonic E).comp hh)
      (Primrec.beq.to_comp.comp ((comp_polyDeg E).comp hh) he))
    ((comp_polyIsZero E).comp (Computable.snd.comp ((comp_skewRdivRrem A).comp hf hh)))

end EffectiveLinearAndInterp

end Papers.arxiv_2607_02751
