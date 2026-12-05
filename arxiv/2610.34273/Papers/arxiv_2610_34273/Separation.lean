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

public import Papers.arxiv_2610_34273.Defs

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1–3.2: Polynomial Multiplication Resource and Separating Shared Tensor Legs

This module formalizes Section 3.1–3.2 (Definition 3.1 `def:polynomial`, Lemma 3.2
`lem:polynomial-rank`, and Theorem 3.4 `thm:separation`) of Huanyi Zhou, *Asymptotic Rank of
Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib

/-! ### Section 3.1: Polynomial Multiplication Resource (`def:polynomial`, `lem:polynomial-rank`) -/

/-- Output dimension `D = 1 + ∑_{j=1}^{n-1} (a_j - 1)` of the polynomial multiplication tensor
`𝒞_n(a_1, ..., a_{n-1})` (`def:polynomial`). -/
@[expose] def polyMulOutDim {m : ℕ} (a : Fin m → ℕ) : ℕ :=
  1 + ∑ j : Fin m, (a j - 1)

theorem polyMulOutDim_eq {m : ℕ} (a : Fin m → ℕ) :
    polyMulOutDim a = 1 + ∑ j : Fin m, (a j - 1) := rfl

theorem polyMulOutDim_pos {m : ℕ} (a : Fin m → ℕ) : 0 < polyMulOutDim a := by
  dsimp [polyMulOutDim]; omega

theorem sum_lt_polyMulOutDim {m : ℕ} {a : Fin m → ℕ} (idx : ∀ j : Fin m, Fin (a j)) :
    (∑ j : Fin m, (idx j).1) < polyMulOutDim a := by
  have hle : ∑ j : Fin m, (idx j).1 ≤ ∑ j : Fin m, (a j - 1) :=
    Finset.sum_le_sum fun j _ ↦ by have := (idx j).2; omega
  dsimp [polyMulOutDim]; omega

/-- **Definition 3.1 (`def:polynomial`)**: `n`-th order polynomial multiplication tensor array
`𝒞_n(a_1, ..., a_{n-1})` with input dimensions `a_0, ..., a_{n-2}` and output dimension
`D = 1 + ∑_{j < n - 1} (a_j - 1)`. -/
@[expose] def polyMulArray (F : Type*) [CommSemiring F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) : TensorArray n F where
  dims d := if hd : d.1 < n - 1 then a ⟨d.1, hd⟩ else polyMulOutDim a
  dims_pos d := by
    split_ifs with hd
    · exact ha ⟨d.1, hd⟩
    · exact polyMulOutDim_pos a
  entry idx :=
    let hn : n - 1 < n := by have : 2 ≤ n := Fact.out; omega
    if (idx ⟨n - 1, hn⟩).1 = ∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1 then 1 else 0

@[simp] theorem polyMulArray_dims (F : Type*) [CommSemiring F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) (d : Fin n) :
    (polyMulArray F a ha).dims d =
      if hd : d.1 < n - 1 then a ⟨d.1, hd⟩ else polyMulOutDim a := rfl

theorem polyMulArray_entry (F : Type*) [CommSemiring F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j)
    (idx : ∀ d : Fin n, Fin ((polyMulArray F a ha).dims d)) :
    (polyMulArray F a ha).entry idx =
      if (idx ⟨n - 1, by have : 2 ≤ n := Fact.out; omega⟩).1 =
          ∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1 then 1 else 0 := rfl

theorem polyMulArray_isNonzero (F : Type*) [CommSemiring F] [Nontrivial F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    (polyMulArray F a ha).IsNonzero := by
  rw [PaperLib.TensorArray.isNonzero_iff]
  refine ⟨fun d ↦ ⟨0, (polyMulArray F a ha).dims_pos d⟩, ?_⟩
  simp [polyMulArray]

/-- **Definition 3.1 (`def:polynomial`)**: `n`-th order polynomial multiplication tensor
`𝒞_n(a_1, ..., a_{n-1})` in `TensorSemiring n F`. -/
@[expose] noncomputable def polyMulTensor (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) : TensorSemiring n F :=
  ofArray (polyMulArray F a ha)

theorem polyMulTensor_eq_ofArray (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    polyMulTensor F a ha = ofArray (polyMulArray F a ha) := rfl

theorem polyMulTensor_ne_zero (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    polyMulTensor F a ha ≠ 0 :=
  PaperLib.TensorSemiring.ofArray_ne_zero_iff.mpr (polyMulArray_isNonzero F a ha)

/-- Lagrange basis polynomial `L_r(X) = ∏_{s ≠ r} (ξ_r - ξ_s)⁻¹ (X - ξ_s)` on `D` distinct nodes. -/
private noncomputable def lagrangeBasis {K : Type*} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) : Polynomial K :=
  ∏ s ∈ Finset.univ.erase r, Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))

private theorem lagrangeBasis_eval_self {K : Type*} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).eval (ξ r) = 1 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun s hs ↦ ?_
  have hne : ξ r - ξ s ≠ 0 := sub_ne_zero.mpr (ξ.injective.ne (Finset.ne_of_mem_erase hs).symm)
  simp [hne]

private theorem lagrangeBasis_eval_ne {K : Type*} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) {r t : Fin D} (hrt : t ≠ r) :
    (lagrangeBasis ξ r).eval (ξ t) = 0 := by
  dsimp [lagrangeBasis]
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrt, Finset.mem_univ t⟩) (by simp)

private theorem lagrangeBasis_natDegree_le {K : Type*} [Field K] {D : ℕ}
    (ξ : Fin D ↪ K) (r : Fin D) :
    (lagrangeBasis ξ r).natDegree ≤ D - 1 := by
  dsimp [lagrangeBasis]
  calc (∏ s ∈ Finset.univ.erase r,
        Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))).natDegree
      ≤ ∑ s ∈ Finset.univ.erase r,
          (Polynomial.C (ξ r - ξ s)⁻¹ * (Polynomial.X - Polynomial.C (ξ s))).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _s ∈ Finset.univ.erase r, 1 := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : (Polynomial.C (ξ r - ξ s)⁻¹).natDegree = 0 := Polynomial.natDegree_C _
        have h2 : (Polynomial.X - Polynomial.C (ξ s)).natDegree ≤ 1 :=
          Polynomial.natDegree_X_sub_C_le (ξ s)
        omega
    _ = D - 1 := by simp

private theorem lagrange_monomial_coeff {K : Type*} [Field K] {D : ℕ} (hD : 0 < D)
    (ξ : Fin D ↪ K) {m : ℕ} (hm : m < D) (s : ℕ) :
    ∑ r : Fin D, (ξ r) ^ m * (lagrangeBasis ξ r).coeff s =
      if m = s then 1 else 0 := by
  classical
  set P : Polynomial K := Polynomial.X ^ m
  set Q : Polynomial K := P - ∑ r : Fin D, Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hdeg_sum : (∑ r : Fin D, Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r).natDegree ≤
        D - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact lagrangeBasis_natDegree_le ξ r
    have hQ_deg : Q.natDegree < D := by
      dsimp [Q]
      refine (Polynomial.natDegree_sub_le _ _).trans_lt ?_
      have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow m
      omega
    have hroots : ∀ t : Fin D, ξ t ∈ Q.roots := by
      intro t
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      dsimp [Q, P]
      have heval_sum :
          (∑ r : Fin D, Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r).eval (ξ t) =
            ∑ r : Fin D, (Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r).eval (ξ t) :=
        map_sum (Polynomial.evalRingHom (ξ t))
          (fun r : Fin D ↦ Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r) Finset.univ
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, heval_sum]
      have hsum : ∑ r : Fin D,
          (Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r).eval (ξ t) = (ξ t) ^ m := by
        rw [Finset.sum_eq_single t]
        · simp [lagrangeBasis_eval_self]
        · intro r _ hrt
          simp [lagrangeBasis_eval_ne ξ hrt.symm]
        · intro h; exact absurd (Finset.mem_univ t) h
      rw [hsum, sub_self]
    have hsub : Finset.univ.map ξ ⊆ Q.roots.toFinset := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
      exact Multiset.mem_toFinset.mpr (hroots t)
    have hcard1 : D ≤ Q.roots.toFinset.card := by
      simpa using Finset.card_le_card hsub
    have hcard2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
    have hcard3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  have hP_eq : P = ∑ r : Fin D, Polynomial.C ((ξ r) ^ m) * lagrangeBasis ξ r :=
    sub_eq_zero.mp hQ_zero
  have hc := congrArg (fun f : Polynomial K ↦ f.coeff s) hP_eq
  dsimp [P] at hc
  rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff] at hc
  simp_rw [Polynomial.coeff_C_mul] at hc
  rw [← hc]
  split_ifs <;> first | rfl | omega

private theorem polyMulTensor_le_of_inj {K : Type*} [Field K] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j)
    (ξ : Fin (polyMulOutDim a) ↪ K) :
    polyMulTensor K a ha ≤ (polyMulOutDim a : TensorSemiring n K) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  set D := polyMulOutDim a
  have hD_pos : 0 < D := polyMulOutDim_pos a
  dsimp only [polyMulTensor]
  rw [PaperLib.TensorSemiring.natCast_eq_diagTensor, PaperLib.TensorSemiring.diagTensor_pos hD_pos]
  refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
  set PA := polyMulArray K a ha
  let L : ∀ d : Fin n, Matrix (Fin (PA.dims d)) (Fin D) K := fun d ↦
    Matrix.of fun i r ↦
      if d.1 < n - 1 then (ξ r) ^ i.1 else (lagrangeBasis ξ r).coeff i.1
  refine ⟨L, ?_⟩
  apply applyLocal_eq_of_entry
  intro idx
  change (∑ u : Fin n → Fin D,
      (diagArray (R := K) n D hD_pos).entry u * ∏ d : Fin n, L d (idx d) (u d)) = PA.entry idx
  let d₀ : Fin n := ⟨0, NeZero.pos n⟩
  let diagEmb : Fin D ↪ (Fin n → Fin D) := ⟨fun r _ ↦ r, fun r₁ r₂ h ↦ congrFun h d₀⟩
  have hvan : ∀ u : Fin n → Fin D, u ∉ Finset.univ.map diagEmb →
      (diagArray (R := K) n D hD_pos).entry u * ∏ d : Fin n, L d (idx d) (u d) = 0 := by
    intro u hu
    rw [PaperLib.TensorArray.diagArray_entry_eq_ite hD_pos u, ifNeg, zero_mul]
    intro hall
    exact hu (Finset.mem_map.mpr ⟨u d₀, Finset.mem_univ _, funext fun d ↦ (hall d).symm⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map diagEmb))
    (fun u _ hu ↦ hvan u hu), Finset.sum_map]
  have hn_lt : n - 1 < n := by omega
  let d_last : Fin n := ⟨n - 1, hn_lt⟩
  have hsum_r : (∑ r : Fin D,
      (diagArray (R := K) n D hD_pos).entry (diagEmb r) *
        ∏ d : Fin n, L d (idx d) (diagEmb r d)) =
      ∑ r : Fin D, (ξ r) ^ (∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1) *
        (lagrangeBasis ξ r).coeff (idx d_last).1 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiag1 : (diagArray (R := K) n D hD_pos).entry (diagEmb r) = 1 := by
      rw [PaperLib.TensorArray.diagArray_entry_eq_ite hD_pos (diagEmb r)]
      exact ifPos fun _ ↦ rfl
    rw [hdiag1, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d_last), mul_comm]
    have hlast : L d_last (idx d_last) (diagEmb r d_last) =
        (lagrangeBasis ξ r).coeff (idx d_last).1 := by
      dsimp [L, d_last, diagEmb]
      exact ifNeg (Nat.lt_irrefl _)
    rw [hlast]
    congr 1
    let inEmb : Fin (n - 1) ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩,
      fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have herase_eq : Finset.univ.erase d_last = Finset.univ.map inEmb := by
      ext d
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
      constructor
      · intro hne
        have hlt : d.1 < n - 1 := by
          have := d.2; have : d.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); omega
        exact ⟨⟨d.1, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        intro h
        have hjv : j.1 = n - 1 := congrArg Fin.val h
        have := j.2; omega
    have hpow_prod : ∀ u : Finset (Fin (n - 1)),
        (∏ j ∈ u, (ξ r) ^ (idx ⟨j.1, by omega⟩).1) =
          (ξ r) ^ (∑ j ∈ u, (idx ⟨j.1, by omega⟩).1) := fun u ↦ by
      classical
      induction u using Finset.induction_on with
      | empty => simp
      | insert j u hj ih => rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, pow_add]
    rw [herase_eq, Finset.prod_map, ← hpow_prod Finset.univ]
    exact Finset.prod_congr rfl fun j _ ↦ by dsimp [L, inEmb, diagEmb]; exact ifPos j.2
  rw [hsum_r]
  have hm_lt : (∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1) < D :=
    sum_lt_polyMulOutDim (a := a)
      (fun j ↦ Fin.cast (by dsimp [PA, polyMulArray]; exact difPos j.2) (idx ⟨j.1, by omega⟩))
  rw [lagrange_monomial_coeff hD_pos ξ hm_lt (idx d_last).1]
  dsimp [PA, polyMulArray, d_last]
  by_cases hsum_eq : (∑ j : Fin (n - 1), (idx ⟨j.1, by omega⟩).1) = (idx d_last).1
  · rw [ifPos hsum_eq, ifPos hsum_eq.symm]
  · rw [ifNeg hsum_eq, ifNeg (Ne.symm hsum_eq)]

/-- Construct an input tuple with prescribed coordinate sum `s ≤ ∑ j, (a j - 1)`. -/
private def tupleOfSum : ∀ {m : ℕ} (a : Fin m → ℕ), (∀ j, 0 < a j) → ∀ (s : ℕ),
    s ≤ ∑ j : Fin m, (a j - 1) → ∀ j : Fin m, Fin (a j)
  | 0, _, _, _, _ => fun j ↦ j.elim0
  | m + 1, a, ha, s, hs =>
    let c₀ : ℕ := min s (a 0 - 1)
    have hc₀_lt : c₀ < a 0 := by have := ha 0; dsimp [c₀]; omega
    have hs_rem : s - c₀ ≤ ∑ j : Fin m, (a j.succ - 1) := by
      have hsum : ∑ j : Fin (m + 1), (a j - 1) = (a 0 - 1) + ∑ j : Fin m, (a j.succ - 1) :=
        Fin.sum_univ_succ _
      dsimp [c₀]; omega
    Fin.cons ⟨c₀, hc₀_lt⟩ (tupleOfSum (fun j ↦ a j.succ) (fun j ↦ ha j.succ) (s - c₀) hs_rem)

private theorem sum_tupleOfSum : ∀ {m : ℕ} (a : Fin m → ℕ) (ha : ∀ j, 0 < a j) (s : ℕ)
    (hs : s ≤ ∑ j : Fin m, (a j - 1)),
    (∑ j : Fin m, (tupleOfSum a ha s hs j).1) = s
  | 0, _, _, s, hs => by simp at hs; exact hs.symm
  | m + 1, a, ha, s, hs => by
    rw [Fin.sum_univ_succ]
    dsimp [tupleOfSum]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [sum_tupleOfSum]
    have hsum : ∑ j : Fin (m + 1), (a j - 1) = (a 0 - 1) + ∑ j : Fin m, (a j.succ - 1) :=
      Fin.sum_univ_succ _
    omega

private theorem flatteningRank_polyMulTensor (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    flatteningRank {d : Fin n | d.1 < n - 1} (polyMulTensor F a ha) = polyMulOutDim a := by
  classical
  have hn2 : 2 ≤ n := Fact.out
  generalize hS_def : ({d : Fin n | d.1 < n - 1} : Set (Fin n)) = S
  have hS_mem : ∀ d : Fin n, d ∈ S ↔ d.1 < n - 1 := fun d ↦ by rw [← hS_def]; rfl
  set D := polyMulOutDim a
  set PA := polyMulArray F a ha
  dsimp only [polyMulTensor]
  refine (PaperLib.TensorSemiring.flatteningRank_ofArray S PA).trans ?_
  rw [PaperLib.TensorArray.flatteningRank_eq_rank]
  set M := PA.flatteningMatrix S
  let d_last : Fin n := ⟨n - 1, by omega⟩
  have hd_compl : d_last ∈ Sᶜ := by simp [Set.mem_compl_iff, hS_mem, d_last]
  have hdim_last : PA.dims d_last = D := by
    dsimp [PA, polyMulArray, d_last, D]
    exact difNeg (Nat.lt_irrefl _)
  have hcol_card : Fintype.card (PaperLib.TensorArray.FlatteningCol S PA.dims) = D := by
    let eCol : PaperLib.TensorArray.FlatteningCol S PA.dims ≃ Fin D :=
      { toFun := fun c ↦ Fin.cast hdim_last (c ⟨d_last, hd_compl⟩)
        invFun := fun s d ↦ by
          have hd_eq : d.1 = d_last := by
            have hnot : ¬ d.1.1 < n - 1 := mt (hS_mem d.1).mpr d.2
            have := d.1.2; ext; dsimp [d_last]; omega
          exact Fin.cast ((congrArg PA.dims hd_eq).trans hdim_last).symm s
        left_inv := fun c ↦ by
          ext d
          have hd_eq : d = ⟨d_last, hd_compl⟩ := by
            have hnot : ¬ d.1.1 < n - 1 := mt (hS_mem d.1).mpr d.2
            have := d.1.2; ext; dsimp [d_last]; omega
          cases hd_eq; simp
        right_inv := fun s ↦ by simp }
    exact (Fintype.card_congr eCol).trans (Fintype.card_fin D)
  have hle_D : M.rank ≤ D := (Matrix.rank_le_card_width M).trans_eq hcol_card
  let colOf : Fin D → PaperLib.TensorArray.FlatteningCol S PA.dims := fun t d ↦ by
    have hd_eq : d.1 = d_last := by
      have hnot : ¬ d.1.1 < n - 1 := mt (hS_mem d.1).mpr d.2
      have := d.1.2; ext; dsimp [d_last]; omega
    exact Fin.cast ((congrArg PA.dims hd_eq).trans hdim_last).symm t
  have hs_le : ∀ s : Fin D, s.1 ≤ ∑ j : Fin (n - 1), (a j - 1) := fun s ↦ by
    have := s.2; dsimp [D, polyMulOutDim] at this; omega
  let rowOf : Fin D → PaperLib.TensorArray.FlatteningRow S PA.dims := fun s d ↦
    have hd_lt : d.1.1 < n - 1 := (hS_mem d.1).mp d.2
    Fin.cast (show a ⟨d.1.1, hd_lt⟩ =
      PA.dims d.1 by dsimp [PA, polyMulArray]; rw [difPos hd_lt])
      (tupleOfSum a ha s.1 (hs_le s) ⟨d.1.1, hd_lt⟩)
  have hM_id : ∀ s t : Fin D, M (rowOf s) (colOf t) = if t = s then 1 else 0 := by
    intro s t
    dsimp only [M]
    rw [PaperLib.TensorArray.flatteningMatrix_apply]
    dsimp [PA, polyMulArray]
    have hout : (PaperLib.TensorArray.joinFlatteningIdx S (rowOf s) (colOf t) d_last).1 = t.1 := by
      have hnot : d_last ∉ S := hd_compl
      simp [hnot, colOf]
    have hin : (∑ j : Fin (n - 1),
        (PaperLib.TensorArray.joinFlatteningIdx S (rowOf s) (colOf t) ⟨j.1, by omega⟩).1) =
          s.1 := by
      have h1 : ∀ j : Fin (n - 1),
          (PaperLib.TensorArray.joinFlatteningIdx S (rowOf s) (colOf t) ⟨j.1, by omega⟩).1 =
            (tupleOfSum a ha s.1 (hs_le s) j).1 := by
        intro j
        have hjS : (⟨j.1, by omega⟩ : Fin n) ∈ S := (hS_mem _).mpr j.2
        simp [hjS, rowOf]
      simp_rw [h1]
      exact sum_tupleOfSum a ha s.1 (hs_le s)
    change (if (PaperLib.TensorArray.joinFlatteningIdx S (rowOf s) (colOf t) d_last).1 =
        ∑ j : Fin (n - 1),
          (PaperLib.TensorArray.joinFlatteningIdx S (rowOf s) (colOf t) ⟨j.1, by omega⟩).1
      then (1 : F) else 0) = _
    rw [hout, hin]
    by_cases hts : t = s
    · subst hts; simp
    · rw [ifNeg (Fin.val_ne_of_ne hts), ifNeg hts]
  have hli : LinearIndependent F (fun t : Fin D ↦ M.col (colOf t)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hval := congrFun hg (rowOf s)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
      hM_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  have hD_le : D ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hli_range : LinearIndependent F
        (fun t : Fin D ↦ (⟨M.col (colOf t), Submodule.subset_span ⟨colOf t, rfl⟩⟩ :
          Submodule.span F (Set.range M.col))) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_val : ∑ t : Fin D, g t • M.col (colOf t) = 0 := by
        simpa using congrArg Subtype.val hg
      exact Fintype.linearIndependent_iff.mp hli g hg_val
    simpa using hli_range.fintype_card_le_finrank
  exact Nat.le_antisymm hle_D hD_le

/-- **Lemma 3.2 (`lem:polynomial-rank`)**: asymptotic rank, degeneration, and interpolation-field
ordinary rank of the polynomial multiplication tensor `𝒞_n(a_1, ..., a_{n-1})`. -/
theorem lem_polynomial_rank (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (a : Fin (n - 1) → ℕ) (ha : ∀ j, 0 < a j) :
    asymptoticRank (polyMulTensor F a ha) = (polyMulOutDim a : ℝ) ∧
    DegeneratesTo (polyMulTensor F a ha) (polyMulOutDim a : TensorSemiring n F) ∧
    ((Nonempty (Fin (polyMulOutDim a) ↪ F)) →
      tensorRank (polyMulTensor F a ha) = polyMulOutDim a) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  set D := polyMulOutDim a
  let ξ_RF : Fin D ↪ RatFunc F :=
    ⟨fun r ↦ algebraMap (Polynomial F) (RatFunc F) (Polynomial.X ^ r.1), fun r₁ r₂ h ↦ by
      have hp := RatFunc.algebraMap_injective F h
      have hd := congrArg Polynomial.natDegree hp
      simp only [Polynomial.natDegree_X_pow] at hd
      exact Fin.ext hd⟩
  have hmap_eq : PaperLib.TensorSemiring.mapRingHom (algebraMap F (RatFunc F))
      (FaithfulSMul.algebraMap_injective F (RatFunc F)) (polyMulTensor F a ha) =
      polyMulTensor (RatFunc F) a ha := by
    dsimp only [polyMulTensor]
    rw [PaperLib.TensorSemiring.mapRingHom_ofArray]
    congr 1; dsimp [polyMulArray]; congr 1; funext idx; split_ifs <;> simp
  have hdeg : DegeneratesTo (polyMulTensor F a ha) (D : TensorSemiring n F) := by
    refine lem_rational_specialization (polyMulTensor F a ha) D ?_
    rw [hmap_eq]
    exact polyMulTensor_le_of_inj a ha ξ_RF
  have haR_le : asymptoticRank (polyMulTensor F a ha) ≤ (D : ℝ) := by
    obtain ⟨⟨φ, hφ⟩, _⟩ :=
      PaperLib.TensorSemiring.isGreatest_spectralPoint_eval (polyMulTensor F a ha)
    exact (hφ : φ _ = asymptoticRank _).symm.trans_le (by simpa using hdeg.spectralPoint_le φ)
  set S : Set (Fin n) := {d : Fin n | d.1 < n - 1}
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S]; omega⟩
  have hSc_ne : Sᶜ.Nonempty := ⟨⟨n - 1, by omega⟩, by simp [S]⟩
  have hfr_eq := flatteningRank_polyMulTensor F a ha
  have hrk_ge : D ≤ tensorRank (polyMulTensor F a ha) := by
    change polyMulOutDim a ≤ _
    rw [← hfr_eq]
    exact (lem_flattening_properties hS_ne hSc_ne).1 (polyMulTensor F a ha) |>.2
  have haR_ge : (D : ℝ) ≤ asymptoticRank (polyMulTensor F a ha) := by
    have hseq : ∀ N : ℕ, 1 ≤ N →
        (D : ℝ) ≤ (tensorRank ((polyMulTensor F a ha) ^ N) : ℝ) ^ (N : ℝ)⁻¹ := by
      intro N hN
      have hfr_le := (lem_flattening_properties hS_ne hSc_ne).1
        ((polyMulTensor F a ha) ^ N) |>.2
      have hfr_D : flatteningRank S (polyMulTensor F a ha) = D := hfr_eq
      have hfr_pow : ∀ M : ℕ, 1 ≤ M →
          flatteningRank S ((polyMulTensor F a ha) ^ M) = D ^ M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          rw [pow_one, pow_one]
          exact hfr_D
        | succ m _ ih =>
          rw [pow_succ (polyMulTensor F a ha) m, pow_succ D m, ← ih, ← hfr_D]
          exact PaperLib.TensorSemiring.flatteningRank_mul S
            ((polyMulTensor F a ha) ^ m) (polyMulTensor F a ha)
      rw [hfr_pow N hN] at hfr_le
      have hcast : ((D : ℝ) ^ N) ≤ (tensorRank ((polyMulTensor F a ha) ^ N) : ℝ) := by
        exact_mod_cast hfr_le
      have hpow_r := Real.rpow_le_rpow (by positivity) hcast (inv_nonneg.mpr (Nat.cast_nonneg N))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg D),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hpow_r
    exact ge_of_tendsto (PaperLib.TensorSemiring.tendsto_asymptoticRank _)
      ((Filter.eventually_ge_atTop 1).mono hseq)
  refine ⟨le_antisymm haR_le haR_ge, hdeg, fun ⟨ξ⟩ ↦ le_antisymm ?_ hrk_ge⟩
  exact PaperLib.StrassenPreorder.abstractRank_le_iff.mpr (polyMulTensor_le_of_inj a ha ξ)

/-! ### Section 3.2: Simultaneous Separation (`thm:separation`) -/

/-- Aligned partial direct sum `A_0 ⊞_{(k-2, k-1)} ⋯ ⊞_{(k-2, k-1)} A_{M-1}` of `M` `k`-th order
tensor arrays sharing dimensions `shared d` on the first `k - 2` legs (`def:partial-direct-sum`). -/
@[expose] def alignedPartialSum {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d) :
    TensorArray k F :=
  let hk2 : 2 ≤ k := Fact.out
  let u : Fin k := ⟨k - 2, by omega⟩
  let v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := by intro heq; have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  partialDirectSum hM u v huv shared hshared
    (fun h ↦ (A h).dims u) (fun h ↦ (A h).dims v)
    (fun h ↦ (A h).dims_pos u) (fun h ↦ (A h).dims_pos v)
    fun h idx ↦ (A h).entry fun d ↦
      Fin.cast (by
        split_ifs with hdu hdv
        · subst hdu; rfl
        · subst hdv; rfl
        · have hlt : d.1 < k - 2 := by
            have := d.2
            have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
            have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
            omega
          exact (halign h d hlt).symm) (idx d)

private theorem exists_sectorIndex {M : ℕ} (n : Fin M → ℕ)
    {x : ℕ} (hx : x < ∑ t : Fin M, n t) :
    ∃ h : Fin M, PaperLib.TensorArray.sectorOffset n h ≤ x ∧
      x < PaperLib.TensorArray.sectorOffset n h + n h := by
  classical
  by_contra hall
  push Not at hall
  let S_all : Finset ℕ := Finset.univ.biUnion fun h : Fin M ↦
    Finset.Ico (PaperLib.TensorArray.sectorOffset n h)
      (PaperLib.TensorArray.sectorOffset n h + n h)
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint fun h : Fin M ↦
      Finset.Ico (PaperLib.TensorArray.sectorOffset n h)
        (PaperLib.TensorArray.sectorOffset n h + n h) := by
    intro h₁ _ h₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rw [Finset.mem_Ico] at hy₁ hy₂
    obtain ⟨heq, _⟩ := PaperLib.TensorArray.eq_of_sectorOffset_overlap
      (Nat.sub_lt_left_of_lt_add hy₁.1 hy₁.2)
      (Nat.sub_lt_left_of_lt_add hy₂.1 hy₂.2)
      ((Nat.add_sub_of_le hy₁.1).trans (Nat.add_sub_of_le hy₂.1).symm)
    exact hne heq
  have hcard_eq : S_all.card = ∑ t : Fin M, n t := by
    dsimp [S_all]
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun h _ ↦ by simp
  have hsub : S_all ⊆ Finset.range (∑ t : Fin M, n t) := by
    intro y hy
    obtain ⟨h, _, hyh⟩ := Finset.mem_biUnion.mp hy
    rw [Finset.mem_Ico] at hyh
    rw [Finset.mem_range]
    have hlt := PaperLib.TensorArray.sectorOffset_add_lt_sum h
      (Nat.sub_lt_left_of_lt_add hyh.1 hyh.2)
    rwa [Nat.add_sub_of_le hyh.1] at hlt
  have heq_set : S_all = Finset.range (∑ t : Fin M, n t) :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hcard_eq])
  have hx_mem : x ∈ S_all := by rw [heq_set]; exact Finset.mem_range.mpr hx
  obtain ⟨h, _, hyh⟩ := Finset.mem_biUnion.mp hx_mem
  rw [Finset.mem_Ico] at hyh
  exact absurd hyh.2 (not_lt.mpr (hall h hyh.1))

/-- Unique sector index `h : Fin M` containing `x < ∑_{t : Fin M} n t`. -/
noncomputable def sectorIndex {M : ℕ} (n : Fin M → ℕ)
    {x : ℕ} (hx : x < ∑ t : Fin M, n t) : Fin M :=
  Classical.choose (exists_sectorIndex n hx)

theorem sectorIndex_spec {M : ℕ} (n : Fin M → ℕ)
    {x : ℕ} (hx : x < ∑ t : Fin M, n t) :
    PaperLib.TensorArray.sectorOffset n (sectorIndex n hx) ≤ x ∧
    x < PaperLib.TensorArray.sectorOffset n (sectorIndex n hx) + n (sectorIndex n hx) :=
  Classical.choose_spec (exists_sectorIndex n hx)

theorem sectorIndex_eq_of_mem {M : ℕ} {n : Fin M → ℕ} {x : ℕ}
    (hx : x < ∑ t : Fin M, n t) {h : Fin M}
    (h1 : PaperLib.TensorArray.sectorOffset n h ≤ x)
    (h2 : x < PaperLib.TensorArray.sectorOffset n h + n h) :
    sectorIndex n hx = h := by
  obtain ⟨hs1, hs2⟩ := sectorIndex_spec n hx
  exact (PaperLib.TensorArray.eq_of_sectorOffset_overlap
    (Nat.sub_lt_left_of_lt_add hs1 hs2)
    (Nat.sub_lt_left_of_lt_add h1 h2)
    ((Nat.add_sub_of_le hs1).trans (Nat.add_sub_of_le h1).symm)).1

theorem alignedPartialSum_dims_u {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d) :
    (alignedPartialSum hM shared hshared A halign).dims
      ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩ =
      ∑ h : Fin M, (A h).dims ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩ := by
  dsimp only [alignedPartialSum]
  rw [PaperLib.TensorArray.partialDirectSum_dims]
  exact ifPos rfl

theorem alignedPartialSum_dims_v {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d) :
    (alignedPartialSum hM shared hshared A halign).dims
      ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩ =
      ∑ h : Fin M, (A h).dims ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩ := by
  have hk2 : 2 ≤ k := Fact.out
  dsimp only [alignedPartialSum]
  rw [PaperLib.TensorArray.partialDirectSum_dims,
    ifNeg (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega), ifPos rfl]

theorem alignedPartialSum_dims_shared {F : Type*} [CommSemiring F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    {d : Fin k} (hlt : d.1 < k - 2) :
    (alignedPartialSum hM shared hshared A halign).dims d = shared d := by
  have hk2 : 2 ≤ k := Fact.out
  dsimp only [alignedPartialSum]
  rw [PaperLib.TensorArray.partialDirectSum_dims,
    ifNeg (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
    ifNeg (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

theorem alignedPartialSum_entry_of_sector {F : Type*} [CommSemiring F]
    {k : ℕ} [Fact (2 ≤ k)] {M : ℕ} (hM : 0 < M)
    (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d)
    (idx : ∀ d : Fin k, Fin ((alignedPartialSum hM shared hshared A halign).dims d)) :
    let u : Fin k := ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩
    let v : Fin k := ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩
    let nu := fun h ↦ (A h).dims u
    let nv := fun h ↦ (A h).dims v
    let hu_lt : (idx u).1 < ∑ h : Fin M, nu h :=
      (idx u).2.trans_eq (alignedPartialSum_dims_u hM shared hshared A halign)
    let hv_lt : (idx v).1 < ∑ h : Fin M, nv h :=
      (idx v).2.trans_eq (alignedPartialSum_dims_v hM shared hshared A halign)
    let h_u := sectorIndex nu hu_lt
    let h_v := sectorIndex nv hv_lt
    (alignedPartialSum hM shared hshared A halign).entry idx =
      if h_eq : h_u = h_v then
        (A h_u).entry fun d ↦
          if hdu : d = u then
            Fin.cast (congrArg (A h_u).dims hdu.symm)
              (⟨(idx u).1 - PaperLib.TensorArray.sectorOffset nu h_u,
                Nat.sub_lt_left_of_lt_add (sectorIndex_spec nu hu_lt).1
                  (sectorIndex_spec nu hu_lt).2⟩ : Fin (nu h_u))
          else if hdv : d = v then
            Fin.cast (congrArg (A h_u).dims hdv.symm)
              (⟨(idx v).1 - PaperLib.TensorArray.sectorOffset nv h_u, by
                have hspec : PaperLib.TensorArray.sectorOffset nv h_v ≤ (idx v).1 ∧
                    (idx v).1 < PaperLib.TensorArray.sectorOffset nv h_v + nv h_v :=
                  sectorIndex_spec nv hv_lt
                rw [← h_eq] at hspec
                exact Nat.sub_lt_left_of_lt_add hspec.1 hspec.2⟩ : Fin (nv h_u))
          else
            Fin.cast (by
              have hk2 : 2 ≤ k := Fact.out
              have hlt : d.1 < k - 2 := by
                have := d.2
                have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
                have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
                omega
              exact (alignedPartialSum_dims_shared hM shared hshared A halign hlt).trans
                (halign h_u d hlt).symm) (idx d)
      else 0 := by
  intro u v nu nv hu_lt hv_lt h_u h_v
  have hk2 : 2 ≤ k := Fact.out
  have huv : u ≠ v := by intro heq; have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  dsimp only [alignedPartialSum]
  refine (PaperLib.TensorArray.partialDirectSum_entry (R := F) hM u v huv shared hshared nu nv
    (fun h ↦ (A h).dims_pos u) (fun h ↦ (A h).dims_pos v) _ idx).trans ?_
  dsimp only
  by_cases h_eq : h_u = h_v
  · rw [difPos h_eq, Finset.sum_eq_single h_u]
    · have hsu := sectorIndex_spec nu hu_lt
      have hsv : PaperLib.TensorArray.sectorOffset nv h_v ≤ (idx v).1 ∧
          (idx v).1 < PaperLib.TensorArray.sectorOffset nv h_v + nv h_v :=
        sectorIndex_spec nv hv_lt
      rw [← h_eq] at hsv
      rw [difPos ⟨hsu.1, hsu.2, hsv.1, hsv.2⟩]
      congr 1; funext d
      by_cases hdu : d = u
      · subst hdu; apply Fin.ext; simp (config := { zetaDelta := true })
      · by_cases hdv : d = v
        · subst hdv; apply Fin.ext
          have hvu : (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ := huv.symm
          simp (config := { zetaDelta := true }) [hvu]
        · rw [difNeg hdu, difNeg hdv]
          apply Fin.ext
          simp only [Fin.val_cast]
          rw [difNeg (fun h ↦ hdu (Fin.ext (congrArg Fin.val h))),
            difNeg (fun h ↦ hdv (Fin.ext (congrArg Fin.val h)))]
          rfl
    · intro h _ hne
      rw [difNeg]
      rintro ⟨h1, h2, _, _⟩
      exact hne (sectorIndex_eq_of_mem hu_lt h1 h2).symm
    · intro h; exact absurd (Finset.mem_univ h_u) h
  · rw [difNeg h_eq]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [difNeg]
    rintro ⟨h1, h2, h3, h4⟩
    have he1 : h_u = h := sectorIndex_eq_of_mem hu_lt h1 h2
    have he2 : h_v = h := sectorIndex_eq_of_mem hv_lt h3 h4
    exact h_eq (he1.trans he2.symm)

/-- Full `r`-block direct sum array separating ALL `k` legs across `m : Fin r`. -/
private noncomputable def fullBlockSum {F : Type*} [CommSemiring F] {k : ℕ} [NeZero k]
    {r : ℕ} (hr : 0 < r) (B : Fin r → TensorArray k F) : TensorArray k F where
  dims d := ∑ m : Fin r, (B m).dims d
  dims_pos d := Finset.sum_pos (fun m _ ↦ (B m).dims_pos d) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  entry j :=
    let m₀ := sectorIndex (fun m ↦ (B m).dims 0) (j 0).2
    if hall : ∀ d : Fin k, sectorIndex (fun m ↦ (B m).dims d) (j d).2 = m₀ then
      (B m₀).entry fun d ↦
        ⟨(j d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) m₀, by
          have hs := sectorIndex_spec (fun m ↦ (B m).dims d) (j d).2
          rw [hall d] at hs
          exact Nat.sub_lt_left_of_lt_add hs.1 hs.2⟩
    else 0

private theorem entry_eq_of_mk_eq {F : Type*} {k r : ℕ} (B : Fin r → TensorArray k F)
    {m₁ m₂ : Fin r} (hm : m₁ = m₂)
    {f₁ : ∀ d : Fin k, Fin ((B m₁).dims d)} {f₂ : ∀ d : Fin k, Fin ((B m₂).dims d)}
    (hf : ∀ d : Fin k, (f₁ d).1 = (f₂ d).1) :
    (B m₁).entry f₁ = (B m₂).entry f₂ := by
  subst hm
  congr 1; funext d; exact Fin.ext (hf d)

private theorem emb_eq_of_mk_eq {k r : ℕ} {S : Fin k → ℕ} {dims : Fin r → Fin k → ℕ}
    (emb : ∀ (m : Fin r) (d : Fin k), Fin (dims m d) → Fin (S d))
    {m₁ m₂ : Fin r} {d : Fin k} (hm : m₁ = m₂)
    {x₁ : Fin (dims m₁ d)} {x₂ : Fin (dims m₂ d)} (hx : x₁.1 = x₂.1) :
    emb m₁ d x₁ = emb m₂ d x₂ := by
  subst hm
  exact congrArg (emb m₁ d) (Fin.ext hx)

private theorem ofArray_fullBlockSum {F : Type*} [Field F] {k : ℕ} [NeZero k] :
    ∀ {r : ℕ} (hr : 0 < r) (B : Fin r → TensorArray k F),
      (∀ m : Fin r, (B m).IsNonzero) →
      ofArray (fullBlockSum hr B) = ∑ m : Fin r, ofArray (B m)
  | 0, hr, _, _ => by omega
  | 1, _, B, _ => by
    rw [Fin.sum_univ_one]
    have hdim1 : ∀ d : Fin k, (B 0).dims d = (fullBlockSum Nat.one_pos B).dims d :=
      fun d ↦ by simp [fullBlockSum]
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
      ⟨fun d ↦ finCongr (hdim1 d), fun j ↦ ?_⟩
    dsimp [fullBlockSum]
    have hsec0 : ∀ d : Fin k,
        sectorIndex (fun m : Fin 1 ↦ (B m).dims d) (finCongr (hdim1 d) (j d)).2 = 0 :=
      fun _ ↦ Subsingleton.elim _ 0
    split_ifs with hall
    · refine entry_eq_of_mk_eq B (hsec0 0).symm fun d ↦ ?_
      have hoff1 : ∀ x : Fin 1,
          PaperLib.TensorArray.sectorOffset (fun m : Fin 1 ↦ (B m).dims d) x = 0 := fun x ↦ by
        rw [Subsingleton.elim x 0]; exact PaperLib.TensorArray.sectorOffset_zero _
      dsimp
      rw [hoff1, Nat.sub_zero]
      rfl
    · exact absurd (fun d ↦ (hsec0 d).trans (hsec0 0).symm) hall
  | r + 2, _, B, hB_nz => by
    have hr1 : 0 < r + 1 := Nat.succ_pos r
    let B_tail : Fin (r + 1) → TensorArray k F := fun m ↦ B m.succ
    have htail_nz : ∀ m, (B_tail m).IsNonzero := fun m ↦ hB_nz m.succ
    have hsum_tail_nz : (fullBlockSum hr1 B_tail).IsNonzero := by
      rw [PaperLib.TensorArray.isNonzero_iff]
      obtain ⟨i₀, hi₀⟩ := PaperLib.TensorArray.isNonzero_iff.mp (htail_nz 0)
      let idx₀ : ∀ d : Fin k, Fin ((fullBlockSum hr1 B_tail).dims d) := fun d ↦
        ⟨(i₀ d).1, by
          have := PaperLib.TensorArray.sectorOffset_add_lt_sum (n := fun m ↦ (B_tail m).dims d)
            0 (i₀ d).2
          simpa [fullBlockSum] using this⟩
      refine ⟨idx₀, ?_⟩
      dsimp [fullBlockSum]
      have hoff0 : ∀ d, PaperLib.TensorArray.sectorOffset (fun m ↦ (B_tail m).dims d) 0 = 0 :=
        fun _ ↦ PaperLib.TensorArray.sectorOffset_zero _
      have hm0 : ∀ d : Fin k, sectorIndex (fun m ↦ (B_tail m).dims d) (idx₀ d).2 = 0 := fun d ↦
        sectorIndex_eq_of_mem (idx₀ d).2 (by rw [hoff0 d]; exact Nat.zero_le _)
          (by rw [hoff0 d, zero_add]; exact (i₀ d).2)
      rw [difPos (fun d ↦ (hm0 d).trans (hm0 0).symm)]
      have h0 := hm0 0
      have hent_eq := entry_eq_of_mk_eq B_tail h0
        (f₁ := fun d ↦ ⟨(idx₀ d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B_tail m).dims d)
          (sectorIndex (fun m ↦ (B_tail m).dims 0) (idx₀ 0).2), by
            have hs := sectorIndex_spec (fun m ↦ (B_tail m).dims d) (idx₀ d).2
            rw [(hm0 d).trans h0.symm] at hs
            exact Nat.sub_lt_left_of_lt_add hs.1 hs.2⟩)
        (f₂ := i₀)
        (fun d ↦ by dsimp [idx₀]; rw [h0, hoff0 d, Nat.sub_zero])
      rwa [hent_eq]
    rw [Fin.sum_univ_succ, ← ofArray_fullBlockSum hr1 B_tail htail_nz,
      ← PaperLib.TensorSemiring.ofArray_kroneckerAdd (hB_nz 0) hsum_tail_nz]
    have hdim_s : ∀ d : Fin k,
        ((B 0).kroneckerAdd (fullBlockSum hr1 B_tail)).dims d =
          (fullBlockSum (Nat.succ_pos (r + 1)) B).dims d :=
      fun d ↦ (Fin.sum_univ_succ fun m ↦ (B m).dims d).symm
    refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
      ⟨fun d ↦ finCongr (hdim_s d), fun j ↦ ?_⟩
    let j' : ∀ d : Fin k, Fin ((fullBlockSum (Nat.succ_pos (r + 1)) B).dims d) :=
      fun d ↦ finCongr (hdim_s d) (j d)
    have hj'_val : ∀ d : Fin k, (j' d).1 = (j d).1 := fun _ ↦ rfl
    have hoff_zero : ∀ d, PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) 0 = 0 :=
      fun _ ↦ PaperLib.TensorArray.sectorOffset_zero _
    have hoff_succ : ∀ (d : Fin k) (m : Fin (r + 1)),
        PaperLib.TensorArray.sectorOffset (fun x ↦ (B x).dims d) m.succ =
          (B 0).dims d + PaperLib.TensorArray.sectorOffset (fun x ↦ (B_tail x).dims d) m :=
      fun d m ↦ PaperLib.TensorArray.sectorOffset_succ (fun x ↦ (B x).dims d) m
    change ((B 0).kroneckerAdd (fullBlockSum hr1 B_tail)).entry j =
      (fullBlockSum (Nat.succ_pos (r + 1)) B).entry j'
    by_cases hL : ∀ d : Fin k, (j d).1 < (B 0).dims d
    · have hm0 : ∀ d : Fin k, sectorIndex (fun m ↦ (B m).dims d) (j' d).2 = 0 := fun d ↦
        sectorIndex_eq_of_mem (j' d).2 (by rw [hoff_zero d]; exact Nat.zero_le _)
          (by rw [hoff_zero d, zero_add, hj'_val d]; exact hL d)
      refine (PaperLib.TensorArray.kroneckerAdd_entry_of_lt _ _ j hL).trans ?_
      dsimp [fullBlockSum]
      rw [difPos (fun d ↦ (hm0 d).trans (hm0 0).symm)]
      exact entry_eq_of_mk_eq B (hm0 0).symm fun d ↦ by
        dsimp; rw [hj'_val d, hm0 0, hoff_zero d, Nat.sub_zero]
    · by_cases hR : ∀ d : Fin k, (B 0).dims d ≤ (j d).1
      · refine (PaperLib.TensorArray.kroneckerAdd_entry_of_ge _ _ j hL hR).trans ?_
        dsimp [fullBlockSum]
        let j_tail : ∀ d : Fin k, Fin (∑ m : Fin (r + 1), (B_tail m).dims d) := fun d ↦
          ⟨(j d).1 - (B 0).dims d, Nat.sub_lt_left_of_lt_add (hR d) (j d).2⟩
        have hsec_succ : ∀ d : Fin k,
            sectorIndex (fun m ↦ (B m).dims d) (j' d).2 =
              (sectorIndex (fun m ↦ (B_tail m).dims d) (j_tail d).2).succ := fun d ↦ by
          set mt := sectorIndex (fun m ↦ (B_tail m).dims d) (j_tail d).2
          obtain ⟨hs1, hs2⟩ := sectorIndex_spec (fun m ↦ (B_tail m).dims d) (j_tail d).2
          have hs1' : PaperLib.TensorArray.sectorOffset (fun m ↦ (B_tail m).dims d) mt ≤
              (j d).1 - (B 0).dims d := hs1
          have hs2' : (j d).1 - (B 0).dims d <
              PaperLib.TensorArray.sectorOffset (fun m ↦ (B_tail m).dims d) mt +
                (B mt.succ).dims d := hs2
          have hRd := hR d
          exact sectorIndex_eq_of_mem (j' d).2
            (by rw [hoff_succ, hj'_val d]; omega)
            (by rw [hoff_succ, hj'_val d]; omega)
        by_cases hall_t : ∀ d : Fin k,
            sectorIndex (fun m ↦ (B_tail m).dims d) (j_tail d).2 =
              sectorIndex (fun m ↦ (B_tail m).dims 0) (j_tail 0).2
        · have hall_full : ∀ d : Fin k,
              sectorIndex (fun m ↦ (B m).dims d) (j' d).2 =
                sectorIndex (fun m ↦ (B m).dims 0) (j' 0).2 :=
            fun d ↦ by rw [hsec_succ d, hsec_succ 0, hall_t d]
          rw [difPos hall_t, difPos hall_full]
          exact entry_eq_of_mk_eq B (hsec_succ 0).symm fun d ↦ by
            dsimp [j_tail]; rw [hj'_val d, hsec_succ 0, hoff_succ]
            have hRd := hR d; omega
        · have hnot_full : ¬ ∀ d : Fin k,
              sectorIndex (fun m ↦ (B m).dims d) (j' d).2 =
                sectorIndex (fun m ↦ (B m).dims 0) (j' 0).2 := by
            intro hall_full; apply hall_t; intro d
            exact Fin.succ_injective _ ((hsec_succ d).symm.trans
              ((hall_full d).trans (hsec_succ 0)))
          rw [difNeg hall_t, difNeg hnot_full]
      · refine (PaperLib.TensorArray.kroneckerAdd_entry_of_mixed _ _ j hL hR).trans ?_
        dsimp [fullBlockSum]
        rw [difNeg]
        intro hall_full
        push Not at hL hR
        obtain ⟨d₁, hd₁⟩ := hL
        obtain ⟨d₂, hd₂⟩ := hR
        have hs₂ : sectorIndex (fun m ↦ (B m).dims d₂) (j' d₂).2 = 0 :=
          sectorIndex_eq_of_mem (j' d₂).2 (by rw [hoff_zero d₂]; exact Nat.zero_le _)
            (by rw [hoff_zero d₂, zero_add, hj'_val d₂]; exact hd₂)
        have hs₁_ne : sectorIndex (fun m ↦ (B m).dims d₁) (j' d₁).2 ≠ 0 := by
          intro h0
          have hspec := (sectorIndex_spec (fun m ↦ (B m).dims d₁) (j' d₁).2).2
          rw [h0, hoff_zero d₁, zero_add, hj'_val d₁] at hspec
          omega
        exact hs₁_ne ((hall_full d₁).trans ((hall_full d₂).symm.trans hs₂))

/-- **Theorem 3.4 (`thm:separation`)**: simultaneous separation of `M` blocks sharing `k - 2` legs
at linear cost `D_{k, M} = 1 + (k - 1) * (M - 1)`, retaining an `M`-dimensional edge in every
block. -/
theorem thm_separation (F : Type*) [Field F] {k : ℕ} [Fact (2 ≤ k)]
    {M : ℕ} (hM : 0 < M) (shared : Fin k → ℕ) (hshared : ∀ d, 0 < shared d)
    (A : Fin M → TensorArray k F)
    (halign : ∀ (h : Fin M) (d : Fin k), d.1 < k - 2 → (A h).dims d = shared d) :
    let u : Fin k := ⟨k - 2, by have : 2 ≤ k := Fact.out; omega⟩
    let v : Fin k := ⟨k - 1, by have : 2 ≤ k := Fact.out; omega⟩
    let D_kM : ℕ := 1 + (k - 1) * (M - 1)
    DegeneratesTo
      (∑ h : Fin M, ofArray (A h) * edgeTensor F k u v M)
      ((D_kM : TensorSemiring k F) * ofArray (alignedPartialSum hM shared hshared A halign)) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  set u : Fin k := ⟨k - 2, by omega⟩
  set v : Fin k := ⟨k - 1, by omega⟩
  have huv : u ≠ v := by intro heq; have := congrArg Fin.val heq; dsimp [u, v] at this; omega
  set D_kM : ℕ := 1 + (k - 1) * (M - 1)
  set A_sum := alignedPartialSum hM shared hshared A halign
  let auxDims : Fin (k - 1) → ℕ := fun _ ↦ M
  have haux_pos : ∀ j : Fin (k - 1), 0 < auxDims j := fun _ ↦ hM
  have hout_eq : polyMulOutDim auxDims = D_kM := by
    simp [polyMulOutDim, auxDims, D_kM]
  set C_arr := polyMulArray F auxDims haux_pos
  set P_arr := A_sum.kroneckerMul C_arr
  set nu := fun h : Fin M ↦ (A h).dims u
  set nv := fun h : Fin M ↦ (A h).dims v
  -- Step 1: Assign integer weights w on P_arr so total weight on supported entries is
  -- ∑_{d < k - 2} (g_d - h)^2 ≥ 0!
  let w : ∀ d : Fin k, Fin (P_arr.dims d) → ℤ := fun d idx_d ↦
    let p := finProdFinEquiv.symm idx_d
    if hlt : d.1 < k - 2 then
      ((p.2).1 : ℤ) ^ 2
    else if hdu : d = u then
      let hu_lt : p.1.1 < ∑ h : Fin M, nu h :=
        p.1.2.trans_eq ((congrArg A_sum.dims hdu).trans
          (alignedPartialSum_dims_u hM shared hshared A halign))
      let h_u := sectorIndex nu hu_lt
      2 * (h_u.1 : ℤ) * ((p.2).1 : ℤ) + ((k - 2 : ℕ) : ℤ) * (h_u.1 : ℤ) ^ 2
    else
      let hv_lt : p.1.1 < ∑ h : Fin M, nv h := by
        have hdv : d = v := by
          have := d.2
          have h2 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
          ext; dsimp [v]; omega
        exact p.1.2.trans_eq ((congrArg A_sum.dims hdv).trans
          (alignedPartialSum_dims_v hM shared hshared A halign))
      let h_v := sectorIndex nv hv_lt;
      -(2 * (h_v.1 : ℤ) * ((p.2).1 : ℤ))
  -- Helper calculating ∑ d, w d (idx d) when h_u = h_v = h and v_out = (∑_{d < k-2} g_d) + u_in.
  have hweight_calc : ∀ (idx : ∀ d : Fin k, Fin (P_arr.dims d)),
      let idxA : ∀ d, Fin (A_sum.dims d) := fun d ↦ (finProdFinEquiv.symm (idx d)).1
      let idxC : ∀ d, Fin (C_arr.dims d) := fun d ↦ (finProdFinEquiv.symm (idx d)).2
      let hu_lt : (idxA u).1 < ∑ h : Fin M, nu h :=
        (idxA u).2.trans_eq (alignedPartialSum_dims_u hM shared hshared A halign)
      let hv_lt : (idxA v).1 < ∑ h : Fin M, nv h :=
        (idxA v).2.trans_eq (alignedPartialSum_dims_v hM shared hshared A halign)
      sectorIndex nu hu_lt = sectorIndex nv hv_lt →
      (idxC v).1 = ∑ j : Fin (k - 1), (idxC ⟨j.1, by omega⟩).1 →
      (∑ d : Fin k, w d (idx d)) =
        ∑ j : Fin (k - 2),
          (((idxC ⟨j.1, by omega⟩).1 : ℤ) - ((sectorIndex nu hu_lt).1 : ℤ)) ^ 2 := by
    intro idx idxA idxC hu_lt hv_lt hsec_eq hsum_v
    set h := sectorIndex nu hu_lt
    -- Split Fin k into {j < k - 2} ∪ {u} ∪ {v}.
    let shEmb : Fin (k - 2) ↪ Fin k := ⟨fun j ↦ ⟨j.1, by omega⟩,
      fun j₁ j₂ h' ↦ Fin.ext (by simpa using congrArg Fin.val h')⟩
    have huniv_split : (Finset.univ : Finset (Fin k)) =
        insert u (insert v (Finset.univ.map shEmb)) := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
      by_cases hlt : d.1 < k - 2
      · exact .inr (.inr ⟨⟨d.1, hlt⟩, Fin.ext rfl⟩)
      · have hd2 := d.2
        rcases eq_or_lt_of_le (Nat.not_lt.mp hlt) with heq | hgt
        · exact .inl (Fin.ext (by dsimp [u]; omega))
        · exact .inr (.inl (Fin.ext (by dsimp [v]; omega)))
    have hu_not : u ∉ insert v (Finset.univ.map shEmb) := by
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or]
      exact ⟨huv, by
        rintro ⟨j, hj⟩
        have hjv : j.1 = u.1 := congrArg Fin.val hj
        have := j.2; dsimp [u] at hjv; omega⟩
    have hv_not : v ∉ Finset.univ.map shEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      rintro ⟨j, hj⟩
      have hjv : j.1 = v.1 := congrArg Fin.val hj
      have := j.2; dsimp [v] at hjv; omega
    rw [huniv_split, Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_map]
    have hwu : w u (idx u) =
        2 * (h.1 : ℤ) * ((idxC u).1 : ℤ) + ((k - 2 : ℕ) : ℤ) * (h.1 : ℤ) ^ 2 := by
      have hnot : ¬ u.1 < k - 2 := by dsimp [u]; omega
      dsimp [w]
      rw [difNeg hnot, difPos rfl]
    have hwv : w v (idx v) = -2 * (h.1 : ℤ) * ((idxC v).1 : ℤ) := by
      have hnot : ¬ v.1 < k - 2 := by dsimp [v]; omega
      have hvu : v ≠ u := huv.symm
      dsimp [w]
      rw [difNeg hnot, difNeg hvu]
      change -(2 * ((sectorIndex nv hv_lt).1 : ℤ) * ((idxC v).1 : ℤ)) = _
      rw [← hsec_eq]
      ring
    have hwsh : ∀ j : Fin (k - 2), w (shEmb j) (idx (shEmb j)) =
        ((idxC ⟨j.1, by omega⟩).1 : ℤ) ^ 2 := fun j ↦ by
      dsimp [w]
      rw [difPos (show (shEmb j).1 < k - 2 from j.2)]
      rfl
    simp_rw [hwsh]
    rw [hwu, hwv]
    -- Also split ∑ j : Fin (k - 1), (idxC j).1 into ∑ j : Fin (k - 2) + idxC u!
    have hsum_k1 : ∑ j : Fin (k - 1), (idxC ⟨j.1, by omega⟩).1 =
        (∑ j : Fin (k - 2), (idxC ⟨j.1, by omega⟩).1) + (idxC u).1 := by
      have hk1 : (k - 2) + 1 = k - 1 := by omega
      let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
      rw [← e.sum_comp, Fin.sum_univ_castSucc]
      rfl
    have hv_Z : ((idxC v).1 : ℤ) =
        (∑ j : Fin (k - 2), ((idxC ⟨j.1, by omega⟩).1 : ℤ)) + ((idxC u).1 : ℤ) := by
      rw [hsum_v, hsum_k1]; push_cast; rfl
    rw [hv_Z]
    have hsq_sum : ∑ j : Fin (k - 2), (((idxC ⟨j.1, by omega⟩).1 : ℤ) - (h.1 : ℤ)) ^ 2 =
        (∑ j : Fin (k - 2), ((idxC ⟨j.1, by omega⟩).1 : ℤ) ^ 2) -
          2 * (h.1 : ℤ) * (∑ j : Fin (k - 2), ((idxC ⟨j.1, by omega⟩).1 : ℤ)) +
          ((k - 2 : ℕ) : ℤ) * (h.1 : ℤ) ^ 2 := by
      have hexp : ∀ j : Fin (k - 2), (((idxC ⟨j.1, by omega⟩).1 : ℤ) - (h.1 : ℤ)) ^ 2 =
          ((idxC ⟨j.1, by omega⟩).1 : ℤ) ^ 2 -
            2 * (h.1 : ℤ) * ((idxC ⟨j.1, by omega⟩).1 : ℤ) + (h.1 : ℤ) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hsq_sum]
    ring
  have hmin : ∀ idx : ∀ d, Fin (P_arr.dims d), P_arr.entry idx ≠ 0 →
      (0 : ℤ) ≤ ∑ d : Fin k, w d (idx d) := by
    intro idx hnz
    let idxA : ∀ d, Fin (A_sum.dims d) := fun d ↦ (finProdFinEquiv.symm (idx d)).1
    let idxC : ∀ d, Fin (C_arr.dims d) := fun d ↦ (finProdFinEquiv.symm (idx d)).2
    let hu_lt0 : (idxA u).1 < ∑ m : Fin M, nu m :=
      (idxA u).2.trans_eq (alignedPartialSum_dims_u hM shared hshared A halign)
    let hv_lt0 : (idxA v).1 < ∑ m : Fin M, nv m :=
      (idxA v).2.trans_eq (alignedPartialSum_dims_v hM shared hshared A halign)
    have hentry_prod : P_arr.entry idx = A_sum.entry idxA * C_arr.entry idxC := rfl
    have hA_nz : A_sum.entry idxA ≠ 0 := fun h0 ↦ hnz (by rw [hentry_prod, h0, zero_mul])
    have hC_nz : C_arr.entry idxC ≠ 0 := fun h0 ↦ hnz (by rw [hentry_prod, h0, mul_zero])
    have hsec_eq : sectorIndex nu hu_lt0 = sectorIndex nv hv_lt0 := by
      have hAs := alignedPartialSum_entry_of_sector hM shared hshared A halign idxA
      dsimp only at hAs
      by_contra hne
      rw [difNeg hne] at hAs
      exact hA_nz hAs
    have hsum_v : (idxC v).1 = ∑ j : Fin (k - 1), (idxC ⟨j.1, by omega⟩).1 := by
      dsimp [C_arr, polyMulArray, v] at hC_nz
      by_contra hne
      rw [ifNeg hne] at hC_nz
      exact hC_nz rfl
    rw [hweight_calc idx hsec_eq hsum_v]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set S_0 : TensorArray k F := ⟨P_arr.dims, P_arr.dims_pos,
    fun idx ↦ if ∑ d : Fin k, w d (idx d) = 0 then P_arr.entry idx else 0⟩
  have hdeg_wt : DegeneratesTo (ofArray S_0) (ofArray P_arr) :=
    PaperLib.TensorSemiring.degeneratesTo_of_weights P_arr w 0 hmin
  -- Step 2: Show ∑ h : Fin M, ofArray (A h) * edgeTensor F k u v M ≤ ofArray S_0!
  classical
  set nzSet : Finset (Fin M) := Finset.univ.filter fun h ↦ (A h).IsNonzero
  have hsum_nz : (∑ h : Fin M, ofArray (A h) * edgeTensor F k u v M) =
      ∑ h ∈ nzSet, ofArray ((A h).kroneckerMul (subsetGhzArray k {u, v} M hM)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : Fin M ↦ (A h).IsNonzero)]
    have hzero_part : ∑ h ∈ Finset.univ.filter (fun h : Fin M ↦ ¬ (A h).IsNonzero),
        ofArray (A h) * edgeTensor F k u v M = 0 :=
      Finset.sum_eq_zero fun h hh ↦ by
        have h0 : ofArray (A h) = 0 :=
          PaperLib.TensorSemiring.ofArray_eq_zero_iff.mpr (Finset.mem_filter.mp hh).2
        rw [h0, zero_mul]
    rw [hzero_part, add_zero]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [edgeTensor_pos F k u v hM, ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
  have hle_S0 : (∑ h : Fin M, ofArray (A h) * edgeTensor F k u v M) ≤ ofArray S_0 := by
    rw [hsum_nz]
    rcases Nat.eq_zero_or_pos nzSet.card with hcard0 | hcard_pos
    · rw [Finset.card_eq_zero.mp hcard0, Finset.sum_empty]
      exact PaperLib.TensorSemiring.zero_le_all _
    · set r := nzSet.card
      let hOf : Fin r ≃ {h : Fin M // h ∈ nzSet} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe nzSet)).symm
      let B : Fin r → TensorArray k F :=
        fun m ↦ (A (hOf m).1).kroneckerMul (subsetGhzArray k {u, v} M hM)
      have hB_nz : ∀ m : Fin r, (B m).IsNonzero := fun m ↦
        PaperLib.TensorArray.kroneckerMul_isNonzero
          (Finset.mem_filter.mp (hOf m).2).2
          (subsetGhzArray_isNonzero ⟨u, Finset.mem_insert_self u {v}⟩ hM)
      have hsum_B : (∑ h ∈ nzSet, ofArray ((A h).kroneckerMul (subsetGhzArray k {u, v} M hM))) =
          ∑ m : Fin r, ofArray (B m) := by
        rw [← Finset.sum_coe_sort nzSet]
        exact (hOf.sum_comp _).symm
      rw [hsum_B, ← ofArray_fullBlockSum hcard_pos B hB_nz]
      refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
      -- Explicit legwise injection emb m d : Fin ((B m).dims d) → Fin (P_arr.dims d)!
      let emb_sh : ∀ (m : Fin r) (d : Fin k), d.1 < k - 2 →
          Fin ((B m).dims d) → Fin (P_arr.dims d) := fun m d hlt j ↦
        let h := (hOf m).1
        let p := finProdFinEquiv.symm j
        have ha_lt : p.1.1 < A_sum.dims d :=
          p.1.2.trans_eq ((halign h d hlt).trans
            (alignedPartialSum_dims_shared hM shared hshared A halign hlt).symm)
        have hg_lt : h.1 < C_arr.dims d := by
          have hd1 : d.1 < k - 1 := by omega
          simp [C_arr, polyMulArray, hd1, auxDims]
        finProdFinEquiv (⟨p.1.1, ha_lt⟩, ⟨h.1, hg_lt⟩)
      let emb_u : ∀ (m : Fin r) (d : Fin k), d = u →
          Fin ((B m).dims d) → Fin (P_arr.dims d) := fun m d hdu j ↦
        let h := (hOf m).1
        let p := finProdFinEquiv.symm j
        have hb_lt : PaperLib.TensorArray.sectorOffset nu h + p.1.1 < A_sum.dims d := by
          have hp1 : p.1.1 < nu h := p.1.2.trans_eq (congrArg (A h).dims hdu)
          exact (PaperLib.TensorArray.sectorOffset_add_lt_sum h hp1).trans_eq
            ((alignedPartialSum_dims_u hM shared hshared A halign).symm.trans
              (congrArg A_sum.dims hdu.symm))
        have hu_c : p.2.1 < C_arr.dims d := by
          have hd1 : u.1 < k - 1 := by dsimp [u]; omega
          have hghz_u : (subsetGhzArray (F := F) k {u, v} M hM).dims d = M := by
            rw [hdu]; simp
          have hC_u : C_arr.dims d = M := by
            rw [hdu]; simp [C_arr, polyMulArray, hd1, auxDims]
          exact (p.2.2.trans_eq hghz_u).trans_eq hC_u.symm
        finProdFinEquiv (⟨PaperLib.TensorArray.sectorOffset nu h + p.1.1, hb_lt⟩,
          ⟨p.2.1, hu_c⟩)
      let emb_v : ∀ (m : Fin r) (d : Fin k), ¬ d.1 < k - 2 → d ≠ u →
          Fin ((B m).dims d) → Fin (P_arr.dims d) := fun m d _ hdu j ↦
        let h := (hOf m).1
        let p := finProdFinEquiv.symm j
        have hdv : d = v := by
          have := d.2
          have h2 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
          ext; dsimp [v]; omega
        have hc_lt : PaperLib.TensorArray.sectorOffset nv h + p.1.1 < A_sum.dims d := by
          have hp1 : p.1.1 < nv h := p.1.2.trans_eq (congrArg (A h).dims hdv)
          exact (PaperLib.TensorArray.sectorOffset_add_lt_sum h hp1).trans_eq
            ((alignedPartialSum_dims_v hM shared hshared A halign).symm.trans
              (congrArg A_sum.dims hdv.symm))
        have hv_c : (k - 2) * h.1 + p.2.1 < C_arr.dims d := by
          have hnot1 : ¬ v.1 < k - 1 := by dsimp [v]; omega
          have hp2 : p.2.1 < M := p.2.2.trans_eq (by rw [hdv]; simp)
          have hh2 := h.2
          have hout_d : C_arr.dims d = D_kM := by
            rw [hdv]; simp [C_arr, polyMulArray, hnot1, hout_eq]
          rw [hout_d]
          dsimp [D_kM]
          have hk1_eq : (k - 1) * (M - 1) = (k - 2) * (M - 1) + (M - 1) := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, add_mul, one_mul]
          have hle_hm : h.1 ≤ M - 1 := by omega
          have hmul_le : (k - 2) * h.1 ≤ (k - 2) * (M - 1) := Nat.mul_le_mul_left _ hle_hm
          omega
        finProdFinEquiv (⟨PaperLib.TensorArray.sectorOffset nv h + p.1.1, hc_lt⟩,
          ⟨(k - 2) * h.1 + p.2.1, hv_c⟩)
      let emb : ∀ (m : Fin r) (d : Fin k), Fin ((B m).dims d) → Fin (P_arr.dims d) :=
        fun m d j ↦
          if hlt : d.1 < k - 2 then emb_sh m d hlt j
          else if hdu : d = u then emb_u m d hdu j
          else emb_v m d hlt hdu j
      have hemb_sh : ∀ (m : Fin r) {d : Fin k} (hlt : d.1 < k - 2) (x : Fin ((B m).dims d)),
          (finProdFinEquiv.symm (emb m d x)).1.1 = (finProdFinEquiv.symm x).1.1 ∧
          (finProdFinEquiv.symm (emb m d x)).2.1 = (hOf m).1.1 := by
        intro m d hlt x
        have heq : emb m d x = emb_sh m d hlt x := difPos hlt
        rw [heq]; dsimp only [emb_sh]; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      have hemb_u : ∀ (m : Fin r) (x : Fin ((B m).dims u)),
          (finProdFinEquiv.symm (emb m u x)).1.1 =
            PaperLib.TensorArray.sectorOffset nu (hOf m).1 + (finProdFinEquiv.symm x).1.1 ∧
          (finProdFinEquiv.symm (emb m u x)).2.1 = (finProdFinEquiv.symm x).2.1 := by
        intro m x
        have hnot : ¬ u.1 < k - 2 := by dsimp [u]; omega
        have heq : emb m u x = emb_u m u rfl x := (difNeg hnot).trans (difPos rfl)
        rw [heq]; dsimp only [emb_u]; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      have hemb_v : ∀ (m : Fin r) (x : Fin ((B m).dims v)),
          (finProdFinEquiv.symm (emb m v x)).1.1 =
            PaperLib.TensorArray.sectorOffset nv (hOf m).1 + (finProdFinEquiv.symm x).1.1 ∧
          (finProdFinEquiv.symm (emb m v x)).2.1 =
            (k - 2) * (hOf m).1.1 + (finProdFinEquiv.symm x).2.1 := by
        intro m x
        have hnot : ¬ v.1 < k - 2 := by dsimp [v]; omega
        have hvu : v ≠ u := huv.symm
        have heq : emb m v x = emb_v m v hnot hvu x := (difNeg hnot).trans (difNeg hvu)
        rw [heq]; dsimp only [emb_v]; rw [Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      -- Define L on each leg d sending fullBlockSum coordinate j (in block m, local j_loc) to
      -- emb m d j_loc!
      set FB := fullBlockSum hcard_pos B
      let L : ∀ d : Fin k, Matrix (Fin (FB.dims d)) (Fin (S_0.dims d)) F :=
        fun d ↦ Matrix.of fun j i ↦
          let m := sectorIndex (fun m ↦ (B m).dims d) j.2
          let j_loc : Fin ((B m).dims d) :=
            ⟨j.1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) m,
              Nat.sub_lt_left_of_lt_add (sectorIndex_spec (fun m ↦ (B m).dims d) j.2).1
                (sectorIndex_spec (fun m ↦ (B m).dims d) j.2).2⟩
          if i = emb m d j_loc then 1 else 0
      refine ⟨L, applyLocal_eq_of_entry L fun j ↦ ?_⟩
      let m_of : Fin k → Fin r := fun d ↦ sectorIndex (fun m ↦ (B m).dims d) (j d).2
      let j_loc : ∀ d : Fin k, Fin ((B (m_of d)).dims d) := fun d ↦
        ⟨(j d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) (m_of d),
          Nat.sub_lt_left_of_lt_add (sectorIndex_spec (fun m ↦ (B m).dims d) (j d).2).1
            (sectorIndex_spec (fun m ↦ (B m).dims d) (j d).2).2⟩
      let i_star : ∀ d : Fin k, Fin (P_arr.dims d) := fun d ↦ emb (m_of d) d (j_loc d)
      rw [Finset.sum_eq_single i_star]
      · have hprod1 : ∏ d : Fin k, L d (j d) (i_star d) = 1 :=
          Finset.prod_eq_one fun d _ ↦ by simp [L, i_star, m_of, j_loc]
        rw [hprod1, mul_one]
        conv_rhs => dsimp [FB, fullBlockSum]
        by_cases hall_m : ∀ d : Fin k, m_of d = m_of 0
        · rw [difPos hall_m]
          set m₀ := m_of 0
          set h := (hOf m₀).1
          -- All legs use block m₀ (hence h = (hOf m₀).1)!
          let j₀ : ∀ d : Fin k, Fin ((B m₀).dims d) := fun d ↦
            ⟨(j d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) m₀, by
              have hs := sectorIndex_spec (fun m ↦ (B m).dims d) (j d).2
              rw [show sectorIndex (fun m ↦ (B m).dims d) (j d).2 = m₀ from hall_m d] at hs
              exact Nat.sub_lt_left_of_lt_add hs.1 hs.2⟩
          have hi_star_eq : i_star = fun d ↦ emb m₀ d (j₀ d) :=
            funext fun d ↦ emb_eq_of_mk_eq (dims := fun m d ↦ (B m).dims d) emb (hall_m d)
              (show (j d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) (m_of d) =
                  (j d).1 - PaperLib.TensorArray.sectorOffset (fun m ↦ (B m).dims d) m₀ by
                rw [hall_m d])
          rw [hi_star_eq]
          -- Compute S_0.entry (fun d ↦ emb m₀ d (j₀ d))!
          dsimp [S_0]
          set idx_star : ∀ d, Fin (P_arr.dims d) := fun d ↦ emb m₀ d (j₀ d)
          let idxA : ∀ d, Fin (A_sum.dims d) := fun d ↦ (finProdFinEquiv.symm (idx_star d)).1
          let idxC : ∀ d, Fin (C_arr.dims d) := fun d ↦ (finProdFinEquiv.symm (idx_star d)).2
          let hu_lt_s : (idxA u).1 < ∑ m : Fin M, nu m :=
            (idxA u).2.trans_eq (alignedPartialSum_dims_u hM shared hshared A halign)
          let hv_lt_s : (idxA v).1 < ∑ m : Fin M, nv m :=
            (idxA v).2.trans_eq (alignedPartialSum_dims_v hM shared hshared A halign)
          have hsec_u : sectorIndex nu hu_lt_s = h := by
            have hp_u : (idxA u).1 = PaperLib.TensorArray.sectorOffset nu h +
                (finProdFinEquiv.symm (j₀ u)).1.1 := (hemb_u m₀ (j₀ u)).1
            have hp_lt : (finProdFinEquiv.symm (j₀ u)).1.1 < nu h :=
              (finProdFinEquiv.symm (j₀ u)).1.2
            exact sectorIndex_eq_of_mem hu_lt_s (by rw [hp_u]; omega) (by rw [hp_u]; omega)
          have hsec_v : sectorIndex nv hv_lt_s = h := by
            have hp_v : (idxA v).1 = PaperLib.TensorArray.sectorOffset nv h +
                (finProdFinEquiv.symm (j₀ v)).1.1 := (hemb_v m₀ (j₀ v)).1
            have hp_lt : (finProdFinEquiv.symm (j₀ v)).1.1 < nv h :=
              (finProdFinEquiv.symm (j₀ v)).1.2
            exact sectorIndex_eq_of_mem hv_lt_s (by rw [hp_v]; omega) (by rw [hp_v]; omega)
          set u_c := (finProdFinEquiv.symm (j₀ u)).2.1
          set v_c := (finProdFinEquiv.symm (j₀ v)).2.1
          have hg_sh : ∀ j' : Fin (k - 2), (idxC ⟨j'.1, by omega⟩).1 = h.1 := fun j' ↦
            (hemb_sh m₀ (show (⟨j'.1, _⟩ : Fin k).1 < k - 2 from j'.2) (j₀ ⟨j'.1, by omega⟩)).2
          have hu_c_eq : (idxC u).1 = u_c := (hemb_u m₀ (j₀ u)).2
          have hv_c_eq : (idxC v).1 = (k - 2) * h.1 + v_c := (hemb_v m₀ (j₀ v)).2
          have hsum_in : ∑ j' : Fin (k - 1), (idxC ⟨j'.1, by omega⟩).1 =
              (k - 2) * h.1 + u_c := by
            have hk1 : (k - 2) + 1 = k - 1 := by omega
            let e : Fin ((k - 2) + 1) ≃ Fin (k - 1) := finCongr hk1
            rw [← e.sum_comp, Fin.sum_univ_castSucc]
            have h1 : ∑ x : Fin (k - 2), (idxC ⟨(e x.castSucc).1, by omega⟩).1 =
                (k - 2) * h.1 := by
              have : ∀ x : Fin (k - 2), (idxC ⟨(e x.castSucc).1, by omega⟩).1 = h.1 :=
                fun x ↦ hg_sh x
              simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have h2 : (idxC ⟨(e (Fin.last (k - 2))).1, by omega⟩).1 = u_c := hu_c_eq
            rw [h1, h2]
          by_cases huv_c : v_c = u_c
          · have hv_match : (idxC v).1 = ∑ j' : Fin (k - 1), (idxC ⟨j'.1, by omega⟩).1 := by
              rw [hv_c_eq, hsum_in, huv_c]
            have hw0 : ∑ d : Fin k, w d (idx_star d) = 0 := by
              rw [hweight_calc idx_star (hsec_u.trans hsec_v.symm) hv_match]
              exact Finset.sum_eq_zero fun j' _ ↦ by rw [hg_sh j', hsec_u, sub_self, sq]; ring
            rw [ifPos hw0]
            change A_sum.entry idxA * C_arr.entry idxC = (B m₀).entry j₀
            have hC1 : C_arr.entry idxC = 1 := by
              dsimp [C_arr, polyMulArray]
              exact ifPos hv_match
            have hghz1 : (subsetGhzArray (F := F) k {u, v} M hM).entry
                (fun d ↦ (finProdFinEquiv.symm (j₀ d)).2) = 1 := by
              rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u {v}) hM, ifPos]
              intro d hd
              rcases Finset.mem_insert.mp hd with rfl | hdv'
              · rfl
              · rw [Finset.mem_singleton.mp hdv']; exact huv_c
            refine Eq.trans ?_ (PaperLib.TensorArray.kroneckerMul_entry _ _ j₀).symm
            rw [hC1, hghz1, mul_one, mul_one]
            have hAs := alignedPartialSum_entry_of_sector hM shared hshared A halign idxA
            dsimp only at hAs
            rw [hAs, difPos (hsec_u.trans hsec_v.symm)]
            -- Match (A (sectorIndex nu hu_lt_s)).entry ... = (A h).entry ...
            refine entry_eq_of_mk_eq A hsec_u fun d ↦ ?_
            by_cases hdu : d = u
            · subst hdu
              rw [difPos rfl, Fin.val_cast]
              dsimp only
              rw [hsec_u]
              have hu1 := (hemb_u m₀ (j₀ u)).1
              change (idxA u).1 - _ = (finProdFinEquiv.symm (j₀ u)).1.1
              rw [hu1]
              exact Nat.add_sub_cancel_left _ _
            · by_cases hdv : d = v
              · subst hdv
                rw [difNeg hdu, difPos rfl, Fin.val_cast]
                change (idxA v).1 - _ = (finProdFinEquiv.symm (j₀ v)).1.1
                rw [(hemb_v m₀ (j₀ v)).1, hsec_u]
                exact Nat.add_sub_cancel_left _ _
              · have hlt : d.1 < k - 2 := by
                  have := d.2
                  have h1 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
                  have h2 : d.1 ≠ k - 1 := fun h' ↦ hdv (Fin.ext h')
                  omega
                rw [difNeg hdu, difNeg hdv, Fin.val_cast]
                exact (hemb_sh m₀ hlt (j₀ d)).1
          · -- v_c ≠ u_c: C_arr.entry idxC = 0 and subsetGhzArray.entry = 0!
            have hv_ne : (idxC v).1 ≠ ∑ j' : Fin (k - 1), (idxC ⟨j'.1, by omega⟩).1 := by
              rw [hv_c_eq, hsum_in]; omega
            have hC0 : C_arr.entry idxC = 0 := by
              dsimp [C_arr, polyMulArray]; exact ifNeg hv_ne
            have hP0 : P_arr.entry idx_star = 0 := by
              change A_sum.entry idxA * C_arr.entry idxC = 0
              rw [hC0, mul_zero]
            have hghz0 : (subsetGhzArray (F := F) k {u, v} M hM).entry
                (fun d ↦ (finProdFinEquiv.symm (j₀ d)).2) = 0 := by
              rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self u {v}) hM, ifNeg]
              intro hall
              exact huv_c (hall v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
            have hB0 : (B m₀).entry j₀ = 0 := by
              change (A h).entry (fun d ↦ (finProdFinEquiv.symm (j₀ d)).1) *
                (subsetGhzArray (F := F) k {u, v} M hM).entry
                  (fun d ↦ (finProdFinEquiv.symm (j₀ d)).2) = 0
              rw [hghz0, mul_zero]
            change (if ∑ d : Fin k, w d (idx_star d) = 0 then P_arr.entry idx_star else 0) =
              (B m₀).entry j₀
            rw [hP0, ite_self, hB0]
        · -- Not all legs choose the same block m_of d! Show S_0.entry i_star = 0!
          rw [difNeg hall_m]
          dsimp [S_0]
          by_cases hw0 : ∑ d : Fin k, w d (i_star d) = 0
          · rw [ifPos hw0]
            by_contra hP_nz
            let idxA : ∀ d, Fin (A_sum.dims d) := fun d ↦ (finProdFinEquiv.symm (i_star d)).1
            let idxC : ∀ d, Fin (C_arr.dims d) := fun d ↦ (finProdFinEquiv.symm (i_star d)).2
            let hu_lt_i : (idxA u).1 < ∑ m : Fin M, nu m :=
              (idxA u).2.trans_eq (alignedPartialSum_dims_u hM shared hshared A halign)
            let hv_lt_i : (idxA v).1 < ∑ m : Fin M, nv m :=
              (idxA v).2.trans_eq (alignedPartialSum_dims_v hM shared hshared A halign)
            have hA_nz : A_sum.entry idxA ≠ 0 := fun h0 ↦ hP_nz (by
              change A_sum.entry idxA * C_arr.entry idxC = 0; rw [h0, zero_mul])
            have hC_nz : C_arr.entry idxC ≠ 0 := fun h0 ↦ hP_nz (by
              change A_sum.entry idxA * C_arr.entry idxC = 0; rw [h0, mul_zero])
            have hsec_eq : sectorIndex nu hu_lt_i = sectorIndex nv hv_lt_i := by
              have hAs := alignedPartialSum_entry_of_sector hM shared hshared A halign idxA
              dsimp only at hAs; by_contra hne; rw [difNeg hne] at hAs; exact hA_nz hAs
            have hsum_v : (idxC v).1 = ∑ j' : Fin (k - 1), (idxC ⟨j'.1, by omega⟩).1 := by
              dsimp [C_arr, polyMulArray, v] at hC_nz
              by_contra hne; rw [ifNeg hne] at hC_nz; exact hC_nz rfl
            have hsq0 := (hweight_calc i_star hsec_eq hsum_v).symm.trans hw0
            have hsq_each : ∀ j' : Fin (k - 2),
                (((idxC ⟨j'.1, by omega⟩).1 : ℤ) - ((sectorIndex nu hu_lt_i).1 : ℤ)) ^ 2 = 0 :=
              fun j' ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
                hsq0 j' (Finset.mem_univ j')
            have hsu_eq : sectorIndex nu hu_lt_i = (hOf (m_of u)).1 := by
              have hp_u : (idxA u).1 = PaperLib.TensorArray.sectorOffset nu (hOf (m_of u)).1 +
                  (finProdFinEquiv.symm (j_loc u)).1.1 := (hemb_u (m_of u) (j_loc u)).1
              have hp_lt : (finProdFinEquiv.symm (j_loc u)).1.1 < nu (hOf (m_of u)).1 :=
                (finProdFinEquiv.symm (j_loc u)).1.2
              exact sectorIndex_eq_of_mem hu_lt_i (by rw [hp_u]; omega) (by rw [hp_u]; omega)
            have hsv_eq : sectorIndex nv hv_lt_i = (hOf (m_of v)).1 := by
              have hp_v : (idxA v).1 = PaperLib.TensorArray.sectorOffset nv (hOf (m_of v)).1 +
                  (finProdFinEquiv.symm (j_loc v)).1.1 := (hemb_v (m_of v) (j_loc v)).1
              have hp_lt : (finProdFinEquiv.symm (j_loc v)).1.1 < nv (hOf (m_of v)).1 :=
                (finProdFinEquiv.symm (j_loc v)).1.2
              exact sectorIndex_eq_of_mem hv_lt_i (by rw [hp_v]; omega) (by rw [hp_v]; omega)
            have hmu_eq_all : ∀ d : Fin k, m_of d = m_of u := by
              intro d
              by_cases hlt : d.1 < k - 2
              · have hg_d : (idxC d).1 = (hOf (m_of d)).1.1 := (hemb_sh (m_of d) hlt (j_loc d)).2
                have hsq_d := sq_eq_zero_iff.mp (hsq_each ⟨d.1, hlt⟩)
                have hd_eq : (⟨d.1, by omega⟩ : Fin k) = d := Fin.ext rfl
                rw [hd_eq, hg_d, hsu_eq] at hsq_d
                have hval_eq : (hOf (m_of d)).1.1 = (hOf (m_of u)).1.1 := by omega
                exact hOf.injective (Subtype.ext (Fin.ext hval_eq))
              · by_cases hdu : d = u
                · subst hdu; rfl
                · have hdv : d = v := by
                    have := d.2; have h2 : d.1 ≠ k - 2 := fun h' ↦ hdu (Fin.ext h')
                    ext; dsimp [v]; omega
                  subst hdv
                  exact hOf.injective (Subtype.ext (hsv_eq.symm.trans (hsec_eq.symm.trans hsu_eq)))
            exact hall_m fun d ↦ (hmu_eq_all d).trans (hmu_eq_all 0).symm
          · rw [ifNeg hw0]
      · intro i _ hne
        have hex : ∃ d : Fin k, i d ≠ i_star d := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨d, hd⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ d) (by simp [L, i_star, m_of, j_loc, hd]),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 3: Compose hle_S0, hdeg_wt, and polyMulTensor F auxDims _ ⊴ D_kM!
  have hP_eq : ofArray P_arr = ofArray A_sum * polyMulTensor F auxDims haux_pos :=
    PaperLib.TensorSemiring.ofArray_kroneckerMul _ _
  have hC_deg : DegeneratesTo (polyMulTensor F auxDims haux_pos) (D_kM : TensorSemiring k F) := by
    rw [← hout_eq]
    exact (lem_polynomial_rank F auxDims haux_pos).2.1
  have hmul_deg : DegeneratesTo (ofArray A_sum * polyMulTensor F auxDims haux_pos)
      ((D_kM : TensorSemiring k F) * ofArray A_sum) := by
    rw [mul_comm (D_kM : TensorSemiring k F)]
    exact (PaperLib.TensorSemiring.DegeneratesTo.refl (ofArray A_sum)).mul hC_deg
  exact (PaperLib.TensorSemiring.DegeneratesTo.of_le hle_S0).trans
    (hdeg_wt.trans (hP_eq ▸ hmul_deg))


end Papers.arxiv_2610_34273
