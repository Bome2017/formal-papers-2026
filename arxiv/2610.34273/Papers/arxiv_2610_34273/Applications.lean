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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2610_34273.ConicComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_34273.SpectralProfile

/-!
# Section 6.1–6.2: Rectangular Matrix Multiplication and Bipartite Support

This module formalizes Subsections 6.1 and 6.2 (`subsec:rectangular-cp`, `subsec:bipartite-cp`) of
Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`):

- **Section 6.1**: Definition 6.1 (`def:rectangular-exponent`: `rectMatMulTensor`,
  `rectMatMulExponent`, `matMulExponent`, `dualMatMulExponent`), the weighted-triangle identity
  `rectMatMulExponent_eq_weightedGraphExponent`, and Proposition 6.2 (`prop:rectangular-cp`:
  `rectBoundPsi`, `prop_rectangular_cp`).
- **Section 6.2**: Definition 6.3 (`def:bipartite-support`: `HasBipartiteSupport`,
  `IsBipartiteGraph`) and Proposition 6.4 (`prop:bipartite-weighted`: `prop_bipartite_weighted`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

local instance instFactTwoLeThree : Fact (2 ≤ 3) := ⟨by decide⟩

/-! ### Section 6.1: Rectangular Matrix Multiplication as a Weighted Triangle -/

/-- Classical `3`-leg matrix multiplication tensor array `⟨M, K, P⟩` over `F` (`M, K, P ≥ 1`),
representing the bilinear trace `∑_{i < M, j < K, l < P} e_{i, j} ⊗ e_{j, l} ⊗ e_{l, i}`. -/
@[expose] def rectMatMulArray (F : Type*) [Field F] (M K P : ℕ)
    (hM : 0 < M) (hK : 0 < K) (hP : 0 < P) : TensorArray 3 F where
  dims := ![M * K, K * P, P * M]
  dims_pos d := by fin_cases d <;> exact Nat.mul_pos ‹_› ‹_›
  entry idx :=
    let ij := finProdFinEquiv.symm (idx 0)
    let jl := finProdFinEquiv.symm (idx 1)
    let li := finProdFinEquiv.symm (idx 2)
    if ij.1 = li.2 ∧ ij.2 = jl.1 ∧ jl.2 = li.1 then 1 else 0

/-- Matrix multiplication tensor `⟨M, K, P⟩` in `TensorSemiring 3 F` (`0` if any dimension is `0`).
-/
@[expose] noncomputable def rectMatMulTensor (F : Type*) [Field F] (M K P : ℕ)
  : TensorSemiring 3 F :=
  if h : 0 < M ∧ 0 < K ∧ 0 < P then
    ofArray (rectMatMulArray F M K P h.1 h.2.1 h.2.2)
  else 0

/-- Symmetric zero-diagonal `3 × 3` real edge-weight matrix with upper entries `(a, b, c)`. -/
@[expose] def triangleWeightMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, a, b], ![a, 0, c], ![b, c, 0]]

theorem isWeightMatrix_triangleWeightMatrix {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IsWeightMatrix (triangleWeightMatrix a b c) where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diag_zero i := by fin_cases i <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> simp [triangleWeightMatrix, ha, hb, hc]

/-- Symmetric unit-diagonal `3 × 3` integer dimension matrix with upper entries `(M, K, P)`. -/
@[expose] def triangleDimMatrix (M K P : ℕ) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of ![![1, M, K], ![M, 1, P], ![K, P, 1]]

theorem isDimMatrix_triangleDimMatrix {M K P : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hP : 1 ≤ P) :
    IsDimMatrix (triangleDimMatrix M K P) where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diag_one i := by fin_cases i <;> rfl
  entry_pos i j := by fin_cases i <;> fin_cases j <;> simp [triangleDimMatrix, hM, hK, hP]

/-- Coordinate-permutation identification `⟨M, K, P⟩ = WT(triangleDimMatrix K M P)` in
`TensorSemiring 3 F` (`M, K, P ≥ 1`). -/
theorem rectMatMulTensor_eq_weightedTriangle (F : Type*) [Field F] {M K P : ℕ}
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hP : 1 ≤ P) :
    rectMatMulTensor F M K P = weightedGraphTensor F (triangleDimMatrix K M P) := by
  have hpos : 0 < M ∧ 0 < K ∧ 0 < P := ⟨hM, hK, hP⟩
  dsimp only [rectMatMulTensor]
  rw [difPos hpos]
  have hup3 : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  rw [weightedGraphTensor_eq_prod, hup3, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  have hQ01 : triangleDimMatrix K M P 0 1 = K := rfl
  have hQ02 : triangleDimMatrix K M P 0 2 = M := rfl
  have hQ12 : triangleDimMatrix K M P 1 2 = P := rfl
  rw [hQ01, hQ02, hQ12, edgeTensor_pos F 3 0 1 hpos.2.1, edgeTensor_pos F 3 0 2 hpos.1,
    edgeTensor_pos F 3 1 2 hpos.2.2, ← mul_assoc,
    ← PaperLib.TensorSemiring.ofArray_kroneckerMul,
    ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
  set A01 := subsetGhzArray (F := F) 3 {0, 1} K hpos.2.1
  set A02 := subsetGhzArray (F := F) 3 {0, 2} M hpos.1
  set A12 := subsetGhzArray (F := F) 3 {1, 2} P hpos.2.2
  set W := (A01.kroneckerMul A02).kroneckerMul A12
  have hd0 : W.dims 0 = K * M * 1 := rfl
  have hd1 : W.dims 1 = K * 1 * P := rfl
  have hd2 : W.dims 2 = 1 * M * P := rfl
  let σ0 : Fin (W.dims 0) ≃ Fin (M * K) :=
    (finCongr hd0).trans (finProdFinEquiv.symm.trans
      ((Equiv.prodCongrRight fun _ ↦ finOneEquiv).trans
        ((Equiv.prodPUnit _).trans (finProdFinEquiv.symm.trans
          ((Equiv.prodComm _ _).trans finProdFinEquiv)))))
  let σ1 : Fin (W.dims 1) ≃ Fin (K * P) :=
    (finCongr hd1).trans (finProdFinEquiv.symm.trans
      ((Equiv.prodCongrLeft fun _ ↦
        finProdFinEquiv.symm.trans ((Equiv.prodCongrRight fun _ ↦ finOneEquiv).trans
          (Equiv.prodPUnit _))).trans finProdFinEquiv))
  let σ2 : Fin (W.dims 2) ≃ Fin (P * M) :=
    (finCongr hd2).trans (finProdFinEquiv.symm.trans
      ((Equiv.prodCongrLeft fun _ ↦
        finProdFinEquiv.symm.trans ((Equiv.prodCongrLeft fun _ ↦ finOneEquiv).trans
          (Equiv.punitProd _))).trans ((Equiv.prodComm _ _).trans finProdFinEquiv)))
  let σ : ∀ d : Fin 3, Fin (W.dims d) ≃ Fin ((rectMatMulArray F M K P hM hK hP).dims d)
    | 0 => σ0
    | 1 => σ1
    | 2 => σ2
  refine ⟨σ, fun idx ↦ ?_⟩
  set p012 := finProdFinEquiv.symm (Fin.cast hd0 (idx 0))
  set p01 := finProdFinEquiv.symm p012.1
  set q012 := finProdFinEquiv.symm (Fin.cast hd1 (idx 1))
  set q01 := finProdFinEquiv.symm q012.1
  set r012 := finProdFinEquiv.symm (Fin.cast hd2 (idx 2))
  set r01 := finProdFinEquiv.symm r012.1
  have hs0 : finProdFinEquiv.symm (σ0 (idx 0)) = (p01.2, p01.1) :=
    Equiv.symm_apply_apply finProdFinEquiv (p01.2, p01.1)
  have hs1 : finProdFinEquiv.symm (σ1 (idx 1)) = (q01.1, q012.2) :=
    Equiv.symm_apply_apply finProdFinEquiv (q01.1, q012.2)
  have hs2 : finProdFinEquiv.symm (σ2 (idx 2)) = (r012.2, r01.2) :=
    Equiv.symm_apply_apply finProdFinEquiv (r012.2, r01.2)
  have hrhs : (rectMatMulArray F M K P hM hK hP).entry (fun d ↦ σ d (idx d)) =
      if p01.2 = r01.2 ∧ p01.1 = q01.1 ∧ q012.2 = r012.2 then 1 else 0 := by
    change (if (finProdFinEquiv.symm (σ0 (idx 0))).1 = (finProdFinEquiv.symm (σ2 (idx 2))).2 ∧
        (finProdFinEquiv.symm (σ0 (idx 0))).2 = (finProdFinEquiv.symm (σ1 (idx 1))).1 ∧
        (finProdFinEquiv.symm (σ1 (idx 1))).2 = (finProdFinEquiv.symm (σ2 (idx 2))).1
      then 1 else 0) = _
    rw [hs0, hs1, hs2]
  have he01 : A01.entry (fun d ↦ (finProdFinEquiv.symm (finProdFinEquiv.symm (idx d)).1).1) =
      if p01.1 = q01.1 then 1 else 0 := by
    dsimp only [A01]
    rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self 0 {1}) hpos.2.1]
    have h0_val : ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).1).1).1 = (p01.1).1 := rfl
    have h1_val : ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 1)).1).1).1 = (q01.1).1 := rfl
    by_cases hkq : p01.1 = q01.1
    · rw [ifPos, ifPos hkq]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd1'
      · rfl
      · rw [Finset.mem_singleton.mp hd1', h1_val, h0_val, hkq]
    · rw [ifNeg, ifNeg hkq]
      intro hall
      exact hkq (Fin.ext (by
        have h := hall 1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
        rw [h1_val, h0_val] at h; exact h.symm))
  have he02 : A02.entry (fun d ↦ (finProdFinEquiv.symm (finProdFinEquiv.symm (idx d)).1).2) =
      if p01.2 = r01.2 then 1 else 0 := by
    dsimp only [A02]
    rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self 0 {2}) hpos.1]
    have h0_val : ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 0)).1).2).1 = (p01.2).1 := rfl
    have h2_val : ((finProdFinEquiv.symm (finProdFinEquiv.symm (idx 2)).1).2).1 = (r01.2).1 := rfl
    by_cases hmr : p01.2 = r01.2
    · rw [ifPos, ifPos hmr]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd2'
      · rfl
      · rw [Finset.mem_singleton.mp hd2', h2_val, h0_val, hmr]
    · rw [ifNeg, ifNeg hmr]
      intro hall
      exact hmr (Fin.ext (by
        have h := hall 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2))
        rw [h2_val, h0_val] at h; exact h.symm))
  have he12 : A12.entry (fun d ↦ (finProdFinEquiv.symm (idx d)).2) =
      if q012.2 = r012.2 then 1 else 0 := by
    dsimp only [A12]
    rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self 1 {2}) hpos.2.2]
    have h1_val : ((finProdFinEquiv.symm (idx 1)).2).1 = (q012.2).1 := rfl
    have h2_val : ((finProdFinEquiv.symm (idx 2)).2).1 = (r012.2).1 := rfl
    by_cases hpr : q012.2 = r012.2
    · rw [ifPos, ifPos hpr]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd2'
      · rfl
      · rw [Finset.mem_singleton.mp hd2', h2_val, h1_val, hpr]
    · rw [ifNeg, ifNeg hpr]
      intro hall
      exact hpr (Fin.ext (by
        have h := hall 2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2))
        rw [h2_val, h1_val] at h; exact h.symm))
  have hlhs : W.entry idx =
      ((if p01.1 = q01.1 then (1 : F) else 0) * (if p01.2 = r01.2 then 1 else 0)) *
        (if q012.2 = r012.2 then 1 else 0) :=
    congrArg₂ (· * ·) (congrArg₂ (· * ·) he01 he02) he12
  rw [hlhs, hrhs]
  by_cases h1 : p01.2 = r01.2 <;> by_cases h2 : p01.1 = q01.1 <;> by_cases h3 : q012.2 = r012.2 <;>
    simp [h1, h2, h3]

/-- Asymptotic upper-bound predicate `R_F(⟨⌈N^a⌉, ⌈N^b⌉, ⌈N^c⌉⟩) = O_ε(N^{γ + ε})` (`∀ ε > 0`). -/
@[expose] def IsAsymptoticMatMulBound (F : Type*) [Field F] (a b c γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N →
      (tensorRank (rectMatMulTensor F ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ c⌉₊) : ℝ) ≤
        C * (N : ℝ) ^ (γ + ε)

/-- **Definition 6.1 (`def:rectangular-exponent`)**: rectangular matrix multiplication exponent
`ω_F(a, b, c) = inf {γ : ℝ | R_F(⟨⌈N^a⌉, ⌈N^b⌉, ⌈N^c⌉⟩) = O_ε(N^{γ + ε}) ∀ ε > 0}`. -/
@[expose] noncomputable def rectMatMulExponent (F : Type*) [Field F] (a b c : ℝ) : ℝ :=
  sInf {γ : ℝ | IsAsymptoticMatMulBound F a b c γ}

/-- **Definition 6.1 (`def:rectangular-exponent`)**: square matrix multiplication exponent
`ω_F = ω_F(1, 1, 1)`. -/
@[expose] noncomputable def matMulExponent (F : Type*) [Field F] : ℝ :=
  rectMatMulExponent F 1 1 1

/-- **Definition 6.1 (`def:rectangular-exponent`)**: dual matrix multiplication exponent
`α_F = sup {k ≥ 0 | ω_F(1, k, 1) = 2}`. -/
@[expose] noncomputable def dualMatMulExponent (F : Type*) [Field F] : ℝ :=
  sSup {k : ℝ | 0 ≤ k ∧ rectMatMulExponent F 1 k 1 = 2}

/-- Exact weighted-triangle formula `ω_F(a, b, c) = Γ_F(triangleWeightMatrix a b c)`
(`a, b, c ≥ 0`). -/
theorem rectMatMulExponent_eq_weightedGraphExponent (F : Type*) [Field F] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    rectMatMulExponent F a b c = weightedGraphExponent F (triangleWeightMatrix a b c) := by
  have hup3 : ∀ f : Fin 3 × Fin 3 → ℝ,
      ∑ p ∈ upperPairs 3, f p = f (0, 1) + f (0, 2) + f (1, 2) := fun f ↦ by
    have heq : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  let π12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hswap_exp : weightedGraphExponent F (triangleWeightMatrix b a c) =
      weightedGraphExponent F (triangleWeightMatrix a b c) := by
    have hsym_ineq : ∀ x y : ℝ,
        weightedGraphExponent F (triangleWeightMatrix x y c) ≤
          weightedGraphExponent F (triangleWeightMatrix y x c) := fun x y ↦ by
      obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F (triangleWeightMatrix x y c)
      obtain ⟨_, hmax⟩ := isGreatest_weightedGraphExponent F (triangleWeightMatrix y x c)
      let ψ := permuteSpectralPoint φ π12
      dsimp only at hφ
      rw [← hφ]
      refine le_trans (le_of_eq ?_) (hmax ⟨ψ, rfl⟩)
      dsimp only
      rw [hup3, hup3]
      have hp01 : spectralEdgeWeight ψ 0 1 = spectralEdgeWeight φ 0 2 := by
        rw [spectralEdgeWeight_permuteSpectralPoint]; rfl
      have hp02 : spectralEdgeWeight ψ 0 2 = spectralEdgeWeight φ 0 1 := by
        rw [spectralEdgeWeight_permuteSpectralPoint]; rfl
      have hp12 : spectralEdgeWeight ψ 1 2 = spectralEdgeWeight φ 1 2 := by
        rw [spectralEdgeWeight_permuteSpectralPoint]
        have h1 : π12 1 = 2 := by decide
        have h2 : π12 2 = 1 := by decide
        rw [h1, h2, spectralEdgeWeight_apply, spectralEdgeWeight_apply, edgeTensor_symm]
        simp only [show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      rw [hp01, hp02, hp12]
      dsimp [triangleWeightMatrix]; ring
    exact le_antisymm (hsym_ineq b a) (hsym_ineq a b)
  rw [← hswap_exp]
  set W := triangleWeightMatrix b a c
  set γ₀ := weightedGraphExponent F W
  have hγ₀_mem : IsAsymptoticMatMulBound F a b c γ₀ := by
    intro ε hε
    obtain ⟨t, ht_gt⟩ := exists_nat_gt (12 / ε + 1)
    have ht1 : 1 ≤ t := by
      have : 0 < 12 / ε := div_pos (by norm_num) hε
      exact_mod_cast (show (1 : ℝ) < (t : ℝ) by linarith).le
    have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    set At := ⌈(t : ℝ) * a⌉₊
    set Bt := ⌈(t : ℝ) * b⌉₊
    set Ct := ⌈(t : ℝ) * c⌉₊
    let Q_t : Matrix (Fin 3) (Fin 3) ℕ := triangleDimMatrix (2 ^ Bt) (2 ^ At) (2 ^ Ct)
    have hQ_t : IsDimMatrix Q_t := isDimMatrix_triangleDimMatrix
      (Nat.one_le_pow _ 2 (by decide)) (Nat.one_le_pow _ 2 (by decide))
      (Nat.one_le_pow _ 2 (by decide))
    have hexp_Qt : Real.logb 2 (asymptoticRank (weightedGraphTensor F Q_t)) ≤
        (t : ℝ) * (γ₀ + ε / 2) := by
      rw [← (lem_weighted_spectral_formula F).1 hQ_t]
      obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F (logWeightMatrix Q_t)
      obtain ⟨_, hmaxW⟩ := isGreatest_weightedGraphExponent F W
      have hφW := hmaxW ⟨φ, rfl⟩
      dsimp only at hφ hφW
      rw [← hφ, hup3]
      rw [hup3] at hφW
      have hl01 : logWeightMatrix Q_t 0 1 = (Bt : ℝ) := by
        rw [logWeightMatrix_apply]
        dsimp [Q_t, triangleDimMatrix]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow zero_lt_two (by norm_num)]
      have hl02 : logWeightMatrix Q_t 0 2 = (At : ℝ) := by
        rw [logWeightMatrix_apply]
        dsimp [Q_t, triangleDimMatrix]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow zero_lt_two (by norm_num)]
      have hl12 : logWeightMatrix Q_t 1 2 = (Ct : ℝ) := by
        rw [logWeightMatrix_apply]
        dsimp [Q_t, triangleDimMatrix]
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow zero_lt_two (by norm_num)]
      rw [hl01, hl02, hl12]
      have hAt : (At : ℝ) ≤ (t : ℝ) * a + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hBt : (Bt : ℝ) ≤ (t : ℝ) * b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hCt : (Ct : ℝ) ≤ (t : ℝ) * c + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      obtain ⟨hp01_0, hp01_1, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 1)
      obtain ⟨hp02_0, hp02_1, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 2)
      obtain ⟨hp12_0, hp12_1, -⟩ := (lem_edge_weights φ).1 (by decide : (1 : Fin 3) ≠ 2)
      have hW01 : W 0 1 = b := rfl
      have hW02 : W 0 2 = a := rfl
      have hW12 : W 1 2 = c := rfl
      rw [hW01, hW02, hW12] at hφW
      have h6_lt : (3 : ℝ) < (t : ℝ) * (ε / 2) := by
        have hm := mul_lt_mul_of_pos_right ht_gt hε
        field_simp at hm; linarith
      nlinarith
    have haR_le : asymptoticRank (weightedGraphTensor F Q_t) ≤
      (2 : ℝ) ^ ((t : ℝ) * (γ₀ + ε / 2)) := by
      have haR_pos : 1 ≤ asymptoticRank (weightedGraphTensor F Q_t) :=
        PaperLib.TensorSemiring.asymptoticRank_pos_of_ne_zero
          (weightedGraphTensor_ne_zero F hQ_t)
      have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_Qt
      rwa [Real.rpow_logb zero_lt_two (by norm_num) (by linarith)] at h1
    have hlim := PaperLib.TensorSemiring.tendsto_asymptoticRank (weightedGraphTensor F Q_t)
    have hlt_bound : asymptoticRank (weightedGraphTensor F Q_t) <
        (2 : ℝ) ^ ((t : ℝ) * (γ₀ + ε)) := by
      refine haR_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_)
      nlinarith
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hlt_bound))
    set M_base := max m₀ 1
    set C_big : ℝ := ((tensorRank ((weightedGraphTensor F Q_t) ^ M_base) : ℝ) + 1) *
      (2 : ℝ) ^ (((t + 1) * M_base : ℕ) * (|γ₀| + ε + 1))
    have hC_pos : 0 < C_big := by dsimp [C_big]; positivity
    refine ⟨C_big, hC_pos, fun N hN ↦ ?_⟩
    set kN : ℕ := Nat.log 2 N + 1
    have hkN_gt : N < 2 ^ kN := Nat.lt_pow_succ_log_self one_lt_two N
    have h2kN_le : 2 ^ kN ≤ 2 * N := by
      dsimp [kN]
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    set m : ℕ := max M_base (kN / t + 1)
    have hm_ge_m0 : m₀ ≤ m := (le_max_left m₀ 1).trans (le_max_left _ _)
    have hm_pos : 1 ≤ m := (le_max_right m₀ 1).trans (le_max_left _ _)
    have hkt_le : kN ≤ t * m := by
      have h1 : kN / t + 1 ≤ m := le_max_right _ _
      have hdiv := Nat.div_add_mod kN t
      have hmod : kN % t < t := Nat.mod_lt kN (by omega)
      nlinarith
    have hceil_le : ∀ (x : ℝ) (hx : 0 ≤ x),
        ⌈(N : ℝ) ^ x⌉₊ ≤ (2 ^ ⌈(t : ℝ) * x⌉₊) ^ m := fun x hx ↦ by
      rw [← pow_mul]
      refine Nat.ceil_le.mpr ?_
      have hNR : (N : ℝ) ≤ ((2 ^ (t * m) : ℕ) : ℝ) := by
        exact_mod_cast (hkN_gt.le.trans (Nat.pow_le_pow_right zero_lt_two hkt_le))
      calc (N : ℝ) ^ x
          ≤ (((2 ^ (t * m) : ℕ) : ℝ)) ^ x := Real.rpow_le_rpow (by positivity) hNR hx
        _ = (2 : ℝ) ^ (((t * m : ℕ) : ℝ) * x) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        _ ≤ (2 : ℝ) ^ ((⌈(t : ℝ) * x⌉₊ * m : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have hc_le : (t : ℝ) * x ≤ (⌈(t : ℝ) * x⌉₊ : ℝ) := Nat.le_ceil _
            push_cast
            nlinarith
        _ = ((2 ^ (⌈(t : ℝ) * x⌉₊ * m) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have hceil_pos : ∀ x : ℝ, 0 ≤ x → 1 ≤ ⌈(N : ℝ) ^ x⌉₊ := fun x _ ↦
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) x)
    have hrect_eq := rectMatMulTensor_eq_weightedTriangle F
      (hceil_pos a ha) (hceil_pos b hb) (hceil_pos c hc)
    have hQt_pow : ∀ r : ℕ,
        weightedGraphTensor F (Matrix.of fun i j ↦ (Q_t i j) ^ r) =
          (weightedGraphTensor F Q_t) ^ r := by
      intro r
      induction r with
      | zero =>
        simp only [pow_zero]
        rw [weightedGraphTensor_eq_prod]
        exact Finset.prod_eq_one fun p _ ↦ edgeTensor_one F p.1 p.2
      | succ r ih =>
        rw [pow_succ, ← ih,
          (lem_graph_multiplicative F).1
            (by
              refine ⟨by ext i j; simp [Matrix.IsSymm.ext_iff.mp hQ_t.symm j i],
                fun i ↦ by simp [hQ_t.diag_one i],
                fun i j ↦ Nat.one_le_pow r _ (hQ_t.entry_pos i j)⟩)
            hQ_t]
        simp only [Matrix.of_apply, pow_succ]
    have hT_le : rectMatMulTensor F ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ c⌉₊ ≤
        (weightedGraphTensor F Q_t) ^ m := by
      rw [hrect_eq, ← hQt_pow m]
      refine (lem_graph_multiplicative F).2.1
        (isDimMatrix_triangleDimMatrix (hceil_pos b hb) (hceil_pos a ha) (hceil_pos c hc))
        fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hceil_le b hb
      · exact hceil_le a ha
      · exact hceil_le c hc
    have hrk_le_m :
        (tensorRank (rectMatMulTensor F ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ c⌉₊) : ℝ) ≤
          (tensorRank ((weightedGraphTensor F Q_t) ^ m) : ℝ) := by
      exact_mod_cast PaperLib.StrassenPreorder.abstractRank_mono hT_le
    have hroot_lt := (hm₀ m hm_ge_m0).le
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hrk_pow_le : (tensorRank ((weightedGraphTensor F Q_t) ^ m) : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) * (t : ℝ) * (γ₀ + ε)) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hroot_lt hmR_pos.le
      rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hmR_pos.ne', Real.rpow_one,
        ← Real.rpow_mul zero_le_two] at hp
      simpa [mul_assoc, mul_left_comm, mul_comm] using hp
    have hγ₀_nn : 0 ≤ γ₀ := by
      obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F W
      dsimp only at hφ
      dsimp [γ₀]; rw [← hφ, hup3]
      obtain ⟨h1, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 1)
      obtain ⟨h2, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 2)
      obtain ⟨h3, -⟩ := (lem_edge_weights φ).1 (by decide : (1 : Fin 3) ≠ 2)
      dsimp [W, triangleWeightMatrix]; positivity
    have hmt_le : (m : ℝ) * (t : ℝ) ≤ (kN : ℝ) + ((t * M_base : ℕ) : ℝ) := by
      by_cases hcase : m = M_base
      · rw [hcase]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) kN]
      · have hm_eq : m = kN / t + 1 := by
          have := max_choice M_base (kN / t + 1)
          rcases this with h1 | h2
          · exact absurd h1 hcase
          · exact h2
        have hmul_le : (kN / t + 1) * t ≤ kN + t * M_base := by
          have h1 : (kN / t) * t ≤ kN := Nat.div_mul_le_self kN t
          have h2 : t ≤ t * M_base := Nat.le_mul_of_pos_right t (le_max_right m₀ 1)
          linarith
        rw [hm_eq]; exact_mod_cast hmul_le
    have h2_pow_le : (2 : ℝ) ^ ((m : ℝ) * (t : ℝ) * (γ₀ + ε)) ≤
        (2 : ℝ) ^ ((((t + 1) * M_base : ℕ) : ℝ) * (|γ₀| + ε + 1)) * (N : ℝ) ^ (γ₀ + ε) := by
      have hexp1 : (m : ℝ) * (t : ℝ) * (γ₀ + ε) ≤
          ((kN : ℝ) + ((t * M_base : ℕ) : ℝ)) * (γ₀ + ε) :=
        mul_le_mul_of_nonneg_right hmt_le (by linarith)
      calc (2 : ℝ) ^ ((m : ℝ) * (t : ℝ) * (γ₀ + ε))
          ≤ (2 : ℝ) ^ (((kN : ℝ) + ((t * M_base : ℕ) : ℝ)) * (γ₀ + ε)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp1
        _ = (2 : ℝ) ^ (((t * M_base : ℕ) : ℝ) * (γ₀ + ε)) *
              (((2 : ℝ) ^ (kN : ℝ)) ^ (γ₀ + ε)) := by
            rw [add_mul, Real.rpow_add zero_lt_two, mul_comm, ← Real.rpow_mul zero_le_two]
        _ ≤ (2 : ℝ) ^ (((t * M_base : ℕ) : ℝ) * (γ₀ + ε)) *
              ((2 * (N : ℝ)) ^ (γ₀ + ε)) := by
            gcongr
            have h2k : (2 : ℝ) ^ (kN : ℝ) = ((2 ^ kN : ℕ) : ℝ) := by
              rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
            rw [h2k]
            exact_mod_cast h2kN_le
        _ = (2 : ℝ) ^ ((((t * M_base : ℕ) : ℝ) + 1) * (γ₀ + ε)) * (N : ℝ) ^ (γ₀ + ε) := by
            rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg N), ← mul_assoc,
              ← Real.rpow_add zero_lt_two]
            congr 2; ring
        _ ≤ (2 : ℝ) ^ ((((t + 1) * M_base : ℕ) : ℝ) * (|γ₀| + ε + 1)) * (N : ℝ) ^ (γ₀ + ε) := by
            refine mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)
            have h1 : (t * M_base : ℕ) + 1 ≤ (t + 1) * M_base := by
              have : 1 ≤ M_base := le_max_right m₀ 1
              nlinarith
            have h2 : (((t * M_base : ℕ) : ℝ) + 1) ≤ (((t + 1) * M_base : ℕ) : ℝ) := by
              exact_mod_cast h1
            have h3 : γ₀ + ε ≤ |γ₀| + ε + 1 := by linarith [le_abs_self γ₀]
            exact mul_le_mul h2 h3 (by linarith) (by positivity)
    have hC_ge : (2 : ℝ) ^ ((((t + 1) * M_base : ℕ) : ℝ) * (|γ₀| + ε + 1)) ≤ C_big := by
      dsimp [C_big]
      have hnn : (0 : ℝ) ≤ (tensorRank ((weightedGraphTensor F Q_t) ^ M_base) : ℝ) :=
        Nat.cast_nonneg _
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact hrk_le_m.trans (hrk_pow_le.trans (h2_pow_le.trans
      (mul_le_mul_of_nonneg_right hC_ge (by positivity))))
  have hγ₀_le_all : ∀ γ : ℝ, IsAsymptoticMatMulBound F a b c γ → γ₀ ≤ γ := by
    intro γ hγ
    obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F W
    dsimp only at hφ
    dsimp only [γ₀]
    rw [← hφ, hup3]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨C, hC_pos, hC_bnd⟩ := hγ (ε / 2) (half_pos hε)
    set S_φ := W 0 1 * spectralEdgeWeight φ 0 1 + W 0 2 * spectralEdgeWeight φ 0 2 +
      W 1 2 * spectralEdgeWeight φ 1 2
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.exp (2 * max (Real.log C) 1 / ε) + 2)
    have hN2 : 2 ≤ N := by
      have : 0 < Real.exp (2 * max (Real.log C) 1 / ε) := Real.exp_pos _
      exact_mod_cast (show (2 : ℝ) < (N : ℝ) by linarith).le
    have hNR_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNR_gt1
    have hlogN_gt : 2 * max (Real.log C) 1 / ε < Real.log (N : ℝ) := by
      have h1 : Real.exp (2 * max (Real.log C) 1 / ε) < (N : ℝ) := by linarith
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr h1
    have hceil_pos : ∀ x : ℝ, 1 ≤ ⌈(N : ℝ) ^ x⌉₊ := fun x ↦
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) x)
    have hφ_le_rk : φ (rectMatMulTensor F ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ c⌉₊) ≤
        C * (N : ℝ) ^ (γ + ε / 2) :=
      (PaperLib.StrassenPreorder.spectralPoint_le_abstractRank φ _).trans
        (hC_bnd N (by omega))
    have hup3_set : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [rectMatMulTensor_eq_weightedTriangle F (hceil_pos a) (hceil_pos b) (hceil_pos c),
      ((lem_edge_weights φ).2.1 (isDimMatrix_triangleDimMatrix (hceil_pos b) (hceil_pos a)
        (hceil_pos c))).1, hup3_set, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, ← mul_assoc] at hφ_le_rk
    obtain ⟨hp01_0, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 1)
    obtain ⟨hp02_0, -⟩ := (lem_edge_weights φ).1 (by decide : (0 : Fin 3) ≠ 2)
    obtain ⟨hp12_0, -⟩ := (lem_edge_weights φ).1 (by decide : (1 : Fin 3) ≠ 2)
    have hNS_le : (N : ℝ) ^ S_φ ≤
        (triangleDimMatrix ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ c⌉₊ 0 1 : ℝ) ^
          spectralEdgeWeight φ 0 1 *
        (triangleDimMatrix ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ c⌉₊ 0 2 : ℝ) ^
          spectralEdgeWeight φ 0 2 *
        (triangleDimMatrix ⌈(N : ℝ) ^ b⌉₊ ⌈(N : ℝ) ^ a⌉₊ ⌈(N : ℝ) ^ c⌉₊ 1 2 : ℝ) ^
          spectralEdgeWeight φ 1 2 := by
      dsimp only [S_φ, W, triangleWeightMatrix, triangleDimMatrix, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith),
        Real.rpow_mul (by linarith), Real.rpow_mul (by linarith), Real.rpow_mul (by linarith)]
      gcongr
      · exact Nat.le_ceil _
      · exact Nat.le_ceil _
      · exact Nat.le_ceil _
    have hineq := hNS_le.trans hφ_le_rk
    have hlog_ineq := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) S_φ) hineq
    rw [Real.log_rpow (by linarith),
      Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at hlog_ineq
    have hdiv_lt : Real.log C / Real.log (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hlogN_pos]
      have hm := mul_lt_mul_of_pos_right hlogN_gt hε
      field_simp at hm
      have hmax_ge : Real.log C ≤ max (Real.log C) 1 := le_max_left _ _
      nlinarith
    rw [div_lt_iff₀ hlogN_pos] at hdiv_lt
    nlinarith
  exact le_antisymm (csInf_le ⟨γ₀, fun γ hγ ↦ hγ₀_le_all γ hγ⟩ hγ₀_mem)
    (le_csInf ⟨γ₀, hγ₀_mem⟩ fun γ hγ ↦ hγ₀_le_all γ hγ)

/-- Closed-form rectangular bound `Ψ(a, b, c)` from Proposition 6.2 (`prop:rectangular-cp`). -/
@[expose] noncomputable def rectBoundPsi (a b c : ℝ) : ℝ :=
  if c * (a + b) ≤ a * b then a + b
  else (a * b + a * c + b * c) ^ 2 / (4 * a * b * c)

/-- **Proposition 6.2 (`prop:rectangular-cp`)**: the rectangular matrix multiplication bound of
Uznański and Amanov–van den Berg–Zuiddam via the three-vertex completely positive / SDP covering
value `Ψ(a, b, c)`. -/
theorem prop_rectangular_cp (F : Type*) [Field F] {a b c : ℝ}
    (hc0 : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    let W := triangleWeightMatrix a b c
    (a * b < c * (a + b) → 0 < 4 * a * b * c) ∧
    uSdpDelta W = rectBoundPsi a b c ∧
    uSdp W = rectBoundPsi a b c ∧
    uCpDelta W = rectBoundPsi a b c ∧
    uCp W = rectBoundPsi a b c ∧
    rectMatMulExponent F a b c ≤ rectBoundPsi a b c ∧
    (c * (a + b) ≤ a * b → rectMatMulExponent F a b c = a + b) := by
  intro W
  have hb0 : 0 ≤ b := hc0.trans hcb
  have ha0 : 0 ≤ a := hb0.trans hba
  have hW : IsWeightMatrix W := isWeightMatrix_triangleWeightMatrix ha0 hb0 hc0
  have hup3 : ∀ f : Fin 3 × Fin 3 → ℝ,
      ∑ p ∈ upperPairs 3, f p = f (0, 1) + f (0, 2) + f (1, 2) := fun f ↦ by
    have heq : upperPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hden_pos : a * b < c * (a + b) → 0 < 4 * a * b * c := fun hgt ↦ by
    have hc_pos : 0 < c := by
      by_contra hc_le
      have hc_eq : c = 0 := le_antisymm (not_lt.mp hc_le) hc0
      rw [hc_eq, zero_mul] at hgt
      linarith [mul_nonneg ha0 hb0]
    have hb_pos : 0 < b := lt_of_lt_of_le hc_pos hcb
    have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
    positivity
  have hcmp_tri := sdp_triangle_comparison hW
  have hcmp_sdp : uSdp W ≤ uCp W := (prop_sdp_gw hW).2.2.2.1.2
  have hcmp_cp := (thm_weighted_cp F).2.1 hW
  have hexp_eq := rectMatMulExponent_eq_weightedGraphExponent F ha0 hb0 hc0
  by_cases hbranch : c * (a + b) ≤ a * b
  · have hpsi : rectBoundPsi a b c = a + b := by simp [rectBoundPsi, hbranch]
    have hcut_ge : a + b ≤ maxCut W := by
      let S : Finset (Fin 3) := {0}
      have hS_mem : S ∈ properCuts 3 := by decide
      have hcutS : cutWeight W S = a + b := by
        have hfilt : (upperPairs 3).filter
            (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)) = {(0, 1), (0, 2)} := by
          decide
        rw [cutWeight_eq_sum, hfilt, Finset.sum_pair (by decide)]
        dsimp [W, triangleWeightMatrix]
      rw [← hcutS]
      exact Finset.le_sup' (cutWeight W) hS_mem
    have hcp_le : uCp W ≤ a + b := by
      by_cases hab0 : a + b = 0
      · have ha_z : a = 0 := by linarith
        have hb_z : b = 0 := by linarith
        have hc_z : c = 0 := by linarith
        have hsum0 : ∑ p ∈ upperPairs 3, W p.1 p.2 = 0 := by
          rw [hup3]; dsimp [W, triangleWeightMatrix]; linarith
        linarith [hcmp_cp.2.2.2]
      · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha0 hb0) (Ne.symm hab0)
        set s := Real.sqrt (a + b)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hab_pos
        let x : Fin 3 → ℝ := ![s, a / s, b / s]
        have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> dsimp [x] <;> positivity
        have hx_cov : ∀ i j : Fin 3, i < j → W i j ≤ x i * x j := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij
          · dsimp [W, triangleWeightMatrix, x]
            rw [mul_div_cancel₀ _ hs_pos.ne']
          · dsimp [W, triangleWeightMatrix, x]
            rw [mul_div_cancel₀ _ hs_pos.ne']
          · dsimp [W, triangleWeightMatrix, x]
            rw [div_mul_div_comm, ← sq, Real.sq_sqrt hab_pos.le, le_div_iff₀ hab_pos]
            exact hbranch
        have hsum_x : (∑ i : Fin 3, x i) ^ 2 / 4 = a + b := by
          have hs_sq : s ^ 2 = a + b := Real.sq_sqrt hab_pos.le
          have hsum3 : ∑ i : Fin 3, x i = s + a / s + b / s := by
            simp [Fin.sum_univ_three, x]
          have hnum : s + a / s + b / s = 2 * s := by
            field_simp [hs_pos.ne']; linarith
          rw [hsum3, hnum]
          ring_nf; linarith
        exact (uCp_le_of_rank_one_cover hW hx_nn hx_cov).trans_eq hsum_x
    have h1 : uSdpDelta W ≤ uSdp W := hcmp_tri.2.trans (min_le_left _ _)
    have h2 : uSdpDelta W ≤ uCpDelta W := hcmp_tri.2.trans (min_le_right _ _)
    rw [hpsi, hexp_eq]
    exact ⟨hden_pos, by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ ↦ by linarith⟩
  · have hgt : a * b < c * (a + b) := not_le.mp hbranch
    have h4abc_pos := hden_pos hgt
    have hc_pos : 0 < c := by nlinarith [mul_nonneg ha0 hb0]
    have hb_pos : 0 < b := lt_of_lt_of_le hc_pos hcb
    have ha_pos : 0 < a := lt_of_lt_of_le hb_pos hba
    have hpsi : rectBoundPsi a b c = (a * b + a * c + b * c) ^ 2 / (4 * a * b * c) := by
      simp [rectBoundPsi, hbranch]
    set x₁ := Real.sqrt (a * b / c)
    set x₂ := Real.sqrt (a * c / b)
    set x₃ := Real.sqrt (b * c / a)
    have hx₁_pos : 0 < x₁ := Real.sqrt_pos.mpr (by positivity)
    have hx₂_pos : 0 < x₂ := Real.sqrt_pos.mpr (by positivity)
    have hx₃_pos : 0 < x₃ := Real.sqrt_pos.mpr (by positivity)
    have hx12 : x₁ * x₂ = a := by
      dsimp [x₁, x₂]
      rw [← Real.sqrt_mul (by positivity)]
      have : (a * b / c) * (a * c / b) = a ^ 2 := by field_simp
      rw [this, Real.sqrt_sq ha0]
    have hx13 : x₁ * x₃ = b := by
      dsimp [x₁, x₃]
      rw [← Real.sqrt_mul (by positivity)]
      have : (a * b / c) * (b * c / a) = b ^ 2 := by field_simp
      rw [this, Real.sqrt_sq hb0]
    have hx23 : x₂ * x₃ = c := by
      dsimp [x₂, x₃]
      rw [← Real.sqrt_mul (by positivity)]
      have : (a * c / b) * (b * c / a) = c ^ 2 := by field_simp
      rw [this, Real.sqrt_sq hc0]
    have hx1_sq : x₁ ^ 2 = a * b / c := Real.sq_sqrt (by positivity)
    have hx2_sq : x₂ ^ 2 = a * c / b := Real.sq_sqrt (by positivity)
    have hx3_sq : x₃ ^ 2 = b * c / a := Real.sq_sqrt (by positivity)
    have hx_cost : (x₁ + x₂ + x₃) ^ 2 / 4 = rectBoundPsi a b c := by
      rw [hpsi]
      have hexp : (x₁ + x₂ + x₃) ^ 2 =
          x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) := by ring
      rw [hexp, hx1_sq, hx2_sq, hx3_sq, hx12, hx13, hx23]
      field_simp; ring
    have hcp_le : uCp W ≤ rectBoundPsi a b c := by
      let x : Fin 3 → ℝ := ![x₁, x₂, x₃]
      have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> dsimp [x] <;> positivity
      have hx_cov : ∀ i j : Fin 3, i < j → W i j ≤ x i * x j := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          dsimp [W, triangleWeightMatrix, x] <;> linarith
      have hsum : ∑ i : Fin 3, x i = x₁ + x₂ + x₃ := by simp [Fin.sum_univ_three, x]
      exact (uCp_le_of_rank_one_cover hW hx_nn hx_cov).trans_eq (by rw [hsum, hx_cost])
    have hx2_le_x1 : x₂ ≤ x₁ := Real.sqrt_le_sqrt (by
      rw [div_le_div_iff₀ hb_pos hc_pos]
      have hsq : c ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hc0 hcb 2
      nlinarith [mul_le_mul_of_nonneg_left hsq ha0])
    have hx3_le_x2 : x₃ ≤ x₂ := Real.sqrt_le_sqrt (by
      rw [div_le_div_iff₀ ha_pos hb_pos]
      have hsq : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb0 hba 2
      nlinarith [mul_le_mul_of_nonneg_left hsq hc0])
    have hx1_lt_sum : x₁ < x₂ + x₃ := by
      have hmul : x₁ * x₁ < x₁ * (x₂ + x₃) := by
        calc x₁ * x₁ = x₁ ^ 2 := (sq x₁).symm
          _ = a * b / c := hx1_sq
          _ < a + b := (div_lt_iff₀ hc_pos).mpr (by linarith)
          _ = x₁ * (x₂ + x₃) := by rw [mul_add, hx12, hx13]
      exact lt_of_mul_lt_mul_left hmul hx₁_pos.le
    set p01 := ((x₁ + x₂) ^ 2 - x₃ ^ 2) / (4 * x₁ * x₂)
    set p02 := ((x₁ + x₃) ^ 2 - x₂ ^ 2) / (4 * x₁ * x₃)
    set p12 := ((x₂ + x₃) ^ 2 - x₁ ^ 2) / (4 * x₂ * x₃)
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, p01, p02], ![p01, 0, p12], ![p02, p12, 0]]
    have hPsym : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hPdiag : ∀ i, P i i = 0 := fun i ↦ by fin_cases i <;> rfl
    have hP_psd : (allOnesMatrix 3 - (2 : ℝ) • P).PosSemidef := by
      set c_ang := (x₃ ^ 2 - x₁ ^ 2 - x₂ ^ 2) / (2 * x₁ * x₂)
      have hc_abs : 1 - c_ang ^ 2 ≥ 0 := by
        have h1 : 1 - c_ang = ((x₁ + x₂ - x₃) * (x₁ + x₂ + x₃)) / (2 * x₁ * x₂) := by
          dsimp [c_ang]; field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring
        have h2 : 1 + c_ang = ((x₃ - x₁ + x₂) * (x₃ + x₁ - x₂)) / (2 * x₁ * x₂) := by
          dsimp [c_ang]; field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring
        have hp1 : 0 < 1 - c_ang := by
          rw [h1]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
        have hp2 : 0 < 1 + c_ang := by
          rw [h2]; exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
        calc (0 : ℝ) ≤ (1 - c_ang) * (1 + c_ang) := (mul_pos hp1 hp2).le
          _ = 1 - c_ang ^ 2 := by ring
      set s_ang := Real.sqrt (1 - c_ang ^ 2)
      have hs_sq : s_ang ^ 2 = 1 - c_ang ^ 2 := Real.sq_sqrt hc_abs
      let u1 : Fin 3 → ℝ := ![1, c_ang, -(x₁ + x₂ * c_ang) / x₃]
      let u2 : Fin 3 → ℝ := ![0, s_ang, -(x₂ * s_ang) / x₃]
      have hu00 : u1 0 ^ 2 + u2 0 ^ 2 = 1 := by dsimp [u1, u2]; norm_num
      have hu11 : u1 1 ^ 2 + u2 1 ^ 2 = 1 := by dsimp [u1, u2]; linarith
      have hu22 : u1 2 ^ 2 + u2 2 ^ 2 = 1 := by
        dsimp [u1, u2]
        rw [show (-(x₂ * s_ang) / x₃) ^ 2 = x₂ ^ 2 * s_ang ^ 2 / x₃ ^ 2 by ring, hs_sq]
        dsimp [c_ang]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      have hu01 : u1 0 * u1 1 + u2 0 * u2 1 = 1 - 2 * p01 := by
        dsimp [u1, u2, p01, c_ang]; field_simp [hx₁_pos.ne', hx₂_pos.ne']; ring
      have hu02 : u1 0 * u1 2 + u2 0 * u2 2 = 1 - 2 * p02 := by
        dsimp [u1, u2, p02, c_ang]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      have hu12 : u1 1 * u1 2 + u2 1 * u2 2 = 1 - 2 * p12 := by
        dsimp [u1, u2, p12]
        rw [show s_ang * (-(x₂ * s_ang) / x₃) = -(x₂ * s_ang ^ 2) / x₃ by ring, hs_sq]
        dsimp [c_ang]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((allOnesMatrix_isSymm 3).sub (hPsym.smul 2)) fun v ↦ ?_
      simp only [star_trivial]
      have hgram : v ⬝ᵥ ((allOnesMatrix 3 - (2 : ℝ) • P) *ᵥ v) =
          (v 0 * u1 0 + v 1 * u1 1 + v 2 * u1 2) ^ 2 +
          (v 0 * u2 0 + v 1 * u2 1 + v 2 * u2 2) ^ 2 := by
        rw [quadForm_allOnes_sub_two hPsym hPdiag v, hup3]
        have hvsum : ∑ i : Fin 3, v i = v 0 + v 1 + v 2 := by simp [Fin.sum_univ_three]
        rw [hvsum]
        have hP01 : P 0 1 = p01 := rfl
        have hP02 : P 0 2 = p02 := rfl
        have hP12 : P 1 2 = p12 := rfl
        rw [hP01, hP02, hP12]
        linear_combination -(v 0 ^ 2) * hu00 - (v 1 ^ 2) * hu11 - (v 2 ^ 2) * hu22 -
          (2 * v 0 * v 1) * hu01 - (2 * v 0 * v 2) * hu02 - (2 * v 1 * v 2) * hu12
      rw [hgram]; positivity
    have hP_tri : SatisfiesPathIneq P := by
      have hid01 : 4 * x₁ * x₂ * x₃ * (p01 - p02 - p12) =
          (x₁ + x₂ + x₃) * ((x₁ - x₂) ^ 2 - x₃ ^ 2) := by
        dsimp [p01, p02, p12]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      have hid02 : 4 * x₁ * x₂ * x₃ * (p02 - p01 - p12) =
          (x₁ + x₂ + x₃) * ((x₁ - x₃) ^ 2 - x₂ ^ 2) := by
        dsimp [p01, p02, p12]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      have hid12 : 4 * x₁ * x₂ * x₃ * (p12 - p01 - p02) =
          (x₁ + x₂ + x₃) * ((x₂ - x₃) ^ 2 - x₁ ^ 2) := by
        dsimp [p01, p02, p12]
        field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
      have hp01_le : p01 ≤ p02 + p12 := by
        have hfac : (x₁ - x₂) ^ 2 - x₃ ^ 2 ≤ 0 := by
          calc (x₁ - x₂) ^ 2 - x₃ ^ 2 = (x₁ - x₂ - x₃) * (x₁ - x₂ + x₃) := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hneg : 4 * x₁ * x₂ * x₃ * (p01 - p02 - p12) ≤ 0 := by
          rw [hid01]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
        have hle := nonpos_of_mul_nonpos_right hneg (by positivity)
        linarith
      have hp02_le : p02 ≤ p01 + p12 := by
        have hfac : (x₁ - x₃) ^ 2 - x₂ ^ 2 ≤ 0 := by
          calc (x₁ - x₃) ^ 2 - x₂ ^ 2 = (x₁ - x₃ - x₂) * (x₁ - x₃ + x₂) := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hneg : 4 * x₁ * x₂ * x₃ * (p02 - p01 - p12) ≤ 0 := by
          rw [hid02]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
        have hle := nonpos_of_mul_nonpos_right hneg (by positivity)
        linarith
      have hp12_le : p12 ≤ p01 + p02 := by
        have hfac : (x₂ - x₃) ^ 2 - x₁ ^ 2 ≤ 0 := by
          calc (x₂ - x₃) ^ 2 - x₁ ^ 2 = (x₂ - x₃ - x₁) * (x₂ - x₃ + x₁) := by ring
            _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hneg : 4 * x₁ * x₂ * x₃ * (p12 - p01 - p02) ≤ 0 := by
          rw [hid12]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
        have hle := nonpos_of_mul_nonpos_right hneg (by positivity)
        linarith
      intro i j k hij hik hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk
      · exact hp01_le
      · exact hp02_le
      · exact hp01_le.trans_eq (add_comm _ _)
      · exact hp12_le
      · exact hp02_le.trans_eq (add_comm _ _)
      · exact hp12_le.trans_eq (add_comm _ _)
    have hP_obj : ∑ p ∈ upperPairs 3, W p.1 p.2 * P p.1 p.2 = rectBoundPsi a b c := by
      rw [hup3, ← hx_cost]
      have hW01 : W 0 1 = a := rfl
      have hW02 : W 0 2 = b := rfl
      have hW12 : W 1 2 = c := rfl
      have hP01 : P 0 1 = p01 := rfl
      have hP02 : P 0 2 = p02 := rfl
      have hP12 : P 1 2 = p12 := rfl
      rw [hW01, hW02, hW12, hP01, hP02, hP12, ← hx12, ← hx13, ← hx23]
      dsimp only [p01, p02, p12]
      field_simp [hx₁_pos.ne', hx₂_pos.ne', hx₃_pos.ne']; ring
    have hsdpD_ge : rectBoundPsi a b c ≤ uSdpDelta W := by
      rw [← hP_obj]
      exact (isGreatest_uSdpDelta W).2 ⟨P, ⟨⟨hPsym, hPdiag, hP_psd⟩, hP_tri⟩, rfl⟩
    have h1 : uSdpDelta W ≤ uSdp W := hcmp_tri.2.trans (min_le_left _ _)
    have h2 : uSdpDelta W ≤ uCpDelta W := hcmp_tri.2.trans (min_le_right _ _)
    have h3 : weightedGraphExponent F W ≤ uCpDelta W := hcmp_cp.2.1
    have h4 : uCpDelta W ≤ uCp W := hcmp_cp.2.2.1
    rw [hexp_eq]
    exact ⟨hden_pos,
      by linarith only [h1, hcmp_sdp, hsdpD_ge, hcp_le],
      by linarith only [h1, hcmp_sdp, hsdpD_ge, hcp_le],
      by linarith only [h2, h4, hsdpD_ge, hcp_le],
      by linarith only [h2, h4, hsdpD_ge, hcp_le],
      by linarith only [h3, h4, hcp_le],
      fun hc_le ↦ absurd hc_le hbranch⟩

/-! ### Section 6.2: Bipartite Support and Exact Graph Exponents -/

/-- **Definition 6.3 (`def:bipartite-support`)**: a weight matrix `W` has *bipartite support* if
there exists a vertex bipartition `(L, Lᶜ)` such that `W i j = 0` whenever `i, j` lie in the same
part. -/
@[expose] def HasBipartiteSupport {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeightMatrix W ∧ ∃ L : Finset (Fin n), ∀ i j : Fin n, (i ∈ L ↔ j ∈ L) → W i j = 0

/-- **Definition 6.3 (`def:bipartite-support`)**: a simple graph `G` is bipartite when its adjacency
weight matrix `A_G` has bipartite support. -/
@[expose] def IsBipartiteGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : Prop :=
  HasBipartiteSupport (graphWeightMatrix G)

/-- **Proposition 6.4 (`prop:bipartite-weighted`)**: exact equality of `Γ_F(W)`, `U_CP^Δ(W)`,
`U_CP(W)`, `MaxCut(W)`, and `∑_{i < j} W_{i, j}` on bipartite-support weight matrices, and
`Γ_F(G) = |E(G)|` on bipartite graphs. -/
theorem prop_bipartite_weighted (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    (∀ {W : Matrix (Fin n) (Fin n) ℝ}, HasBipartiteSupport W →
      weightedGraphExponent F W = uCpDelta W ∧
      uCpDelta W = uCp W ∧
      uCp W = maxCut W ∧
      maxCut W = ∑ p ∈ upperPairs n, W p.1 p.2) ∧
    (∀ {G : _root_.SimpleGraph (Fin n)} [Fintype G.edgeSet], IsBipartiteGraph G →
      graphExponent F G = (G.edgeFinset.card : ℝ)) := by
  have hbnd_W : ∀ {W : Matrix (Fin n) (Fin n) ℝ}, HasBipartiteSupport W →
      weightedGraphExponent F W = uCpDelta W ∧
      uCpDelta W = uCp W ∧
      uCp W = maxCut W ∧
      maxCut W = ∑ p ∈ upperPairs n, W p.1 p.2 := by
    rintro W ⟨hW, L, hbip⟩
    have hchain := (thm_weighted_cp F).2.1 hW
    have hsum_le_cut : ∑ p ∈ upperPairs n, W p.1 p.2 ≤ maxCut W := by
      by_cases hall0 : ∀ p ∈ upperPairs n, W p.1 p.2 = 0
      · rw [Finset.sum_eq_zero hall0]
        obtain ⟨S₀, hS₀⟩ := properCuts_nonempty (n := n)
        exact (Finset.sum_nonneg fun p _ ↦ hW.nonneg p.1 p.2).trans
          (Finset.le_sup' (cutWeight W) hS₀)
      · push Not at hall0
        obtain ⟨p₀, hp₀, hp₀_ne⟩ := hall0
        have hdiff : ¬ (p₀.1 ∈ L ↔ p₀.2 ∈ L) := fun hiff ↦ hp₀_ne (hbip p₀.1 p₀.2 hiff)
        have hL_mem : L ∈ properCuts n := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · by_cases h1 : p₀.1 ∈ L
            · exact ⟨p₀.1, h1⟩
            · have h2 : p₀.2 ∈ L := by tauto
              exact ⟨p₀.2, h2⟩
          · intro huniv
            exact hdiff ⟨fun _ ↦ huniv ▸ Finset.mem_univ _, fun _ ↦ huniv ▸ Finset.mem_univ _⟩
        have hcutL : cutWeight W L = ∑ p ∈ upperPairs n, W p.1 p.2 := by
          rw [cutWeight_eq_sum]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
          apply hbip p.1 p.2
          by_contra hiff
          exact hnot (Finset.mem_filter.mpr ⟨hp, by tauto⟩)
        rw [← hcutL]
        exact Finset.le_sup' (cutWeight W) hL_mem
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨hbnd_W, fun {G} _ hG ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hbnd_W hG
  have hexp_sum : graphExponent F G = ∑ p ∈ upperPairs n, graphWeightMatrix G p.1 p.2 := by
    rw [graphExponent_eq_weightedGraphExponent]; linarith
  rw [hexp_sum]
  let _ := Classical.decRel G.Adj
  have hsum_card : ∑ p ∈ upperPairs n, graphWeightMatrix G p.1 p.2 =
      (((upperPairs n).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs n) (fun p ↦ G.Adj p.1 p.2)]
    have h0 : ∑ p ∈ (upperPairs n).filter (fun p ↦ ¬ G.Adj p.1 p.2),
        graphWeightMatrix G p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦ graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2
    have h1' : ∑ p ∈ (upperPairs n).filter (fun p ↦ G.Adj p.1 p.2),
        graphWeightMatrix G p.1 p.2 =
        (((upperPairs n).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p hp ↦
        (graphWeightMatrix_apply_of_adj (Finset.mem_filter.mp hp).2).trans Nat.cast_one.symm
    rw [h0, add_zero, h1']
  rw [hsum_card]
  congr 1
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  · have hlt₁ := mem_upperPairs.mp (Finset.mem_filter.mp hp₁).1
    have hlt₂ := mem_upperPairs.mp (Finset.mem_filter.mp hp₂).1
    rcases Sym2.eq_iff.mp heq with ⟨h11, h12⟩ | ⟨h12, h21⟩
    · exact Prod.ext h11 h12
    · exfalso; rw [h12, h21] at hlt₁; exact lt_asymm hlt₁ hlt₂
  · induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hlt, hadj⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hgt, hadj.symm⟩, Sym2.eq_swap⟩

end Papers.arxiv_2610_34273
