module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.TarskiLowerBound
public import Papers.arxiv_2604_08223.TarskiUpperBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems and Corollaries: `Ω((log n)^2)` and `Θ((log n)^2)` Grid Tarski (`§1.2`, `§4.3`)

This module completes the formalization of Reed Phillips, *The Quantum Query Complexity of Finding
a Tarski Fixed Point on the 2D Grid* (`arXiv:2604.08223`), proving Lemma 14, Theorem 1,
Corollary 1, Corollary 2, and concrete intended-domain non-vacuity witnesses under standard Lean
axioms:

1. **Lemma 14 (`tarski_complexity_monotone`, `lem:complexity-monotone`, `main.tex:626-629`)**:
   monotonicity of `tarskiQuantumQueryComplexity n k` in both grid side length `n` and dimension
   `k`.
2. **Theorem 1 (`tarski_2d_quantum_query_lower_bound_explicit` and
   `tarski_2d_quantum_query_lower_bound`, `thm:intro_main`, `main.tex:64-66`, `main.tex:633-648`)**:
   `(Real.log n) ^ 2 / (145152 * π ^ 2) ≤ tarskiQuantumQueryComplexity n 2` for all `2 ≤ n`, hence
   `TARSKI(n, 2)` has quantum query complexity `Ω((log n)^2)`.
3. **Corollary 1 (`tarski_kd_quantum_query_lower_bound_explicit` and
   `tarski_kd_quantum_query_lower_bound`, `cor:k-geq-2-tarski-lower-bound`, `main.tex:70-72`)**:
   `TARSKI(n, k)` has quantum query complexity `Ω((log n)^2)` for all `k ≥ 2`.
4. **Corollary 2 (`tarski_2d_3d_quantum_query_theta`, `main.tex:76-78`)**:
   for `k ∈ {2, 3}`, `TARSKI(n, k)` has quantum query complexity `Θ((log n)^2)` under standard Lean
   axioms.
5. **Intended-domain non-vacuity witnesses** (`nondegenerate_tarski_witnesses`).
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function Cslib.Quantum PaperLib.Quantum

/-! ### 1. Lemma 14: Monotonicity of `TARSKI(n, k)` Quantum Query Complexity (`§4.3`) -/

private def clampGrid {n' n k' k : ℕ} (hn' : 1 ≤ n') (hk : k' ≤ k)
    (x : GridLattice n k) : GridLattice n' k' :=
  fun i ↦ ⟨min (x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val (n' - 1), by omega⟩

private def embedGrid {n' n k' k : ℕ} (hn' : 1 ≤ n') (hn : n' ≤ n)
    (y : GridLattice n' k') : GridLattice n k :=
  fun j ↦
    if hj : j.val < k' then
      ⟨(y ⟨j.val, hj⟩).val, lt_of_lt_of_le (y ⟨j.val, hj⟩).isLt hn⟩
    else
      ⟨0, by omega⟩

private theorem clampGrid_embedGrid {n' n k' k : ℕ} (hn' : 1 ≤ n') (hn : n' ≤ n) (hk : k' ≤ k)
    (y : GridLattice n' k') :
    clampGrid hn' hk (embedGrid hn' hn y) = y := by
  ext i
  have hi : i.val < k' := i.isLt
  have hy : (y i).val ≤ n' - 1 := by have := (y i).isLt; omega
  simp [clampGrid, embedGrid, hi, Nat.min_eq_left hy]

private theorem embedGrid_injective {n' n k' k : ℕ} (hn' : 1 ≤ n') (hn : n' ≤ n) (hk : k' ≤ k) :
    Function.Injective (embedGrid (k' := k') (k := k) hn' hn) :=
  Function.LeftInverse.injective (clampGrid_embedGrid hn' hn hk)

private theorem clampGrid_mono {n' n k' k : ℕ} (hn' : 1 ≤ n') (hk : k' ≤ k) :
    Monotone (clampGrid (n := n) hn' hk) := by
  intro x₁ x₂ hx i
  have hxi : (x₁ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val ≤
      (x₂ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).val := hx _
  exact Fin.le_iff_val_le_val.mpr (by dsimp only [clampGrid]; omega)

private theorem embedGrid_mono {n' n k' k : ℕ} (hn' : 1 ≤ n') (hn : n' ≤ n) :
    Monotone (embedGrid (k' := k') (k := k) hn' hn) := by
  intro y₁ y₂ hy j
  dsimp only [embedGrid]
  split_ifs with hj
  · exact Fin.le_iff_val_le_val.mpr (hy ⟨j.val, hj⟩)
  · exact le_rfl

/-- **Lemma 14** (`lem:complexity-monotone`, `main.tex:626-629`, Appendix E `main.tex:1254-1274`):
if `n' ≤ n` and `k' ≤ k`, the bounded-error quantum query complexity of `TARSKI(n', k')` is at
most that of `TARSKI(n, k)`. -/
theorem tarski_complexity_monotone {n' n k' k : ℕ} (hn : n' ≤ n) (hk : k' ≤ k) :
    tarskiQuantumQueryComplexity n' k' ≤ tarskiQuantumQueryComplexity n k := by
  classical
  -- Case 1: `k' = 0` (`GridLattice n' 0` is a singleton, solved in `0` queries)
  rcases Nat.eq_zero_or_pos k' with rfl | hk'
  · let x₀ : GridLattice n' 0 := Fin.elim0
    let A₀ : XorQuantumAlgorithm (GridLattice n' 0) (GridLattice n' 0) (GridLattice n' 0) :=
      { B := 0
        W := Unit
        instFintypeW := inferInstance
        instDecidableEqW := inferInstance
        enc := fun _ ↦ Fin.elim0
        enc_injective := fun g₁ g₂ _ ↦ by ext i; exact Fin.elim0 i
        U := fun _ ↦ LinearIsometryEquiv.refl ℂ _
        ψ₀ := ket (x₀, Fin.elim0, ())
        norm_ψ₀ := norm_ket _
        out := fun _ ↦ x₀ }
    refine (quantumQueryComplexityRel_le_of_algorithm (T := 0) A₀ fun f ↦ ?_).trans
      (Nat.zero_le _)
    have hfp : IsTarskiFixedPoint f.1 x₀ := by
      rw [isTarskiFixedPoint_iff]; ext i; exact Fin.elim0 i
    rw [XorQuantumAlgorithm.successProb_eq_measureProb, XorQuantumAlgorithm.finalState_eq_runValue]
    dsimp only [runValue, A₀]
    rw [measureProb]
    have hmem : (x₀, (Fin.elim0 : Fin 0 → Bool), ()) ∈
        univ.filter (fun _ ↦ IsTarskiFixedPoint f.1 x₀) :=
      mem_filter.mpr ⟨mem_univ _, hfp⟩
    have h1 : (1 : ℝ) ≤ ∑ q ∈ univ.filter (fun _ ↦ IsTarskiFixedPoint f.1 x₀),
        ‖(ket (x₀, (Fin.elim0 : Fin 0 → Bool), ()) :
          ValueState (GridLattice n' 0) (Fin 0 → Bool) Unit).ofLp q‖ ^ 2 := by
      refine (?_ : (1 : ℝ) ≤ ‖(ket (x₀, (Fin.elim0 : Fin 0 → Bool), ()) :
          ValueState (GridLattice n' 0) (Fin 0 → Bool) Unit).ofLp
            (x₀, Fin.elim0, ())‖ ^ 2).trans
        (single_le_sum (f := fun q ↦
          ‖(ket (x₀, (Fin.elim0 : Fin 0 → Bool), ()) :
            ValueState (GridLattice n' 0) (Fin 0 → Bool) Unit).ofLp q‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hmem)
      simp [ket]
    change 1 - 1 / 3 ≤ ∑ q ∈ univ.filter (fun _ ↦ IsTarskiFixedPoint f.1 x₀),
      ‖(ket (x₀, (Fin.elim0 : Fin 0 → Bool), ()) :
        ValueState (GridLattice n' 0) (Fin 0 → Bool) Unit).ofLp q‖ ^ 2
    linarith
  -- Case 2: `k' ≥ 1` and `n' = 0` (`GridLattice 0 k'` is empty, so `sInf ∅ = 0`)
  rcases Nat.eq_zero_or_pos n' with rfl | hn'
  · rw [tarskiQuantumQueryComplexity_zero_left hk']
    exact Nat.zero_le _
  -- Case 3: `1 ≤ n' ≤ n` and `1 ≤ k' ≤ k`
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (GridLattice n k) := ⟨fun _ ↦ ⟨0, hn1⟩⟩
  obtain ⟨A, hA⟩ := exists_optimal_xorAlgorithm_rel (MonotoneGridFns n k)
    (fun f x ↦ IsTarskiFixedPoint f.1 x)
    (fun f ↦ exists_tarskiFixedPoint hn1 f.2) (ε := (1 / 3 : ℝ)) (by norm_num)
  set T := tarskiQuantumQueryComplexity n k
  let y₀ : GridLattice n' k' := fun _ ↦ ⟨0, hn'⟩
  let W' := GridLattice n k × A.W
  let enc' : GridLattice n' k' → Fin A.B → Bool := A.enc ∘ embedGrid (k := k) hn' hn
  have henc'_inj : Function.Injective enc' :=
    A.enc_injective.comp (embedGrid_injective hn' hn hk)
  -- Embed `ValueState (GridLattice n k) (Fin A.B → Bool) A.W` into `{y = y₀}` fiber of `A'`:
  let embedState (ψ : ValueState (GridLattice n k) (Fin A.B → Bool) A.W) :
      ValueState (GridLattice n' k') (Fin A.B → Bool) W' :=
    WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦ if y = y₀ then ψ.ofLp (x, a, z) else 0
  have hnorm_embed (ψ : ValueState (GridLattice n k) (Fin A.B → Bool) A.W) :
      ‖embedState ψ‖ = ‖ψ‖ := by
    have hsq : ‖embedState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type]
      rw [sum_eq_single y₀
        (fun y _ hy ↦ sum_eq_zero fun a _ ↦ sum_eq_zero fun ⟨x, z⟩ _ ↦ by
          change ‖if y = y₀ then ψ.ofLp (x, a, z) else 0‖ ^ 2 = 0; simp [hy])
        (fun h ↦ (h (mem_univ y₀)).elim)]
      rw [sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _, sum_comm]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun z _ ↦ ?_
      change ‖if y₀ = y₀ then ψ.ofLp (x, a, z) else 0‖ ^ 2 = ‖ψ.ofLp (x, a, z)‖ ^ 2
      rw [ite_eq_left rfl]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Lift any unitary `V` on `A`'s state space to act on `{y = y₀}` and as identity on `{y ≠ y₀}`:
  let projState (Φ : ValueState (GridLattice n' k') (Fin A.B → Bool) W') :
      ValueState (GridLattice n k) (Fin A.B → Bool) A.W :=
    WithLp.toLp 2 fun ⟨x, a, z⟩ ↦ Φ.ofLp (y₀, a, (x, z))
  let liftUnitary (V : ValueState (GridLattice n k) (Fin A.B → Bool) A.W ≃ₗᵢ[ℂ]
        ValueState (GridLattice n k) (Fin A.B → Bool) A.W) :
      ValueState (GridLattice n' k') (Fin A.B → Bool) W' ≃ₗᵢ[ℂ]
        ValueState (GridLattice n' k') (Fin A.B → Bool) W' :=
    { toFun := fun Φ ↦ WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
        if y = y₀ then (V (projState Φ)).ofLp (x, a, z) else Φ.ofLp (y, a, (x, z))
      invFun := fun Φ ↦ WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
        if y = y₀ then (V.symm (projState Φ)).ofLp (x, a, z) else Φ.ofLp (y, a, (x, z))
      map_add' := fun Φ₁ Φ₂ ↦ by
        ext ⟨y, a, ⟨x, z⟩⟩
        have hp : projState (Φ₁ + Φ₂) = projState Φ₁ + projState Φ₂ := by ext; rfl
        by_cases hy : y = y₀
        · simp [hy, hp, map_add]
        · simp [hy]
      map_smul' := fun r Φ ↦ by
        ext ⟨y, a, ⟨x, z⟩⟩
        have hp : projState (r • Φ) = r • projState Φ := by ext; rfl
        by_cases hy : y = y₀
        · simp [hy, hp, map_smul]
        · simp [hy]
      left_inv := fun Φ ↦ by
        ext ⟨y, a, ⟨x, z⟩⟩
        by_cases hy : y = y₀
        · subst hy
          simp only [↓reduceIte]
          have hp : projState (WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
              if y = y₀ then (V (projState Φ)).ofLp (x, a, z) else Φ.ofLp (y, a, (x, z))) =
              V (projState Φ) := by ext ⟨x', a', z'⟩; simp [projState]
          rw [hp, V.symm_apply_apply]
        · simp [hy]
      right_inv := fun Φ ↦ by
        ext ⟨y, a, ⟨x, z⟩⟩
        by_cases hy : y = y₀
        · subst hy
          simp only [↓reduceIte]
          have hp : projState (WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
              if y = y₀ then (V.symm (projState Φ)).ofLp (x, a, z) else Φ.ofLp (y, a, (x, z))) =
              V.symm (projState Φ) := by ext ⟨x', a', z'⟩; simp [projState]
          rw [hp, V.apply_symm_apply]
        · simp [hy]
      norm_map' := fun Φ ↦ by
        have hsq : ‖(WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
            if y = y₀ then (V (projState Φ)).ofLp (x, a, z) else Φ.ofLp (y, a, (x, z)) :
            ValueState (GridLattice n' k') (Fin A.B → Bool) W')‖ ^ 2 = ‖Φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fintype.sum_prod_type]
          rw [← add_sum_erase _ _ (mem_univ y₀),
            ← add_sum_erase (a := y₀) _ _ (mem_univ y₀)]
          congr 1
          · rw [sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _,
              sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _]
            have h0 : (∑ a, ∑ x, ∑ z,
                ‖(WithLp.toLp 2 fun ⟨y, a, ⟨x, z⟩⟩ ↦
                  if y = y₀ then (V (projState Φ)).ofLp (x, a, z)
                  else Φ.ofLp (y, a, (x, z)) :
                  ValueState (GridLattice n' k') (Fin A.B → Bool) W').ofLp (y₀, a, (x, z))‖ ^ 2) =
                ∑ a, ∑ x, ∑ z, ‖(V (projState Φ)).ofLp (x, a, z)‖ ^ 2 :=
              sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ by
                change ‖if y₀ = y₀ then (V (projState Φ)).ofLp (x, a, z)
                  else Φ.ofLp (y₀, a, (x, z))‖ ^ 2 = _
                rw [ite_eq_left rfl]
            rw [h0, sum_comm]
            have hV_norm : ‖V (projState Φ)‖ ^ 2 = ‖projState Φ‖ ^ 2 := by
              rw [V.norm_map]
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hV_norm
            simp only [Fintype.sum_prod_type] at hV_norm
            dsimp only [projState] at hV_norm
            exact hV_norm.trans sum_comm
          · refine sum_congr rfl fun y hy ↦ sum_congr rfl fun a _ ↦
              sum_congr rfl fun ⟨x, z⟩ _ ↦ ?_
            have hne : y ≠ y₀ := ne_of_mem_erase hy
            change ‖if y = y₀ then (V (projState Φ)).ofLp (x, a, z)
              else Φ.ofLp (y, a, (x, z))‖ ^ 2 = _
            rw [ite_eq_right hne]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hlift_embed (V : ValueState (GridLattice n k) (Fin A.B → Bool) A.W ≃ₗᵢ[ℂ]
        ValueState (GridLattice n k) (Fin A.B → Bool) A.W)
      (ψ : ValueState (GridLattice n k) (Fin A.B → Bool) A.W) :
      liftUnitary V (embedState ψ) = embedState (V ψ) := by
    ext ⟨y, a, ⟨x, z⟩⟩
    have hp : projState (embedState ψ) = ψ := by ext ⟨x', a', z'⟩; simp [projState, embedState]
    by_cases hy : y = y₀
    · simp [liftUnitary, embedState, hy, hp]
    · simp [liftUnitary, embedState, hy]
  -- Involutive query-register swap `y₀ ↔ clampGrid x`:
  let loadedSwap : Equiv.Perm (GridLattice n' k' × (Fin A.B → Bool) × W') :=
    { toFun := fun ⟨y, a, ⟨x, z⟩⟩ ↦
        let y' := if y = y₀ then clampGrid hn' hk x else if y = clampGrid hn' hk x then y₀ else y
        (y', a, (x, z))
      invFun := fun ⟨y, a, ⟨x, z⟩⟩ ↦
        let y' := if y = y₀ then clampGrid hn' hk x else if y = clampGrid hn' hk x then y₀ else y
        (y', a, (x, z))
      left_inv := fun ⟨y, a, ⟨x, z⟩⟩ ↦ by
        dsimp only
        set cx := clampGrid hn' hk x
        by_cases h1 : y = y₀
        · subst h1; simp
        · by_cases h2 : y = cx
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨y, a, ⟨x, z⟩⟩ ↦ by
        dsimp only
        set cx := clampGrid hn' hk x
        by_cases h1 : y = y₀
        · subst h1; simp
        · by_cases h2 : y = cx
          · subst h2; simp [h1]
          · simp [h1, h2] }
  let swapIso : ValueState (GridLattice n' k') (Fin A.B → Bool) W' ≃ₗᵢ[ℂ]
      ValueState (GridLattice n' k') (Fin A.B → Bool) W' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ loadedSwap
  have hswap_invol (Φ : ValueState (GridLattice n' k') (Fin A.B → Bool) W') :
      swapIso (swapIso Φ) = Φ := by
    ext q
    simp only [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply]
    change Φ.ofLp (loadedSwap.symm (loadedSwap q)) = Φ.ofLp q
    rw [loadedSwap.symm_apply_apply]
  let U' (t : ℕ) : ValueState (GridLattice n' k') (Fin A.B → Bool) W' ≃ₗᵢ[ℂ]
      ValueState (GridLattice n' k') (Fin A.B → Bool) W' :=
    if t = 0 then
      if 0 < T then (liftUnitary (A.U 0)).trans swapIso else liftUnitary (A.U 0)
    else if t < T then
      (swapIso.trans (liftUnitary (A.U t))).trans swapIso
    else if t = T then
      swapIso.trans (liftUnitary (A.U T))
    else
      LinearIsometryEquiv.refl ℂ _
  let A' : XorQuantumAlgorithm (GridLattice n' k') (GridLattice n' k') (GridLattice n' k') :=
    { B := A.B
      W := W'
      instFintypeW := inferInstance
      instDecidableEqW := inferInstance
      enc := enc'
      enc_injective := henc'_inj
      U := U'
      ψ₀ := embedState A.ψ₀
      norm_ψ₀ := (hnorm_embed A.ψ₀).trans A.norm_ψ₀
      out := fun ⟨_, a, ⟨x, z⟩⟩ ↦ clampGrid hn' hk (A.out (x, a, z)) }
  refine quantumQueryComplexityRel_le_of_algorithm A' fun f ↦ ?_
  let fExt : GridLattice n k → GridLattice n k :=
    embedGrid hn' hn ∘ f.1 ∘ clampGrid hn' hk
  have hfExt_mono : fExt ∈ MonotoneGridFns n k :=
    (embedGrid_mono hn' hn).comp (f.2.comp (clampGrid_mono hn' hk))
  have horacle_sim (ψ : ValueState (GridLattice n k) (Fin A.B → Bool) A.W) :
      swapIso (valueOracle (xorOracleStep enc') f.1 (swapIso (embedState ψ))) =
        embedState (valueOracle (xorOracleStep A.enc) fExt ψ) := by
    ext ⟨y, a, ⟨x, z⟩⟩
    let y' := if y = y₀ then clampGrid hn' hk x else if y = clampGrid hn' hk x then y₀ else y
    have hsw1 : (swapIso (valueOracle (xorOracleStep enc') f.1 (swapIso (embedState ψ)))).ofLp
        (y, a, (x, z)) =
        (valueOracle (xorOracleStep enc') f.1 (swapIso (embedState ψ))).ofLp (y', a, (x, z)) := rfl
    rw [hsw1, valueOracle_xorOracleStep_apply]
    let y'' := if y' = y₀ then clampGrid hn' hk x else if y' = clampGrid hn' hk x then y₀ else y'
    have hsw2 : (swapIso (embedState ψ)).ofLp (y', xorPerm (enc' (f.1 y')) a, (x, z)) =
        (if y'' = y₀ then ψ.ofLp (x, xorPerm (enc' (f.1 y')) a, z) else 0) := rfl
    rw [hsw2]
    have hrhs : (embedState (valueOracle (xorOracleStep A.enc) fExt ψ)).ofLp (y, a, (x, z)) =
        (if y = y₀ then ψ.ofLp (x, xorPerm (A.enc (fExt x)) a, z) else 0) := by
      change (if y = y₀ then (valueOracle (xorOracleStep A.enc) fExt ψ).ofLp (x, a, z) else 0) = _
      rw [valueOracle_xorOracleStep_apply]
    rw [hrhs]
    have hy'' : y'' = y := congrArg Prod.fst (loadedSwap.left_inv (y, a, (x, z)))
    rw [hy'']
    by_cases hy : y = y₀
    · have hy'_eq : y' = clampGrid hn' hk x := by dsimp only [y']; exact ite_eq_left hy
      rw [ite_eq_left hy, ite_eq_left hy, hy'_eq]; rfl
    · rw [ite_eq_right hy, ite_eq_right hy]
  have hrun_eq : ∀ t : ℕ, t ≤ T →
      A'.finalState f.1 t =
        if t < T then
          swapIso (embedState (A.finalState fExt t))
        else
          embedState (A.finalState fExt T) := by
    intro t ht
    induction t with
    | zero =>
      by_cases hT0 : 0 < T
      · simp [XorQuantumAlgorithm.finalState_eq_runValue, runValue, A', U', hT0, hlift_embed]
      · have hTz : T = 0 := by omega
        rw [ite_eq_right hT0, hTz]
        simp [XorQuantumAlgorithm.finalState_eq_runValue, runValue, A', U', hTz, hlift_embed]
    | succ t ih =>
      have ht_lt : t < T := by omega
      have ih' := ih ht_lt.le
      simp only [ht_lt, ↓reduceIte] at ih'
      change U' (t + 1) (valueOracle (xorOracleStep enc') f.1 (A'.finalState f.1 t)) = _
      rw [ih']
      have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      by_cases ht1 : t + 1 < T
      · have hU : U' (t + 1) = (swapIso.trans (liftUnitary (A.U (t + 1)))).trans swapIso := by
          dsimp only [U']; rw [ite_eq_right hne0, ite_eq_left ht1]
        rw [hU]
        simp only [ht1, ↓reduceIte, LinearIsometryEquiv.trans_apply, horacle_sim, hlift_embed]
        rfl
      · have ht_eq : t + 1 = T := by omega
        have hU : U' (t + 1) = swapIso.trans (liftUnitary (A.U T)) := by
          dsimp only [U']; rw [ite_eq_right hne0, ite_eq_right ht1, ite_eq_left ht_eq]
        rw [hU]
        simp only [ht1, ↓reduceIte, LinearIsometryEquiv.trans_apply, horacle_sim, hlift_embed]
        rw [← ht_eq]
        rfl
  have hfinal := hrun_eq T le_rfl
  simp only [lt_irrefl, ↓reduceIte] at hfinal
  have hfp_imp (x : GridLattice n k) (hfp : IsTarskiFixedPoint fExt x) :
      IsTarskiFixedPoint f.1 (clampGrid hn' hk x) := by
    rw [isTarskiFixedPoint_iff] at hfp ⊢
    have h1 := congrArg (clampGrid hn' hk) hfp
    dsimp only [fExt, Function.comp_apply] at h1
    rwa [clampGrid_embedGrid] at h1
  have hprob_le : A.successProb fExt T (IsTarskiFixedPoint fExt) ≤
      A'.successProb f.1 T (IsTarskiFixedPoint f.1) := by
    rw [XorQuantumAlgorithm.successProb_eq_measureProb,
      XorQuantumAlgorithm.successProb_eq_measureProb, hfinal, measureProb, measureProb]
    let embQ : (GridLattice n k × (Fin A.B → Bool) × A.W) ↪
        (GridLattice n' k' × (Fin A.B → Bool) × W') :=
      { toFun := fun ⟨x, a, z⟩ ↦ (y₀, a, (x, z))
        inj' := fun ⟨x₁, a₁, z₁⟩ ⟨x₂, a₂, z₂⟩ h ↦ by
          injection h with _ h2
          injection h2 with ha hxz
          injection hxz with hx hz
          subst ha hx hz; rfl }
    have hmap_sub : (univ.filter fun q ↦ IsTarskiFixedPoint fExt (A.out q)).map embQ ⊆
        univ.filter fun q' ↦ IsTarskiFixedPoint f.1 (A'.out q') := by
      intro q' hq'
      rw [mem_map] at hq'
      rcases hq' with ⟨⟨x, a, z⟩, hmem, rfl⟩
      rw [mem_filter] at hmem ⊢
      exact ⟨mem_univ _, hfp_imp _ hmem.2⟩
    calc
      ∑ q ∈ univ.filter (fun q ↦ IsTarskiFixedPoint fExt (A.out q)),
          ‖(A.finalState fExt T).ofLp q‖ ^ 2
        = ∑ q ∈ univ.filter (fun q ↦ IsTarskiFixedPoint fExt (A.out q)),
            ‖(embedState (A.finalState fExt T)).ofLp (embQ q)‖ ^ 2 := by
              refine sum_congr rfl fun ⟨x, a, z⟩ _ ↦ ?_
              change ‖(A.finalState fExt T).ofLp (x, a, z)‖ ^ 2 =
                ‖if y₀ = y₀ then (A.finalState fExt T).ofLp (x, a, z) else 0‖ ^ 2
              rw [ite_eq_left rfl]
      _ = ∑ q' ∈ (univ.filter (fun q ↦ IsTarskiFixedPoint fExt (A.out q))).map embQ,
            ‖(embedState (A.finalState fExt T)).ofLp q'‖ ^ 2 :=
              (sum_map (univ.filter fun q ↦ IsTarskiFixedPoint fExt (A.out q)) embQ
                (fun q' ↦ ‖(embedState (A.finalState fExt T)).ofLp q'‖ ^ 2)).symm
      _ ≤ ∑ q' ∈ univ.filter (fun q' ↦ IsTarskiFixedPoint f.1 (A'.out q')),
            ‖(embedState (A.finalState fExt T)).ofLp q'‖ ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hmap_sub (fun _ _ _ ↦ sq_nonneg _)
  exact (hA ⟨fExt, hfExt_mono⟩).trans hprob_le

/-! ### 2. Small-Grid Lower Bound `1 ≤ tarskiQuantumQueryComplexity 2 1` -/

/-- Even on the `2`-point `1`-dimensional grid `GridLattice 2 1`, finding a Tarski fixed point with
probability at least `2 / 3` requires at least `1` query: a `0`-query algorithm has an
input-independent output distribution that cannot simultaneously place probability `≥ 2 / 3` on `0`
(unique fixed point of constant `0`) and `≥ 2 / 3` on `1` (unique fixed point of constant `1`). -/
theorem one_le_tarskiQuantumQueryComplexity_two_one :
    1 ≤ tarskiQuantumQueryComplexity 2 1 := by
  classical
  by_contra hlt
  have h0 : tarskiQuantumQueryComplexity 2 1 = 0 := by omega
  have : Nonempty (GridLattice 2 1) := ⟨fun _ ↦ 0⟩
  obtain ⟨A, hA⟩ := exists_optimal_xorAlgorithm_rel (MonotoneGridFns 2 1)
    (fun f x ↦ IsTarskiFixedPoint f.1 x)
    (fun f ↦ exists_tarskiFixedPoint (by norm_num) f.2) (ε := (1 / 3 : ℝ)) (by norm_num)
  rw [tarskiQuantumQueryComplexity_eq_rel] at h0
  rw [h0] at hA
  let p0 : GridLattice 2 1 := fun _ ↦ 0
  let p1 : GridLattice 2 1 := fun _ ↦ 1
  have hp01_ne : p0 ≠ p1 := fun h ↦ by simpa [p0, p1] using congrFun h 0
  let f0 : MonotoneGridFns 2 1 := ⟨fun _ ↦ p0, fun _ _ _ _ ↦ le_rfl⟩
  let f1 : MonotoneGridFns 2 1 := ⟨fun _ ↦ p1, fun _ _ _ _ ↦ le_rfl⟩
  have hprob0 := hA f0
  have hprob1 := hA f1
  rw [XorQuantumAlgorithm.successProb_eq_measureProb,
    XorQuantumAlgorithm.finalState_eq_runValue] at hprob0 hprob1
  dsimp only [runValue] at hprob0 hprob1
  set ψ := (A.U 0).toLinearIsometry A.ψ₀
  have hnorm_ψ : ‖ψ‖ = 1 := ((A.U 0).toLinearIsometry.norm_map A.ψ₀).trans A.norm_ψ₀
  have hfilt0 : (univ.filter fun q ↦ IsTarskiFixedPoint f0.1 (A.out q)) =
      (univ.filter fun q ↦ A.out q = p0) := by
    ext q; simp [isTarskiFixedPoint_iff, f0, eq_comm]
  have hfilt1 : (univ.filter fun q ↦ IsTarskiFixedPoint f1.1 (A.out q)) =
      (univ.filter fun q ↦ A.out q = p1) := by
    ext q; simp [isTarskiFixedPoint_iff, f1, eq_comm]
  rw [hfilt0, measureProb] at hprob0
  rw [hfilt1, measureProb] at hprob1
  have hdisj : Disjoint (univ.filter fun q ↦ A.out q = p0)
      (univ.filter fun q ↦ A.out q = p1) := by
    rw [disjoint_filter]
    intro q _ hq0 hq1
    exact hp01_ne (hq0.symm.trans hq1)
  have hsum_le : (∑ q ∈ univ.filter (fun q ↦ A.out q = p0), ‖ψ.ofLp q‖ ^ 2) +
      (∑ q ∈ univ.filter (fun q ↦ A.out q = p1), ‖ψ.ofLp q‖ ^ 2) ≤ 1 := by
    rw [← sum_union hdisj]
    have h1 : ∑ q ∈ (univ.filter fun q ↦ A.out q = p0) ∪ (univ.filter fun q ↦ A.out q = p1),
        ‖ψ.ofLp q‖ ^ 2 ≤ ∑ q : GridLattice 2 1 × (Fin A.B → Bool) × A.W, ‖ψ.ofLp q‖ ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h2 : ∑ q : GridLattice 2 1 × (Fin A.B → Bool) × A.W, ‖ψ.ofLp q‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hnorm_ψ, one_pow]
    linarith
  linarith

/-! ### 3. Theorem 1 and Corollaries 1–2 (`§1.2`, `§4.3`) -/

private theorem exists_grid_param_of_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    ∃ a : ℕ, 2 ≤ a ∧ tarskiGridSize a ≤ n ∧ n < tarskiGridSize (a + 1) := by
  let P (m : ℕ) : Prop := n < tarskiGridSize m
  have hex : ∃ m : ℕ, P m := ⟨n + 2, by
    dsimp only [P]
    rw [tarskiGridSize_eq]
    have h1 : n + 1 ≤ (n + 2) ^ 2 + (n + 2) - 1 := by
      have : 4 ≤ (n + 2) ^ 2 := by nlinarith
      omega
    have h2 : n < (n + 2) * (n + 1) := by nlinarith
    exact h2.trans_le (Nat.mul_le_mul_left (n + 2) h1)⟩
  classical
  let m := Nat.find hex
  have hm_lt : n < tarskiGridSize m := Nat.find_spec hex
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hle2 : m ≤ 2 := by omega
    have h0 : tarskiGridSize 0 = 0 := by simp [tarskiGridSize_eq]
    have h1 : tarskiGridSize 1 = 1 := by simp [tarskiGridSize_eq]
    have h2 : tarskiGridSize 2 = 10 := by simp [tarskiGridSize_eq]
    interval_cases m <;> omega
  refine ⟨m - 1, by omega, ?_, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hm_lt⟩
  by_contra hgt
  exact Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one) (not_le.mp hgt)

/-- **Theorem 1** (`thm:intro_main`, `main.tex:64-66`, `main.tex:633-648`, explicit universal
bound): for all `n ≥ 2`,
`(Real.log n) ^ 2 / (145152 * π ^ 2) ≤ tarskiQuantumQueryComplexity n 2`. -/
theorem tarski_2d_quantum_query_lower_bound_explicit {n : ℕ} (hn : 2 ≤ n) :
    (Real.log (n : ℝ)) ^ 2 / (145152 * Real.pi ^ 2) ≤
      (tarskiQuantumQueryComplexity n 2 : ℝ) := by
  by_cases hn10 : 10 ≤ n
  · obtain ⟨a, ha2, hle_n, hlt_succ⟩ := exists_grid_param_of_ge_ten hn10
    -- Bound `n < tarskiGridSize (a + 1) ≤ a ^ 6` for `a ≥ 2`:
    have ha6 : tarskiGridSize (a + 1) ≤ a ^ 6 := by
      rw [tarskiGridSize_eq, sq]
      have hsub : (a + 1) * (a + 1) + (a + 1) - 1 = a * a + 3 * a + 1 := by
        have : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by ring
        omega
      rw [hsub]
      have ha2_ge : 4 ≤ a ^ 2 := by nlinarith
      have ha3_ge : 8 ≤ a ^ 3 := by nlinarith
      nlinarith
    have hn_le_a6 : (n : ℝ) ≤ (a : ℝ) ^ 6 := by
      exact_mod_cast (hlt_succ.le.trans ha6)
    have hlog_le : Real.log (n : ℝ) ≤ 6 * Real.log (a : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < n) hn_le_a6
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hlog_sq_le : (Real.log (n : ℝ)) ^ 2 ≤ 36 * (Real.log (a : ℝ)) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_le 2
      linarith
    have hlog_a_le : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
    have hlog_a_nn : 0 ≤ Real.log (a : ℝ) := Real.log_natCast_nonneg a
    have hnos := nos_lower_bound_explicit (a + 1) a
    have hred := tarski_nos_reduction ha2
    have hgs_pos : 1 ≤ tarskiGridSize a := pos_tarskiGridSize (by omega)
    have hsa_q := tarski_spectral_adversary_lower_bound hgs_pos (k := 2) (by norm_num)
    have hmono : (tarskiQuantumQueryComplexity (tarskiGridSize a) 2 : ℝ) ≤
        (tarskiQuantumQueryComplexity n 2 : ℝ) := by
      exact_mod_cast tarski_complexity_monotone hle_n (le_refl 2)
    have hpi_pos : 0 < Real.pi ^ 2 := by positivity
    calc
      (Real.log (n : ℝ)) ^ 2 / (145152 * Real.pi ^ 2)
          ≤ (36 * (Real.log (a : ℝ)) ^ 2) / (145152 * Real.pi ^ 2) :=
            div_le_div_of_nonneg_right hlog_sq_le (by positivity)
      _ = ((Real.log (a : ℝ) * Real.log (a : ℝ)) / (16 * Real.pi ^ 2)) / 252 := by ring
      _ ≤ ((Real.log ((a + 1 : ℕ) : ℝ) * Real.log (a : ℝ)) / (16 * Real.pi ^ 2)) / 252 := by
            refine div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlog_a_le hlog_a_nn) (by positivity))
              (by norm_num)
      _ ≤ spectralAdversary (NOSDomain (a + 1) a) (nestedOrderedSearch (a + 1) a) / 252 :=
            div_le_div_of_nonneg_right hnos (by norm_num)
      _ = (spectralAdversary (NOSDomain (a + 1) a) (nestedOrderedSearch (a + 1) a) / 7) / 36 := by
            ring
      _ ≤ tarskiSpectralAdversary (tarskiGridSize a) 2 / 36 :=
            div_le_div_of_nonneg_right hred (by norm_num)
      _ ≤ (tarskiQuantumQueryComplexity (tarskiGridSize a) 2 : ℝ) := hsa_q
      _ ≤ (tarskiQuantumQueryComplexity n 2 : ℝ) := hmono
  · -- Small-grid regime `2 ≤ n < 10`: `1 ≤ Q(n, 2)` while `(log n)^2 < 9 < 145152 * π^2`
    have hn_lt10 : n ≤ 9 := by omega
    have hQ_ge1 : (1 : ℝ) ≤ (tarskiQuantumQueryComplexity n 2 : ℝ) := by
      exact_mod_cast one_le_tarskiQuantumQueryComplexity_two_one.trans
        (tarski_complexity_monotone hn (by norm_num))
    have hlog_lt3 : Real.log (n : ℝ) < 3 := by
      have hexp3 : (n : ℝ) < Real.exp 3 := by
        have hhalf : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
          have := Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)
          linarith
        have hsq1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; ring_nf
        have hcube1 : Real.exp 1 * Real.exp 1 * Real.exp 1 = Real.exp 3 := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        have he1 : (9 / 4 : ℝ) < Real.exp 1 := by nlinarith
        have he2 : (81 / 16 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
        have he3 : (729 / 64 : ℝ) < Real.exp 3 := by nlinarith
        have hn9 : (n : ℝ) ≤ 9 := Nat.cast_le.mpr hn_lt10
        linarith
      rw [← Real.log_exp 3]
      exact Real.log_lt_log (by positivity) hexp3
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hfrac_le1 : (Real.log (n : ℝ)) ^ 2 / (145152 * Real.pi ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    exact hfrac_le1.trans hQ_ge1

/-- **Theorem 1** (`thm:intro_main`, `main.tex:64-66`, asymptotic `Ω((log n)^2)` form):
the bounded-error quantum query complexity of `TARSKI(n, 2)` is `Ω((log n)^2)`. -/
theorem tarski_2d_quantum_query_lower_bound :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 2 ≤ n →
      c * (Real.log (n : ℝ)) ^ 2 ≤ (tarskiQuantumQueryComplexity n 2 : ℝ) :=
  ⟨1 / (145152 * Real.pi ^ 2), by positivity, fun _ hn ↦ by
    simpa [div_eq_inv_mul] using tarski_2d_quantum_query_lower_bound_explicit hn⟩

/-- **Corollary 1** (`cor:k-geq-2-tarski-lower-bound`, `main.tex:70-72`, explicit universal bound):
for all `k ≥ 2` and `n ≥ 2`,
`(Real.log n) ^ 2 / (145152 * π ^ 2) ≤ tarskiQuantumQueryComplexity n k`. -/
theorem tarski_kd_quantum_query_lower_bound_explicit {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (Real.log (n : ℝ)) ^ 2 / (145152 * Real.pi ^ 2) ≤
      (tarskiQuantumQueryComplexity n k : ℝ) :=
  (tarski_2d_quantum_query_lower_bound_explicit hn).trans
    (by exact_mod_cast tarski_complexity_monotone (le_refl n) hk)

/-- **Corollary 1** (`cor:k-geq-2-tarski-lower-bound`, `main.tex:70-72`, asymptotic `Ω((log n)^2)`
form): the bounded-error quantum query complexity of `TARSKI(n, k)` is `Ω((log n)^2)` for all
`k ≥ 2`. -/
theorem tarski_kd_quantum_query_lower_bound :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 2 ≤ n →
      c * (Real.log (n : ℝ)) ^ 2 ≤ (tarskiQuantumQueryComplexity n k : ℝ) :=
  ⟨1 / (145152 * Real.pi ^ 2), by positivity, fun _ hk _ hn ↦ by
    simpa [div_eq_inv_mul] using tarski_kd_quantum_query_lower_bound_explicit hn hk⟩

/-- **Corollary 2** (`main.tex:76-78`): for `k ∈ {2, 3}`, the bounded-error quantum query
complexity of `TARSKI(n, k)` is `Θ((log n)^2)` under standard Lean axioms. -/
theorem tarski_2d_3d_quantum_query_theta :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k ∈ ({2, 3} : Set ℕ), ∀ n : ℕ, 2 ≤ n →
      c₁ * (Real.log (n : ℝ)) ^ 2 ≤ (tarskiQuantumQueryComplexity n k : ℝ) ∧
        (tarskiQuantumQueryComplexity n k : ℝ) ≤ c₂ * (Real.log (n : ℝ)) ^ 2 := by
  refine ⟨1 / (145152 * Real.pi ^ 2), by positivity, 900, by norm_num, fun k hk n hn ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  · refine ⟨by simpa [div_eq_inv_mul] using tarski_2d_quantum_query_lower_bound_explicit hn, ?_⟩
    have h23 : (tarskiQuantumQueryComplexity n 2 : ℝ) ≤
        (tarskiQuantumQueryComplexity n 3 : ℝ) := by
      exact_mod_cast tarski_complexity_monotone (le_refl n) (by norm_num)
    have h3 : (tarskiQuantumQueryComplexity n 3 : ℝ) ≤
        ((14 * (Nat.log 2 n + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast tarski_3d_quantum_query_upper_bound_nat hn
    exact (h23.trans h3).trans (fourteen_mul_natLog_add_three_sq_le hn)
  · refine ⟨by simpa [div_eq_inv_mul] using
        tarski_kd_quantum_query_lower_bound_explicit hn (by norm_num), ?_⟩
    have h3 : (tarskiQuantumQueryComplexity n 3 : ℝ) ≤
        ((14 * (Nat.log 2 n + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast tarski_3d_quantum_query_upper_bound_nat hn
    exact h3.trans (fourteen_mul_natLog_add_three_sq_le hn)

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness for `n = 2` (`tarskiGridSize 2 = 10`, a `10 × 10`
2D grid with `|tarskiHardInstances| = 3 * 2^3 = 24` distinct unique-fixed-point herringbone
instances) and `NOS_{3, 2}`, confirming that all domain, spine, hard-instance, spectral-adversary,
and quantum query complexity carriers are non-degenerately inhabited. -/
theorem nondegenerate_tarski_witnesses :
    tarskiGridSize 2 = 10 ∧
      ∃ f₁ ∈ tarskiHardInstances 2 (by norm_num : 2 ≤ 2),
      ∃ f₂ ∈ tarskiHardInstances 2 (by norm_num : 2 ≤ 2),
        f₁ ≠ f₂ ∧
        f₁ ∈ UniqueTarskiDomain (tarskiGridSize 2) 2 ∧
        f₂ ∈ UniqueTarskiDomain (tarskiGridSize 2) 2 ∧
        0 < spectralAdversary (NOSDomain 3 2) (nestedOrderedSearch 3 2) ∧
        0 < tarskiSpectralAdversary 10 2 ∧
        1 ≤ tarskiQuantumQueryComplexity 10 2 := by
  have hgs : tarskiGridSize 2 = 10 := by simp [tarskiGridSize_eq]
  have hn2 : 2 ≤ 2 := le_rfl
  let C₀ : Fin 3 → Fin 2 := fun _ ↦ 0
  let f₁ := tarskiHardFn hn2 0 C₀
  let f₂ := tarskiHardFn hn2 1 C₀
  have hne : f₁ ≠ f₂ := fun h ↦ by
    have hinj := @tarskiHardFn_injective 2 hn2 (0, C₀) (1, C₀) h
    have : (0 : Fin 3) = 1 := congrArg Prod.fst hinj
    cases this
  have hnos_pos : 0 < spectralAdversary (NOSDomain 3 2) (nestedOrderedSearch 3 2) := by
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    exact lt_of_lt_of_le (by positivity) (nos_lower_bound_explicit 3 2)
  have htarski_sa_pos : 0 < tarskiSpectralAdversary 10 2 := by
    rw [← hgs]
    exact lt_of_lt_of_le (div_pos hnos_pos (by norm_num)) (tarski_nos_reduction hn2)
  have hQ_ge1 : 1 ≤ tarskiQuantumQueryComplexity 10 2 :=
    one_le_tarskiQuantumQueryComplexity_two_one.trans
      (tarski_complexity_monotone (by norm_num) (by norm_num))
  exact ⟨hgs, f₁, ⟨0, C₀, rfl⟩, f₂, ⟨1, C₀, rfl⟩, hne,
    tarskiHardFn_mem_uniqueTarskiDomain hn2 0 C₀,
    tarskiHardFn_mem_uniqueTarskiDomain hn2 1 C₀,
    hnos_pos, htarski_sa_pos, hQ_ge1⟩

end Papers.arxiv_2604_08223
