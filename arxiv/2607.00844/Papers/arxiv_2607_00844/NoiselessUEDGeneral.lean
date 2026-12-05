module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.MatrixTools

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2607_00844.NoiselessUEDOpen
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Noiseless Universal Experiment Design on Arbitrary Prior Knowledge (`arXiv:2607.00844v1`)

This module formalizes Subsection 3.2 (`UED.tex:233-438`) and Appendix D–E (`appendix.tex:187-224`):

- **Arbitrary-prior-knowledge data informativity (`prop:data_best`, `eq:rank_data_gen`,
  `cor:inf_noise-free_general`)**: characterization via `[Ahat - A  Bhat - B] [H_1(x); H_1(u)] ≠ 0`
  and the difference-set sufficient condition `(F, G) ∈ Σ_pk - Σ_pk`.
- **Generalized matrix universality condition (`th:GM_noiseless_generalized`,
  `eq:th:GM_noiseless_generalized-1`)**: sufficiency of
  `[F  G] M_{A,B}^{(k)} D_A^{(k)} H_{k+1}(u) ≠ 0` for all `(A, B) ∈ Σ_pk ⊆ Σ^{(k)}` and nonzero
  `(F, G) ∈ Σ_pk - Σ_pk`, together with the minimum sample-length bound `k + 1 ≤ T`.
- **Non-open uncontrollable counterexample (`ex:3`, `rem:uncont`)**: `3 × 3`, single-input system
  class `Σ_pk ⊆ Σ^{(2)}` consisting entirely of uncontrollable systems that nevertheless admits a
  universal input of length `T = k + 1 = 3` (and is therefore non-open).
- **Controllable specialization and generalized fundamental lemma
  (`cor:GM_noiseless_generalized_prime`, `eq:cor:GM_noiseless_generalized-1`,
  `cor:Willems_generalized`)**: full-row-rank sufficient condition and sufficiency of persistency
  of excitation of order `k + 1` on `Σ_pk ⊆ Σ_cont ∩ Σ^{(k)}`.

## Main declarations

- `Papers.«arxiv-2607.00844».isInformativeFor_zero_iff_forall_sub_mul_dataMatrix_ne_zero`
- `Papers.«arxiv-2607.00844».isInformativeFor_zero_of_forall_sub_mem_mul_dataMatrix_ne_zero`
- `Papers.«arxiv-2607.00844».isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero`
- `Papers.«arxiv-2607.00844».length_ge_of_sub_mul_MAB_DA_hankelH_ne_zero`
- `Papers.«arxiv-2607.00844».matEx3A`, `Papers.«arxiv-2607.00844».matEx3B`,
  `Papers.«arxiv-2607.00844».sigmaPkEx3`, `Papers.«arxiv-2607.00844».uEx3`,
  `Papers.«arxiv-2607.00844».isUniversalInput_uEx3`,
  `Papers.«arxiv-2607.00844».enablesUniversalDesign_sigmaPkEx3_and_uncontrollable`
- `Papers.«arxiv-2607.00844».isUniversalInput_of_rank_MAB_DA_hankelH_k`,
  `Papers.«arxiv-2607.00844».controllablePairs_of_rank_MAB_DA_hankelH_k`
- `Papers.«arxiv-2607.00844».isUniversalInput_of_isPE_of_minPolyDegLe`

## Source correspondence

- `UED.tex:238-251`, `appendix.tex:187-207` (`\label{prop:data_best}`, `\label{eq:rank_data_gen}`):
  `isInformativeFor_zero_iff_forall_sub_mul_dataMatrix_ne_zero`.
- `UED.tex:256-264` (`\label{cor:inf_noise-free_general}`):
  `isInformativeFor_zero_of_forall_sub_mem_mul_dataMatrix_ne_zero`.
- `UED.tex:350-364`, `appendix.tex:210-224` (`\label{th:GM_noiseless_generalized}`,
  `\label{eq:th:GM_noiseless_generalized-1}`):
  `isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero`,
  `length_ge_of_sub_mul_MAB_DA_hankelH_ne_zero`.
- `UED.tex:366-395` (`\label{ex:3}`, `\label{rem:uncont}`): `matEx3A`, `matEx3B`, `sigmaPkEx3`,
  `uEx3`, `sigmaPkEx3_nonempty`, `sigmaPkEx3_subset_minPolyDegLe`, `annihilatingCoeffs_matEx3A_two`,
  `mul_MAB_DA_matEx3_eq`, `mul_MAB_DA_hankelH_uEx3_eq`, `isUniversalInput_uEx3`,
  `enablesUniversalDesign_sigmaPkEx3_and_uncontrollable`.
- `UED.tex:401-409` (`\label{cor:GM_noiseless_generalized_prime}`,
  `\label{eq:cor:GM_noiseless_generalized-1}`): `isUniversalInput_of_rank_MAB_DA_hankelH_k`,
  `controllablePairs_of_rank_MAB_DA_hankelH_k`.
- `UED.tex:413-416` (`\label{cor:Willems_generalized}`):
  `isUniversalInput_of_isPE_of_minPolyDegLe`.

## Formalization notes

None (redundant `(A_true, B_true)` trajectory assumptions in `prop:data_best` /
`cor:inf_noise-free_general`, redundant `1 ≤ k ≤ n` bounds in `th:GM_noiseless_generalized` /
`cor:GM_noiseless_generalized_prime` / `cor:Willems_generalized`, and redundant `Σ_pk ⊆ Σ_cont`
in `cor:GM_noiseless_generalized_prime` are omitted, with controllability from the rank condition
proved separately in `controllablePairs_of_rank_MAB_DA_hankelH_k`).
-/

public section

open scoped ENNReal Matrix Pointwise

namespace Papers.arxiv_2607_00844

/-! ### 1. Arbitrary-Prior-Knowledge Informativity and Generalized Matrix Condition -/

section ArbitraryPriorKnowledge

/-- **Noiseless informativity for arbitrary prior knowledge (`prop:data_best`, `eq:rank_data_gen`,
`UED.tex:238-251`, `appendix.tex:187-207`)**: given `(Ahat, Bhat) ∈ Σ_D ∩ Σ_pk`, the data `(u, x)`
are `Σ_pk`-informative for identification iff `[Ahat - A  Bhat - B] [H_1(x); H_1(u)] ≠ 0` for all
`(A, B) ∈ Σ_pk \ {(Ahat, Bhat)}`. -/
theorem isInformativeFor_zero_iff_forall_sub_mul_dataMatrix_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    {pHat : Matrix n n ℝ × Matrix n m ℝ}
    (hpHat : pHat ∈ consistentSystems 0 T u x ∩ SigmaPk) :
    IsInformativeFor SigmaPk 0 0 T u x ↔
      ∀ p ∈ SigmaPk, p ≠ pHat →
        Matrix.fromCols (pHat.1 - p.1) (pHat.2 - p.2) * dataMatrix u x ≠ 0 := by
  have hHatEq : hankel1 (stateSuffix x) = Matrix.fromCols pHat.1 pHat.2 * dataMatrix u x :=
    consistentSystems_zero_iff.mp hpHat.1
  have hmem_iff : ∀ p : Matrix n n ℝ × Matrix n m ℝ,
      p ∈ consistentSystems 0 T u x ↔
        Matrix.fromCols (pHat.1 - p.1) (pHat.2 - p.2) * dataMatrix u x = 0 := by
    intro p
    rw [consistentSystems_zero_iff, hHatEq]
    have hfc : Matrix.fromCols (pHat.1 - p.1) (pHat.2 - p.2) =
        Matrix.fromCols pHat.1 pHat.2 - Matrix.fromCols p.1 p.2 := by
      ext i (j | j) <;> simp
    rw [hfc, Matrix.sub_mul, sub_eq_zero, eq_comm]
  rw [isInformativeFor_zero_iff]
  constructor
  · intro hsub p hp hpne hmul
    exact hpne (hsub ⟨(hmem_iff p).mpr hmul, hp⟩ hpHat)
  · intro hne p₁ hp₁ p₂ hp₂
    have heq₁ : p₁ = pHat := by
      by_contra h1
      exact hne p₁ hp₁.2 h1 ((hmem_iff p₁).mp hp₁.1)
    have heq₂ : p₂ = pHat := by
      by_contra h2
      exact hne p₂ hp₂.2 h2 ((hmem_iff p₂).mp hp₂.1)
    exact heq₁.trans heq₂.symm

/-- **Difference-set sufficient condition for noiseless informativity (`cor:inf_noise-free_general`,
`UED.tex:256-264`)**: `(u, x)` is `Σ_pk`-informative for identification if
`[F  G] [H_1(x); H_1(u)] ≠ 0` for all nonzero `(F, G) ∈ Σ_pk - Σ_pk`. -/
theorem isInformativeFor_zero_of_forall_sub_mem_mul_dataMatrix_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {T : ℕ}
    {u : Fin T → m → ℝ} {x : Fin (T + 1) → n → ℝ}
    (hne : ∀ q ∈ SigmaPk - SigmaPk, q ≠ 0 →
      Matrix.fromCols q.1 q.2 * dataMatrix u x ≠ 0) :
    IsInformativeFor SigmaPk 0 0 T u x := by
  by_cases hne_inter : (consistentSystems 0 T u x ∩ SigmaPk).Nonempty
  · obtain ⟨pHat, hpHat⟩ := hne_inter
    refine (isInformativeFor_zero_iff_forall_sub_mul_dataMatrix_ne_zero hpHat).mpr
      fun p hp hpne ↦ ?_
    exact hne (pHat - p) (Set.sub_mem_sub hpHat.2 hp) (sub_ne_zero.mpr hpne.symm)
  · rw [isInformativeFor_zero_iff, Set.not_nonempty_iff_eq_empty.mp hne_inter]
    exact Set.subsingleton_empty

private lemma hankel1_linear_output_eq {n m p : Type*} [Fintype n] [Fintype m] {T : ℕ}
    (u : Fin T → m → ℝ) (x : Fin (T + 1) → n → ℝ) (F : Matrix p n ℝ) (G : Matrix p m ℝ) :
    hankel1 (fun t ↦ F *ᵥ x t.castSucc + G *ᵥ u t) =
      Matrix.fromCols F G * dataMatrix u x := by
  ext r t
  rw [hankel1_apply, Pi.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, dataMatrix_def]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, hankel1_apply, statePrefix_apply, Matrix.mulVec, dotProduct]

/-- **Generalized matrix criterion for arbitrary prior knowledge (`th:GM_noiseless_generalized`,
`eq:th:GM_noiseless_generalized-1`, `UED.tex:350-360`, `appendix.tex:210-224`)**: if
`Σ_pk ⊆ Σ^{(k)}` and `[F  G] M_{A,B}^{(k)} D_A^{(k)} H_{k+1}(u) ≠ 0` for all nonzero
`(F, G) ∈ Σ_pk - Σ_pk` and all `(A, B) ∈ Σ_pk`, then `u` is `Σ_pk`-universal for
identification. -/
theorem isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {k T : ℕ}
    (hMin : SigmaPk ⊆ minPolyDegLe n m k) {u : Fin T → m → ℝ}
    (hne : ∀ q ∈ SigmaPk - SigmaPk, q ≠ 0 → ∀ p ∈ SigmaPk,
      Matrix.fromCols q.1 q.2 * MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1) ≠ 0) :
    IsUniversalInput SigmaPk 0 0 T u := by
  rw [isUniversalInput_iff]
  intro ⟨A, B⟩ hp x hx
  rw [mem_restrictedBehavior_iff le_rfl] at hx
  rcases hx with ⟨w, hw, hstep⟩
  have hstep0 : ∀ t : Fin T, x t.succ = A *ᵥ x t.castSucc + B *ᵥ u t + (0 : Fin T → n → ℝ) t := by
    intro t
    have hw0 : w t = 0 :=
      (euclidNorm_eq_zero_iff _).mp (le_antisymm (hw t) (euclidNorm_nonneg _))
    simpa [hw0] using hstep t
  refine isInformativeFor_zero_of_forall_sub_mem_mul_dataMatrix_ne_zero fun ⟨F, G⟩ hFG hFG0 ↦ ?_
  intro hzero
  have hid := traj_shiftSelectorQ_identity (mem_minPolyDegLe_iff.mp (hMin hp)) hstep0 F G
  have hw0 : hankelH (0 : Fin T → n → ℝ) (k + 1) = 0 := by
    by_cases hk : k + 1 ≤ T
    · ext r c; rw [hankelH_apply _ (k + 1) r c hk]; rfl
    · ext r c; exact absurd c.isLt (by omega)
  dsimp only at hid
  rw [hankel1_linear_output_eq, hzero, Matrix.zero_mul, hw0, Matrix.mul_zero, add_zero] at hid
  exact hne (F, G) hFG hFG0 (A, B) hp hid.symm

/-- **Sample-length lower bound for `eq:th:GM_noiseless_generalized-1` (`UED.tex:364`)**:
any input satisfying `[F  G] M_{A,B}^{(k)} D_A^{(k)} H_{k+1}(u) ≠ 0` has length `T ≥ k + 1`. -/
theorem length_ge_of_sub_mul_MAB_DA_hankelH_ne_zero {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {F : Matrix p n ℝ} {G : Matrix p m ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k T : ℕ} {u : Fin T → m → ℝ}
    (hne : Matrix.fromCols F G * MAB A B k * DA A m k * hankelH u (k + 1) ≠ 0) :
    k + 1 ≤ T := by
  by_contra hlt
  have hT0 : T + 1 - (k + 1) = 0 := by omega
  have hzero : hankelH u (k + 1) = 0 := by ext r c; exact absurd c.isLt (by omega)
  apply hne
  rw [hzero, Matrix.mul_zero]

end ArbitraryPriorKnowledge

/-! ### 2. Uncontrollable Non-Open Example (`ex:3` and `rem:uncont`) -/

section ExampleUncontrollable

/-- State matrix `A(α)` from `ex:3` (`UED.tex:370-374`). -/
def matEx3A (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ if r = 0 ∧ (c = 1 ∨ c = 2) then α else 0

/-- Input matrix `B(β)` from `ex:3` (`UED.tex:374-376`). -/
def matEx3B (β : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = 2 then β else 0

/-- Prior knowledge set `Σ_pk` from `ex:3` (`UED.tex:369-377`). -/
def sigmaPkEx3 : Set (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 1) ℝ) :=
  {p | ∃ α β : ℝ, β ≠ 0 ∧ p = (matEx3A α, matEx3B β)}

/-- Input signal `u_[0,2]` from `ex:3` (`UED.tex:385`): `u(0) = 0`, `u(1) = u(2) = 1`. -/
def uEx3 : Fin 3 → Fin 1 → ℝ
  | 0, _ => 0
  | _, _ => 1

/-- `sigmaPkEx3` is nonempty. -/
theorem sigmaPkEx3_nonempty : sigmaPkEx3.Nonempty :=
  ⟨(matEx3A 0, matEx3B 1), 0, 1, one_ne_zero, rfl⟩

/-- Every `(A, B) ∈ sigmaPkEx3` satisfies `A^2 = 0`, so `sigmaPkEx3 ⊆ Σ^{(2)}` (`UED.tex:378`). -/
theorem sigmaPkEx3_subset_minPolyDegLe : sigmaPkEx3 ⊆ minPolyDegLe (Fin 3) (Fin 1) 2 := by
  rintro ⟨A, B⟩ ⟨α, β, _, hEq⟩
  rw [mem_minPolyDegLe_iff]
  have hA : A = matEx3A α := congrArg Prod.fst hEq
  have hA₂ : A ^ 2 = 0 := by
    rw [hA]; ext r c
    fin_cases r <;> fin_cases c <;> simp [matEx3A, pow_two, Matrix.mul_apply]
  have hdvd : minpoly ℝ A ∣ Polynomial.X ^ 2 :=
    minpoly.dvd ℝ A (by simp [map_pow, Polynomial.aeval_X, hA₂])
  exact (Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)).trans
    (by simp)

/-- Canonical degree-`2` annihilating coefficients of `matEx3A α` are `[0, 0, 1]`
(`UED.tex:378-379`). -/
theorem annihilatingCoeffs_matEx3A_two (α : ℝ) :
    annihilatingCoeffs (matEx3A α) 2 = fun i : Fin 3 ↦ if i = 2 then 1 else 0 := by
  let A := matEx3A α
  have hA2 : A ^ 2 = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A, matEx3A, pow_two, Matrix.mul_apply]
  have hdeg : (minpoly ℝ A).natDegree ≤ 2 := by
    have hdvd : minpoly ℝ A ∣ Polynomial.X ^ 2 :=
      minpoly.dvd ℝ A (by simp [map_pow, Polynomial.aeval_X, hA2])
    exact (Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero 2 Polynomial.X_ne_zero)).trans
      (by simp)
  have hd2 : annihilatingCoeffs A 2 2 = 1 := annihilatingCoeffs_last hdeg
  have haev := annihilatingCoeffs_aeval hdeg
  rw [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, hA2,
    smul_zero, add_zero] at haev
  have hd0 : annihilatingCoeffs A 2 0 = 0 := by
    simpa [A, matEx3A] using congrFun (congrFun haev 1) 1
  have hd1 : annihilatingCoeffs A 2 1 = 0 := by
    by_cases hα : α = 0
    · have hA0 : A = 0 := by
        subst hα; ext r c; fin_cases r <;> fin_cases c <;> simp [A, matEx3A]
      let pC : Polynomial ℂ := (annihilatingPoly A 2).map (algebraMap ℝ ℂ)
      have hpC_monic : pC.Monic := annihilatingPoly_monic.map (algebraMap ℝ ℂ)
      have hpC_deg : pC.natDegree = 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
          annihilatingPoly_natDegree hdeg]
      have hsplits : pC.Splits := IsAlgClosed.splits pC
      have hcard : pC.roots.card = 2 := by
        rw [← hsplits.natDegree_eq_card_roots, hpC_deg]
      have hroots0 : ∀ z ∈ pC.roots, z = 0 := by
        intro z hz
        have hroot := (Polynomial.mem_roots hpC_monic.ne_zero).mp hz
        rcases annihilatingPoly_isRoot_map_complex hroot with rfl | hchar
        · rfl
        · rw [Polynomial.IsRoot, ← Matrix.charpoly_map, Matrix.eval_charpoly, hA0] at hchar
          have hzero_mat : ((0 : Matrix (Fin 3) (Fin 3) ℝ).map (algebraMap ℝ ℂ)) = 0 := by
            ext i j; simp
          have hsc : Matrix.scalar (Fin 3) z = Matrix.diagonal (fun _ ↦ z) := rfl
          rw [hzero_mat, sub_zero, hsc, Matrix.det_diagonal] at hchar
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hchar
          by_contra hz0; exact pow_ne_zero 3 hz0 hchar
      have hprod : pC = Polynomial.X ^ 2 := by
        calc pC = (pC.roots.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod :=
              hsplits.eq_prod_roots_of_monic hpC_monic
          _ = (pC.roots.map (fun _ : ℂ ↦ Polynomial.X)).prod := by
              congr 1; exact Multiset.map_congr rfl fun z hz ↦ by
                rw [hroots0 z hz, map_zero, sub_zero]
          _ = Polynomial.X ^ 2 := by
              rw [Multiset.map_const', hcard, Multiset.prod_replicate]
      have hc1 : ((annihilatingCoeffs A 2 1 : ℝ) : ℂ) = 0 := by
        rw [annihilatingCoeffs_apply, ← Complex.coe_algebraMap, ← Polynomial.coeff_map,
          show (annihilatingPoly A 2).map (algebraMap ℝ ℂ) = pC from rfl, hprod]
        simp [Polynomial.coeff_X_pow]
      exact Complex.ofReal_eq_zero.mp hc1
    · rw [hd0, zero_smul, zero_add] at haev
      have h01 := congrFun (congrFun haev 0) 1
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, A, matEx3A, Matrix.of_apply,
        Fin.isValue, true_and, true_or, ↓reduceIte, mul_eq_zero] at h01
      exact h01.resolve_right hα
  ext i
  fin_cases i <;> simp [A, hd0, hd1, hd2]

/-- Explicit matrix formula `[F  G] M_{A,B}^{(2)} D_A^{(2)} = [0  β f e_1  g e_3]`
(`UED.tex:381-385`). -/
theorem mul_MAB_DA_matEx3_eq (α β f g : ℝ) :
    Matrix.fromCols (matEx3A f) (matEx3B g) * MAB (matEx3A α) (matEx3B β) 2 *
        DA (matEx3A α) (Fin 1) 2 =
      Matrix.of fun (r : Fin 3) (c : Fin 3 × Fin 1) ↦
        match r, c.1 with
        | 0, 1 => β * f
        | 2, 2 => g
        | _, _ => 0 := by
  have hd := annihilatingCoeffs_matEx3A_two α
  have hDA : ∀ j s : Fin 3, ∀ b a : Fin 1, DA (matEx3A α) (Fin 1) 2 (j, b) (s, a) =
      if (j : ℕ) + (s : ℕ) = 2 then 1 else 0 := by
    intro j s b a; fin_cases b; fin_cases a
    rw [DA_def, DAOf_apply, hd]
    by_cases hle : (j : ℕ) + (s : ℕ) ≤ 2
    · rw [dite_eq_left hle, Matrix.one_apply_eq, mul_one]
      have hiff : (⟨(j : ℕ) + (s : ℕ), Nat.lt_succ_of_le hle⟩ : Fin 3) = 2 ↔
          (j : ℕ) + (s : ℕ) = 2 := by simp [Fin.ext_iff]
      simp [hiff]
    · rw [dite_eq_right hle, zero_mul]
      exact (ite_eq_right (by omega)).symm
  ext r ⟨c, a⟩
  fin_cases a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_sum_type, hDA]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, matEx3A, matEx3B, mul_comm]

/-- Explicit product `[F  G] M_{A,B}^{(2)} D_A^{(2)} H_3(u_[0,2]) = [β f, 0, g]ᵀ`
(`UED.tex:387-389`). -/
theorem mul_MAB_DA_hankelH_uEx3_eq (α β f g : ℝ) :
    Matrix.fromCols (matEx3A f) (matEx3B g) * MAB (matEx3A α) (matEx3B β) 2 *
        DA (matEx3A α) (Fin 1) 2 * hankelH uEx3 3 =
      Matrix.of fun (r : Fin 3) (_ : Fin 1) ↦
        match r with
        | 0 => β * f
        | 1 => 0
        | 2 => g := by
  rw [mul_MAB_DA_matEx3_eq α β f g]
  have hH : ∀ j : Fin 3, hankelH uEx3 3 (j, 0) 0 = if j = 0 then 0 else 1 := by
    intro j; rw [hankelH_apply uEx3 3 (j, 0) 0 (by decide)]; fin_cases j <;> simp [uEx3]
  ext r c
  obtain rfl : c = 0 := Fin.ext (by omega)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Fin.sum_univ_one, hH]
  fin_cases r <;> simp [Fin.sum_univ_three]

/-- `uEx3` is `sigmaPkEx3`-universal via `th:GM_noiseless_generalized` (`ex:3`,
`UED.tex:389-390`). -/
theorem isUniversalInput_uEx3 : IsUniversalInput sigmaPkEx3 0 0 3 uEx3 := by
  refine isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero sigmaPkEx3_subset_minPolyDegLe ?_
  rintro ⟨F, G⟩ hFG hFG0 ⟨A, B⟩ hp
  rcases Set.mem_sub.mp hFG with ⟨⟨A₁, B₁⟩, ⟨α₁, β₁, _, h₁⟩, ⟨A₂, B₂⟩, ⟨α₂, β₂, _, h₂⟩, hsub⟩
  rcases hp with ⟨α, β, hβ, hpEq⟩
  have h1 : A₁ - A₂ = F := congrArg Prod.fst hsub
  have hA₁ : A₁ = matEx3A α₁ := congrArg Prod.fst h₁
  have hA₂ : A₂ = matEx3A α₂ := congrArg Prod.fst h₂
  have hF : F = matEx3A (α₁ - α₂) := by
    rw [← h1, hA₁, hA₂]; ext r c; simp only [Matrix.sub_apply, matEx3A, Matrix.of_apply]
    split_ifs <;> ring
  have h2 : B₁ - B₂ = G := congrArg Prod.snd hsub
  have hB₁ : B₁ = matEx3B β₁ := congrArg Prod.snd h₁
  have hB₂ : B₂ = matEx3B β₂ := congrArg Prod.snd h₂
  have hG : G = matEx3B (β₁ - β₂) := by
    rw [← h2, hB₁, hB₂]; ext r c; simp only [Matrix.sub_apply, matEx3B, Matrix.of_apply]
    split_ifs <;> ring
  have hfg_ne : α₁ - α₂ ≠ 0 ∨ β₁ - β₂ ≠ 0 := by
    by_contra h0; push Not at h0; apply hFG0
    rw [hF, hG, h0.1, h0.2]; ext r c <;> [simp [matEx3A]; simp [matEx3B]]
  have hA : A = matEx3A α := congrArg Prod.fst hpEq
  have hB : B = matEx3B β := congrArg Prod.snd hpEq
  rw [hF, hG, hA, hB, mul_MAB_DA_hankelH_uEx3_eq]
  intro hzero
  rcases hfg_ne with hf | hg
  · have h0 := congrFun (congrFun hzero 0) 0
    simp only [Matrix.of_apply, Matrix.zero_apply, mul_eq_zero] at h0
    exact h0.elim hβ hf
  · have h2 := congrFun (congrFun hzero 2) 0
    simp only [Matrix.of_apply, Matrix.zero_apply] at h2
    exact hg h2

/-- **Non-open uncontrollable universal-design remark (`rem:uncont`, `UED.tex:392-395`)**:
`sigmaPkEx3` enables universal experiment design (`T = 3`), every member of `sigmaPkEx3` is
uncontrollable, and hence `sigmaPkEx3` is not open. -/
theorem enablesUniversalDesign_sigmaPkEx3_and_uncontrollable :
    EnablesUniversalDesign sigmaPkEx3 0 0 ∧
      (∀ p ∈ sigmaPkEx3, p ∉ controllablePairs (Fin 3) (Fin 1)) ∧
      ¬ IsOpen sigmaPkEx3 := by
  have hEn : EnablesUniversalDesign sigmaPkEx3 0 0 := by
    rw [enablesUniversalDesign_iff]; exact ⟨3, by decide, uEx3, isUniversalInput_uEx3⟩
  have hUn : ∀ p ∈ sigmaPkEx3, p ∉ controllablePairs (Fin 3) (Fin 1) := by
    rintro ⟨A, B⟩ ⟨α, β, _, hEq⟩ hCtrl
    have hA : A = matEx3A α := congrArg Prod.fst hEq
    have hB : B = matEx3B β := congrArg Prod.snd hEq
    rw [mem_controllablePairs_iff, ← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank] at hCtrl
    have hinj : Function.Injective (Matrix.controllabilityMatrix A B).vecMul :=
      (Matrix.rank_eq_card_iff_vecMul_injective _).mp hCtrl
    have hv : (Pi.single (1 : Fin 3) (1 : ℝ)) ᵥ* Matrix.controllabilityMatrix A B = 0 := by
      ext ⟨k, a⟩; obtain rfl : a = 0 := Subsingleton.elim a 0
      rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hrow1 : (Matrix.controllabilityMatrix A B) 1 (k, 0) = 0 := by
        rw [Matrix.controllabilityMatrix_apply]
        rcases k with ⟨k, hk⟩
        simp only [Fintype.card_fin] at hk
        interval_cases k <;> simp [hA, hB, matEx3A, matEx3B, pow_two, Matrix.mul_apply]
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · rw [hrow1, mul_zero]
      · intro i _ hi; simp [hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have h0 := congrFun (hinj (hv.trans (Matrix.zero_vecMul _).symm)) 1
    simp at h0
  refine ⟨hEn, hUn, fun hOpen ↦ ?_⟩
  have hSub := (enablesUniversalDesign_zero_iff_subset_controllablePairs hOpen).mp hEn
  obtain ⟨p, hp⟩ := sigmaPkEx3_nonempty
  exact hUn p hp (hSub hp)

end ExampleUncontrollable

/-! ### 3. Controllable Specialization and Generalized Fundamental Lemma -/

section GeneralizedWillems

/-- **Full-rank generalized matrix condition (`cor:GM_noiseless_generalized_prime`,
`eq:cor:GM_noiseless_generalized-1`, `UED.tex:401-409`)**: if `Σ_pk ⊆ Σ^{(k)}` and
`rank (M_{A,B}^{(k)} D_A^{(k)} H_{k+1}(u)) = n + m` for all `(A, B) ∈ Σ_pk` (which automatically
implies `Σ_pk ⊆ Σ_cont`), then `u` is `Σ_pk`-universal for identification. -/
theorem isUniversalInput_of_rank_MAB_DA_hankelH_k {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {k T : ℕ}
    (hMin : SigmaPk ⊆ minPolyDegLe n m k) {u : Fin T → m → ℝ}
    (hrank : ∀ p ∈ SigmaPk,
      (MAB p.1 p.2 k * DA p.1 m k * hankelH u (k + 1)).rank =
        Fintype.card n + Fintype.card m) :
    IsUniversalInput SigmaPk 0 0 T u := by
  refine isUniversalInput_of_sub_mul_MAB_DA_hankelH_ne_zero hMin fun ⟨F, G⟩ _ hFG0 ⟨A, B⟩ hp ↦ ?_
  have hinj : Function.Injective (MAB A B k * DA A m k * hankelH u (k + 1)).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum]
    exact hrank (A, B) hp
  intro hzero
  apply hFG0
  have hrow : ∀ i : n, (fun c : n ⊕ m ↦ Matrix.fromCols F G i c) = 0 := fun i ↦ hinj (by
    ext c
    dsimp only at hzero
    have h0 := congrFun (congrFun hzero i) c
    rw [Matrix.mul_assoc (Matrix.fromCols F G), Matrix.mul_assoc (Matrix.fromCols F G)] at h0
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using h0)
  ext i j
  · exact by simpa using congrFun (hrow i) (Sum.inl j)
  · exact by simpa using congrFun (hrow i) (Sum.inr j)

/-- The generalized rank condition `eq:cor:GM_noiseless_generalized-1` automatically implies
`(A, B) ∈ Σ_cont`. -/
theorem controllablePairs_of_rank_MAB_DA_hankelH_k {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {k T : ℕ}
    {u : Fin T → m → ℝ}
    (hrank : (MAB A B k * DA A m k * hankelH u (k + 1)).rank =
      Fintype.card n + Fintype.card m) :
    (A, B) ∈ controllablePairs n m := by
  have hle : (MAB A B k * DA A m k * hankelH u (k + 1)).rank ≤ (MAB A B k).rank := by
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  have hupper : (MAB A B k).rank ≤ Fintype.card n + Fintype.card m := by
    simpa [Fintype.card_sum] using Matrix.rank_le_card_height (MAB A B k)
  have hMAB : (MAB A B k).rank = Fintype.card (n ⊕ m) := by
    rw [Fintype.card_sum]
    exact le_antisymm hupper (hrank.symm.trans_le hle)
  have hinj : Function.Injective (MAB A B k).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective (MAB A B k)).mp hMAB
  rw [mem_controllablePairs_iff, Matrix.isControllable_iff]
  by_contra hlt
  obtain ⟨φ, hφ0, hφ⟩ :=
    Submodule.exists_le_ker_of_lt_top (Matrix.reachableSubmodule A B) (lt_top_iff_ne_top.mpr hlt)
  let ξ : n → ℝ := fun i ↦ φ (Pi.single i 1)
  have hξ0 : ξ ≠ 0 := by
    intro hz
    apply hφ0
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ i : n, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, show φ (Pi.single i 1) = 0 from congrFun hz i, smul_zero]
  have hdot : ∀ y ∈ Matrix.reachableSubmodule A B, ξ ⬝ᵥ y = 0 := by
    intro y hy
    have hy' : y = ∑ i : n, y i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ξ ⬝ᵥ y = φ y := by
          conv_rhs => rw [hy', map_sum]
          simp [dotProduct, ξ, mul_comm]
      _ = 0 := hφ hy
  have hvec : (Sum.elim ξ (0 : m → ℝ)) ᵥ* MAB A B k = 0 := by
    ext ⟨j, a⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply]
    by_cases hj : 0 < (j : ℕ)
    · have hr : (∑ _b : m, (0 : ℝ) * MAB A B k (Sum.inr _b) (j, a)) = 0 := by simp
      rw [hr, add_zero]
      have hcol : (fun i ↦ MAB A B k (Sum.inl i) (j, a)) =
          (A ^ ((j : ℕ) - 1) * B) *ᵥ Pi.single a (1 : ℝ) := by
        ext i; simp [hj, Matrix.mulVec_single]
      simp_rw [show ∀ i : n, ξ i * MAB A B k (Sum.inl i) (j, a) =
          ξ i * ((A ^ ((j : ℕ) - 1) * B) *ᵥ Pi.single a (1 : ℝ)) i from fun i ↦
          congrArg (ξ i * ·) (congrFun hcol i)]
      exact hdot _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule A B ((j : ℕ) - 1) _)
    · have hl : (∑ i : n, ξ i * MAB A B k (Sum.inl i) (j, a)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hj]
      have hr : (∑ _b : m, (0 : ℝ) * MAB A B k (Sum.inr _b) (j, a)) = 0 := by simp
      rw [hl, hr, add_zero]
  have h0 := hinj (hvec.trans (Matrix.zero_vecMul _).symm)
  exact hξ0 (funext fun i ↦ congrFun h0 (Sum.inl i))

private lemma rank_MAB_DA_hankelH_of_isPE {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) {k T : ℕ}
    (hctrl : Matrix.IsControllable A B) (hdeg : (minpoly ℝ A).natDegree ≤ k)
    {u : Fin T → m → ℝ} (hPE : IsPE u (k + 1)) :
    (MAB A B k * DA A m k * hankelH u (k + 1)).rank = Fintype.card n + Fintype.card m := by
  have hMAB : (MAB A B k).rank = Fintype.card n + Fintype.card m :=
    rank_MAB_eq_of_isControllable_of_minpoly_le hctrl hdeg
  have hinj_MAB : Function.Injective (MAB A B k).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum]; exact hMAB
  have hinj_DA : Function.Injective (DA A m k).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (isUnit_DA hdeg)
  have hinj_H : Function.Injective (hankelH u (k + 1)).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_prod, Fintype.card_fin, mul_comm]
    exact ((isPE_iff u (k + 1)).mp hPE).2
  have hcomp : (MAB A B k * DA A m k * hankelH u (k + 1)).vecMul =
      (hankelH u (k + 1)).vecMul ∘ (DA A m k).vecMul ∘ (MAB A B k).vecMul := by
    ext v c
    dsimp [Function.comp]
    rw [Matrix.mul_assoc (MAB A B k), ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have hinj : Function.Injective (MAB A B k * DA A m k * hankelH u (k + 1)).vecMul := by
    rw [hcomp]
    exact hinj_H.comp (hinj_DA.comp hinj_MAB)
  rw [← Fintype.card_sum (α := n) (β := m)]
  exact (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj

/-- **Generalized Willems' fundamental lemma (`cor:Willems_generalized`, `UED.tex:413-416`)**:
if `Σ_pk ⊆ Σ_cont ∩ Σ^{(k)}` and `u` is persistently exciting of order `k + 1`, then `u` is
`Σ_pk`-universal for identification. -/
theorem isUniversalInput_of_isPE_of_minPolyDegLe {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {SigmaPk : Set (Matrix n n ℝ × Matrix n m ℝ)} {k T : ℕ}
    (hCtrl : SigmaPk ⊆ controllablePairs n m) (hMin : SigmaPk ⊆ minPolyDegLe n m k)
    {u : Fin T → m → ℝ} (hPE : IsPE u (k + 1)) :
    IsUniversalInput SigmaPk 0 0 T u :=
  isUniversalInput_of_rank_MAB_DA_hankelH_k hMin fun p hp ↦
    rank_MAB_DA_hankelH_of_isPE p.1 p.2 (mem_controllablePairs_iff.mp (hCtrl hp))
      (mem_minPolyDegLe_iff.mp (hMin hp)) hPE

/-- Non-vacuity check on `Fin 2 × Fin 2` for `cor:Willems_generalized` with `k = 1 < n = 2`:
`Σ_pk = {(0, 1)}` lies in `Σ_cont ∩ Σ^{(1)}` and admits a PE input of order `k + 1 = 2`
(`T < 2n + m` can fail only at `n`-th order, here `k + 1 = 2 < n + 1 = 3`). -/
theorem willems_generalized_nonvacuity_fin_two :
    let SigmaPk : Set (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) := {(0, 1)}
    SigmaPk ⊆ controllablePairs (Fin 2) (Fin 2) ∧
      SigmaPk ⊆ minPolyDegLe (Fin 2) (Fin 2) 1 ∧
      ∃ T : ℕ, 0 < T ∧ ∃ u : Fin T → Fin 2 → ℝ,
        IsPE u (1 + 1) ∧ IsUniversalInput SigmaPk 0 0 T u := by
  intro SigmaPk
  have hCtrl : SigmaPk ⊆ controllablePairs (Fin 2) (Fin 2) := by
    rintro ⟨A, B⟩ hmem
    rcases Set.mem_singleton_iff.mp hmem with hEq
    have hA : A = 0 := congrArg Prod.fst hEq
    have hB : B = 1 := congrArg Prod.snd hEq
    rw [mem_controllablePairs_iff, Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro y
    rw [show y = B *ᵥ y by rw [hB, Matrix.one_mulVec]]
    exact Matrix.mulVec_mem_reachableSubmodule A B y
  have hMin : SigmaPk ⊆ minPolyDegLe (Fin 2) (Fin 2) 1 := by
    rintro ⟨A, B⟩ hmem
    have hA : A = 0 := congrArg Prod.fst (Set.mem_singleton_iff.mp hmem)
    rw [mem_minPolyDegLe_iff, hA]
    have hdvd : minpoly ℝ (0 : Matrix (Fin 2) (Fin 2) ℝ) ∣ Polynomial.X := by
      refine minpoly.dvd ℝ 0 ?_
      simp
    exact (Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero).trans (by simp)
  obtain ⟨T, hT, u, hPE⟩ := exists_isPE (Fin 2) (k := 1 + 1) (by decide)
  exact ⟨hCtrl, hMin, T, hT, u, hPE, isUniversalInput_of_isPE_of_minPolyDegLe hCtrl hMin hPE⟩

end GeneralizedWillems

end Papers.arxiv_2607_00844
