module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.Setup

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Locality of Multicommutators for SLT Operators

This module formalizes Appendix B of Henheik–Lemm–Wessel
(`arXiv:2610.25249v1`) under standard Lean axioms:

- **Commutators & nested multicommutators**: `comm A B := A * B - B * A`, norm bound
  `norm_comm_le`, recursive nested commutator `iterComm A O` (`[A_{k-1}, [..., [A_0, O]...]]`),
  and multilinear expansion `iterComm_sum`.
- **Disjoint-support vanishing & support containment**: `comm_localEmbed_eq_zero_of_disjoint`
  (via `TauCeti.QuantumSpin.commute_inclusion_inclusion`), `iterComm_localEmbed_mem_range`,
  `iterComm_localEmbed_eq_zero_of_disjoint`, `comm_iterComm_localEmbed_eq_zero_of_disjoint`, and
  the chain-diameter bound `setDist_le_sum_finsetDiam_of_chain`.
- **Stretched-exponential polynomial moment bound**: `stretchedExp_moment_bound` on graphs
  satisfying `IsVolumeGrowthGraph G D Cvol`.
- **Multicommutator locality estimate (`\eqref{eq:comm-SLT-two-obs}`)**:
  `norm_comm_iterComm_le`.

## Source correspondence

- `\label{lem:multi-commutator-with-two-observables}`, `\eqref{eq:comm-SLT-two-obs}`:
  `norm_comm_iterComm_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Commutators, Multicommutators, and Operator Norm Bounds -/

section Commutator

variable {Λ S : Type*} [DecidableEq Λ] [Fintype S] {Y : Finset Λ}

/-- The commutator `[A, B] = A B - B A` in a local observable algebra `A_Y`. -/
def comm (A B : LocalAlg S Y) : LocalAlg S Y :=
  A * B - B * A

theorem comm_def (A B : LocalAlg S Y) : comm A B = A * B - B * A :=
  rfl

@[simp]
theorem comm_zero_left (B : LocalAlg S Y) : comm 0 B = 0 := by
  simp [comm]

@[simp]
theorem comm_zero_right (A : LocalAlg S Y) : comm A 0 = 0 := by
  simp [comm]

theorem comm_add_left (A₁ A₂ B : LocalAlg S Y) :
    comm (A₁ + A₂) B = comm A₁ B + comm A₂ B := by
  simp only [comm, add_mul, mul_add]
  abel

theorem comm_add_right (A B₁ B₂ : LocalAlg S Y) :
    comm A (B₁ + B₂) = comm A B₁ + comm A B₂ := by
  simp only [comm, add_mul, mul_add]
  abel

theorem comm_sum_left {ι : Type*} (s : Finset ι) (f : ι → LocalAlg S Y) (B : LocalAlg S Y) :
    comm (∑ i ∈ s, f i) B = ∑ i ∈ s, comm (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comm_add_left, ih]

theorem comm_sum_right {ι : Type*} (A : LocalAlg S Y) (s : Finset ι) (f : ι → LocalAlg S Y) :
    comm A (∑ i ∈ s, f i) = ∑ i ∈ s, comm A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, comm_add_right, ih]

theorem comm_eq_zero_of_commute {A B : LocalAlg S Y} (h : Commute A B) : comm A B = 0 :=
  sub_eq_zero.mpr h.eq

/-- Operator norm bound `‖[A, B]‖ ≤ 2 ‖A‖ ‖B‖`. -/
theorem norm_comm_le [DecidableEq S] (A B : LocalAlg S Y) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc ‖comm A B‖
      = ‖A * B - B * A‖ := rfl
    _ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Recursive nested commutator `[A_{k-1}, [..., [A_0, O]...]]`, equal to `O` when `k = 0`. -/
def iterComm : ∀ {k : ℕ}, (Fin k → LocalAlg S Y) → LocalAlg S Y → LocalAlg S Y
  | 0, _, O => O
  | _ + 1, A, O => comm (A (Fin.last _)) (iterComm (fun j => A j.castSucc) O)

@[simp]
theorem iterComm_zero (A : Fin 0 → LocalAlg S Y) (O : LocalAlg S Y) : iterComm A O = O :=
  rfl

@[simp]
theorem iterComm_succ {k : ℕ} (A : Fin (k + 1) → LocalAlg S Y) (O : LocalAlg S Y) :
    iterComm A O = comm (A (Fin.last k)) (iterComm (fun j => A j.castSucc) O) :=
  rfl

@[simp]
theorem iterComm_zero_right : ∀ {k : ℕ} (A : Fin k → LocalAlg S Y), iterComm A 0 = 0
  | 0, _ => rfl
  | _ + 1, A => by simp [iterComm_zero_right]

theorem iterComm_add_right : ∀ {k : ℕ} (A : Fin k → LocalAlg S Y) (O₁ O₂ : LocalAlg S Y),
    iterComm A (O₁ + O₂) = iterComm A O₁ + iterComm A O₂
  | 0, _, _, _ => rfl
  | _ + 1, A, O₁, O₂ => by simp [iterComm_add_right, comm_add_right]

theorem iterComm_sum_right {k : ℕ} (A : Fin k → LocalAlg S Y) {ι : Type*} (s : Finset ι)
    (f : ι → LocalAlg S Y) :
    iterComm A (∑ i ∈ s, f i) = ∑ i ∈ s, iterComm A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, iterComm_add_right, ih]

/-- Multilinear expansion of `iterComm` over finite sums in each slot. -/
theorem iterComm_sum {ι : Type*} :
    ∀ {k : ℕ} (s : Fin k → Finset ι) (B : Fin k → ι → LocalAlg S Y) (O : LocalAlg S Y),
      iterComm (fun j => ∑ i ∈ s j, B j i) O =
        ∑ z ∈ Fintype.piFinset s, iterComm (fun j => B j (z j)) O
  | 0, _, _, O => by simp
  | k + 1, s, B, O => by
    classical
    rw [iterComm_succ, comm_sum_left, iterComm_sum (fun j : Fin k => s j.castSucc)]
    simp_rw [comm_sum_right]
    rw [← Finset.sum_product']
    refine Finset.sum_bij'
      (fun p _ => Fin.snoc p.2 p.1)
      (fun z _ => (z (Fin.last k), fun j : Fin k => z j.castSucc))
      (fun p hp => ?_) (fun z hz => ?_) (fun p _ => ?_) (fun z _ => ?_) (fun p _ => ?_)
    · rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using hp.1
      · intro i
        simpa using hp.2 i
    · rw [Fintype.mem_piFinset] at hz
      rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨hz (Fin.last k), fun i => hz i.castSucc⟩
    · refine Prod.ext ?_ (funext fun i => ?_)
      · simp
      · simp
    · ext j
      refine Fin.lastCases ?_ ?_ j <;> simp
    · simp only [iterComm_succ, Fin.snoc_last, Fin.snoc_castSucc]

/-- Operator norm bound for nested commutators:
`‖iterComm A O‖ ≤ 2 ^ k * (∏ j, ‖A j‖) * ‖O‖`. -/
theorem norm_iterComm_le [DecidableEq S] :
    ∀ {k : ℕ} (A : Fin k → LocalAlg S Y) (O : LocalAlg S Y),
      ‖iterComm A O‖ ≤ (2 : ℝ) ^ k * (∏ j : Fin k, ‖A j‖) * ‖O‖
  | 0, _, O => by simp
  | k + 1, A, O => by
    rw [iterComm_succ]
    calc ‖comm (A (Fin.last k)) (iterComm (fun j => A j.castSucc) O)‖
        ≤ 2 * ‖A (Fin.last k)‖ * ‖iterComm (fun j => A j.castSucc) O‖ :=
          norm_comm_le _ _
      _ ≤ 2 * ‖A (Fin.last k)‖ *
            ((2 : ℝ) ^ k * (∏ j : Fin k, ‖A j.castSucc‖) * ‖O‖) := by
          refine mul_le_mul_of_nonneg_left (norm_iterComm_le _ _) ?_
          exact mul_nonneg zero_le_two (norm_nonneg _)
      _ = (2 : ℝ) ^ (k + 1) * (∏ j : Fin (k + 1), ‖A j‖) * ‖O‖ := by
          rw [pow_succ', Fin.prod_univ_castSucc]
          ring

/-- Canonical local algebra embeddings `A_X →⋆ₐ[ℂ] A_Z` are operator-norm contractive. -/
private theorem norm_localEmbed_le [DecidableEq S] {X Z : Finset Λ} (h : X ⊆ Z) (A : LocalAlg S X) :
    ‖localEmbed h A‖ ≤ ‖A‖ := by
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let K := {i : Z // (i : Λ) ∉ X}
  let M : Matrix ((X → S) × (K → S)) ((X → S) × (K → S)) ℂ :=
    A ⊗ₖ (1 : Matrix (K → S) (K → S) ℂ)
  have hentry : ∀ i i' : Z → S, (localEmbed h A) i i' = M (e i) (e i') := by
    intro i i'
    have hsub := congrFun (congrFun (TauCeti.QuantumSpin.submatrix_inclusion h A) (e i)) (e i')
    change (TauCeti.QuantumSpin.inclusion h A) i i' = M (e i) (e i')
    simpa [M, e] using hsub
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
  intro v
  let w : EuclideanSpace ℂ ((X → S) × (K → S)) := WithLp.toLp 2 fun p => v.ofLp (e.symm p)
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm fun i => ‖v.ofLp i‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hsq
  have hmul : ∀ i : Z → S, ((localEmbed h A) *ᵥ v.ofLp) i = (M *ᵥ w.ofLp) (e i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, hentry, w]
    have hcomp :
        (∑ i' : Z → S, M (e i) (e i') * v.ofLp (e.symm (e i'))) =
        ∑ p : (X → S) × (K → S), M (e i) p * v.ofLp (e.symm p) :=
      Equiv.sum_comp e fun p => M (e i) p * v.ofLp (e.symm p)
    simpa only [Equiv.symm_apply_apply] using hcomp
  have hlhs_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h A) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hre : (∑ i : Z → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h A) v).ofLp i‖ ^ 2) =
        ∑ i : Z → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M w).ofLp (e i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖((localEmbed h A) *ᵥ v.ofLp) i‖ ^ 2 = ‖(M *ᵥ w.ofLp) (e i)‖ ^ 2
      rw [hmul]
    rw [hre]
    exact (Equiv.sum_comp e fun p => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M w).ofLp p‖ ^ 2).le
  have hM_le : ‖M‖ ≤ ‖A‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff (norm_nonneg A)]
    intro u
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M u‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
        EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hslice : ∀ ζ : K → S,
          (∑ σ : X → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M u).ofLp (σ, ζ)‖ ^ 2) ≤
            ‖A‖ ^ 2 * ∑ σ' : X → S, ‖u.ofLp (σ', ζ)‖ ^ 2 := by
        intro ζ
        let uζ : EuclideanSpace ℂ (X → S) := WithLp.toLp 2 fun σ' => u.ofLp (σ', ζ)
        have hrow : ∀ σ : X → S,
            (Matrix.toEuclideanCLM (𝕜 := ℂ) M u).ofLp (σ, ζ) =
              (Matrix.toEuclideanCLM (𝕜 := ℂ) A uζ).ofLp σ := by
          intro σ
          change (M *ᵥ u.ofLp) (σ, ζ) = (A *ᵥ uζ.ofLp) σ
          simp only [Matrix.mulVec, dotProduct, M, Matrix.kronecker_apply, Matrix.one_apply,
            Fintype.sum_prod_type, uζ]
          refine Finset.sum_congr rfl fun σ' _ => ?_
          rw [Finset.sum_eq_single ζ]
          · simp
          · intro ζ' _ hζ'
            simp [Ne.symm hζ']
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hAu : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A uζ‖ ≤ ‖A‖ * ‖uζ‖ := by
          simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
            ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) uζ
        have hAu_sq := pow_le_pow_left₀ (norm_nonneg _) hAu 2
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at hAu_sq
        calc ∑ σ : X → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M u).ofLp (σ, ζ)‖ ^ 2
            = ∑ σ : X → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A uζ).ofLp σ‖ ^ 2 :=
              Finset.sum_congr rfl fun σ _ => by rw [hrow σ]
          _ ≤ ‖A‖ ^ 2 * ∑ σ' : X → S, ‖u.ofLp (σ', ζ)‖ ^ 2 := hAu_sq
      calc ∑ σ : X → S, ∑ ζ : K → S, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M u).ofLp (σ, ζ)‖ ^ 2
          = ∑ ζ : K → S, ∑ σ : X → S,
              ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M u).ofLp (σ, ζ)‖ ^ 2 :=
            Finset.sum_comm
        _ ≤ ∑ ζ : K → S, (‖A‖ ^ 2 * ∑ σ' : X → S, ‖u.ofLp (σ', ζ)‖ ^ 2) :=
            Finset.sum_le_sum fun ζ _ => hslice ζ
        _ = ‖A‖ ^ 2 * ∑ σ' : X → S, ∑ ζ : K → S, ‖u.ofLp (σ', ζ)‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mp hsq
  have hMw : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M w‖ ≤ ‖M‖ * ‖w‖ := by
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) w
  have hlhs_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (localEmbed h A) v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlhs_sq
  exact hlhs_le.trans (hMw.trans ((mul_le_mul_of_nonneg_right hM_le (norm_nonneg w)).trans_eq
    (by rw [hw_norm])))

end Commutator

/-! ### 2. Disjoint-Support Vanishing, Support Containment, and Chain Distances -/

section SupportLocality

variable {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]

/-- Observables localized on disjoint subsets commute (`[ι_Z(B), ι_W(C)] = 0`). -/
theorem comm_localEmbed_eq_zero_of_disjoint {Y Z W : Finset Λ} (hZ : Z ⊆ Y) (hW : W ⊆ Y)
    (hdisj : Disjoint Z W) (B : LocalAlg S Z) (C : LocalAlg S W) :
    comm (localEmbed hZ B) (localEmbed hW C) = 0 :=
  comm_eq_zero_of_commute (TauCeti.QuantumSpin.commute_inclusion_inclusion hZ hW hdisj B C)

/-- Chain distance bound for intersecting support sequences: when `X` and `Y` are disjoint,
each `Z l` meets `X ∪ ⋃_{j < l} Z_j`, and `X ∪ ⋃_j Z_j` meets `Y`, we have
`d(X, Y) ≤ ∑_j diam(Z_j)`. -/
theorem setDist_le_sum_finsetDiam_of_chain (G : SimpleGraph Λ) (hG : G.Connected)
    {X Y : Finset Λ} (hXY : Disjoint X Y) {k : ℕ} (Z : Fin k → Finset Λ)
    (hchain : ∀ l : Fin k,
      ¬Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin k => j < l).biUnion Z))
    (hY : ¬Disjoint (X ∪ Finset.univ.biUnion Z) Y) :
    setDist G X Y ≤ ∑ j : Fin k, finsetDiam G (Z j) := by
  refine setDist_le_sum_finsetDiam G hG Z
    (fun l => Finset.not_disjoint_iff_nonempty_inter.mp (hchain l)) ?_
  rw [Finset.not_disjoint_iff_nonempty_inter, Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp hXY, Finset.empty_union] at hY
  exact hY

private lemma localEmbed_trans {X Y Z : Finset Λ} (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (x : LocalAlg S X) :
    localEmbed h₂ (localEmbed h₁ x) = localEmbed (h₁.trans h₂) x :=
  TauCeti.QuantumSpin.inclusion_inclusion h₁ h₂ x

section UnivSupport

variable [Fintype Λ]

/-- The nested commutator `iterComm B O` of observables supported on `Z_0, ..., Z_{k-1}` and
`O` supported on `X` remains localized inside `X ∪ ⋃_{j} Z_j`. -/
theorem iterComm_localEmbed_mem_range :
    ∀ {k : ℕ} {X : Finset Λ} (hX : X ⊆ Finset.univ) (O₀ : LocalAlg S X)
      (Z : Fin k → Finset Λ) (Ψ : ∀ l : Fin k, LocalAlg S (Z l)),
      ∃ M : LocalAlg S (X ∪ Finset.univ.biUnion Z),
        iterComm (fun l => localEmbed (Finset.subset_univ (Z l)) (Ψ l)) (localEmbed hX O₀) =
          localEmbed (Finset.subset_univ _) M
  | 0, X, hX, O₀, Z, _ => by
    have hsub : X ⊆ X ∪ Finset.univ.biUnion Z := Finset.subset_union_left
    refine ⟨localEmbed hsub O₀, ?_⟩
    rw [iterComm_zero, localEmbed_trans]
  | k + 1, X, hX, O₀, Z, Ψ => by
    let Z' : Fin k → Finset Λ := fun j => Z j.castSucc
    let Ψ' : ∀ j : Fin k, LocalAlg S (Z' j) := fun j => Ψ j.castSucc
    obtain ⟨M', hM'⟩ := iterComm_localEmbed_mem_range hX O₀ Z' Ψ'
    let S_prev : Finset Λ := X ∪ Finset.univ.biUnion Z'
    let S_all : Finset Λ := X ∪ Finset.univ.biUnion Z
    have h_prev : S_prev ⊆ S_all := by
      refine Finset.union_subset_union_right ?_
      intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨j, _, hxj⟩ := hx
      exact ⟨j.castSucc, Finset.mem_univ _, hxj⟩
    have h_last : Z (Fin.last k) ⊆ S_all :=
      (Finset.subset_biUnion_of_mem Z (Finset.mem_univ (Fin.last k))).trans
        Finset.subset_union_right
    refine ⟨comm (localEmbed h_last (Ψ (Fin.last k))) (localEmbed h_prev M'), ?_⟩
    rw [iterComm_succ]
    change comm (localEmbed (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)))
      (iterComm (fun j => localEmbed (Finset.subset_univ (Z' j)) (Ψ' j)) (localEmbed hX O₀)) = _
    rw [hM']
    simp only [comm, map_sub, map_mul, localEmbed_trans]

/-- If some `Z l` is disjoint from `X ∪ ⋃_{j < l} Z_j`, the nested commutator vanishes. -/
theorem iterComm_localEmbed_eq_zero_of_disjoint :
    ∀ {k : ℕ} {X : Finset Λ} (hX : X ⊆ Finset.univ) (O₀ : LocalAlg S X)
      (Z : Fin k → Finset Λ) (Ψ : ∀ l : Fin k, LocalAlg S (Z l)) {l : Fin k},
      Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin k => j < l).biUnion Z) →
      iterComm (fun j => localEmbed (Finset.subset_univ (Z j)) (Ψ j)) (localEmbed hX O₀) = 0
  | 0, _, _, _, _, _, l, _ => l.elim0
  | k + 1, X, hX, O₀, Z, Ψ, l, hdisj => by
    let Z' : Fin k → Finset Λ := fun j => Z j.castSucc
    let Ψ' : ∀ j : Fin k, LocalAlg S (Z' j) := fun j => Ψ j.castSucc
    refine Fin.lastCases ?_ ?_ l hdisj
    · intro hdisj_last
      have hfilter : (Finset.univ.filter fun j : Fin (k + 1) => j < Fin.last k).biUnion Z =
          Finset.univ.biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Z']
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_,
          fun ⟨i, hxi⟩ => ⟨i.castSucc, Fin.castSucc_lt_last i, hxi⟩⟩
        have hlt : j.1 < k := hj
        exact ⟨⟨j.1, hlt⟩, hxj⟩
      rw [hfilter] at hdisj_last
      obtain ⟨M', hM'⟩ := iterComm_localEmbed_mem_range hX O₀ Z' Ψ'
      rw [iterComm_succ]
      change comm (localEmbed (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)))
        (iterComm (fun j => localEmbed (Finset.subset_univ (Z' j)) (Ψ' j)) (localEmbed hX O₀)) = 0
      rw [hM']
      exact comm_localEmbed_eq_zero_of_disjoint (Finset.subset_univ _) (Finset.subset_univ _)
        hdisj_last _ _
    · intro i hdisj_cast
      have hfilter : (Finset.univ.filter fun j : Fin (k + 1) => j < i.castSucc).biUnion Z =
          (Finset.univ.filter fun m : Fin k => m < i).biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Z']
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_,
          fun ⟨m, hm, hxm⟩ => ⟨m.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hm, hxm⟩⟩
        have hlt : j.1 < i.1 := hj
        have hjk : j.1 < k := Nat.lt_trans hlt i.2
        exact ⟨⟨j.1, hjk⟩, hlt, hxj⟩
      rw [hfilter] at hdisj_cast
      have hinner := iterComm_localEmbed_eq_zero_of_disjoint hX O₀ Z' Ψ' hdisj_cast
      rw [iterComm_succ]
      change comm (localEmbed (Finset.subset_univ (Z (Fin.last k))) (Ψ (Fin.last k)))
        (iterComm (fun j => localEmbed (Finset.subset_univ (Z' j)) (Ψ' j)) (localEmbed hX O₀)) = 0
      rw [hinner, comm_zero_right]

/-- If `X ∪ ⋃_{j} Z_j` is disjoint from `Y`, then `[iterComm B O, Otilde] = 0`. -/
theorem comm_iterComm_localEmbed_eq_zero_of_disjoint {k : ℕ} {X Y : Finset Λ}
    (hX : X ⊆ Finset.univ) (hY : Y ⊆ Finset.univ) (O₀ : LocalAlg S X)
    (Otilde : LocalAlg S Y) (Z : Fin k → Finset Λ) (Ψ : ∀ l : Fin k, LocalAlg S (Z l))
    (hdisj : Disjoint (X ∪ Finset.univ.biUnion Z) Y) :
    comm (iterComm (fun j => localEmbed (Finset.subset_univ (Z j)) (Ψ j)) (localEmbed hX O₀))
      (localEmbed hY Otilde) = 0 := by
  obtain ⟨M, hM⟩ := iterComm_localEmbed_mem_range hX O₀ Z Ψ
  rw [hM]
  exact comm_localEmbed_eq_zero_of_disjoint (Finset.subset_univ _) hY hdisj M Otilde

end UnivSupport

end SupportLocality

/-! ### 3. Stretched-Exponential Polynomial Moment Bound -/

section MomentBound

/-- Elementary exponential moment bound `y ^ N * exp (-y) ≤ N ^ N` for `y ≥ 0` and `1 ≤ N`. -/
private lemma pow_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) {N : ℕ} (hN : 1 ≤ N) :
    y ^ N * Real.exp (-y) ≤ (N : ℝ) ^ N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : y / (N : ℝ) ≤ Real.exp (y / (N : ℝ)) := by
    linarith [Real.add_one_le_exp (y / (N : ℝ))]
  have hpow : (y / (N : ℝ)) ^ N ≤ Real.exp y := by
    calc (y / (N : ℝ)) ^ N
        ≤ (Real.exp (y / (N : ℝ))) ^ N :=
          pow_le_pow_left₀ (div_nonneg hy hN_pos.le) hstep N
      _ = Real.exp ((N : ℝ) * (y / (N : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp y := by rw [mul_div_cancel₀ _ hN_pos.ne']
  rw [div_pow, div_le_iff₀ (pow_pos hN_pos N), mul_comm (Real.exp y)] at hpow
  calc y ^ N * Real.exp (-y)
      ≤ ((N : ℝ) ^ N * Real.exp y) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (N : ℝ) ^ N * (Real.exp y * Real.exp (-y)) := by ring
    _ = (N : ℝ) ^ N := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Uniform bound on `(1 + Cvol * x ^ D) ^ m * exp (-δ * x ^ p)` for `x ≥ 0`. -/
private lemma poly_mul_exp_neg_rpow_le {D : ℕ} {Cvol δ p : ℝ} (hCvol : 0 ≤ Cvol)
    (hδ : 0 < δ) (hp : 0 < p) (m : ℕ) :
    ∃ M > 0, ∀ x : ℝ, 0 ≤ x →
      (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p) ≤ M := by
  let N : ℕ := Nat.ceil ((D * m : ℝ) / p) + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNp : (D * m : ℝ) ≤ (N : ℝ) * p := by
    have h1 : (D * m : ℝ) / p ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    exact (div_le_iff₀ hp).mp h1
  let M₁ : ℝ := (1 + Cvol) ^ m
  let M₂ : ℝ := M₁ * (N : ℝ) ^ N / δ ^ N
  have hM₁_pos : 0 < M₁ := pow_pos (by linarith) m
  have hM₂_pos : 0 < M₂ :=
    div_pos (mul_pos hM₁_pos (pow_pos (Nat.cast_pos.mpr hN1) N)) (pow_pos hδ N)
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁_pos, fun x hx => ?_⟩
  by_cases hx1 : x ≤ 1
  · refine le_trans ?_ (le_max_left M₁ M₂)
    have hpowD : x ^ D ≤ 1 := pow_le_one₀ hx hx1
    have hbase : 1 + Cvol * x ^ D ≤ 1 + Cvol := by nlinarith
    have hexp : Real.exp (-δ * x ^ p) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
      nlinarith
    calc (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p)
        ≤ M₁ * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hbase m) hexp
          (Real.exp_pos _).le hM₁_pos.le
      _ = M₁ := mul_one _
  · push Not at hx1
    refine le_trans ?_ (le_max_right M₁ M₂)
    have h1xD : 1 ≤ x ^ D := one_le_pow₀ hx1.le
    have hbase : 1 + Cvol * x ^ D ≤ (1 + Cvol) * x ^ D := by nlinarith
    have hleft : (1 + Cvol * x ^ D) ^ m ≤ M₁ * x ^ (D * m) := by
      calc (1 + Cvol * x ^ D) ^ m
          ≤ ((1 + Cvol) * x ^ D) ^ m := pow_le_pow_left₀ (by positivity) hbase m
        _ = M₁ * x ^ (D * m) := by rw [mul_pow, ← pow_mul]
    have hpow_cmp : x ^ (D * m) ≤ (x ^ p) ^ N := by
      calc x ^ (D * m)
          = x ^ ((D * m : ℝ)) := by norm_cast
        _ ≤ x ^ ((N : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le hx1.le hNp
        _ = x ^ (p * (N : ℝ)) := by rw [mul_comm]
        _ = (x ^ p) ^ (N : ℝ) := Real.rpow_mul hx p (N : ℝ)
        _ = (x ^ p) ^ N := Real.rpow_natCast _ N
    let y : ℝ := δ * x ^ p
    have hy : 0 ≤ y := mul_nonneg hδ.le (Real.rpow_nonneg hx p)
    have hyN : (x ^ p) ^ N * Real.exp (-δ * x ^ p) ≤ (N : ℝ) ^ N / δ ^ N := by
      have hxp_eq : x ^ p = y / δ := by
        simp [y, mul_div_cancel_left₀ _ hδ.ne']
      have hneg : -δ * x ^ p = -y := by simp [y]
      calc (x ^ p) ^ N * Real.exp (-δ * x ^ p)
          = (y / δ) ^ N * Real.exp (-y) := by rw [hneg, hxp_eq]
        _ = (y ^ N * Real.exp (-y)) / δ ^ N := by rw [div_pow, div_mul_eq_mul_div]
        _ ≤ (N : ℝ) ^ N / δ ^ N :=
            div_le_div_of_nonneg_right (pow_mul_exp_neg_le hy hN1) (pow_nonneg hδ.le N)
    calc (1 + Cvol * x ^ D) ^ m * Real.exp (-δ * x ^ p)
        ≤ (M₁ * (x ^ p) ^ N) * Real.exp (-δ * x ^ p) :=
          mul_le_mul_of_nonneg_right
            (hleft.trans (mul_le_mul_of_nonneg_left hpow_cmp hM₁_pos.le))
            (Real.exp_pos _).le
      _ = M₁ * ((x ^ p) ^ N * Real.exp (-δ * x ^ p)) := by ring
      _ ≤ M₁ * ((N : ℝ) ^ N / δ ^ N) := mul_le_mul_of_nonneg_left hyN hM₁_pos.le
      _ = M₂ := by simp [M₂, mul_div_assoc]

/-- **Stretched-exponential polynomial moment bound**: on any graph `G` in `\mathcal{G}(D, \Cvol)`,
`|Z| ^ m * \chi_{\delta, p}(\mathrm{diam}(Z))` is bounded by a constant `M > 0` depending
only on `D, Cvol, δ, p, m` for all `z ∈ Z`. -/
theorem stretchedExp_moment_bound {D : ℕ} {Cvol δ p : ℝ} (hCvol : 0 ≤ Cvol) (hδ : 0 < δ)
    (hp : 0 < p) (m : ℕ) :
    ∃ M > 0, ∀ {Λ : Type*} [Fintype Λ] (G : SimpleGraph Λ),
      IsVolumeGrowthGraph G D Cvol →
      ∀ (z : Λ) (Z : Finset Λ), z ∈ Z →
        (Z.card : ℝ) ^ m * stretchedExp δ p (finsetDiam G Z) ≤ M := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := poly_mul_exp_neg_rpow_le (D := D) hCvol hδ hp m
  refine ⟨max M₀ ((1 + Cvol) ^ m), lt_max_of_lt_left hM₀_pos, fun G hvol z Z hz => ?_⟩
  change QuantumSpin.IsVolumeGrowthGraph G D Cvol at hvol
  rw [QuantumSpin.isVolumeGrowthGraph_def] at hvol
  let r : ℝ := finsetDiam G Z
  have hr_nonneg : 0 ≤ r := QuantumSpin.subsetDiam_nonneg G Z
  have hsub : Z ⊆ graphBall G r z := QuantumSpin.subset_graphBall_subsetDiam G hz
  have hcard_le : (Z.card : ℝ) ≤ ((graphBall G r z).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · refine le_trans ?_ (le_max_right M₀ ((1 + Cvol) ^ m))
    have hball1 : graphBall G r z ⊆ graphBall G 1 z := by
      intro y hy
      rw [QuantumSpin.mem_graphBall_iff] at hy ⊢
      linarith
    have hcard1 : (Z.card : ℝ) ≤ 1 + Cvol := by
      calc (Z.card : ℝ)
          ≤ ((graphBall G 1 z).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (hsub.trans hball1))
        _ ≤ 1 + Cvol * (1 : ℝ) ^ D := hvol z 1 zero_lt_one
        _ = 1 + Cvol := by simp
    have hchi0 : stretchedExp δ p r = 1 := by
      rw [← hr0]
      exact QuantumSpin.stretchedExp_zero δ hp
    rw [hchi0, mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard1 m
  · refine le_trans ?_ (le_max_left M₀ ((1 + Cvol) ^ m))
    have hcard_r : (Z.card : ℝ) ≤ 1 + Cvol * r ^ D := hcard_le.trans (hvol z r hr_pos)
    calc (Z.card : ℝ) ^ m * stretchedExp δ p r
        ≤ (1 + Cvol * r ^ D) ^ m * stretchedExp δ p r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r m)
            (QuantumSpin.stretchedExp_pos δ p r).le
      _ = (1 + Cvol * r ^ D) ^ m * Real.exp (-δ * r ^ p) := by
          congr 1
          exact QuantumSpin.stretchedExp_def δ p r
      _ ≤ M₀ := hM₀ r hr_nonneg

end MomentBound

/-! ### 4. Main Multicommutator Locality Estimate (`\eqref{eq:comm-SLT-two-obs}`) -/

section MainTheorem

/-- Expanding `H_Φ(Λ) = ∑_{Z ⊆ Λ} ι_Z(Φ(Z))` over all `Z : Finset Λ`. -/
private lemma localHamiltonian_univ_eq_sum {Λ S : Type*} [Fintype Λ] [DecidableEq Λ]
    [Fintype S] [DecidableEq S] (Φ : TauCeti.QuantumSpin.Interaction ℂ Λ S) :
    Φ.localHamiltonian Finset.univ =
      ∑ Z : Finset Λ, localEmbed (Finset.subset_univ Z) (Φ Z) := by
  rw [TauCeti.QuantumSpin.Interaction.localHamiltonian_def]
  have h : (∑ X ∈ (Finset.univ : Finset Λ).powerset.attach,
        inclusion (Finset.mem_powerset.1 X.2) (Φ X)) =
      ∑ X ∈ (Finset.univ : Finset Λ).powerset,
        localEmbed (Finset.subset_univ X) (Φ X) :=
    Finset.sum_attach (Finset.univ : Finset Λ).powerset
      (fun X => localEmbed (Finset.subset_univ X) (Φ X))
  simpa [Finset.powerset_univ] using h

/-- Product of stretched exponentials is bounded by the stretched exponential of the sum for
`0 ≤ b` and `0 < p ≤ 1`. -/
private lemma stretchedExp_prod_le_stretchedExp_sum {b p : ℝ} (hb : 0 ≤ b) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    ∀ {k : ℕ} (f : Fin k → ℝ), (∀ j, 0 ≤ f j) →
      ∏ j : Fin k, stretchedExp b p (f j) ≤ stretchedExp b p (∑ j : Fin k, f j)
  | 0, _, _ => by simp [hp0]
  | k + 1, f, hf => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    calc (∏ j : Fin k, stretchedExp b p (f j.castSucc)) * stretchedExp b p (f (Fin.last k))
        ≤ stretchedExp b p (∑ j : Fin k, f j.castSucc) * stretchedExp b p (f (Fin.last k)) :=
          mul_le_mul_of_nonneg_right
            (stretchedExp_prod_le_stretchedExp_sum hb hp0 hp1 _ fun j => hf j.castSucc)
            (QuantumSpin.stretchedExp_pos b p _).le
      _ ≤ stretchedExp b p ((∑ j : Fin k, f j.castSucc) + f (Fin.last k)) :=
          stretchedExp_mul_le_stretchedExp_add hb hp0.le hp1
            (Finset.sum_nonneg fun j _ => hf j.castSucc) (hf (Fin.last k))

/-- Splitting `stretchedExp b p r = stretchedExp b' p r * stretchedExp (b - b') p r`. -/
private lemma stretchedExp_split {b b' p r : ℝ} :
    stretchedExp b p r = stretchedExp b' p r * stretchedExp (b - b') p r := by
  change QuantumSpin.stretchedExp b p r =
    QuantumSpin.stretchedExp b' p r * QuantumSpin.stretchedExp (b - b') p r
  rw [QuantumSpin.stretchedExp_def, QuantumSpin.stretchedExp_def,
    QuantumSpin.stretchedExp_def, ← Real.exp_add]
  congr 1
  ring

/-- Subadditivity of nonnegative sums over a `Finset.biUnion`. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b _ => hf b
      linarith
    exact hunion.trans (add_le_add_right ih _)

/-- Cardinality bound `|X ∪ ⋃_{j < r} Z_j| ≤ 2^r * |X| * ∏_{j < r} |Z_j|` when `X` and each
`Z_j` are nonempty. -/
private lemma card_union_biUnion_le {Λ : Type*} [DecidableEq Λ] {X : Finset Λ}
    (hX : 1 ≤ X.card) :
    ∀ {r : ℕ} (Z : Fin r → Finset Λ), (∀ j : Fin r, 1 ≤ (Z j).card) →
      ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        (2 : ℝ) ^ r * (X.card : ℝ) * ∏ j : Fin r, ((Z j).card : ℝ)
  | 0, _, _ => by simp
  | m + 1, Z, hZ => by
    have hsplit : X ∪ Finset.univ.biUnion Z =
        (X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)) ∪ Z (Fin.last m) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro (hx | ⟨j, hxj⟩)
        · exact Or.inl (Or.inl hx)
        · refine Fin.lastCases ?_ ?_ j hxj
          · exact Or.inr
          · intro i hxi
            exact Or.inl (Or.inr ⟨i, hxi⟩)
      · rintro ((hx | ⟨i, hxi⟩) | hlast)
        · exact Or.inl hx
        · exact Or.inr ⟨i.castSucc, hxi⟩
        · exact Or.inr ⟨Fin.last m, hlast⟩
    let S_m := X ∪ Finset.univ.biUnion (fun j : Fin m => Z j.castSucc)
    have hSm_card : 1 ≤ S_m.card := hX.trans (Finset.card_le_card Finset.subset_union_left)
    have hlast_card : 1 ≤ (Z (Fin.last m)).card := hZ (Fin.last m)
    have hunion_nat : (S_m ∪ Z (Fin.last m)).card ≤ 2 * S_m.card * (Z (Fin.last m)).card := by
      calc (S_m ∪ Z (Fin.last m)).card
          ≤ S_m.card + (Z (Fin.last m)).card := Finset.card_union_le _ _
        _ ≤ S_m.card * (Z (Fin.last m)).card + S_m.card * (Z (Fin.last m)).card :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by omega)))
            (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by omega)))
        _ = 2 * S_m.card * (Z (Fin.last m)).card := by ring
    have hunion_real : ((X ∪ Finset.univ.biUnion Z).card : ℝ) ≤
        2 * (S_m.card : ℝ) * ((Z (Fin.last m)).card : ℝ) := by
      rw [hsplit]
      exact_mod_cast hunion_nat
    have ih := card_union_biUnion_le hX (fun j : Fin m => Z j.castSucc) (fun j => hZ j.castSucc)
    calc ((X ∪ Finset.univ.biUnion Z).card : ℝ)
        ≤ 2 * (S_m.card : ℝ) * ((Z (Fin.last m)).card : ℝ) := hunion_real
      _ ≤ 2 * ((2 : ℝ) ^ m * (X.card : ℝ) * ∏ j : Fin m, ((Z j.castSucc).card : ℝ)) *
            ((Z (Fin.last m)).card : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih zero_le_two) ?_
          exact Nat.cast_nonneg _
      _ = (2 : ℝ) ^ (m + 1) * (X.card : ℝ) * ∏ j : Fin (m + 1), ((Z j).card : ℝ) := by
          rw [pow_succ', Fin.prod_univ_castSucc]
          ring

/-- Prefix intersection condition `Z_l ∩ (X ∪ ⋃_{j < l} Z_j) ≠ ∅` for `l : Fin r`. -/
private def PrefixChain {Λ : Type*} [DecidableEq Λ] (X : Finset Λ) {r : ℕ}
    (Z : Fin r → Finset Λ) : Prop :=
  ∀ l : Fin r, ¬Disjoint (Z l) (X ∪ (Finset.univ.filter fun j : Fin r => j < l).biUnion Z)

private lemma prefixChain_snoc_iff {Λ : Type*} [DecidableEq Λ] (X : Finset Λ) {m : ℕ}
    (Z' : Fin m → Finset Λ) (U : Finset Λ) :
    PrefixChain X (Fin.snoc Z' U) ↔
      PrefixChain X Z' ∧ ¬Disjoint U (X ∪ Finset.univ.biUnion Z') := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      have hfilter : (Finset.univ.filter fun j : Fin (m + 1) => j < i.castSucc).biUnion
            (Fin.snoc Z' U) =
          (Finset.univ.filter fun q : Fin m => q < i).biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_, fun ⟨q, hq, hxq⟩ =>
          ⟨q.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hq, by simpa using hxq⟩⟩
        have hlt : j.1 < i.1 := hj
        have hjm : j.1 < m := Nat.lt_trans hlt i.2
        have hj_eq : j = (⟨j.1, hjm⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hj_eq, Fin.snoc_castSucc] at hxj
        exact ⟨⟨j.1, hjm⟩, hlt, hxj⟩
      rw [Fin.snoc_castSucc, hfilter] at hi
      exact hi
    · have hlast := h (Fin.last m)
      have hfilter : (Finset.univ.filter fun j : Fin (m + 1) => j < Fin.last m).biUnion
            (Fin.snoc Z' U) =
          Finset.univ.biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_,
          fun ⟨q, hxq⟩ => ⟨q.castSucc, Fin.castSucc_lt_last q, by simpa using hxq⟩⟩
        have hjm : j.1 < m := hj
        have hj_eq : j = (⟨j.1, hjm⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hj_eq, Fin.snoc_castSucc] at hxj
        exact ⟨⟨j.1, hjm⟩, hxj⟩
      rw [Fin.snoc_last, hfilter] at hlast
      exact hlast
  · rintro ⟨hprev, hlast⟩ l
    refine Fin.lastCases ?_ ?_ l
    · have hfilter : (Finset.univ.filter fun j : Fin (m + 1) => j < Fin.last m).biUnion
            (Fin.snoc Z' U) =
          Finset.univ.biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_,
          fun ⟨q, hxq⟩ => ⟨q.castSucc, Fin.castSucc_lt_last q, by simpa using hxq⟩⟩
        have hjm : j.1 < m := hj
        have hj_eq : j = (⟨j.1, hjm⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hj_eq, Fin.snoc_castSucc] at hxj
        exact ⟨⟨j.1, hjm⟩, hxj⟩
      rw [Fin.snoc_last, hfilter]
      exact hlast
    · intro i
      have hfilter : (Finset.univ.filter fun j : Fin (m + 1) => j < i.castSucc).biUnion
            (Fin.snoc Z' U) =
          (Finset.univ.filter fun q : Fin m => q < i).biUnion Z' := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hxj⟩ => ?_, fun ⟨q, hq, hxq⟩ =>
          ⟨q.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hq, by simpa using hxq⟩⟩
        have hlt : j.1 < i.1 := hj
        have hjm : j.1 < m := Nat.lt_trans hlt i.2
        have hj_eq : j = (⟨j.1, hjm⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hj_eq, Fin.snoc_castSucc] at hxj
        exact ⟨⟨j.1, hjm⟩, hlt, hxj⟩
      rw [Fin.snoc_castSucc, hfilter]
      exact hprev i

/-- Backward induction bound over prefix chains of length `r ≤ k`. -/
private lemma sum_prefixChain_le {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [Fintype S] [DecidableEq S] (G : SimpleGraph Λ) {b b' p M₀ : ℝ}
    (hb : b' < b) (hp0 : 0 < p) (hM₀_pos : 0 < M₀) {k : ℕ}
    (hmom : ∀ (z : Λ) (Z : Finset Λ), z ∈ Z →
      (Z.card : ℝ) ^ k * stretchedExp (b - b') p (finsetDiam G Z) ≤ M₀)
    {X : Finset Λ} (hX : 1 ≤ X.card) :
    ∀ {r : ℕ}, r ≤ k → [DecidablePred (PrefixChain X (r := r))] →
      ∀ (Φ : Fin r → TauCeti.QuantumSpin.Interaction ℂ Λ S),
      ∑ Z ∈ Finset.univ.filter (PrefixChain X),
        (∏ j : Fin r, ‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j))) *
          (∏ j : Fin r, ((Z j).card : ℝ) ^ (k - r)) ≤
      ((2 : ℝ) ^ k * M₀) ^ r * (X.card : ℝ) ^ r * ∏ j : Fin r, sltNorm G b p (Φ j)
  | 0, _, _, _ => by
    have huniv :
        (Finset.univ.filter (PrefixChain X) : Finset (Fin 0 → Finset Λ)) = Finset.univ := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro l
      exact l.elim0
    rw [huniv]
    simp
  | m + 1, hm1, _, Φ => by
    classical
    let Φ' : Fin m → TauCeti.QuantumSpin.Interaction ℂ Λ S := fun j => Φ j.castSucc
    let w : ∀ {q : ℕ}, (Fin q → TauCeti.QuantumSpin.Interaction ℂ Λ S) →
        Fin q → Finset Λ → ℝ :=
      fun Ψ j U => ‖Ψ j U‖ / stretchedExp b' p (finsetDiam G U)
    have hw_nonneg : ∀ {q : ℕ} (Ψ : Fin q → TauCeti.QuantumSpin.Interaction ℂ Λ S)
        (j : Fin q) (U : Finset Λ), 0 ≤ w Ψ j U :=
      fun Ψ j U => div_nonneg (norm_nonneg _) (QuantumSpin.stretchedExp_pos b' p _).le
    have hsplit_sum :
        (∑ Z ∈ Finset.univ.filter (PrefixChain X),
          (∏ j : Fin (m + 1), w Φ j (Z j)) *
            (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) =
        ∑ Z' ∈ Finset.univ.filter (PrefixChain X),
          ((∏ j : Fin m, w Φ' j (Z' j)) *
            (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1)))) *
          ∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
            w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) := by
      symm
      simp_rw [Finset.mul_sum]
      trans ∑ p ∈ (Finset.univ.filter (PrefixChain X)).sigma
          (fun Z' => Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z'))),
        ((∏ j : Fin m, w Φ' j (p.1 j)) *
          (∏ j : Fin m, ((p.1 j).card : ℝ) ^ (k - (m + 1)))) *
          (w Φ (Fin.last m) p.2 * (p.2.card : ℝ) ^ (k - (m + 1)))
      · exact Finset.sum_sigma' (β := ℝ) _ _ _
      refine Finset.sum_bij'
        (fun (p : Σ _ : Fin m → Finset Λ, Finset Λ) _ => Fin.snoc p.1 p.2)
        (fun Z _ => ⟨fun j : Fin m => Z j.castSucc, Z (Fin.last m)⟩)
        (fun p hp => ?_) (fun Z hZ => ?_) (fun p _ => ?_) (fun Z _ => ?_) (fun p _ => ?_)
      · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (prefixChain_snoc_iff X p.1 p.2).mpr ⟨hp.1.2, hp.2.2⟩⟩
      · rw [Finset.mem_filter] at hZ
        have hsnoc : Fin.snoc (fun j : Fin m => Z j.castSucc) (Z (Fin.last m)) = Z := by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        rw [← hsnoc, prefixChain_snoc_iff] at hZ
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, hZ.2.1⟩, ⟨Finset.mem_univ _, hZ.2.2⟩⟩
      · refine Sigma.ext (funext fun i => ?_) ?_
        · simp
        · simp
      · ext j
        refine Fin.lastCases ?_ ?_ j <;> simp
      · simp only [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc, Φ']
        ring
    have hinner : ∀ Z' ∈ Finset.univ.filter (PrefixChain X),
        (∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
          w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1))) ≤
        ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
          ∏ j : Fin m, ((Z' j).card : ℝ) := by
      intro Z' hZ'
      rw [Finset.mem_filter] at hZ'
      let S_prev := X ∪ Finset.univ.biUnion Z'
      have hsub_filter :
          Finset.univ.filter (fun U : Finset Λ => ¬Disjoint U S_prev) ⊆
            S_prev.biUnion (fun z => Finset.univ.filter (fun U : Finset Λ => z ∈ U)) := by
        intro U hU
        rw [Finset.mem_filter, Finset.not_disjoint_iff] at hU
        obtain ⟨_, z, hzU, hzS⟩ := hU
        exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU⟩⟩
      have hterm_le : ∀ z ∈ S_prev, ∀ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
          w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) ≤
            (‖Φ (Fin.last m) U‖ / stretchedExp b p (finsetDiam G U)) * M₀ := by
        intro z _ U hU
        rw [Finset.mem_filter] at hU
        have hU_card1 : (1 : ℝ) ≤ (U.card : ℝ) :=
          Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨z, hU.2⟩)
        have hpow_le : (U.card : ℝ) ^ (k - (m + 1)) ≤ (U.card : ℝ) ^ k :=
          pow_le_pow_right₀ hU_card1 (Nat.sub_le k (m + 1))
        have hw_eq : w Φ (Fin.last m) U =
            (‖Φ (Fin.last m) U‖ / stretchedExp b p (finsetDiam G U)) *
              stretchedExp (b - b') p (finsetDiam G U) := by
          dsimp [w]
          rw [stretchedExp_split (b := b) (b' := b')]
          have hne : stretchedExp (b - b') p (finsetDiam G U) ≠ 0 :=
            (QuantumSpin.stretchedExp_pos _ _ _).ne'
          field_simp [hne]
        rw [hw_eq, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg (norm_nonneg _) (QuantumSpin.stretchedExp_pos b p _).le)
        calc stretchedExp (b - b') p (finsetDiam G U) * (U.card : ℝ) ^ (k - (m + 1))
            ≤ stretchedExp (b - b') p (finsetDiam G U) * (U.card : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hpow_le (QuantumSpin.stretchedExp_pos _ _ _).le
          _ = (U.card : ℝ) ^ k * stretchedExp (b - b') p (finsetDiam G U) := by ring
          _ ≤ M₀ := hmom z U hU.2
      have hsum_U :
          (∑ U ∈ Finset.univ.filter (fun U : Finset Λ => ¬Disjoint U S_prev),
            w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1))) ≤
          (S_prev.card : ℝ) * (sltNorm G b p (Φ (Fin.last m)) * M₀) := by
        calc (∑ U ∈ Finset.univ.filter (fun U : Finset Λ => ¬Disjoint U S_prev),
              w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)))
            ≤ ∑ U ∈ S_prev.biUnion (fun z => Finset.univ.filter (fun U : Finset Λ => z ∈ U)),
                w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_filter fun U _ _ =>
                mul_nonneg (hw_nonneg _ _ _) (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ ∑ z ∈ S_prev, ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
                w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)) :=
              sum_biUnion_le_of_nonneg S_prev _ _ fun U =>
                mul_nonneg (hw_nonneg _ _ _) (pow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ ∑ z ∈ S_prev, (sltNorm G b p (Φ (Fin.last m)) * M₀) := by
              refine Finset.sum_le_sum fun z hz => ?_
              calc (∑ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
                    w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)))
                  ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
                      (‖Φ (Fin.last m) U‖ / stretchedExp b p (finsetDiam G U)) * M₀ :=
                    Finset.sum_le_sum fun U hU => hterm_le z hz U hU
                _ = (∑ U ∈ Finset.univ.filter (fun U : Finset Λ => z ∈ U),
                      ‖Φ (Fin.last m) U‖ / stretchedExp b p (finsetDiam G U)) * M₀ := by
                    rw [Finset.sum_mul]
                _ ≤ sltNorm G b p (Φ (Fin.last m)) * M₀ := by
                    refine mul_le_mul_of_nonneg_right ?_ hM₀_pos.le
                    refine le_trans (le_of_eq
                      (QuantumSpin.siteSltNorm_def G b p (Φ (Fin.last m)) z).symm) ?_
                    exact QuantumSpin.siteSltNorm_le_sltInteractionNorm G b p (Φ (Fin.last m)) z
          _ = (S_prev.card : ℝ) * (sltNorm G b p (Φ (Fin.last m)) * M₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hZ'_card : ∀ j : Fin m, 1 ≤ (Z' j).card := by
        intro j
        have hj := hZ'.2 j
        rw [Finset.not_disjoint_iff] at hj
        obtain ⟨z, hz, _⟩ := hj
        exact Finset.card_pos.mpr ⟨z, hz⟩
      have hS_prev_card : (S_prev.card : ℝ) ≤
          (2 : ℝ) ^ k * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ) := by
        calc (S_prev.card : ℝ)
            ≤ (2 : ℝ) ^ m * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ) :=
              card_union_biUnion_le hX Z' hZ'_card
          _ ≤ (2 : ℝ) ^ k * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le hm1))
                  (Nat.cast_nonneg _))
                (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
      calc (∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U S_prev),
            w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)))
          ≤ (S_prev.card : ℝ) * (sltNorm G b p (Φ (Fin.last m)) * M₀) := hsum_U
        _ ≤ ((2 : ℝ) ^ k * (X.card : ℝ) * ∏ j : Fin m, ((Z' j).card : ℝ)) *
              (sltNorm G b p (Φ (Fin.last m)) * M₀) :=
            mul_le_mul_of_nonneg_right hS_prev_card
              (mul_nonneg (QuantumSpin.sltInteractionNorm_nonneg G b p _) hM₀_pos.le)
        _ = ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
              ∏ j : Fin m, ((Z' j).card : ℝ) := by ring
    have hexp_shift : k - (m + 1) + 1 = k - m := by omega
    have hstep :
        (∑ Z ∈ Finset.univ.filter (PrefixChain X),
          (∏ j : Fin (m + 1), w Φ j (Z j)) *
            (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1)))) ≤
        ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
          ∑ Z' ∈ Finset.univ.filter (PrefixChain X),
            (∏ j : Fin m, w Φ' j (Z' j)) *
              (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m)) := by
      rw [hsplit_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun Z' hZ' => ?_
      have hnonneg_prefix :
          0 ≤ (∏ j : Fin m, w Φ' j (Z' j)) *
            (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1))) :=
        mul_nonneg (Finset.prod_nonneg fun j _ => hw_nonneg _ _ _)
          (Finset.prod_nonneg fun j _ => pow_nonneg (Nat.cast_nonneg _) _)
      calc ((∏ j : Fin m, w Φ' j (Z' j)) *
              (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1)))) *
            (∑ U ∈ Finset.univ.filter (fun U => ¬Disjoint U (X ∪ Finset.univ.biUnion Z')),
              w Φ (Fin.last m) U * (U.card : ℝ) ^ (k - (m + 1)))
          ≤ ((∏ j : Fin m, w Φ' j (Z' j)) *
              (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - (m + 1)))) *
            (((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
              ∏ j : Fin m, ((Z' j).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinner Z' hZ') hnonneg_prefix
        _ = ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
              ((∏ j : Fin m, w Φ' j (Z' j)) *
                ∏ j : Fin m, (((Z' j).card : ℝ) ^ (k - (m + 1)) * ((Z' j).card : ℝ))) := by
            rw [Finset.prod_mul_distrib]
            ring
        _ = ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
              ((∏ j : Fin m, w Φ' j (Z' j)) *
                ∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m)) := by
            congr 2
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← pow_succ, hexp_shift]
    have ih := sum_prefixChain_le G hb hp0 hM₀_pos hmom hX (Nat.le_of_succ_le hm1) Φ'
    calc (∑ Z ∈ Finset.univ.filter (PrefixChain X),
          (∏ j : Fin (m + 1), w Φ j (Z j)) *
            (∏ j : Fin (m + 1), ((Z j).card : ℝ) ^ (k - (m + 1))))
        ≤ ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
            ∑ Z' ∈ Finset.univ.filter (PrefixChain X),
              (∏ j : Fin m, w Φ' j (Z' j)) *
                (∏ j : Fin m, ((Z' j).card : ℝ) ^ (k - m)) := hstep
      _ ≤ ((2 : ℝ) ^ k * M₀) * (X.card : ℝ) * sltNorm G b p (Φ (Fin.last m)) *
            (((2 : ℝ) ^ k * M₀) ^ m * (X.card : ℝ) ^ m * ∏ j : Fin m, sltNorm G b p (Φ' j)) :=
          mul_le_mul_of_nonneg_left ih
            (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hM₀_pos.le)
              (Nat.cast_nonneg _)) (QuantumSpin.sltInteractionNorm_nonneg G b p _))
      _ = ((2 : ℝ) ^ k * M₀) ^ (m + 1) * (X.card : ℝ) ^ (m + 1) *
            ∏ j : Fin (m + 1), sltNorm G b p (Φ j) := by
          rw [pow_succ', pow_succ', Fin.prod_univ_castSucc]
          dsimp [Φ']
          ring

/-- **Multicommutator locality bound (`\label{lem:multi-commutator-with-two-observables}`,
`\eqref{eq:comm-SLT-two-obs}`)**: for disjoint regions `X, Y ⊂ Λ` in `G ∈ \mathcal{G}(D, \Cvol)`,
`(b, p)`-localized SLT Hamiltonians `A_j = H_{Φ_j}(Λ)`, and local observables `O ∈ A_X`,
`\tilde{O} ∈ A_Y`,
`‖[[A_{k-1}, [..., [A_0, O]...]], \tilde{O}]‖ ≤`
`C_k ‖O‖ ‖\tilde{O}‖ |X|^k χ_{b', p}(d(X, Y)) ∏_j ‖Φ_j‖_{b, p}`. -/
theorem norm_comm_iterComm_le {D : ℕ} {Cvol b b' p : ℝ} {k : ℕ}
    (hCvol : 0 ≤ Cvol) (hb' : 0 < b') (hb : b' < b) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hk : 1 ≤ k) :
    ∃ C_k > 0, ∀ {Λ S : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      [Fintype S] [DecidableEq S] (G : SimpleGraph Λ), G.Connected →
      IsVolumeGrowthGraph G D Cvol → ∀ {X Y : Finset Λ}
      (hX : X ⊆ Finset.univ) (hY : Y ⊆ Finset.univ), Disjoint X Y →
      ∀ (Φ : Fin k → TauCeti.QuantumSpin.Interaction ℂ Λ S)
        (O : LocalAlg S X) (Otilde : LocalAlg S Y),
      ‖comm (iterComm (fun j => (Φ j).localHamiltonian Finset.univ) (localEmbed hX O))
          (localEmbed hY Otilde)‖ ≤
        C_k * ‖O‖ * ‖Otilde‖ * (X.card : ℝ) ^ k * stretchedExp b' p (setDist G X Y) *
          ∏ j : Fin k, sltNorm G b p (Φ j) := by
  have hδ : 0 < b - b' := sub_pos.mpr hb
  obtain ⟨M₀, hM₀_pos, hmom⟩ := stretchedExp_moment_bound (D := D) hCvol hδ hp0 k
  let C_k : ℝ := (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ k * M₀) ^ k
  have hCk_pos : 0 < C_k :=
    mul_pos (pow_pos zero_lt_two _) (pow_pos (mul_pos (pow_pos zero_lt_two _) hM₀_pos) _)
  refine ⟨C_k, hCk_pos, fun {Λ S} _ _ _ _ _ G hG hvol {X Y} hX hY hXY Φ O Otilde => ?_⟩
  classical
  let term : (Fin k → Finset Λ) → LocalAlg S Finset.univ := fun Z =>
    comm (iterComm (fun j => localEmbed (Finset.subset_univ (Z j)) (Φ j (Z j))) (localEmbed hX O))
      (localEmbed hY Otilde)
  have hexpand :
      comm (iterComm (fun j => (Φ j).localHamiltonian Finset.univ) (localEmbed hX O))
        (localEmbed hY Otilde) =
      ∑ Z : Fin k → Finset Λ, term Z := by
    have hH : (fun j => (Φ j).localHamiltonian Finset.univ) =
        fun j => ∑ U ∈ (Finset.univ : Finset (Finset Λ)),
          localEmbed (Finset.subset_univ U) (Φ j U) := by
      funext j
      exact localHamiltonian_univ_eq_sum (Φ j)
    rw [hH, iterComm_sum, comm_sum_left]
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Finset Λ))) =
        Finset.univ := by
      ext Z
      simp
    rw [hpi]
  let ChainCond : (Fin k → Finset Λ) → Prop := fun Z =>
    PrefixChain X Z ∧ ¬Disjoint (X ∪ Finset.univ.biUnion Z) Y
  have hvanish : ∀ Z : Fin k → Finset Λ, ¬ChainCond Z → term Z = 0 := by
    intro Z hZ
    dsimp [ChainCond, PrefixChain] at hZ
    rw [not_and_or, not_forall] at hZ
    rcases hZ with ⟨l, hl⟩ | hdisjY
    · rw [not_not] at hl
      dsimp [term]
      rw [iterComm_localEmbed_eq_zero_of_disjoint hX O Z (fun j => Φ j (Z j)) hl, comm_zero_left]
    · rw [not_not] at hdisjY
      exact comm_iterComm_localEmbed_eq_zero_of_disjoint hX hY O Otilde Z
        (fun j => Φ j (Z j)) hdisjY
  have hfilter_eq : (∑ Z : Fin k → Finset Λ, term Z) =
      ∑ Z ∈ Finset.univ.filter ChainCond, term Z := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ ChainCond term]
    have hzero : (∑ Z ∈ Finset.univ.filter (fun Z => ¬ChainCond Z), term Z) = 0 :=
      Finset.sum_eq_zero fun Z hZ => hvanish Z (Finset.mem_filter.mp hZ).2
    rw [hzero, add_zero]
  have hterm_bound : ∀ Z ∈ Finset.univ.filter ChainCond,
      ‖term Z‖ ≤ (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * stretchedExp b' p (setDist G X Y) *
        ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j))) := by
    intro Z hZ
    rw [Finset.mem_filter] at hZ
    have hdist : setDist G X Y ≤ ∑ j : Fin k, finsetDiam G (Z j) :=
      setDist_le_sum_finsetDiam_of_chain G hG hXY Z hZ.2.1 hZ.2.2
    have hchi_le : ∏ j : Fin k, stretchedExp b' p (finsetDiam G (Z j)) ≤
        stretchedExp b' p (setDist G X Y) :=
      (stretchedExp_prod_le_stretchedExp_sum hb'.le hp0 hp1 _ fun j =>
        QuantumSpin.subsetDiam_nonneg G (Z j)).trans
        (QuantumSpin.stretchedExp_anti hb'.le hp0.le (QuantumSpin.setDist_nonneg G X Y) hdist)
    have hnorm_raw : ‖term Z‖ ≤ (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * ∏ j : Fin k, ‖Φ j (Z j)‖ := by
      calc ‖term Z‖
          ≤ 2 * ‖iterComm (fun j => localEmbed (Finset.subset_univ (Z j)) (Φ j (Z j)))
                (localEmbed hX O)‖ * ‖localEmbed hY Otilde‖ :=
            norm_comm_le _ _
        _ ≤ 2 * ((2 : ℝ) ^ k *
              (∏ j : Fin k, ‖localEmbed (Finset.subset_univ (Z j)) (Φ j (Z j))‖) *
              ‖localEmbed hX O‖) * ‖localEmbed hY Otilde‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left (norm_iterComm_le _ _) zero_le_two
        _ ≤ 2 * ((2 : ℝ) ^ k * (∏ j : Fin k, ‖Φ j (Z j)‖) * ‖O‖) * ‖Otilde‖ := by
            refine mul_le_mul ?_ (norm_localEmbed_le hY Otilde) (norm_nonneg _) ?_
            · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              refine mul_le_mul ?_ (norm_localEmbed_le hX O) (norm_nonneg _) ?_
              · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
                induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
                | empty => simp
                | insert j s hj ih =>
                  rw [Finset.prod_insert hj, Finset.prod_insert hj]
                  exact mul_le_mul (norm_localEmbed_le (Finset.subset_univ (Z j)) (Φ j (Z j))) ih
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
              · exact mul_nonneg (pow_nonneg zero_le_two _)
                  (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            · exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _))
        _ = (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * ∏ j : Fin k, ‖Φ j (Z j)‖ := by
            rw [pow_succ']
            ring
    have hprod_rewrite : (∏ j : Fin k, ‖Φ j (Z j)‖) =
        (∏ j : Fin k, stretchedExp b' p (finsetDiam G (Z j))) *
          ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [mul_div_cancel₀ _ (QuantumSpin.stretchedExp_pos b' p _).ne']
    calc ‖term Z‖
        ≤ (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * ∏ j : Fin k, ‖Φ j (Z j)‖ := hnorm_raw
      _ = (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ *
            ((∏ j : Fin k, stretchedExp b' p (finsetDiam G (Z j))) *
              ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j)))) := by
          rw [hprod_rewrite]
      _ ≤ (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ *
            (stretchedExp b' p (setDist G X Y) *
              ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j)))) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _)) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_right hchi_le
            (Finset.prod_nonneg fun j _ =>
              div_nonneg (norm_nonneg _) (QuantumSpin.stretchedExp_pos b' p _).le)
      _ = (2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * stretchedExp b' p (setDist G X Y) *
            ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j))) := by ring
  by_cases hX_empty : X = ∅
  · subst hX_empty
    have hchain_empty : Finset.univ.filter ChainCond = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro Z _ hZ
      have hzero := hZ.1 ⟨0, hk⟩
      have hfilt_empty : (Finset.univ.filter fun j : Fin k => j < ⟨0, hk⟩) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Nat.zero_le j.1
      rw [hfilt_empty, Finset.biUnion_empty, Finset.union_empty] at hzero
      exact hzero (disjoint_empty_right _)
    rw [hexpand, hfilter_eq, hchain_empty, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCk_pos.le (norm_nonneg _))
      (norm_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
      (QuantumSpin.stretchedExp_pos b' p _).le)
      (Finset.prod_nonneg fun j _ => QuantumSpin.sltInteractionNorm_nonneg G b p _)
  · have hX_card : 1 ≤ X.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX_empty)
    have hprefix_sum := sum_prefixChain_le G hb hp0 hM₀_pos (fun z Z hz => hmom G hvol z Z hz)
      hX_card le_rfl Φ
    simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one] at hprefix_sum
    have hsub_prefix :
        (Finset.univ.filter ChainCond : Finset (Fin k → Finset Λ)) ⊆
          Finset.univ.filter (PrefixChain X) := by
      intro Z hZ
      rw [Finset.mem_filter] at hZ ⊢
      exact ⟨Finset.mem_univ _, hZ.2.1⟩
    have hsum_le :
        (∑ Z ∈ Finset.univ.filter ChainCond,
          ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j)))) ≤
        ((2 : ℝ) ^ k * M₀) ^ k * (X.card : ℝ) ^ k * ∏ j : Fin k, sltNorm G b p (Φ j) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_prefix fun Z _ _ =>
        Finset.prod_nonneg fun j _ =>
          div_nonneg (norm_nonneg _) (QuantumSpin.stretchedExp_pos b' p _).le).trans hprefix_sum
    rw [hexpand, hfilter_eq]
    calc ‖∑ Z ∈ Finset.univ.filter ChainCond, term Z‖
        ≤ ∑ Z ∈ Finset.univ.filter ChainCond, ‖term Z‖ := norm_sum_le _ _
      _ ≤ ∑ Z ∈ Finset.univ.filter ChainCond,
            ((2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * stretchedExp b' p (setDist G X Y) *
              ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j)))) :=
          Finset.sum_le_sum hterm_bound
      _ = ((2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * stretchedExp b' p (setDist G X Y)) *
            ∑ Z ∈ Finset.univ.filter ChainCond,
              ∏ j : Fin k, (‖Φ j (Z j)‖ / stretchedExp b' p (finsetDiam G (Z j))) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2 : ℝ) ^ (k + 1) * ‖O‖ * ‖Otilde‖ * stretchedExp b' p (setDist G X Y)) *
            (((2 : ℝ) ^ k * M₀) ^ k * (X.card : ℝ) ^ k * ∏ j : Fin k, sltNorm G b p (Φ j)) :=
          mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))
              (norm_nonneg _)) (QuantumSpin.stretchedExp_pos b' p _).le)
      _ = C_k * ‖O‖ * ‖Otilde‖ * (X.card : ℝ) ^ k * stretchedExp b' p (setDist G X Y) *
            ∏ j : Fin k, sltNorm G b p (Φ j) := by
          dsimp [C_k]
          ring

end MainTheorem

end Papers.arxiv_2610_25249
