module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_07380.QuantumRealization
public import Papers.arxiv_2609_07380.Wirings

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Multi-Copy Parallel Wirings, Tripartite XOR Wiring, AND Wiring, and Tensor Powers

Concrete multi-copy classical wirings and tensor powers (`Section 3` Eq. `\label{wiring}`,
`Section 4` Eq. `\label{and_wiring}`, and `Section 5` Eq. `\label{catalyst}`) in Bora Ulu, Mirjam
Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic Superactivation of Genuine Multipartite
Nonlocality* (`arXiv:2609.07380v1`):

1. **Parallel two-box wirings and quantum realizability (`parallelOrderedWiring`,
   `isQuantumBehaviour_parallelOrderedWiring`)**: Non-adaptive two-box wirings preserve quantum
   behaviours (`𝒬_K`) via tensor-product states and coarse-grained Kronecker POVMs.
2. **Tripartite XOR wiring (`tripartiteXorWiring`, Eq. `\label{wiring}`, Figure 1b)**: Parallel
   wiring of two tripartite binary boxes outputting `a₁ k + a₂ k : Fin 2`, preserving `𝒩𝒮_3`,
   `ℒ_3`, and `𝒬_3`.
3. **`m`-copy multiplicative / AND wiring (`multiCopyAndWiring`, Eq. `\label{and_wiring}`,
   Figure 2)**: Parallel wiring of `m` copies of a `K`-partite box with commutative monoid output
   alphabets (bitwise Boolean AND on `Fin 2` and `Fin r → Fin 2`), with multilinearity and
   preservation of `𝒩𝒮_K`, `ℒ_K`, and `𝒬_K`.
4. **`m`-fold tensor power (`tensorPower`, `P^{\otimes m}`, Eq. `\label{catalyst}`)**: Joint
   behaviour of `m` independent copies of a `K`-partite box, preserving `IsBehaviour`, `𝒩𝒮_K`,
   `ℒ_K`, and `𝒬_K`, with `0`-copy and `1`-copy biseparability lemmas.

## Main declarations

- `Papers.arxiv_2609_07380.parallelOrderedWiring`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_parallelOrderedWiring`.
- `Papers.arxiv_2609_07380.tripartiteXorOrderedWiring`,
  `Papers.arxiv_2609_07380.tripartiteXorWiring`,
  `Papers.arxiv_2609_07380.tripartiteXorWiring_apply`,
  `Papers.arxiv_2609_07380.isNonSignalling_tripartiteXorWiring`,
  `Papers.arxiv_2609_07380.isLocal_tripartiteXorWiring`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_tripartiteXorWiring`.
- `Papers.arxiv_2609_07380.mulOrderedWiring`,
  `Papers.arxiv_2609_07380.multiCopyAndWiring`,
  `Papers.arxiv_2609_07380.multiCopyAndWiring_linear`,
  `Papers.arxiv_2609_07380.isNonSignalling_multiCopyAndWiring`,
  `Papers.arxiv_2609_07380.isLocal_multiCopyAndWiring`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_multiCopyAndWiring`,
  `Papers.arxiv_2609_07380.fin2_prod_eq_ite_all_one`.
- `Papers.arxiv_2609_07380.tensorPower`,
  `Papers.arxiv_2609_07380.isBehaviour_tensorPower`,
  `Papers.arxiv_2609_07380.isNonSignalling_tensorPower`,
  `Papers.arxiv_2609_07380.isLocal_tensorPower`,
  `Papers.arxiv_2609_07380.isQuantumBehaviour_tensorPower`,
  `Papers.arxiv_2609_07380.isBiseparableNS_tensorPower_zero`,
  `Papers.arxiv_2609_07380.isBiseparableNS_tensorPower_one`.

## Source correspondence

- `paper__.tex`, Section 3 (`\label{wiring}`, lines 212–215),
  Section 4 (`\label{and_wiring}`, lines 336–339), and Section 5 (`\label{catalyst}`, lines
  384–390).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2609_07380

/-! ### 1. Parallel two-box wirings and quantum realizability -/

section ParallelQuantumWiring

/-- Parallel (non-adaptive) two-box ordered wiring: each party `i : Fin K` independently maps its
external input `x i` to box-1 input `g₁ i (x i)` and box-2 input `g₂ i (x i)`, then combines
outcomes via `out i (x i) a₁ a₂`. -/
def parallelOrderedWiring {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i) :
    OrderedWiring X₁ A₁ X₂ A₂ X A where
  party := fun i ↦ .firstThenSecond (g₁ i) (fun x _ ↦ g₂ i x) (out i)

@[simp] theorem parallelOrderedWiring_party {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i) (i : Fin K) :
    (parallelOrderedWiring g₁ g₂ out).party i =
      .firstThenSecond (g₁ i) (fun x _ ↦ g₂ i x) (out i) := by rfl

@[simp] theorem parallelOrderedWiring_box1Input {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i) (x : ∀ i, X i) (a₂ : ∀ i, A₂ i) :
    (parallelOrderedWiring g₁ g₂ out).box1Input x a₂ = fun i ↦ g₁ i (x i) := by
  ext i; simp

@[simp] theorem parallelOrderedWiring_box2Input {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i) (x : ∀ i, X i) (a₁ : ∀ i, A₁ i) :
    (parallelOrderedWiring g₁ g₂ out).box2Input x a₁ = fun i ↦ g₂ i (x i) := by
  ext i; simp

@[simp] theorem parallelOrderedWiring_finalOutput {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i) (x : ∀ i, X i)
    (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i) :
    (parallelOrderedWiring g₁ g₂ out).finalOutput x a₁ a₂ =
      fun i ↦ out i (x i) (a₁ i) (a₂ i) := by
  ext i; simp

/-- Every parallel (non-adaptive) two-box wiring preserves quantum-realizable behaviours (`𝒬_K`). -/
theorem isQuantumBehaviour_parallelOrderedWiring.{u} {K : ℕ} {X₁ A₁ X₂ A₂ X A : Fin K → Type*}
    [∀ i, Fintype (A₁ i)] [∀ i, Fintype (A₂ i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (g₁ : ∀ i, X i → X₁ i) (g₂ : ∀ i, X i → X₂ i)
    (out : ∀ i, X i → A₁ i → A₂ i → A i)
    {P₁ : Behaviour X₁ A₁} {P₂ : Behaviour X₂ A₂}
    (hP₁ : IsQuantumBehaviour.{u} P₁) (hP₂ : IsQuantumBehaviour.{u} P₂) :
    IsQuantumBehaviour.{u} ((parallelOrderedWiring g₁ g₂ out).apply P₁ P₂) := by
  classical
  obtain ⟨d₁, hfin₁, hdec₁, ρ₁, M₁, hρ₁, rfl⟩ := (isQuantumBehaviour_iff.{u} P₁).mp hP₁
  obtain ⟨d₂, hfin₂, hdec₂, ρ₂, M₂, hρ₂, rfl⟩ := (isQuantumBehaviour_iff.{u} P₂).mp hP₂
  let d : Fin K → Type u := fun i ↦ d₁ i × d₂ i
  let eD : (∀ i, d i) ≃ (∀ i, d₁ i) × (∀ i, d₂ i) :=
    { toFun := fun u ↦ (fun i ↦ (u i).1, fun i ↦ (u i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let ρ : CStarMatrix (∀ i, d i) (∀ i, d i) ℂ :=
    CStarMatrix.ofMatrix ((Matrix.kronecker (CStarMatrix.ofMatrix.symm ρ₁)
      (CStarMatrix.ofMatrix.symm ρ₂)).submatrix eD eD)
  have hρ_nonneg : 0 ≤ ρ := by
    rw [CStarMatrix.nonneg_iff_posSemidef]
    exact ((CStarMatrix.nonneg_iff_posSemidef.mp hρ₁.nonneg).kronecker
      (CStarMatrix.nonneg_iff_posSemidef.mp hρ₂.nonneg)).submatrix eD
  have hρ_tr : CStarMatrix.trace ρ = 1 := by
    have h0 : CStarMatrix.trace ρ =
        ∑ u : ∀ i, d i, CStarMatrix.ofMatrix.symm ρ₁ (eD u).1 (eD u).1 *
          CStarMatrix.ofMatrix.symm ρ₂ (eD u).2 (eD u).2 := rfl
    rw [h0, Equiv.sum_comp eD (fun p ↦ CStarMatrix.ofMatrix.symm ρ₁ p.1 p.1 *
        CStarMatrix.ofMatrix.symm ρ₂ p.2 p.2), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have htr1 : ∑ u, CStarMatrix.ofMatrix.symm ρ₁ u u = 1 := hρ₁.trace_eq_one
    have htr2 : ∑ u, CStarMatrix.ofMatrix.symm ρ₂ u u = 1 := hρ₂.trace_eq_one
    rw [htr1, htr2, mul_one]
  let kronElem : ∀ i, X₁ i → A₁ i → X₂ i → A₂ i → CStarMatrix (d i) (d i) ℂ :=
    fun i x₁ b₁ x₂ b₂ ↦ CStarMatrix.ofMatrix
      (Matrix.kronecker (CStarMatrix.ofMatrix.symm (M₁ i x₁ b₁))
        (CStarMatrix.ofMatrix.symm (M₂ i x₂ b₂)))
  have hkron_nonneg : ∀ i x₁ b₁ x₂ b₂, 0 ≤ kronElem i x₁ b₁ x₂ b₂ :=
    fun i x₁ b₁ x₂ b₂ ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
      ((CStarMatrix.nonneg_iff_posSemidef.mp ((M₁ i x₁).nonneg b₁)).kronecker
        (CStarMatrix.nonneg_iff_posSemidef.mp ((M₂ i x₂).nonneg b₂)))
  let M : ∀ i, X i → QuantumInformation.QuantumObservable (d i) (A i) := fun i x ↦
    ⟨fun a ↦ ∑ b₁ : A₁ i, ∑ b₂ : A₂ i,
        if a = out i x b₁ b₂ then kronElem i (g₁ i x) b₁ (g₂ i x) b₂ else 0,
      fun a ↦ Finset.sum_nonneg fun b₁ _ ↦ Finset.sum_nonneg fun b₂ _ ↦ by
        split_ifs
        exacts [hkron_nonneg i (g₁ i x) b₁ (g₂ i x) b₂, le_rfl],
      by
        rw [Finset.sum_comm]
        have hswap : (∑ b₁ : A₁ i, ∑ a : A i, ∑ b₂ : A₂ i,
            if a = out i x b₁ b₂ then kronElem i (g₁ i x) b₁ (g₂ i x) b₂ else 0) =
            ∑ b₁ : A₁ i, ∑ b₂ : A₂ i, kronElem i (g₁ i x) b₁ (g₂ i x) b₂ := by
          refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
          simp
        rw [hswap]
        ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
        have hk_apply : ∀ b₁ b₂, kronElem i (g₁ i x) b₁ (g₂ i x) b₂ (u₁, u₂) (v₁, v₂) =
            M₁ i (g₁ i x) b₁ u₁ v₁ * M₂ i (g₂ i x) b₂ u₂ v₂ := fun _ _ ↦ rfl
        simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply, hk_apply]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have h1 := congrArg (fun Z : CStarMatrix (d₁ i) (d₁ i) ℂ ↦ Z u₁ v₁)
          (M₁ i (g₁ i x)).sum_eq_one
        have h2 := congrArg (fun Z : CStarMatrix (d₂ i) (d₂ i) ℂ ↦ Z u₂ v₂)
          (M₂ i (g₂ i x)).sum_eq_one
        simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply] at h1 h2
        rw [h1, h2]
        by_cases h12 : u₁ = v₁ <;> by_cases h22 : u₂ = v₂ <;> simp [Prod.ext_iff, h12, h22]⟩
  refine (isQuantumBehaviour_iff.{u} _).mpr
    ⟨d, inferInstance, inferInstance, ρ, M,
      (CStarMatrix.isDensityMatrix_iff ρ).mpr ⟨hρ_nonneg, hρ_tr⟩, ?_⟩
  ext a x
  rw [OrderedWiring.apply_def, quantumBehaviour_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  let eA : (∀ i, A₁ i × A₂ i) ≃ (∀ i, A₁ i) × (∀ i, A₂ i) :=
    { toFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
      invFun := fun q i ↦ (q.1 i, q.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpovm : piPOVMElement M a x =
      ∑ a₁ : ∀ i, A₁ i, ∑ a₂ : ∀ i, A₂ i,
        if a = (fun i ↦ out i (x i) (a₁ i) (a₂ i)) then
          CStarMatrix.ofMatrix
            ((Matrix.kronecker
              (CStarMatrix.ofMatrix.symm (piPOVMElement M₁ a₁ (fun i ↦ g₁ i (x i))))
              (CStarMatrix.ofMatrix.symm (piPOVMElement M₂ a₂ (fun i ↦ g₂ i (x i))))).submatrix
              eD eD)
        else 0 := by
    ext u v
    rw [piPOVMElement_apply]
    have hsite : ∀ i : Fin K, M i (x i) (a i) (u i) (v i) =
        ∑ p : A₁ i × A₂ i,
          if a i = out i (x i) p.1 p.2 then
            M₁ i (g₁ i (x i)) p.1 (u i).1 (v i).1 * M₂ i (g₂ i (x i)) p.2 (u i).2 (v i).2
          else 0 := by
      intro i
      change (∑ b₁ : A₁ i, ∑ b₂ : A₂ i,
          if a i = out i (x i) b₁ b₂ then kronElem i (g₁ i (x i)) b₁ (g₂ i (x i)) b₂ else 0)
            (u i) (v i) = _
      rw [← Fintype.sum_prod_type', CStarMatrix.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> rfl
    simp_rw [hsite]
    rw [Fintype.prod_sum, ← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
    simp only [CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    by_cases ha : a = fun i ↦ out i (x i) (a₁ i) (a₂ i)
    · simp only [ha, ↓reduceIte, eA, Equiv.coe_fn_symm_mk, CStarMatrix.ofMatrix_apply,
        Matrix.submatrix_apply, Finset.prod_mul_distrib]
      rw [← piPOVMElement_apply, ← piPOVMElement_apply]
      rfl
    · have hex : ∃ i, a i ≠ out i (x i) (a₁ i) (a₂ i) := by
        by_contra hall; push Not at hall; exact ha (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      simp only [ha, ↓reduceIte, CStarMatrix.zero_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp [eA, hi₀]
  have htr_prod : ∀ (a₁ : ∀ i, A₁ i) (a₂ : ∀ i, A₂ i),
      CStarMatrix.trace (ρ * CStarMatrix.ofMatrix
        ((Matrix.kronecker
          (CStarMatrix.ofMatrix.symm (piPOVMElement M₁ a₁ (fun i ↦ g₁ i (x i))))
          (CStarMatrix.ofMatrix.symm (piPOVMElement M₂ a₂ (fun i ↦ g₂ i (x i))))).submatrix
          eD eD)) =
      CStarMatrix.trace (ρ₁ * piPOVMElement M₁ a₁ (fun i ↦ g₁ i (x i))) *
        CStarMatrix.trace (ρ₂ * piPOVMElement M₂ a₂ (fun i ↦ g₂ i (x i))) := by
    intro a₁ a₂
    let Q₁ := piPOVMElement M₁ a₁ (fun i ↦ g₁ i (x i))
    let Q₂ := piPOVMElement M₂ a₂ (fun i ↦ g₂ i (x i))
    have hL : CStarMatrix.trace (ρ * CStarMatrix.ofMatrix
        ((Matrix.kronecker (CStarMatrix.ofMatrix.symm Q₁)
          (CStarMatrix.ofMatrix.symm Q₂)).submatrix eD eD)) =
        ∑ u : ∀ i, d i, ∑ v : ∀ i, d i,
          (CStarMatrix.ofMatrix.symm ρ₁ (eD u).1 (eD v).1 *
            CStarMatrix.ofMatrix.symm ρ₂ (eD u).2 (eD v).2) *
          (CStarMatrix.ofMatrix.symm Q₁ (eD v).1 (eD u).1 *
            CStarMatrix.ofMatrix.symm Q₂ (eD v).2 (eD u).2) := rfl
    rw [hL, Equiv.sum_comp eD (fun p ↦ ∑ v : ∀ i, d i,
        (CStarMatrix.ofMatrix.symm ρ₁ p.1 (eD v).1 *
          CStarMatrix.ofMatrix.symm ρ₂ p.2 (eD v).2) *
        (CStarMatrix.ofMatrix.symm Q₁ (eD v).1 p.1 *
          CStarMatrix.ofMatrix.symm Q₂ (eD v).2 p.2))]
    have hinner : ∀ p : (∀ i, d₁ i) × (∀ i, d₂ i),
        (∑ v : ∀ i, d i,
          (CStarMatrix.ofMatrix.symm ρ₁ p.1 (eD v).1 *
            CStarMatrix.ofMatrix.symm ρ₂ p.2 (eD v).2) *
          (CStarMatrix.ofMatrix.symm Q₁ (eD v).1 p.1 *
            CStarMatrix.ofMatrix.symm Q₂ (eD v).2 p.2)) =
        (∑ v₁ : ∀ i, d₁ i, CStarMatrix.ofMatrix.symm ρ₁ p.1 v₁ *
          CStarMatrix.ofMatrix.symm Q₁ v₁ p.1) *
        (∑ v₂ : ∀ i, d₂ i, CStarMatrix.ofMatrix.symm ρ₂ p.2 v₂ *
          CStarMatrix.ofMatrix.symm Q₂ v₂ p.2) := by
      intro p
      rw [Equiv.sum_comp eD (fun q ↦
        (CStarMatrix.ofMatrix.symm ρ₁ p.1 q.1 * CStarMatrix.ofMatrix.symm ρ₂ p.2 q.2) *
        (CStarMatrix.ofMatrix.symm Q₁ q.1 p.1 * CStarMatrix.ofMatrix.symm Q₂ q.2 p.2)),
        Fintype.sum_prod_type]
      have h_rearrange : ∀ (v₁ : ∀ i, d₁ i) (v₂ : ∀ i, d₂ i),
          (CStarMatrix.ofMatrix.symm ρ₁ p.1 v₁ * CStarMatrix.ofMatrix.symm ρ₂ p.2 v₂) *
            (CStarMatrix.ofMatrix.symm Q₁ v₁ p.1 * CStarMatrix.ofMatrix.symm Q₂ v₂ p.2) =
          (CStarMatrix.ofMatrix.symm ρ₁ p.1 v₁ * CStarMatrix.ofMatrix.symm Q₁ v₁ p.1) *
            (CStarMatrix.ofMatrix.symm ρ₂ p.2 v₂ * CStarMatrix.ofMatrix.symm Q₂ v₂ p.2) :=
        fun _ _ ↦ by ring
      simp_rw [h_rearrange, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [hpovm, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [CStarMatrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [CStarMatrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  split_ifs with ha
  · rw [htr_prod a₁ a₂]
    have him₁ : (CStarMatrix.trace (ρ₁ * piPOVMElement M₁ a₁ (fun i ↦ g₁ i (x i)))).im = 0 :=
      (Complex.nonneg_iff.mp (trace_mul_piPOVMElement_nonneg hρ₁ M₁ a₁ _)).2.symm
    have him₂ : (CStarMatrix.trace (ρ₂ * piPOVMElement M₂ a₂ (fun i ↦ g₂ i (x i)))).im = 0 :=
      (Complex.nonneg_iff.mp (trace_mul_piPOVMElement_nonneg hρ₂ M₂ a₂ _)).2.symm
    simp [quantumBehaviour_def, Complex.mul_re, him₁, him₂]
  · simp

end ParallelQuantumWiring

/-! ### 2. Tripartite XOR wiring (`\label{wiring}`, Figure 1b) -/

section TripartiteXorWiring

/-- The tripartite XOR wiring (`\label{wiring}`, Figure 1b) as an `OrderedWiring`: each party
`k : Fin 3` forwards its binary input `x k` to both boxes and outputs `a₁ k + a₂ k : Fin 2`. -/
def tripartiteXorOrderedWiring :
    OrderedWiring (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)
      (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)
      (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  parallelOrderedWiring (fun _ x ↦ x) (fun _ x ↦ x) (fun _ _ a₁ a₂ ↦ a₁ + a₂)

/-- Application of the tripartite XOR wiring `\mathcal{V}[P₁, P₂]`. -/
def tripartiteXorWiring
    (P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2) :=
  tripartiteXorOrderedWiring.apply P₁ P₂

/-- Explicit convolution formula for `tripartiteXorWiring`:
`𝒱[P₁, P₂](a | x) = ∑ a₁, P₁(a₁ | x) * P₂(a - a₁ | x)`. -/
theorem tripartiteXorWiring_apply
    (P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (a x : Fin 3 → Fin 2) :
    tripartiteXorWiring P₁ P₂ a x =
      ∑ a₁ : Fin 3 → Fin 2, P₁ a₁ x * P₂ (fun k ↦ a k - a₁ k) x := by
  rw [tripartiteXorWiring, tripartiteXorOrderedWiring, OrderedWiring.apply_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have hiff : ∀ a₂ : Fin 3 → Fin 2,
      (a = fun k ↦ a₁ k + a₂ k) ↔ a₂ = fun k ↦ a k - a₁ k := by
    intro a₂
    constructor
    · intro h
      exact funext fun k ↦ eq_sub_of_add_eq' (congrFun h k).symm
    · rintro rfl
      exact funext fun k ↦ (add_sub_cancel (a₁ k) (a k)).symm
  have hrew : (∑ a₂ : Fin 3 → Fin 2,
      if a = fun k ↦ a₁ k + a₂ k then P₁ a₁ x * P₂ a₂ x else 0) =
      ∑ a₂ : Fin 3 → Fin 2,
        if a₂ = fun k ↦ a k - a₁ k then P₁ a₁ x * P₂ a₂ x else 0 := by
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have ha₂ := hiff a₂
    split_ifs <;> tauto
  rw [hrew, Finset.sum_ite_eq']
  simp

/-- Left linearity of `tripartiteXorWiring`. -/
theorem tripartiteXorWiring_linear_left {m : ℕ} (q : Fin m → ℝ)
    (P₁ : Fin m → Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    tripartiteXorWiring (fun a x ↦ ∑ l, q l * P₁ l a x) P₂ =
      fun a x ↦ ∑ l, q l * tripartiteXorWiring (P₁ l) P₂ a x :=
  tripartiteXorOrderedWiring.apply_linear_left q P₁ P₂

/-- Right linearity of `tripartiteXorWiring`. -/
theorem tripartiteXorWiring_linear_right {m : ℕ}
    (P₁ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2))
    (q : Fin m → ℝ)
    (P₂ : Fin m → Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)) :
    tripartiteXorWiring P₁ (fun a x ↦ ∑ l, q l * P₂ l a x) =
      fun a x ↦ ∑ l, q l * tripartiteXorWiring P₁ (P₂ l) a x :=
  tripartiteXorOrderedWiring.apply_linear_right P₁ q P₂

/-- The tripartite XOR wiring preserves non-signalling distributions (`𝒩𝒮_3`). -/
theorem isNonSignalling_tripartiteXorWiring
    {P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    IsNonSignalling (tripartiteXorWiring P₁ P₂) :=
  tripartiteXorOrderedWiring.isNonSignalling hP₁ hP₂

/-- The tripartite XOR wiring preserves local distributions (`ℒ_3`). -/
theorem isLocal_tripartiteXorWiring
    {P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP₁ : IsLocal P₁) (hP₂ : IsLocal P₂) :
    IsLocal (tripartiteXorWiring P₁ P₂) :=
  tripartiteXorOrderedWiring.isLocal hP₁ hP₂

/-- The tripartite XOR wiring preserves quantum-realizable distributions (`𝒬_3`). -/
theorem isQuantumBehaviour_tripartiteXorWiring.{u}
    {P₁ P₂ : Behaviour (fun _ : Fin 3 ↦ Fin 2) (fun _ : Fin 3 ↦ Fin 2)}
    (hP₁ : IsQuantumBehaviour.{u} P₁) (hP₂ : IsQuantumBehaviour.{u} P₂) :
    IsQuantumBehaviour.{u} (tripartiteXorWiring P₁ P₂) :=
  isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _ hP₁ hP₂

end TripartiteXorWiring

/-! ### 3. `m`-copy multiplicative / AND wiring (`\label{and_wiring}`, Figure 2) -/

section MultiCopyAndWiring

/-- Two-box step wiring for `multiCopyAndWiring`: each party `k : Fin K` forwards its input `x k`
to both boxes and multiplies the two outcomes `b₁ * b₂` in `A k` (on `Fin 2` and `Fin r → Fin 2`,
multiplication is componentwise Boolean AND with identity `1`). -/
def mulOrderedWiring {K : ℕ} (X A : Fin K → Type*) [∀ i, Mul (A i)] :
    OrderedWiring X A X A X A :=
  parallelOrderedWiring (fun _ x ↦ x) (fun _ x ↦ x) (fun _ _ b₁ b₂ ↦ b₁ * b₂)

/-- Parallel wiring of `m` copies of a `K`-partite box where each party `k : Fin K` forwards input
`x k` to all `m` copies and forms the product `∏ j : Fin m, as j k` in `A k` (on `Fin 2` and
`Fin r → Fin 2`, this is the `1`-neutral componentwise Boolean AND gate of Eq. `\label{and_wiring}`,
Figure 2). -/
def multiCopyAndWiring {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin m → Behaviour X A) : Behaviour X A :=
  fun a x ↦ ∑ as : Fin m → ∀ i, A i,
    if a = (fun i ↦ ∏ j : Fin m, as j i) then
      ∏ j : Fin m, P j (as j) x
    else 0

/-- Definitional unfolding of `multiCopyAndWiring`. -/
theorem multiCopyAndWiring_def {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin m → Behaviour X A) (a : ∀ i, A i) (x : ∀ i, X i) :
    multiCopyAndWiring m P a x = ∑ as : Fin m → ∀ i, A i,
      if a = (fun i ↦ ∏ j : Fin m, as j i) then
        ∏ j : Fin m, P j (as j) x
      else 0 := by rfl

/-- On `Fin 2`, the product `∏ j : Fin m, b j` equals `1` iff `∀ j, b j = 1` (and `0` otherwise),
matching the Boolean AND gate `b_1 ∧ ⋯ ∧ b_m` of Eq. `\label{and_wiring}`. -/
theorem fin2_prod_eq_ite_all_one {m : ℕ} (b : Fin m → Fin 2) :
    (∏ j : Fin m, b j) = if ∀ j : Fin m, b j = 1 then (1 : Fin 2) else 0 := by
  split_ifs with hall
  · exact Finset.prod_eq_one fun j _ ↦ hall j
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hj₀0 : b j₀ = (0 : Fin 2) := by
      rcases h : b j₀ with ⟨v, hv⟩
      have hv0 : v = 0 := by
        by_contra hv1
        have : v = 1 := by omega
        exact hj₀ (h ▸ Fin.ext this)
      exact Fin.ext hv0
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j₀), hj₀0, zero_mul]

/-- Zero-copy base case of `multiCopyAndWiring`: outputs `1` deterministically for every party. -/
theorem multiCopyAndWiring_zero {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (P : Fin 0 → Behaviour X A) :
    multiCopyAndWiring 0 P = detBehaviour (fun _ _ ↦ (1 : A _)) := by
  ext a x
  simp [multiCopyAndWiring_def, detBehaviour_def]

/-- Inductive step for `multiCopyAndWiring` via the 2-box `mulOrderedWiring`. -/
theorem multiCopyAndWiring_succ {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin (m + 1) → Behaviour X A) :
    multiCopyAndWiring (m + 1) P =
      (mulOrderedWiring X A).apply (P 0) (multiCopyAndWiring m (fun j ↦ P j.succ)) := by
  ext a x
  rw [multiCopyAndWiring_def,
    ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ∀ i, A i)),
    Fintype.sum_prod_type, mulOrderedWiring, OrderedWiring.apply_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput, multiCopyAndWiring_def]
  refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  have hpull : ∀ a₂ : ∀ i, A i,
      P 0 a₀ x * (∑ as : Fin m → ∀ i, A i,
        if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
          ∏ j : Fin m, P j.succ (as j) x
        else 0) =
      ∑ as : Fin m → ∀ i, A i,
        if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
          P 0 a₀ x * ∏ j : Fin m, P j.succ (as j) x
        else 0 := by
    intro a₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun as _ ↦ ?_
    split_ifs <;> ring
  have hswap : (∑ a₂ : ∀ i, A i,
      if a = (fun i ↦ a₀ i * a₂ i) then
        P 0 a₀ x * (∑ as : Fin m → ∀ i, A i,
          if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
            ∏ j : Fin m, P j.succ (as j) x
          else 0)
      else 0) =
      ∑ as : Fin m → ∀ i, A i, ∑ a₂ : ∀ i, A i,
        if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
          if a = (fun i ↦ a₀ i * a₂ i) then
            P 0 a₀ x * ∏ j : Fin m, P j.succ (as j) x
          else 0
        else 0 := by
    have h1 : ∀ a₂ : ∀ i, A i,
        (if a = (fun i ↦ a₀ i * a₂ i) then
          P 0 a₀ x * (∑ as : Fin m → ∀ i, A i,
            if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
              ∏ j : Fin m, P j.succ (as j) x
            else 0)
        else 0) =
        ∑ as : Fin m → ∀ i, A i,
          if a₂ = (fun i ↦ ∏ j : Fin m, as j i) then
            if a = (fun i ↦ a₀ i * a₂ i) then
              P 0 a₀ x * ∏ j : Fin m, P j.succ (as j) x
            else 0
          else 0 := by
      intro a₂
      rw [hpull a₂]
      by_cases ha : a = (fun i ↦ a₀ i * a₂ i)
      · simp only [ha, ↓reduceIte]
      · simp only [ha, ↓reduceIte]
        exact (Finset.sum_eq_zero fun as _ ↦ by split_ifs <;> rfl).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
  symm
  rw [hswap]
  refine Finset.sum_congr rfl fun as _ ↦ ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- Multilinearity of `multiCopyAndWiring` under finite linear combinations in each copy
(used in Eq. `\label{wired_dist_appendA}`). -/
theorem multiCopyAndWiring_linear {K m r : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (q : Fin m → Fin r → ℝ) (Q : Fin m → Fin r → Behaviour X A) :
    multiCopyAndWiring m (fun j a x ↦ ∑ l : Fin r, q j l * Q j l a x) =
      fun a x ↦ ∑ ls : Fin m → Fin r,
        (∏ j : Fin m, q j (ls j)) * multiCopyAndWiring m (fun j ↦ Q j (ls j)) a x := by
  ext a x
  simp only [multiCopyAndWiring_def]
  have hexp : ∀ as : Fin m → ∀ i, A i,
      (if a = (fun i ↦ ∏ j : Fin m, as j i) then
        ∏ j : Fin m, ∑ l : Fin r, q j l * Q j l (as j) x
      else 0) =
      ∑ ls : Fin m → Fin r,
        if a = (fun i ↦ ∏ j : Fin m, as j i) then
          (∏ j : Fin m, q j (ls j)) * (∏ j : Fin m, Q j (ls j) (as j) x)
        else 0 := by
    intro as
    by_cases ha : a = (fun i ↦ ∏ j : Fin m, as j i)
    · simp only [ha, ↓reduceIte]
      rw [Fintype.prod_sum (fun j (l : Fin r) ↦ q j l * Q j l (as j) x)]
      refine Finset.sum_congr rfl fun ls _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    · simp [ha]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ls _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun as _ ↦ ?_
  split_ifs <;> ring

/-- The `m`-copy multiplicative / AND wiring preserves non-signalling distributions (`𝒩𝒮_K`). -/
theorem isNonSignalling_multiCopyAndWiring {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin m → Behaviour X A) (hP : ∀ j, IsNonSignalling (P j)) :
    IsNonSignalling (multiCopyAndWiring m P) := by
  have _ : ∀ i, Nonempty (A i) := fun i ↦ ⟨1⟩
  induction m with
  | zero =>
    rw [multiCopyAndWiring_zero]
    exact isNonSignalling_detBehaviour _
  | succ m ih =>
    rw [multiCopyAndWiring_succ]
    exact (mulOrderedWiring X A).isNonSignalling (hP 0)
      (ih (fun j ↦ P j.succ) (fun j ↦ hP j.succ))

/-- The `m`-copy multiplicative / AND wiring preserves local distributions (`ℒ_K`). -/
theorem isLocal_multiCopyAndWiring {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin m → Behaviour X A) (hP : ∀ j, IsLocal (P j)) :
    IsLocal (multiCopyAndWiring m P) := by
  induction m with
  | zero =>
    rw [multiCopyAndWiring_zero]
    exact isLocal_detBehaviour _
  | succ m ih =>
    rw [multiCopyAndWiring_succ]
    exact (mulOrderedWiring X A).isLocal (hP 0)
      (ih (fun j ↦ P j.succ) (fun j ↦ hP j.succ))

/-- The `m`-copy multiplicative / AND wiring preserves quantum-realizable distributions (`𝒬_K`). -/
theorem isQuantumBehaviour_multiCopyAndWiring.{u} {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, CommMonoid (A i)]
    (m : ℕ) (P : Fin m → Behaviour X A) (hP : ∀ j, IsQuantumBehaviour.{u} (P j)) :
    IsQuantumBehaviour.{u} (multiCopyAndWiring m P) := by
  induction m with
  | zero =>
    rw [multiCopyAndWiring_zero]
    exact isQuantumBehaviour_detBehaviour.{u} _
  | succ m ih =>
    rw [multiCopyAndWiring_succ, mulOrderedWiring]
    exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _ (hP 0)
      (ih (fun j ↦ P j.succ) (fun j ↦ hP j.succ))

end MultiCopyAndWiring

/-! ### 4. `m`-fold tensor power `P^{\otimes m}` -/

section TensorPower

/-- Joint `K`-partite behaviour `P^{\otimes m}` of `m` independent copies of `P`, with local input
alphabet `Fin m → X i` and local output alphabet `Fin m → A i` (`Section 5`, Eq.
`\label{catalyst}`). -/
def tensorPower {K : ℕ} {X A : Fin K → Type*} (m : ℕ) (P : Behaviour X A) :
    Behaviour (fun i ↦ Fin m → X i) (fun i ↦ Fin m → A i) :=
  fun a x ↦ ∏ j : Fin m, P (fun i ↦ a i j) (fun i ↦ x i j)

/-- Definitional unfolding of `tensorPower`. -/
theorem tensorPower_def {K : ℕ} {X A : Fin K → Type*} (m : ℕ) (P : Behaviour X A)
    (a : ∀ i, Fin m → A i) (x : ∀ i, Fin m → X i) :
    tensorPower m P a x = ∏ j : Fin m, P (fun i ↦ a i j) (fun i ↦ x i j) := by rfl

/-- Zero-copy tensor power `P^{\otimes 0}` is the unique deterministic behaviour on empty tuples. -/
theorem tensorPower_zero {K : ℕ} {X A : Fin K → Type*} [∀ i, DecidableEq (A i)]
    (P : Behaviour X A) :
    tensorPower 0 P = detBehaviour (fun _ _ ↦ Fin.elim0) := by
  ext a x
  have ha : a = fun _ ↦ Fin.elim0 := funext fun _ ↦ funext fun j ↦ Fin.elim0 j
  rw [tensorPower_def, detBehaviour_def]
  simp [ha]

/-- Inductive decomposition of `tensorPower (m + 1) P` as a parallel two-box wiring of `P` and
`tensorPower m P`. -/
theorem tensorPower_succ {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (m : ℕ) (P : Behaviour X A) :
    tensorPower (m + 1) P =
      (parallelOrderedWiring (fun _ (x : Fin (m + 1) → _) ↦ x 0)
        (fun _ (x : Fin (m + 1) → _) ↦ Fin.tail x)
        (fun _ _ b₁ b₂ ↦ Fin.cons b₁ b₂)).apply P (tensorPower m P) := by
  classical
  ext a x
  rw [OrderedWiring.apply_def]
  simp_rw [parallelOrderedWiring_box1Input, parallelOrderedWiring_box2Input,
    parallelOrderedWiring_finalOutput]
  have hiff : ∀ (a₁ : ∀ i, A i) (a₂ : ∀ i, Fin m → A i),
      (a = fun i ↦ Fin.cons (a₁ i) (a₂ i)) ↔
        (a₁ = fun i ↦ a i 0) ∧ (a₂ = fun i ↦ Fin.tail (a i)) := by
    intro a₁ a₂
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simpa using (congrArg (fun f ↦ f 0) (congrFun h i)).symm
      · simpa using (congrArg Fin.tail (congrFun h i)).symm
    · rintro ⟨rfl, rfl⟩
      exact funext fun i ↦ (Fin.cons_self_tail (a i)).symm
  have hsum : (∑ a₁ : ∀ i, A i, ∑ a₂ : ∀ i, Fin m → A i,
      if a = fun i ↦ Fin.cons (a₁ i) (a₂ i) then
        P a₁ (fun i ↦ x i 0) * tensorPower m P a₂ (fun i ↦ Fin.tail (x i))
      else 0) =
      ∑ a₁ : ∀ i, A i,
        if a₁ = fun i ↦ a i 0 then
          ∑ a₂ : ∀ i, Fin m → A i,
            if a₂ = fun i ↦ Fin.tail (a i) then
              P a₁ (fun i ↦ x i 0) * tensorPower m P a₂ (fun i ↦ Fin.tail (x i))
            else 0
        else 0 := by
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    by_cases ha₁ : a₁ = fun i ↦ a i 0
    · simp only [ha₁, ↓reduceIte]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      have hc := hiff (fun i ↦ a i 0) a₂
      split_ifs <;> tauto
    · simp only [ha₁, ↓reduceIte]
      refine Finset.sum_eq_zero fun a₂ _ ↦ ?_
      have hc := hiff a₁ a₂
      split_ifs <;> tauto
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', tensorPower_def, Fin.prod_univ_succ,
    Fin.tail]

private def flipPiEquiv (K m : ℕ) (A : Fin K → Type*) :
    (∀ i : Fin K, Fin m → A i) ≃ (Fin m → ∀ i : Fin K, A i) where
  toFun a j i := a i j
  invFun b i j := b j i
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] private lemma flipPiEquiv_symm_apply {K m : ℕ} {A : Fin K → Type*}
    (b : Fin m → ∀ i : Fin K, A i) (i : Fin K) :
    (flipPiEquiv K m A).symm b i = fun j ↦ b j i := rfl

/-- `tensorPower m P` is a valid behaviour whenever `P` is. -/
theorem isBehaviour_tensorPower {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)]
    (m : ℕ) {P : Behaviour X A} (hP : IsBehaviour P) :
    IsBehaviour (tensorPower m P) := by
  rw [isBehaviour_iff]
  refine ⟨fun a x ↦ Finset.prod_nonneg fun j _ ↦ hP.nonneg _ _, fun x ↦ ?_⟩
  simp_rw [tensorPower_def]
  rw [← Equiv.sum_comp (flipPiEquiv K m A).symm]
  simp only [flipPiEquiv_symm_apply]
  rw [← Fintype.prod_sum (fun j (b : ∀ i, A i) ↦ P b (fun i ↦ x i j))]
  simp [hP.sum_eq_one]

/-- `tensorPower m P` preserves `IsNonSignalling`. -/
theorem isNonSignalling_tensorPower {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (m : ℕ) {P : Behaviour X A} (hP : IsNonSignalling P) :
    IsNonSignalling (tensorPower m P) := by
  rw [isNonSignalling_iff]
  refine ⟨isBehaviour_tensorPower m hP.isBehaviour, fun S a₀ x x' hx ↦ ?_⟩
  have hmarg : ∀ y : ∀ i, Fin m → X i,
      marginalSum S a₀ (tensorPower m P) y =
        ∏ j : Fin m, marginalSum S (fun i ↦ a₀ i j) P (fun i ↦ y i j) := by
    intro y
    simp only [marginalSum_def, tensorPower_def]
    rw [← Equiv.sum_comp (flipPiEquiv K m A).symm]
    symm
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hR
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : ∀ i ∉ S, b j i = a₀ i j := fun i hi ↦ congrFun (hR i hi) j
      split_ifs
      rfl
    · have nhall : ¬ ∀ j : Fin m, ∀ i ∉ S, b j i = a₀ i j :=
        fun hall ↦ hR fun i hi ↦ funext fun j ↦ hall j i hi
      push Not at nhall
      obtain ⟨j₀, i₀, hi₀, hne⟩ := nhall
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hj₀ : ¬ ∀ i ∉ S, b j₀ i = a₀ i j₀ := fun h ↦ hne (h i₀ hi₀)
      simp [hj₀]
  rw [hmarg x, hmarg x']
  exact Finset.prod_congr rfl fun j _ ↦
    hP.marginal_eq S (fun i ↦ a₀ i j) fun i hi ↦ congrFun (hx i hi) j

/-- `tensorPower m P` preserves `IsLocal`. -/
theorem isLocal_tensorPower {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Finite (A i)] [∀ i, DecidableEq (A i)]
    (m : ℕ) {P : Behaviour X A} (hP : IsLocal P) :
    IsLocal (tensorPower m P) := by
  have _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  induction m with
  | zero => rw [tensorPower_zero]; exact isLocal_detBehaviour _
  | succ m ih => rw [tensorPower_succ]; exact OrderedWiring.isLocal _ hP ih

/-- `tensorPower m P` preserves `IsQuantumBehaviour`. -/
theorem isQuantumBehaviour_tensorPower.{u} {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)]
    (m : ℕ) {P : Behaviour X A} (hP : IsQuantumBehaviour.{u} P) :
    IsQuantumBehaviour.{u} (tensorPower m P) := by
  classical
  induction m with
  | zero => rw [tensorPower_zero]; exact isQuantumBehaviour_detBehaviour.{u} _
  | succ m ih =>
    rw [tensorPower_succ]
    exact isQuantumBehaviour_parallelOrderedWiring.{u} _ _ _ hP ih

/-- For `2 ≤ K`, the `0`-copy tensor power `P^{\otimes 0}` is biseparable (`𝒩²_K`). -/
theorem isBiseparableNS_tensorPower_zero {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (hK : 2 ≤ K) (P : Behaviour X A) :
    IsBiseparableNS (tensorPower 0 P) := by
  rw [tensorPower_zero]
  exact isBiseparableNS_of_isLocal hK (isLocal_detBehaviour _)

private lemma isNonSignalling_finOneLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {Q : Behaviour Y B}
    (hQ : IsNonSignalling Q) :
    IsNonSignalling (fun (a : ∀ i, Fin 1 → B i) (x : ∀ i, Fin 1 → Y i) ↦
      Q (fun i ↦ a i 0) (fun i ↦ x i 0)) := by
  let eB : (∀ i, Fin 1 → B i) ≃ ∀ i, B i :=
    { toFun := fun a i ↦ a i 0, invFun := fun b i _ ↦ b i,
      left_inv := fun a ↦ by ext i j; fin_cases j; rfl, right_inv := fun _ ↦ rfl }
  rw [isNonSignalling_iff, isBehaviour_iff]
  refine ⟨⟨fun a x ↦ hQ.isBehaviour.nonneg _ _, fun x ↦ ?_⟩, fun S a₀ x x' hx ↦ ?_⟩
  · rw [← Equiv.sum_comp eB.symm]; exact hQ.isBehaviour.sum_eq_one _
  · simp only [marginalSum_def]
    have hcond : ∀ a : ∀ i, Fin 1 → B i,
        (∀ i ∉ S, a i = a₀ i) ↔ (∀ i ∉ S, a i 0 = a₀ i 0) :=
      fun a ↦ ⟨fun h i hi ↦ congrFun (h i hi) 0, fun h i hi ↦ by ext j; fin_cases j; exact h i hi⟩
    simp_rw [hcond]
    rw [← Equiv.sum_comp eB.symm, ← Equiv.sum_comp eB.symm]
    dsimp only [eB, Equiv.coe_fn_symm_mk]
    rw [← marginalSum_def, ← marginalSum_def]
    exact hQ.marginal_eq S (fun i ↦ a₀ i 0) (fun i hi ↦ congrFun (hx i hi) 0)

/-- The `1`-copy tensor power `P^{\otimes 1}` is biseparable whenever `P` is (`𝒩²_K`). -/
theorem isBiseparableNS_tensorPower_one {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {P : Behaviour X A} (hP : IsBiseparableNS P) :
    IsBiseparableNS (tensorPower 1 P) := by
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, hPeq⟩ := (isBiseparableNS_iff P).mp hP
  refine (isBiseparableNS_iff _).mpr ⟨m, q, α,
    fun l a x ↦ P₁ l (fun i ↦ a i 0) (fun i ↦ x i 0),
    fun l a x ↦ P₂ l (fun i ↦ a i 0) (fun i ↦ x i 0),
    hq, hsum, hα,
    fun l ↦ ⟨isNonSignalling_finOneLift (hNS l).1, isNonSignalling_finOneLift (hNS l).2⟩, ?_⟩
  ext a x
  simp only [tensorPower_def, Fin.prod_univ_one]
  rw [hPeq]
  simp only [bipartitionProd_def]

end TensorPower

end Papers.arxiv_2609_07380
