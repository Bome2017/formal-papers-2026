module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace
public import PaperLib.LinearAlgebra.QuantumInformation.ProductOneHot
public import PaperLib.LinearAlgebra.QuantumInformation.XYMixer
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# OFM Kernel, Multi-Register Encodings, and Depth-$p$ CE--QAOA Dynamics

Formalizes Section 2 (`subsec:subspace-constrained-dynamics`) and the depth-$p$ circuit invariants
opening Section 3 (`sec:results`) of Onah, Hadfield, and Michielsen, *Separating Geometry From
Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`):

1. **Multi-register $k$-hot subspaces and product Dicke states** (`eq:multi-ecit`,
   `eq:multi-ecit-cardinality`): `productKHotSubspace`, `productDickeState`, unit-norm theorem,
   and $k = 1$ specialization to `productOneHotSubspace` and `productUniformOneHotState`.
2. **The Onah--Firt--Michielsen (OFM) kernel** (`def:kernel-requirement`, `eq:mixer`,
   `eq:initial-state`): diagonal Hamiltonian decomposition `ofmProblemHamiltonian`, penalty level
   sets `ofmPenaltyLevel`, symmetric zero set `ofmSymZeroSet`, full feasible set `ofmFeasibleSet`,
   explicit squared integer-affine plus linear-forbid penalty structure
   (`evalIntAffine`, `IsAffineSquaredPenalty`) and implied integer-bounded spectrum
   (`IsIntegerBoundedPenalty`, `isIntegerBoundedPenalty_of_affineSquared`,
   `IsAffineSquaredPenalty.exists_isIntegerBoundedPenalty`), $S_m \times S_n$ pattern symmetry
   (`IsPatternSymmetricPenalty`, `InOFMKernel`, `mem_ofmPenaltyLevel_perm_iff`,
   `mem_ofmSymZeroSet_perm_iff`), $O(1)$ norm bound
   `norm_normalizedCompleteXYHamiltonian_le_on_oneHot`, qubit-polynomial permutation penalty
   (`permPenalty`, `isAffineSquaredPenalty_permPenalty`, `inOFMKernel_permPenalty`), and
   symmetry-breaking witness `witness_ofmKernel_symBreak_fin_three`.
3. **Depth-$p$ CE--QAOA circuits**: `ceQaoaLayer`, `ceQaoaUnitary`, `ceQaoaState`, unitarity,
   one-hot subspace invariance, and `eq_sum_inner_productOneHotKet_of_mem`.

## Main declarations

- `Papers.«arxiv-2607.13630».productKHotSubspace`, `Papers.«arxiv-2607.13630».productDickeState`,
  `Papers.«arxiv-2607.13630».isNormalizedState_productDickeState`.
- `Papers.«arxiv-2607.13630».ofmProblemHamiltonian`, `Papers.«arxiv-2607.13630».ofmPenaltyLevel`,
  `Papers.«arxiv-2607.13630».ofmSymZeroSet`, `Papers.«arxiv-2607.13630».ofmFeasibleSet`,
  `Papers.«arxiv-2607.13630».evalIntAffine`, `Papers.«arxiv-2607.13630».IsAffineSquaredPenalty`,
  `Papers.«arxiv-2607.13630».IsAffineSquaredPenalty.exists_isIntegerBoundedPenalty`,
  `Papers.«arxiv-2607.13630».IsIntegerBoundedPenalty`,
  `Papers.«arxiv-2607.13630».IsPatternSymmetricPenalty`, `Papers.«arxiv-2607.13630».InOFMKernel`,
  `Papers.«arxiv-2607.13630».norm_normalizedCompleteXYHamiltonian_le_on_oneHot`,
  `Papers.«arxiv-2607.13630».permPenalty`,
  `Papers.«arxiv-2607.13630».isAffineSquaredPenalty_permPenalty`,
  `Papers.«arxiv-2607.13630».inOFMKernel_permPenalty`,
  `Papers.«arxiv-2607.13630».witness_ofmKernel_symBreak_fin_three`.
- `Papers.«arxiv-2607.13630».ceQaoaLayer`, `Papers.«arxiv-2607.13630».ceQaoaUnitary`,
  `Papers.«arxiv-2607.13630».ceQaoaState`,
  `Papers.«arxiv-2607.13630».ceQaoaState_mem_productOneHotSubspace`,
  `Papers.«arxiv-2607.13630».eq_sum_inner_productOneHotKet_of_mem`.

## Source correspondence

Formalizes `def:kernel-requirement`, `eq:multi-ecit`, `eq:multi-ecit-cardinality`, `eq:mixer`,
`eq:initial-state`, and depth-$p$ CE--QAOA dynamics (`subsec:ofm-kernel-ceqaoa-dynamics` and
opening of `sec:results`) from `main.tex` (`arXiv:2607.13630v4`).
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Multi-Register $k$-Hot Subspaces and Product Dicke States -/

section ProductKHot

/-- The multi-register $k$-hot subspace $\mathcal{H}_k^{\otimes m} \subseteq
\mathrm{QubitSpace}(m n)$ spanned by all computational basis kets whose $m$ local blocks each have
Hamming weight $k$. -/
noncomputable def productKHotSubspace (m n k : ℕ) : Submodule ℂ (QubitSpace (m * n)) :=
  Submodule.span ℂ
    (Set.range fun X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k} ↦
      ket (blockBitsEquiv m n fun b ↦ (X b).1))

/-- Definitional expansion of `productKHotSubspace`. -/
lemma productKHotSubspace_def (m n k : ℕ) :
    productKHotSubspace m n k =
      Submodule.span ℂ
        (Set.range fun X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k} ↦
          ket (blockBitsEquiv m n fun b ↦ (X b).1)) := by rfl

private lemma blockBits_kHot_inj {m n k : ℕ}
    {X₁ X₂ : Fin m → {x : Fin n → Bool // qubitBitWeight x = k}}
    (h : blockBitsEquiv m n (fun b ↦ (X₁ b).1) = blockBitsEquiv m n (fun b ↦ (X₂ b).1)) :
    X₁ = X₂ :=
  funext fun b ↦ Subtype.ext (congrFun ((blockBitsEquiv m n).injective h) b)

private lemma ne_blockBits_kHot_of_qubitBitWeight_ne {m n k : ℕ} {y : Fin (m * n) → Bool}
    (X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k})
    (hy : ∃ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) ≠ k) :
    y ≠ blockBitsEquiv m n fun b ↦ (X b).1 := fun hEq ↦ by
  rcases hy with ⟨b, hb⟩
  exact hb (by rw [hEq, Equiv.symm_apply_apply]; exact (X b).2)

private lemma sum_kHot_ket_apply {m n k : ℕ} (f : (Fin (m * n) → Bool) → ℂ)
    (y : Fin (m * n) → Bool) :
    (∑ X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k},
      f (blockBitsEquiv m n fun b ↦ (X b).1) *
        (ket (blockBitsEquiv m n fun b ↦ (X b).1)).ofLp y) =
      if ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) = k then f y else 0 := by
  simp only [ket_apply]
  split_ifs with hy
  · let X₀ : Fin m → {x : Fin n → Bool // qubitBitWeight x = k} :=
      fun b ↦ ⟨(blockBitsEquiv m n).symm y b, hy b⟩
    have hX₀ : blockBitsEquiv m n (fun b ↦ (X₀ b).1) = y :=
      (blockBitsEquiv m n).apply_symm_apply y
    rw [Finset.sum_eq_single X₀]
    · simp [hX₀]
    · intro X _ hne
      have hne' : y ≠ blockBitsEquiv m n fun b ↦ (X b).1 :=
        fun hEq ↦ hne (blockBits_kHot_inj (hX₀.trans hEq)).symm
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ X₀) hnot
  · push Not at hy
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    simp [ne_blockBits_kHot_of_qubitBitWeight_ne X hy]

/-- Coordinate vanishing characterization of `productKHotSubspace m n k`. -/
theorem mem_productKHotSubspace_iff (m n k : ℕ) (ψ : QubitSpace (m * n)) :
    ψ ∈ productKHotSubspace m n k ↔
      ∀ y : Fin (m * n) → Bool,
        (∃ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) ≠ k) → ψ.ofLp y = 0 := by
  rw [productKHotSubspace_def]
  refine ⟨fun hψ ↦ ?_, fun hψ ↦ ?_⟩
  · induction hψ using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨X, rfl⟩
      intro y hy; simp [ket_apply, ne_blockBits_kHot_of_qubitBitWeight_ne X hy]
    | zero => intro y _; simp
    | add u v _ _ hu hv => intro y hy; simp [hu y hy, hv y hy]
    | smul c u _ hu => intro y hy; simp [hu y hy]
  · have hexp :
        ψ = ∑ X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k},
          ψ.ofLp (blockBitsEquiv m n fun b ↦ (X b).1) •
            ket (blockBitsEquiv m n fun b ↦ (X b).1) := by
      ext y
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        sum_kHot_ket_apply]
      split_ifs with hy
      · rfl
      · push Not at hy; exact hψ y hy
    rw [hexp]
    exact Submodule.sum_mem _ fun X _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self X))

/-- At Hamming weight $k = 1$, `productKHotSubspace m n 1` coincides with
`productOneHotSubspace m n`. -/
theorem productKHotSubspace_one_eq (m n : ℕ) :
    productKHotSubspace m n 1 = productOneHotSubspace m n := by
  ext ψ; rw [mem_productKHotSubspace_iff, mem_productOneHotSubspace_iff]

/-- The multi-register product Dicke state
$\ket{D_k^{(n)}}^{\otimes m} \in \mathrm{QubitSpace}(m n)$. -/
noncomputable def productDickeState (m n k : ℕ) : QubitSpace (m * n) :=
  ((1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) : ℂ) •
    ∑ X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k},
      ket (blockBitsEquiv m n fun b ↦ (X b).1)

lemma productDickeState_def (m n k : ℕ) :
    productDickeState m n k =
      ((1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) : ℂ) •
        ∑ X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k},
          ket (blockBitsEquiv m n fun b ↦ (X b).1) := by rfl

/-- Coordinate evaluation of `productDickeState`. -/
@[simp, grind =]
lemma productDickeState_apply (m n k : ℕ) (y : Fin (m * n) → Bool) :
    (productDickeState m n k).ofLp y =
      if ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm y b) = k then
        ((1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) : ℂ)
      else 0 := by
  rw [productDickeState_def]
  have h1 := sum_kHot_ket_apply (k := k) (fun _ : Fin (m * n) → Bool ↦ (1 : ℂ)) y
  simp only [one_mul] at h1
  simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, h1]
  split_ifs <;> simp

/-- The product Dicke state lies in `productKHotSubspace m n k`. -/
lemma productDickeState_mem (m n k : ℕ) :
    productDickeState m n k ∈ productKHotSubspace m n k := by
  rw [productDickeState_def, productKHotSubspace_def]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun X _ ↦ Submodule.subset_span (Set.mem_range_self X))

/-- For $k \le n$, the product Dicke state $\ket{D_k^{(n)}}^{\otimes m}$ is a normalized quantum
state. -/
theorem isNormalizedState_productDickeState {m n k : ℕ} (hk : k ≤ n) :
    IsNormalizedState (productDickeState m n k) := by
  have hinner : ⟪productDickeState m n k, productDickeState m n k⟫_ℂ = 1 := by
    nth_rw 1 [productDickeState_def]
    rw [inner_smul_left, sum_inner]
    have hterm : ∀ X : Fin m → {x : Fin n → Bool // qubitBitWeight x = k},
        ⟪ket (blockBitsEquiv m n fun b ↦ (X b).1), productDickeState m n k⟫_ℂ =
          ((1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) : ℂ) := fun X ↦ by
      rw [inner_ket_left, productDickeState_apply, ite_eq_left_iff.mpr fun h ↦
        absurd (fun b ↦ by rw [Equiv.symm_apply_apply]; exact (X b).2) h]
    simp_rw [hterm]
    have hcard :
        Fintype.card (Fin m → {x : Fin n →
          Bool // qubitBitWeight x = k}) = (Nat.choose n k) ^ m := by
      rw [Fintype.card_fun, card_qubitBitWeight_eq, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Complex.conj_ofReal]
    have hcpos : (0 : ℝ) < ((Nat.choose n k) ^ m : ℕ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (Nat.choose_pos hk))
    have hsq :
        (1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) *
          (1 / Real.sqrt (((Nat.choose n k) ^ m : ℕ) : ℝ) : ℝ) =
            (((Nat.choose n k) ^ m : ℕ) : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hcpos.le, one_div]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_left_comm, hsq,
      mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one]
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]; simp

/-- At Hamming weight $k = 1$, `productDickeState m n 1` coincides with the uniform one-hot
product state `productUniformOneHotState m n`. -/
theorem productDickeState_one_eq (m n : ℕ) :
    productDickeState m n 1 = productUniformOneHotState m n := by
  ext y; simp [Nat.choose_one_right]

end ProductKHot

/-! ### 2. The Onah--Firt--Michielsen (OFM) Kernel (`def:kernel-requirement`) -/

section OFMKernelDefinition

/-- The decomposed diagonal problem Hamiltonian $H_C = H_{\mathrm{pen}} + H_{\mathrm{obj}} +
H'_{\mathrm{pen}}$ on `QubitSpace (m * n)` (`def:kernel-requirement`). -/
noncomputable def ofmProblemHamiltonian {m n : ℕ}
    (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  diagBasisOp Epen + diagBasisOp Eobj + diagBasisOp Epen'

lemma ofmProblemHamiltonian_def {m n : ℕ} (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ) :
    ofmProblemHamiltonian Epen Eobj Epen' =
      diagBasisOp Epen + diagBasisOp Eobj + diagBasisOp Epen' := by rfl

/-- The decomposed OFM problem Hamiltonian acts as the single diagonal operator with eigenvalue
function `Epen + Eobj + Epen'`. -/
theorem ofmProblemHamiltonian_eq_diagBasisOp {m n : ℕ}
    (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ) :
    ofmProblemHamiltonian Epen Eobj Epen' =
      diagBasisOp (fun x ↦ Epen x + Eobj x + Epen' x) := by
  ext ψ x; simp [ofmProblemHamiltonian_def, add_mul]

/-- The penalty level set $L_t = \{x \in [n]^m : \langle x \mid H_{\mathrm{pen}} \mid x \rangle
= t\}$ (`def:kernel-requirement`(b)). -/
noncomputable def ofmPenaltyLevel (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) (t : ℝ) :
    Finset (Fin m → Fin n) :=
  @Finset.filter _ (fun x : Fin m → Fin n ↦ Epen (productOneHotBits x) = t)
    (Classical.decPred _) Finset.univ

lemma ofmPenaltyLevel_def (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) (t : ℝ) :
    ofmPenaltyLevel m n Epen t =
      @Finset.filter _ (fun x : Fin m → Fin n ↦ Epen (productOneHotBits x) = t)
        (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_ofmPenaltyLevel {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ} {t : ℝ}
    {x : Fin m → Fin n} :
    x ∈ ofmPenaltyLevel m n Epen t ↔ Epen (productOneHotBits x) = t := by
  classical simp [ofmPenaltyLevel_def]

/-- Membership in `ofmPenaltyLevel` in terms of the diagonal matrix element
$\langle x \mid H_{\mathrm{pen}} \mid x \rangle = t$. -/
theorem mem_ofmPenaltyLevel_iff_inner {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ} {t : ℝ}
    {x : Fin m → Fin n} :
    x ∈ ofmPenaltyLevel m n Epen t ↔
      ⟪productOneHotKet x, diagBasisOp Epen (productOneHotKet x)⟫_ℂ = (t : ℂ) := by
  rw [mem_ofmPenaltyLevel, productOneHotKet_def, inner_ket_left, diagBasisOp_apply, ket_apply]
  simp [Complex.ofReal_inj]

/-- Integer-affine linear form $c_0 + \sum_{q=0}^{N-1} c_q y_q$ on $N$-bit strings
(`def:kernel-requirement`(a)). -/
def evalIntAffine {N : ℕ} (c₀ : ℤ) (c : Fin N → ℤ) (y : Fin N → Bool) : ℤ :=
  c₀ + ∑ q : Fin N, if y q then c q else 0

lemma evalIntAffine_def {N : ℕ} (c₀ : ℤ) (c : Fin N → ℤ) (y : Fin N → Bool) :
    evalIntAffine c₀ c y = c₀ + ∑ q : Fin N, if y q then c q else 0 := by rfl

/-- Explicit penalty structure of `def:kernel-requirement`(a): $E_{\mathrm{pen}}$ is a sum of
squared integer-affine penalties plus optional nonnegative integer linear-forbid weights, with all
integer coefficients bounded in magnitude by $B$. -/
def IsAffineSquaredPenalty (m n B : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) : Prop :=
  ∃ (K : ℕ) (c₀ : Fin K → ℤ) (c : Fin K → Fin (m * n) → ℤ) (w : Fin (m * n) → ℕ),
    (∀ k, (c₀ k).natAbs ≤ B ∧ ∀ q, (c k q).natAbs ≤ B) ∧
    (∀ q, w q ≤ B) ∧
    ∀ y : Fin (m * n) → Bool,
      Epen y = ((∑ k : Fin K, (evalIntAffine (c₀ k) (c k) y) ^ 2 +
        ∑ q : Fin (m * n), ((if y q then w q else 0 : ℕ) : ℤ) : ℤ) : ℝ)

lemma isAffineSquaredPenalty_def (m n B : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    IsAffineSquaredPenalty m n B Epen =
      ∃ (K : ℕ) (c₀ : Fin K → ℤ) (c : Fin K → Fin (m * n) → ℤ) (w : Fin (m * n) → ℕ),
        (∀ k, (c₀ k).natAbs ≤ B ∧ ∀ q, (c k q).natAbs ≤ B) ∧ (∀ q, w q ≤ B) ∧
        ∀ y : Fin (m * n) → Bool,
          Epen y = ((∑ k : Fin K, (evalIntAffine (c₀ k) (c k) y) ^ 2 +
            ∑ q : Fin (m * n), ((if y q then w q else 0 : ℕ) : ℤ) : ℤ) : ℝ) := by rfl

@[simp, grind =] lemma isAffineSquaredPenalty_iff {m n B : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ} :
    IsAffineSquaredPenalty m n B Epen ↔
      ∃ (K : ℕ) (c₀ : Fin K → ℤ) (c : Fin K → Fin (m * n) → ℤ) (w : Fin (m * n) → ℕ),
        (∀ k, (c₀ k).natAbs ≤ B ∧ ∀ q, (c k q).natAbs ≤ B) ∧ (∀ q, w q ≤ B) ∧
        ∀ y : Fin (m * n) → Bool,
          Epen y = ((∑ k : Fin K, (evalIntAffine (c₀ k) (c k) y) ^ 2 +
            ∑ q : Fin (m * n), ((if y q then w q else 0 : ℕ) : ℤ) : ℤ) : ℝ) := by rfl

/-- Spectral consequence in `def:kernel-requirement`(a): the symmetric penalty $H_{\mathrm{pen}}$
has non-negative integer spectrum bounded by $t_{\max}$ on $\mathcal{H}_{\mathrm{OH}}$. -/
def IsIntegerBoundedPenalty (m n tMax : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) : Prop :=
  ∀ x : Fin m → Fin n, ∃ k : ℕ, k ≤ tMax ∧ Epen (productOneHotBits x) = (k : ℝ)

lemma isIntegerBoundedPenalty_def (m n tMax : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    IsIntegerBoundedPenalty m n tMax Epen =
      ∀ x : Fin m → Fin n, ∃ k : ℕ, k ≤ tMax ∧ Epen (productOneHotBits x) = (k : ℝ) := by rfl

@[simp, grind =] lemma isIntegerBoundedPenalty_iff {m n tMax : ℕ}
    {Epen : (Fin (m * n) → Bool) → ℝ} :
    IsIntegerBoundedPenalty m n tMax Epen ↔
      ∀ x : Fin m → Fin n, ∃ k : ℕ, k ≤ tMax ∧ Epen (productOneHotBits x) = (k : ℝ) := by rfl

private lemma sum_productOneHotBits_ite {M : Type*} [AddCommMonoid M] {m n : ℕ}
    (x : Fin m → Fin n) (f : Fin (m * n) → M) :
    (∑ q : Fin (m * n), if productOneHotBits x q then f q else 0) =
      ∑ b : Fin m, f (finProdFinEquiv (b, x b)) := by
  rw [← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hbit : ∀ c : Fin n,
      productOneHotBits x (finProdFinEquiv (b, c)) = decide (c = x b) := fun c ↦ by
    simpa using congrFun (congrFun (blockBitsEquiv_symm_productOneHotBits x) b) c
  simp_rw [hbit, decide_eq_true_eq]; simp

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_evalIntAffine_productOneHotBits_le {m n B : ℕ} {c₀ : ℤ}
    {c : Fin (m * n) → ℤ} (hc₀ : c₀.natAbs ≤ B) (hc : ∀ q, (c q).natAbs ≤ B)
    (x : Fin m → Fin n) :
    (evalIntAffine c₀ c (productOneHotBits x)).natAbs ≤ (m + 1) * B := by
  rw [evalIntAffine_def, sum_productOneHotBits_ite]
  calc (c₀ + ∑ b : Fin m, c (finProdFinEquiv (b, x b))).natAbs
      ≤ c₀.natAbs + (∑ b : Fin m, c (finProdFinEquiv (b, x b))).natAbs := Int.natAbs_add_le _ _
    _ ≤ B + ∑ b : Fin m, (c (finProdFinEquiv (b, x b))).natAbs :=
        Nat.add_le_add hc₀ (natAbs_sum_le _ _)
    _ ≤ B + ∑ _b : Fin m, B := Nat.add_le_add_left (Finset.sum_le_sum fun b _ ↦ hc _) _
    _ = (m + 1) * B := by simp; ring

/-- Explicit polynomial spectrum bound for `def:kernel-requirement`(a): any squared integer-affine
plus linear-forbid penalty with $K$ affine terms, affine coefficients bounded by $B$, and linear
forbid weights bounded by $W$ satisfies `IsIntegerBoundedPenalty` on $\mathcal{H}_{\mathrm{OH}}$
with $t_{\max} = K ((m + 1) B)^2 + m W$. -/
theorem isIntegerBoundedPenalty_of_affineSquared {m n K B W : ℕ}
    {Epen : (Fin (m * n) → Bool) → ℝ} {c₀ : Fin K → ℤ} {c : Fin K → Fin (m * n) → ℤ}
    {w : Fin (m * n) → ℕ} (hc : ∀ k, (c₀ k).natAbs ≤ B ∧ ∀ q, (c k q).natAbs ≤ B)
    (hw : ∀ q, w q ≤ W)
    (hE : ∀ y : Fin (m * n) → Bool,
      Epen y = ((∑ k : Fin K, (evalIntAffine (c₀ k) (c k) y) ^ 2 +
        ∑ q : Fin (m * n), ((if y q then w q else 0 : ℕ) : ℤ) : ℤ) : ℝ)) :
    IsIntegerBoundedPenalty m n (K * ((m + 1) * B) ^ 2 + m * W) Epen := by
  rw [isIntegerBoundedPenalty_iff]; intro x
  refine ⟨(∑ k : Fin K, (evalIntAffine (c₀ k) (c k) (productOneHotBits x)).natAbs ^ 2) +
      ∑ b : Fin m, w (finProdFinEquiv (b, x b)), ?_, ?_⟩
  · have h1 : (∑ k : Fin K, (evalIntAffine (c₀ k) (c k) (productOneHotBits x)).natAbs ^ 2) ≤
        K * ((m + 1) * B) ^ 2 := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        Nat.pow_le_pow_left (natAbs_evalIntAffine_productOneHotBits_le (hc k).1 (hc k).2 x) 2
    have h2 : (∑ b : Fin m, w (finProdFinEquiv (b, x b))) ≤ m * W := by
      simpa using Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hw (finProdFinEquiv (b, x b))
    exact Nat.add_le_add h1 h2
  · rw [hE (productOneHotBits x)]
    have hw_sum : (∑ q : Fin (m * n), ((if productOneHotBits x q then w q else 0 : ℕ) : ℤ)) =
        ∑ b : Fin m, (w (finProdFinEquiv (b, x b)) : ℤ) :=
      (Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp).trans
        (sum_productOneHotBits_ite x fun q ↦ (w q : ℤ))
    have hsq : ∀ k : Fin K, (evalIntAffine (c₀ k) (c k) (productOneHotBits x)) ^ 2 =
        (((evalIntAffine (c₀ k) (c k) (productOneHotBits x)).natAbs ^ 2 : ℕ) : ℤ) := fun k ↦ by
      rw [Nat.cast_pow, Int.natAbs_sq]
    simp only [hsq, hw_sum, ← Nat.cast_sum, ← Nat.cast_add, Int.cast_natCast]

/-- Implication in `def:kernel-requirement`(a): every `IsAffineSquaredPenalty` has non-negative
integer spectrum bounded by some $t_{\max} \in \mathbb{N}$ on $\mathcal{H}_{\mathrm{OH}}$. -/
theorem IsAffineSquaredPenalty.exists_isIntegerBoundedPenalty {m n B : ℕ}
    {Epen : (Fin (m * n) → Bool) → ℝ} (h : IsAffineSquaredPenalty m n B Epen) :
    ∃ tMax : ℕ, IsIntegerBoundedPenalty m n tMax Epen := by
  rcases (isAffineSquaredPenalty_iff.mp h) with ⟨K, c₀, c, w, hc, hw, hE⟩
  exact ⟨K * ((m + 1) * B) ^ 2 + m * B, isIntegerBoundedPenalty_of_affineSquared hc hw hE⟩

/-- Property (b) of `def:kernel-requirement`: $H_{\mathrm{pen}}$ is invariant under block
permutations $\sigma \in S_m$ and global symbol relabelings $\pi \in S_n$. -/
def IsPatternSymmetricPenalty (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (x : Fin m → Fin n),
    Epen (productOneHotBits fun b ↦ π (x (σ b))) = Epen (productOneHotBits x)

lemma isPatternSymmetricPenalty_def (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    IsPatternSymmetricPenalty m n Epen =
      ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (x : Fin m → Fin n),
        Epen (productOneHotBits fun b ↦ π (x (σ b))) = Epen (productOneHotBits x) := by rfl

@[simp, grind =] lemma isPatternSymmetricPenalty_iff {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ} :
    IsPatternSymmetricPenalty m n Epen ↔
      ∀ (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (x : Fin m → Fin n),
        Epen (productOneHotBits fun b ↦ π (x (σ b))) = Epen (productOneHotBits x) := by rfl

/-- Under `IsPatternSymmetricPenalty`, every penalty level set $L_t$ is preserved setwise by
the product action of $S_m \times S_n$. -/
theorem mem_ofmPenaltyLevel_perm_iff {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ}
    (hsym : IsPatternSymmetricPenalty m n Epen) (σ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) (x : Fin m → Fin n) (t : ℝ) :
    (fun b ↦ π (x (σ b))) ∈ ofmPenaltyLevel m n Epen t ↔ x ∈ ofmPenaltyLevel m n Epen t := by
  rw [isPatternSymmetricPenalty_iff] at hsym; simp [hsym σ π x]

/-- Membership of a problem Hamiltonian $H_C$ on `QubitSpace (m * n)` in the
Onah--Firt--Michielsen (OFM) kernel (`def:kernel-requirement`): $n \ge 2$ and $H_C$ decomposes
as $H_{\mathrm{pen}} + H_{\mathrm{obj}} + H'_{\mathrm{pen}}$ with all three diagonal in the
computational basis and $H_{\mathrm{pen}}$ satisfying squared integer-affine plus linear-forbid
penalty structure, integer-bounded spectrum up to $t_{\max}$, and $S_m \times S_n$ pattern
symmetry on $\mathcal{H}_{\mathrm{OH}}$. -/
def InOFMKernel (m n tMax : ℕ) (HC : QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n)) : Prop :=
  2 ≤ n ∧ ∃ (B : ℕ) (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ),
    HC = ofmProblemHamiltonian Epen Eobj Epen' ∧ IsAffineSquaredPenalty m n B Epen ∧
      IsIntegerBoundedPenalty m n tMax Epen ∧ IsPatternSymmetricPenalty m n Epen

lemma inOFMKernel_def (m n tMax : ℕ) (HC : QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n)) :
    InOFMKernel m n tMax HC = (2 ≤ n ∧ ∃ (B : ℕ) (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ),
      HC = ofmProblemHamiltonian Epen Eobj Epen' ∧ IsAffineSquaredPenalty m n B Epen ∧
        IsIntegerBoundedPenalty m n tMax Epen ∧ IsPatternSymmetricPenalty m n Epen) := by rfl

@[simp, grind =] lemma inOFMKernel_iff {m n tMax : ℕ}
    {HC : QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n)} :
    InOFMKernel m n tMax HC ↔ 2 ≤ n ∧ ∃ (B : ℕ) (Epen Eobj Epen' : (Fin (m * n) → Bool) → ℝ),
      HC = ofmProblemHamiltonian Epen Eobj Epen' ∧ IsAffineSquaredPenalty m n B Epen ∧
        IsIntegerBoundedPenalty m n tMax Epen ∧ IsPatternSymmetricPenalty m n Epen := by rfl

/-- Constant-order operator-norm bound $\|\widetilde{H}_{XY}^{(b)} \psi\| \le 2 \|\psi\|$ on the
one-hot subspace $\mathcal{H}_1$ (`def:kernel-requirement`(c), $\|\widetilde{H}_{XY}^{(b)}\| =
O(1)$). -/
theorem norm_normalizedCompleteXYHamiltonian_le_on_oneHot {n : ℕ} (hn : 2 ≤ n)
    {ψ : QubitSpace n} (hψ : ψ ∈ fixedWeightSubspace n 1) :
    ‖normalizedCompleteXYHamiltonian n ψ‖ ≤ 2 * ‖ψ‖ := by
  set u : QubitSpace n := uniformOneHotState n
  set c : ℂ := ⟪u, ψ⟫_ℂ
  set v : QubitSpace n := ψ - c • u
  have hu_norm : ‖u‖ = 1 :=
    (isNormalizedState_iff u).mp (isNormalizedState_uniformOneHotState (by omega))
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
  have hv_orth : ⟪u, v⟫_ℂ = 0 := by
    rw [show v = ψ - c • u from rfl, inner_sub_right, inner_smul_right, hu_inner, mul_one,
      sub_self]
  have hv_mem : v ∈ fixedWeightSubspace n 1 :=
    Submodule.sub_mem _ hψ (Submodule.smul_mem _ _ (uniformOneHotState_mem n))
  have hsum_v : ∑ r : Fin n, ⟪qubitOneHotKet r, v⟫_ℂ = 0 := by
    have h1 : ⟪u, v⟫_ℂ = ((1 / Real.sqrt n : ℝ) : ℂ) * ∑ r : Fin n, ⟪qubitOneHotKet r, v⟫_ℂ := by
      simp only [u, uniformOneHotState_def, inner_smul_left, sum_inner, Complex.conj_ofReal]
    exact (mul_eq_zero.mp (h1.symm.trans hv_orth)).resolve_left
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hv_eq :
      v = ∑ r : Fin n, ⟪qubitOneHotKet r, v⟫_ℂ • (qubitOneHotKet r -
        ((1 / Real.sqrt n : ℝ) : ℂ) • u) := by
    have hv_exp : v = ∑ r : Fin n, ⟪qubitOneHotKet r, v⟫_ℂ • qubitOneHotKet r :=
      (eq_sum_qubitOneHotKet_of_mem hv_mem).trans (Finset.sum_congr rfl fun r _ ↦ by
        rw [← inner_ket_left, ← qubitOneHotKet_def])
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_v, zero_smul, sub_zero]
    exact hv_exp
  have hHv : normalizedCompleteXYHamiltonian n v = ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) • v := by
    nth_rw 1 [hv_eq]; rw [map_sum]
    have hterm : ∀ r : Fin n,
        normalizedCompleteXYHamiltonian n
            (⟪qubitOneHotKet r, v⟫_ℂ • (qubitOneHotKet r - ((1 / Real.sqrt n : ℝ) : ℂ) • u)) =
          ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) •
            (⟪qubitOneHotKet r, v⟫_ℂ • (qubitOneHotKet r - ((1 / Real.sqrt n : ℝ) : ℂ) • u)) :=
              fun r ↦ by
      rw [map_smul, normalizedCompleteXYHamiltonian_oneHotDev hn r, smul_comm]
    simp_rw [hterm, ← Finset.smul_sum, ← hv_eq]
  have hHψ :
      normalizedCompleteXYHamiltonian n ψ =
        (2 : ℂ) • (c • u) + ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) • v := by
    rw [show ψ = c • u + v by simp [v], map_add, map_smul,
      normalizedCompleteXYHamiltonian_uniformOneHotState hn, hHv, smul_comm]
  have horth_cu_v : ⟪c • u, v⟫_ℂ = 0 := by rw [inner_smul_left, hv_orth, mul_zero]
  have hnorm_sq_ψ : ‖ψ‖ ^ 2 = ‖c • u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [show ψ = c • u + v by simp [v], sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_cu_v]
  have horth_H : ⟪(2 : ℂ) • (c • u), ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ) • v⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, horth_cu_v, mul_zero, mul_zero]
  have hnorm_sq_H :
      ‖normalizedCompleteXYHamiltonian n ψ‖ ^ 2 =
        4 * ‖c • u‖ ^ 2 + (2 / ((n : ℝ) - 1)) ^ 2 * ‖v‖ ^ 2 := by
    rw [hHψ, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_H, ← sq, ← sq,
      norm_smul (2 : ℂ), norm_smul ((-2 / ((n : ℝ) - 1) : ℝ) : ℂ), mul_pow, mul_pow]
    have hlam : ‖((-2 / ((n : ℝ) - 1) : ℝ) : ℂ)‖ ^ 2 = (2 / ((n : ℝ) - 1)) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [show ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) by norm_num, hlam]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hlam_le : (2 / ((n : ℝ) - 1)) ^ 2 ≤ 4 := by
    have hdiv : 2 / ((n : ℝ) - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    nlinarith [show 0 ≤ 2 / ((n : ℝ) - 1) by positivity]
  have hsq_le : ‖normalizedCompleteXYHamiltonian n ψ‖ ^ 2 ≤ (2 * ‖ψ‖) ^ 2 := by
    rw [hnorm_sq_H, mul_pow, hnorm_sq_ψ]; nlinarith [sq_nonneg ‖v‖]
  nlinarith [norm_nonneg (normalizedCompleteXYHamiltonian n ψ), norm_nonneg ψ]

/-- Exact attainment of the operator norm $2$ on the uniform one-hot state $\ket{W_n}$ for
$n \ge 2$. -/
theorem norm_normalizedCompleteXYHamiltonian_uniformOneHotState {n : ℕ} (hn : 2 ≤ n) :
    ‖normalizedCompleteXYHamiltonian n (uniformOneHotState n)‖ = 2 := by
  rw [normalizedCompleteXYHamiltonian_uniformOneHotState hn, norm_smul,
    (isNormalizedState_iff _).mp (isNormalizedState_uniformOneHotState (by omega))]
  norm_num

/-- Concrete intended-domain OFM penalty: the explicit qubit-polynomial position-based permutation
/ TSP column-sum squared penalty $\sum_{c \in [n]} \bigl(\sum_{b \in [m]} y_{b, c} - 1\bigr)^2$ on
`(m * n)`-bit strings. -/
noncomputable def permPenalty (m n : ℕ) (y : Fin (m * n) → Bool) : ℝ :=
  ∑ c : Fin n, ((∑ b : Fin m, if (blockBitsEquiv m n).symm y b c then (1 : ℝ) else 0) - 1) ^ 2

lemma permPenalty_def (m n : ℕ) (y : Fin (m * n) → Bool) :
    permPenalty m n y =
      ∑ c : Fin n,
        ((∑ b : Fin m, if (blockBitsEquiv m n).symm y b c then (1 : ℝ) else 0) - 1) ^ 2 := by rfl

/-- Evaluation of `permPenalty` on a one-hot word `productOneHotBits x`. -/
theorem permPenalty_productOneHotBits (m n : ℕ) (x : Fin m → Fin n) :
    permPenalty m n (productOneHotBits x) =
      ∑ c : Fin n, (((Finset.univ.filter fun b : Fin m ↦ x b = c).card : ℝ) - 1) ^ 2 := by
  rw [permPenalty_def, blockBitsEquiv_symm_productOneHotBits]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2; rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl fun b _ ↦ by by_cases h : x b = c <;> [simp [h]; simp [h, Ne.symm h]]

private lemma eval_permPenalty_repr (m n : ℕ) (y : Fin (m * n) → Bool) :
    permPenalty m n y =
      ((∑ c : Fin n,
          (evalIntAffine (-1)
            (fun q : Fin (m * n) ↦ if (finProdFinEquiv.symm q).2 = c then 1 else 0) y) ^ 2 +
        ∑ q : Fin (m * n), ((if y q then (0 : ℕ) else 0 : ℕ) : ℤ) : ℤ) : ℝ) := by
  rw [permPenalty_def]
  simp only [ite_self, Nat.cast_zero, Finset.sum_const_zero, add_zero, Int.cast_sum, Int.cast_pow]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsum :
      (evalIntAffine (-1) (fun q ↦ if (finProdFinEquiv.symm q).2 = c then 1 else 0) y : ℝ) =
        (∑ b : Fin m, if (blockBitsEquiv m n).symm y b c then (1 : ℝ) else 0) - 1 := by
    rw [evalIntAffine_def, ← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hrow : ∀ b : Fin m,
        (∑ c' : Fin n,
          if y (finProdFinEquiv (b, c')) then
            if (finProdFinEquiv.symm (finProdFinEquiv (b, c'))).2 = c then (1 : ℤ) else 0
          else 0) =
        if (blockBitsEquiv m n).symm y b c then (1 : ℤ) else 0 := fun b ↦ by
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single c]
      · simp [blockBitsEquiv_symm_apply]
      · intro c' _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ c) hnot
    simp_rw [hrow]; push_cast; ring
  rw [hsum]

private lemma permPenalty_coeff_bounds (m n : ℕ) (c : Fin n) :
    (-1 : ℤ).natAbs ≤ 1 ∧
      ∀ q : Fin (m * n), (if (finProdFinEquiv.symm q).2 = c then (1 : ℤ) else 0).natAbs ≤ 1 :=
  ⟨by simp, fun q ↦ by split_ifs <;> simp⟩

/-- The position-based permutation penalty `permPenalty m n` is an explicit squared integer-affine
penalty with coefficient bound $B = 1$ (`IsAffineSquaredPenalty m n 1 (permPenalty m n)`). -/
theorem isAffineSquaredPenalty_permPenalty (m n : ℕ) :
    IsAffineSquaredPenalty m n 1 (permPenalty m n) :=
  isAffineSquaredPenalty_iff.mpr
    ⟨n, fun _ ↦ -1, fun c q ↦ if (finProdFinEquiv.symm q).2 = c then 1 else 0, fun _ ↦ 0,
      permPenalty_coeff_bounds m n, fun _ ↦ Nat.zero_le 1, eval_permPenalty_repr m n⟩

/-- The permutation penalty belongs to the OFM kernel (`InOFMKernel`) for every $n \ge 2$ and
$m \in \mathbb{N}$, witnessing joint intended-domain non-vacuity of `def:kernel-requirement`. -/
theorem inOFMKernel_permPenalty {m n : ℕ} (hn : 2 ≤ n)
    (Eobj Epen' : (Fin (m * n) → Bool) → ℝ) :
    InOFMKernel m n (n * (m + 1) ^ 2)
      (ofmProblemHamiltonian (permPenalty m n) Eobj Epen') := by
  rw [inOFMKernel_iff]
  refine ⟨hn, 1, permPenalty m n, Eobj, Epen', rfl, isAffineSquaredPenalty_permPenalty m n, ?_, ?_⟩
  · simpa using isIntegerBoundedPenalty_of_affineSquared (m := m) (n := n) (K := n) (B := 1)
      (W := 0) (permPenalty_coeff_bounds m n) (fun _ ↦ le_rfl) (eval_permPenalty_repr m n)
  · rw [isPatternSymmetricPenalty_iff]
    intro σ π x
    rw [permPenalty_productOneHotBits, permPenalty_productOneHotBits]
    refine Fintype.sum_equiv π.symm _ _ fun c ↦ ?_
    congr 2; congr 1
    refine Finset.card_bij (fun b _ ↦ σ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun b hb ↦ ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact π.eq_symm_apply.mpr hb
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; simp [hb]

/-- When $m = n$, the zero-penalty level set $L_0$ of `permPenalty n n` consists precisely of
bijections `Fin n → Fin n` (valid tours in the position-based TSP encoding). -/
theorem mem_ofmPenaltyLevel_zero_permPenalty_iff (n : ℕ) (x : Fin n → Fin n) :
    x ∈ ofmPenaltyLevel n n (permPenalty n n) 0 ↔ Function.Bijective x := by
  rw [mem_ofmPenaltyLevel, permPenalty_productOneHotBits,
    Finset.sum_eq_zero_iff_of_nonneg (fun c _ ↦ sq_nonneg _)]
  constructor
  · intro h
    have hsurj : Function.Surjective x := fun c ↦ by
      have hc := sq_eq_zero_iff.mp (h c (Finset.mem_univ c))
      have hcard : (Finset.univ.filter fun b : Fin n ↦ x b = c).card = 1 := by
        exact_mod_cast (show ((Finset.univ.filter fun b : Fin n ↦ x b = c).card : ℝ) = 1 by
          linarith)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (hcard ▸ zero_lt_one)
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · intro hbij c _
    obtain ⟨b₀, hb₀⟩ := hbij.2 c
    have hfilt : (Finset.univ.filter fun b : Fin n ↦ x b = c) = {b₀} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hb ↦ hbij.1 (hb.trans hb₀.symm), fun hb ↦ hb ▸ hb₀⟩
    rw [hfilt, Finset.card_singleton]; norm_num

/-- The symmetric zero-penalty set
$\mathcal{F}_0 := L_0 = \{x \in [n]^m : H_{\mathrm{pen}}(x) = 0\}$
(`def:kernel-requirement`(b)). -/
noncomputable def ofmSymZeroSet (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    Finset (Fin m → Fin n) :=
  ofmPenaltyLevel m n Epen 0

/-- Definitional expansion of `ofmSymZeroSet`. -/
lemma ofmSymZeroSet_def (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    ofmSymZeroSet m n Epen = ofmPenaltyLevel m n Epen 0 := by rfl

/-- Membership characterization of `ofmSymZeroSet`. -/
@[simp, grind =]
lemma mem_ofmSymZeroSet {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ} {x : Fin m → Fin n} :
    x ∈ ofmSymZeroSet m n Epen ↔ Epen (productOneHotBits x) = 0 := by
  rw [ofmSymZeroSet_def, mem_ofmPenaltyLevel]

/-- Membership in `ofmSymZeroSet` in terms of the diagonal matrix element
$\langle x \mid H_{\mathrm{pen}} \mid x \rangle = 0$. -/
theorem mem_ofmSymZeroSet_iff_inner {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ}
    {x : Fin m → Fin n} :
    x ∈ ofmSymZeroSet m n Epen ↔
      ⟪productOneHotKet x, diagBasisOp Epen (productOneHotKet x)⟫_ℂ = 0 := by
  rw [ofmSymZeroSet_def, mem_ofmPenaltyLevel_iff_inner, Complex.ofReal_zero]

/-- Under `IsPatternSymmetricPenalty`, the symmetric zero-penalty set $\mathcal{F}_0$ is
preserved setwise by the product action of $S_m \times S_n$ (`def:kernel-requirement`(b)). -/
theorem mem_ofmSymZeroSet_perm_iff {m n : ℕ} {Epen : (Fin (m * n) → Bool) → ℝ}
    (hsym : IsPatternSymmetricPenalty m n Epen) (σ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) (x : Fin m → Fin n) :
    (fun b ↦ π (x (σ b))) ∈ ofmSymZeroSet m n Epen ↔ x ∈ ofmSymZeroSet m n Epen := by
  rw [ofmSymZeroSet_def]
  exact mem_ofmPenaltyLevel_perm_iff hsym σ π x 0

/-- The full problem feasible set
$\mathcal{F} = \mathcal{F}_0 \cap \{x \in [n]^m : H'_{\mathrm{pen}}(x) = 0\}$
(`def:kernel-requirement`(b)). -/
noncomputable def ofmFeasibleSet (m n : ℕ) (Epen Epen' : (Fin (m * n) → Bool) → ℝ) :
    Finset (Fin m → Fin n) :=
  ofmSymZeroSet m n Epen ∩ ofmPenaltyLevel m n Epen' 0

/-- Definitional expansion of `ofmFeasibleSet`. -/
lemma ofmFeasibleSet_def (m n : ℕ) (Epen Epen' : (Fin (m * n) → Bool) → ℝ) :
    ofmFeasibleSet m n Epen Epen' = ofmSymZeroSet m n Epen ∩ ofmPenaltyLevel m n Epen' 0 := by
  rfl

/-- Membership characterization of `ofmFeasibleSet`. -/
@[simp, grind =]
lemma mem_ofmFeasibleSet {m n : ℕ} {Epen Epen' : (Fin (m * n) → Bool) → ℝ}
    {x : Fin m → Fin n} :
    x ∈ ofmFeasibleSet m n Epen Epen' ↔
      Epen (productOneHotBits x) = 0 ∧ Epen' (productOneHotBits x) = 0 := by
  rw [ofmFeasibleSet_def, Finset.mem_inter, mem_ofmSymZeroSet, mem_ofmPenaltyLevel]

/-- Every feasible configuration in $\mathcal{F}$ belongs to the symmetric zero-penalty set
$\mathcal{F}_0$ (`def:kernel-requirement`(b)). -/
theorem ofmFeasibleSet_subset_ofmSymZeroSet (m n : ℕ) (Epen Epen' : (Fin (m * n) → Bool) → ℝ) :
    ofmFeasibleSet m n Epen Epen' ⊆ ofmSymZeroSet m n Epen := by
  rw [ofmFeasibleSet_def]; exact Finset.inter_subset_left

/-- When the symmetry-breaking penalty vanishes ($H'_{\mathrm{pen}} = 0$), the full feasible set
$\mathcal{F}$ coincides with $\mathcal{F}_0$ (`def:kernel-requirement`(b)). -/
theorem ofmFeasibleSet_eq_ofmSymZeroSet_of_zero (m n : ℕ) (Epen : (Fin (m * n) → Bool) → ℝ) :
    ofmFeasibleSet m n Epen 0 = ofmSymZeroSet m n Epen := by
  ext x; simp

/-- Concrete intended-domain non-vacuity witness on $m = n = 3$ with `permPenalty 3 3` and
symmetry-breaking penalty $H'_{\mathrm{pen}}(y) = \mathbf{1}[y_0 = \mathrm{false}]$: the Hamiltonian
lies in `InOFMKernel`, `![0, 1, 2]` lies in `ofmFeasibleSet`, while `![1, 0, 2]` lies in
`ofmSymZeroSet` yet outside `ofmFeasibleSet` (`def:kernel-requirement`(b)). -/
theorem witness_ofmKernel_symBreak_fin_three :
    let Epen' : (Fin (3 * 3) → Bool) → ℝ := fun y ↦ if y 0 then 0 else 1
    InOFMKernel 3 3 (3 * (3 + 1) ^ 2) (ofmProblemHamiltonian (permPenalty 3 3) 0 Epen') ∧
      ![(0 : Fin 3), 1, 2] ∈ ofmFeasibleSet 3 3 (permPenalty 3 3) Epen' ∧
      ![(1 : Fin 3), 0, 2] ∈ ofmSymZeroSet 3 3 (permPenalty 3 3) ∧
      ![(1 : Fin 3), 0, 2] ∉ ofmFeasibleSet 3 3 (permPenalty 3 3) Epen' := by
  intro Epen'
  have hbij0 : Function.Bijective ![(0 : Fin 3), 1, 2] :=
    (show Function.Involutive ![(0 : Fin 3), 1, 2] from fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          cases i using Fin.cases with
          | zero => simp
          | succ i => exact Fin.elim0 i).bijective
  have hbij1 : Function.Bijective ![(1 : Fin 3), 0, 2] :=
    (show Function.Involutive ![(1 : Fin 3), 0, 2] from fun i ↦ by
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          cases i using Fin.cases with
          | zero => simp
          | succ i => exact Fin.elim0 i).bijective
  have hmem0 : ![(0 : Fin 3), 1, 2] ∈ ofmSymZeroSet 3 3 (permPenalty 3 3) := by
    rw [ofmSymZeroSet_def, mem_ofmPenaltyLevel_zero_permPenalty_iff]; exact hbij0
  have hmem1 : ![(1 : Fin 3), 0, 2] ∈ ofmSymZeroSet 3 3 (permPenalty 3 3) := by
    rw [ofmSymZeroSet_def, mem_ofmPenaltyLevel_zero_permPenalty_iff]; exact hbij1
  have hprod0 : finProdFinEquiv ((0 : Fin 3), (0 : Fin 3)) = (0 : Fin (3 * 3)) := by decide
  have hbit0 : productOneHotBits ![(0 : Fin 3), 1, 2] 0 = true := by
    have h := congrFun (congrFun (blockBitsEquiv_symm_productOneHotBits ![(0 : Fin 3), 1, 2]) 0) 0
    rw [blockBitsEquiv_symm_apply, hprod0, oneHotBits_apply] at h
    exact h.trans (by decide)
  have hbit1 : productOneHotBits ![(1 : Fin 3), 0, 2] 0 = false := by
    have h := congrFun (congrFun (blockBitsEquiv_symm_productOneHotBits ![(1 : Fin 3), 0, 2]) 0) 0
    rw [blockBitsEquiv_symm_apply, hprod0, oneHotBits_apply] at h
    exact h.trans (by decide)
  refine ⟨inOFMKernel_permPenalty (m := 3) (n := 3) (by decide) 0 Epen', ?_, hmem1, ?_⟩
  · rw [mem_ofmFeasibleSet]
    refine ⟨mem_ofmSymZeroSet.mp hmem0, ?_⟩
    dsimp only [Epen']
    rw [hbit0]
    simp
  · intro hfeas
    rw [mem_ofmFeasibleSet] at hfeas
    have h1 : Epen' (productOneHotBits ![(1 : Fin 3), 0, 2]) = 0 := hfeas.2
    dsimp only [Epen'] at h1
    rw [hbit1] at h1
    simp at h1

end OFMKernelDefinition

/-! ### 3. Depth-$p$ CE--QAOA Circuit and Persistent One-Hot Invariance -/

section CEQAOACircuit

/-- One alternating layer $U_M(\beta) e^{-i\gamma H_C}$ of CE--QAOA on `QubitSpace (m * n)`
using the complete-graph block-XY product mixer (`main.tex:858-866`). -/
noncomputable def ceQaoaLayer (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : ℝ) :
    QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n) :=
  (completeXYProductMixer m n β).comp (diagPhaseUnitary γ E)

lemma ceQaoaLayer_def (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : ℝ) :
    ceQaoaLayer m n E γ β = (completeXYProductMixer m n β).comp (diagPhaseUnitary γ E) := by rfl

@[simp, grind =]
lemma ceQaoaLayer_apply (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : ℝ)
    (ψ : QubitSpace (m * n)) :
    ceQaoaLayer m n E γ β ψ = completeXYProductMixer m n β (diagPhaseUnitary γ E ψ) := by rfl

/-- Every CE--QAOA layer preserves inner products (is unitary). -/
lemma inner_ceQaoaLayer (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : ℝ)
    (ψ φ : QubitSpace (m * n)) :
    ⟪ceQaoaLayer m n E γ β ψ, ceQaoaLayer m n E γ β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [ceQaoaLayer_apply, ceQaoaLayer_apply, inner_completeXYProductMixer, inner_diagPhaseUnitary]

/-- Every diagonal phase unitary preserves `productOneHotSubspace m n`. -/
lemma diagPhaseUnitary_mapsTo_productOneHotSubspace (m n : ℕ) (γ : ℝ)
    (E : (Fin (m * n) → Bool) → ℝ) :
    Set.MapsTo (diagPhaseUnitary γ E)
      (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  intro ψ hψ
  change ψ ∈ productOneHotSubspace m n at hψ
  change diagPhaseUnitary γ E ψ ∈ productOneHotSubspace m n
  rw [mem_productOneHotSubspace_iff] at hψ ⊢
  intro y hy; rw [diagPhaseUnitary_apply, hψ y hy, mul_zero]

/-- Every CE--QAOA layer preserves `productOneHotSubspace m n`. -/
lemma ceQaoaLayer_mapsTo_productOneHotSubspace (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ)
    (γ β : ℝ) :
    Set.MapsTo (ceQaoaLayer m n E γ β)
      (productOneHotSubspace m n) (productOneHotSubspace m n) :=
  (completeXYProductMixer_mapsTo_productOneHotSubspace m n β).comp
    (diagPhaseUnitary_mapsTo_productOneHotSubspace m n γ E)

/-- The depth-$p$ CE--QAOA unitary $\prod_{\ell=1}^p U_M(\beta_\ell) e^{-i\gamma_\ell H_C}$ on
`QubitSpace (m * n)`, ordered so layer $0$ acts first and layer $p - 1$ acts last. -/
noncomputable def ceQaoaUnitary (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (QubitSpace (m * n) →ₗ[ℂ] QubitSpace (m * n))
  | 0, _, _ => LinearMap.id
  | p + 1, γ, β =>
      (ceQaoaLayer m n E (γ (Fin.last p)) (β (Fin.last p))).comp
        (ceQaoaUnitary m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc))

@[simp]
lemma ceQaoaUnitary_zero (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin 0 → ℝ) :
    ceQaoaUnitary m n E γ β = LinearMap.id := by rfl

lemma ceQaoaUnitary_succ (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin (p + 1) → ℝ) :
    ceQaoaUnitary m n E γ β =
      (ceQaoaLayer m n E (γ (Fin.last p)) (β (Fin.last p))).comp
        (ceQaoaUnitary m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) := by rfl

/-- Every depth-$p$ CE--QAOA unitary preserves inner products (is unitary). -/
lemma inner_ceQaoaUnitary (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (ψ φ : QubitSpace (m * n)) :
    ⟪ceQaoaUnitary m n E γ β ψ, ceQaoaUnitary m n E γ β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ceQaoaUnitary_succ, LinearMap.comp_apply, LinearMap.comp_apply, inner_ceQaoaLayer, ih]

/-- Every depth-$p$ CE--QAOA unitary preserves $\ell^2$ norms. -/
@[simp]
lemma norm_ceQaoaUnitary (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (ψ : QubitSpace (m * n)) :
    ‖ceQaoaUnitary m n E γ β ψ‖ = ‖ψ‖ := by
  have h := inner_ceQaoaUnitary m n E γ β ψ ψ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖ceQaoaUnitary m n E γ β ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (ceQaoaUnitary m n E γ β ψ), norm_nonneg ψ]

/-- Every depth-$p$ CE--QAOA unitary preserves `productOneHotSubspace m n`. -/
lemma ceQaoaUnitary_mapsTo_productOneHotSubspace (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ)
    {p : ℕ} (γ β : Fin p → ℝ) :
    Set.MapsTo (ceQaoaUnitary m n E γ β)
      (productOneHotSubspace m n) (productOneHotSubspace m n) := by
  induction p with
  | zero => exact Set.mapsTo_id _
  | succ p ih =>
    rw [ceQaoaUnitary_succ]
    exact (ceQaoaLayer_mapsTo_productOneHotSubspace m n E _ _).comp (ih _ _)

/-- The depth-$p$ CE--QAOA output state
$\ket{\psi_p(\vec{\gamma}, \vec{\beta})} = U(\vec{\gamma}, \vec{\beta}) \ket{s_0}$
(`main.tex:858-866`). -/
noncomputable def ceQaoaState (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) : QubitSpace (m * n) :=
  ceQaoaUnitary m n E γ β (productUniformOneHotState m n)

lemma ceQaoaState_def (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ} (γ β : Fin p → ℝ) :
    ceQaoaState m n E γ β = ceQaoaUnitary m n E γ β (productUniformOneHotState m n) := by rfl

@[simp]
lemma ceQaoaState_zero (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin 0 → ℝ) :
    ceQaoaState m n E γ β = productUniformOneHotState m n := by rfl

lemma ceQaoaState_succ (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin (p + 1) → ℝ) :
    ceQaoaState m n E γ β =
      ceQaoaLayer m n E (γ (Fin.last p)) (β (Fin.last p))
        (ceQaoaState m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) := by rfl

/-- Every depth-$p$ CE--QAOA state remains inside the encoded one-hot manifold
$\mathcal{H}_{\mathrm{OH}}$. -/
theorem ceQaoaState_mem_productOneHotSubspace (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ)
    {p : ℕ} (γ β : Fin p → ℝ) :
    ceQaoaState m n E γ β ∈ productOneHotSubspace m n :=
  ceQaoaUnitary_mapsTo_productOneHotSubspace m n E γ β (productUniformOneHotState_mem m n)

/-- For $n \ge 1$, every depth-$p$ CE--QAOA state is a normalized quantum state. -/
theorem isNormalizedState_ceQaoaState {m n : ℕ} (hn : 1 ≤ n) (E : (Fin (m * n) → Bool) → ℝ)
    {p : ℕ} (γ β : Fin p → ℝ) :
    IsNormalizedState (ceQaoaState m n E γ β) := by
  rw [isNormalizedState_iff, ceQaoaState_def, norm_ceQaoaUnitary]
  exact (isNormalizedState_iff _).mp (isNormalizedState_productUniformOneHotState hn)

/-- Inner-product resolution of the identity on `productOneHotSubspace m n`: every state
$\psi \in \mathcal{H}_{\mathrm{OH}}$ expands in the orthonormal product one-hot basis as
$\psi = \sum_{x \in [n]^m} \langle x \mid \psi \rangle \ket{x}$. -/
theorem eq_sum_inner_productOneHotKet_of_mem {m n : ℕ} {ψ : QubitSpace (m * n)}
    (hψ : ψ ∈ productOneHotSubspace m n) :
    ψ = ∑ x : Fin m → Fin n, ⟪productOneHotKet x, ψ⟫_ℂ • productOneHotKet x := by
  refine (eq_sum_productOneHotKet_of_mem hψ).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [productOneHotKet_def, inner_ket_left]

end CEQAOACircuit

end Papers.arxiv_2607_13630
