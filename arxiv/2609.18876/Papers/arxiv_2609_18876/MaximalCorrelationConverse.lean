module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson, "Low-Rank Masking for Single-Server
Matrix Multiplication", arXiv:2609.18876 (v1), https://arxiv.org/abs/2609.18876v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2609_18876.MaximalCorrelationUpper
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maximal-Correlation Secrecy Converse Lower Bound (`arxiv-2609.18876`)

This module formalizes Theorem 5 (`\label{thm:converse}`, Eq. `\eqref{eq:lower}`), the full-view
converse lower bound, factor-of-two near-optimality, and a concrete `ZMod 2` witness for Section 2.5
("Maximal-Correlation Secrecy") of Alejandro Cohen, Rafael G. L. D'Oliveira, and Alex Sprintson,
*"Low-Rank Masking for Single-Server Matrix Multiplication"* (`arXiv:2609.18876v1`,
`main.tex`).

## Main declarations

-  `Papers.arxiv_2609_18876.transformedUploadJointPMF`,
  `Papers.arxiv_2609_18876.transformedFullViewPMF`:
  joint distributions of $(A, L_1(A + K)L_2)$ and $((A, B), (X, Y, X Y))$ for input-independent
  additive masks combined with secret invertible matrices $L_1, L_2$.
- `Papers.arxiv_2609_18876.kerCard`, `Papers.arxiv_2609_18876.kerCard_eq_pow`,
  `Papers.arxiv_2609_18876.kerCard_mul_isUnit`:
  kernel cardinality $g(M) = |\ker M| = q^{n - \mathrm{rank}(M)}$ and its invariance under
  multiplication by invertible matrices.
- `Papers.arxiv_2609_18876.converseLowerBound_le`:
  elementary inequality $\frac{q^{-r}}{2} \le \frac{q^{2n-r} - 2q^n + 1}{(q^n - 1)^2}$ for
  $r + 2 \le n$.
- `Papers.arxiv_2609_18876.maxCorr_transformedUpload_ge`,
  `Papers.arxiv_2609_18876.maxCorr_transformedUpload_ge_half_pow`:
  Theorem 5 (`\label{thm:converse}`, Eq. `\eqref{eq:lower}`), proving
  $\rho_{\mathrm{m}}(A; L_1(A + K)L_2) \ge \frac{q^{2n-r} - 2q^n + 1}{(q^n - 1)^2} \ge
  \frac{q^{-r}}{2}$ whenever $L_1, L_2$ are invertible and $\mathrm{rank}(K) \le r \le n - 2$
  almost surely.
- `Papers.arxiv_2609_18876.maxCorr_transformedFullView_ge`,
  `Papers.arxiv_2609_18876.maxCorr_single_le_two_mul_transformedUpload`:
  full-view converse lower bound $\rho_{\mathrm{m}}((A, B); \mathcal{T}) \ge \rho_{\mathrm{m}}(A;
  X)$
  and factor-of-two near-optimality of Low-Rank Ball and Low-Rank Factors masking.
- `Papers.arxiv_2609_18876.witness_converse_zmodTwo`:
  concrete intended-domain witness over $\mathbb{F}_2$ for $n = 3$ and $r = 1$.

## Source correspondence

All labels below refer to `main.tex` (`arXiv:2609.18876v1`):
- Section 2.5, `\label{thm:converse}` and Eq. `\eqref{eq:lower}`
  (lines 206–214, proof lines 260–266):
  `Papers.arxiv_2609_18876.transformedUploadJointPMF`,
  `Papers.arxiv_2609_18876.transformedFullViewPMF`,
  `Papers.arxiv_2609_18876.converseLowerBound_le`,
  `Papers.arxiv_2609_18876.maxCorr_transformedUpload_ge`,
  `Papers.arxiv_2609_18876.maxCorr_transformedUpload_ge_half_pow`,
  `Papers.arxiv_2609_18876.maxCorr_transformedFullView_ge`,
  `Papers.arxiv_2609_18876.maxCorr_single_le_two_mul_transformedUpload`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_18876

@[expose] public section

open scoped BigOperators ENNReal Matrix

/-! ### Section 1: Transformed Additive Masking Laws and Kernel Test Function -/

section TransformedUpload

/-- Joint probability mass function of $(A, L_1(A + K)L_2)$ for secret input $A \sim p_A$ and
independent tuple $(L_1, L_2, K) \sim p_{L_1, L_2, K}$. -/
noncomputable def transformedUploadJointPMF {n : ℕ} {F : Type*} [Mul F] [AddCommMonoid F]
    (pA : PMF (Matrix (Fin n) (Fin n) F))
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F)) :
    PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :=
  pA.bind fun a ↦ pL12K.map fun l12k ↦ (a, l12k.1 * (a + l12k.2.2) * l12k.2.1)

/-- Definitional unfolding of `transformedUploadJointPMF`. -/
theorem transformedUploadJointPMF_def {n : ℕ} {F : Type*} [Mul F] [AddCommMonoid F]
    (pA : PMF (Matrix (Fin n) (Fin n) F))
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F)) :
    transformedUploadJointPMF pA pL12K =
      pA.bind fun a ↦ pL12K.map fun l12k ↦ (a, l12k.1 * (a + l12k.2.2) * l12k.2.1) := rfl

/-- Joint probability mass function of $((A, B), (X, Y, X Y))$ where
$X = L_1(A + K)L_2$ and $Y = M_1(B + S)M_2$ for independent $(A, B) \sim p_{AB}$,
$(L_1, L_2, K) \sim p_{L_1, L_2, K}$, and $(M_1, M_2, S) \sim p_{M_1, M_2, S}$. -/
noncomputable def transformedFullViewPMF {n : ℕ} {F : Type*} [Mul F] [AddCommMonoid F]
    (pAB : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (pL12K pM12S : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F)) :
    PMF ((Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) ×
      (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F)) :=
  pAB.bind fun ab ↦ pL12K.bind fun l12k ↦ pM12S.map fun m12s ↦
    let x := l12k.1 * (ab.1 + l12k.2.2) * l12k.2.1
    let y := m12s.1 * (ab.2 + m12s.2.2) * m12s.2.1
    (ab, (x, y, x * y))

/-- Definitional unfolding of `transformedFullViewPMF`. -/
theorem transformedFullViewPMF_def {n : ℕ} {F : Type*} [Mul F] [AddCommMonoid F]
    (pAB : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
    (pL12K pM12S : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F)) :
    transformedFullViewPMF pAB pL12K pM12S =
      pAB.bind fun ab ↦ pL12K.bind fun l12k ↦ pM12S.map fun m12s ↦
        let x := l12k.1 * (ab.1 + l12k.2.2) * l12k.2.1
        let y := m12s.1 * (ab.2 + m12s.2.2) * m12s.2.1
        (ab, (x, y, x * y)) := rfl

private lemma sum_toReal_transformedUpload {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (pA : PMF (Matrix (Fin n) (Fin n) F))
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F))
    (u : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F → ℝ) :
    ∑ ω : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F,
        (transformedUploadJointPMF pA pL12K ω).toReal * u ω =
      ∑ l12k, (pL12K l12k).toReal *
        ∑ a, (pA a).toReal * u (a, l12k.1 * (a + l12k.2.2) * l12k.2.1) := by
  classical
  let joint := pA.bind fun a ↦ pL12K.map fun l12k ↦ (a, l12k)
  have hmap : transformedUploadJointPMF pA pL12K =
      joint.map fun p ↦ (p.1, p.2.1 * (p.1 + p.2.2.2) * p.2.2.1) := by
    rw [transformedUploadJointPMF_def, PMF.map_bind]
    refine congrArg (pA.bind ·) (funext fun a ↦ ?_)
    rw [PMF.map_comp]
    rfl
  have hjoint : ∀ a l12k, joint (a, l12k) = pA a * pL12K l12k := fun a l12k ↦ by
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply (fun l ↦ (a, l)), tsum_eq_single l12k]
      · simp
      · intro l hl
        simp [show (a, l12k) ≠ (a, l) from fun h ↦ hl (Prod.mk.inj h).2.symm]
    · intro a' ha'
      rw [PMF.map_apply (fun l ↦ (a', l)), mul_eq_zero]
      right
      refine (tsum_congr fun l ↦ ?_).trans tsum_zero
      simp [show (a, l12k) ≠ (a', l) from fun h ↦ ha' (Prod.mk.inj h).1.symm]
  rw [hmap, sum_toReal_map_pmf, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l12k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hjoint a l12k, ENNReal.toReal_mul]
  ring

/-- Kernel cardinality $g(M) = |\ker M|$ of an $n \times n$ matrix $M$ over a field $F$. -/
noncomputable def kerCard (n : ℕ) (F : Type*) [Field F]
    (M : Matrix (Fin n) (Fin n) F) : ℕ :=
  Nat.card (LinearMap.ker M.mulVecLin)

/-- Exact formula $|\ker M| = |F|^{n - \mathrm{rank}(M)}$ over a finite field $F$. -/
theorem kerCard_eq_pow (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M : Matrix (Fin n) (Fin n) F) :
    kerCard n F M = Fintype.card F ^ (n - M.rank) := by
  let := Fintype.ofFinite (LinearMap.ker M.mulVecLin)
  rw [kerCard, ← Fintype.card_eq_nat_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker M.mulVecLin)]
  congr 1
  have hrk := M.mulVecLin.finrank_range_add_finrank_ker
  have hr1 : Module.finrank F (LinearMap.range M.mulVecLin) = M.rank := rfl
  have hr2 : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Kernel cardinality is invariant under left and right multiplication by invertible matrices:
$|\ker(L_1 M L_2)| = |\ker M|$ whenever $L_1$ and $L_2$ are units. -/
theorem kerCard_mul_isUnit (n : ℕ) (F : Type*) [Field F] [Finite F]
    {L₁ L₂ M : Matrix (Fin n) (Fin n) F} (hL₁ : IsUnit L₁) (hL₂ : IsUnit L₂) :
    kerCard n F (L₁ * M * L₂) = kerCard n F M := by
  let := Fintype.ofFinite F
  rw [kerCard_eq_pow, kerCard_eq_pow, Matrix.rank_mul_right_of_isUnit _ hL₂,
    Matrix.rank_mul_left_of_isUnit hL₁]

private lemma kerCard_eq_sum_ite (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (M : Matrix (Fin n) (Fin n) F) :
    (kerCard n F M : ℝ) =
      (by
        classical
        exact ∑ v : Fin n → F, if M *ᵥ v = 0 then (1 : ℝ) else 0) := by
  classical
  rw [kerCard, ← Fintype.card_eq_nat_card, Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [LinearMap.mem_ker]

end TransformedUpload

/-! ### Section 2: Row-by-Row Linear Counting for Kernel Co-Occurrence -/

section KernelCounting

private def rowDotPair {n : ℕ} {F : Type*} [Field F] (v w : Fin n → F) :
    (Fin n → F) →ₗ[F] F × F where
  toFun a := (a ⬝ᵥ v, a ⬝ᵥ w)
  map_add' a b := by ext <;> simp [add_dotProduct]
  map_smul' c a := by ext <;> simp [smul_dotProduct]

private lemma finrank_range_rowDotPair_zero_zero {n : ℕ} {F : Type*} [Field F] :
    Module.finrank F (LinearMap.range (rowDotPair (0 : Fin n → F) 0)) = 0 := by
  have hzero : rowDotPair (0 : Fin n → F) 0 = 0 := by
    ext a <;> simp [rowDotPair]
  rw [hzero, LinearMap.range_zero, finrank_bot]

private lemma finrank_range_rowDotPair_zero_left {n : ℕ} {F : Type*} [Field F]
    {w : Fin n → F} (hw : w ≠ 0) :
    Module.finrank F (LinearMap.range (rowDotPair 0 w)) = 1 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  have hrange : LinearMap.range (rowDotPair 0 w) = LinearMap.range (LinearMap.inr F F F) := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      exact ⟨a ⬝ᵥ w, by ext <;> simp [rowDotPair]⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨Pi.single j₀ (c * (w j₀)⁻¹), ?_⟩
      ext
      · simp [rowDotPair]
      · simp [rowDotPair, mul_assoc, inv_mul_cancel₀ hj₀]
  rw [hrange, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_self]

private lemma finrank_range_rowDotPair_smul {n : ℕ} {F : Type*} [Field F]
    {v : Fin n → F} (hv : v ≠ 0) (c : F) :
    Module.finrank F (LinearMap.range (rowDotPair v (c • v))) = 1 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  let φ : F →ₗ[F] F × F := LinearMap.id.prod (c • LinearMap.id)
  have hinj : Function.Injective φ := fun x y h ↦ congrArg Prod.fst h
  have hrange : LinearMap.range (rowDotPair v (c • v)) = LinearMap.range φ := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      refine ⟨a ⬝ᵥ v, ?_⟩
      ext <;> simp [φ, rowDotPair, dotProduct_smul, smul_eq_mul]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single j₀ (x * (v j₀)⁻¹), ?_⟩
      ext
      · simp [φ, rowDotPair, mul_assoc, inv_mul_cancel₀ hj₀]
      · simp only [φ, rowDotPair, LinearMap.prod_apply, LinearMap.id_coe,
          smul_eq_mul, dotProduct_smul]
        change c * (Pi.single j₀ (x * (v j₀)⁻¹) ⬝ᵥ v) = c * x
        simp only [dotProduct, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        calc c * (x * (v j₀)⁻¹ * v j₀) = c * (x * ((v j₀)⁻¹ * v j₀)) := by ring
          _ = c * x := by rw [inv_mul_cancel₀ hj₀, mul_one]
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_self]

private lemma exists_dual_pair_of_not_smul {n : ℕ} {F : Type*} [Field F]
    {v w : Fin n → F} (hv : v ≠ 0) (hvw : ∀ c : F, w ≠ c • v) :
    ∃ a₁ a₂ : Fin n → F,
      a₁ ⬝ᵥ v = 1 ∧ a₂ ⬝ᵥ v = 0 ∧ a₂ ⬝ᵥ w = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let a₁ : Fin n → F := Pi.single i₀ (v i₀)⁻¹
  have ha₁v : a₁ ⬝ᵥ v = 1 := by simp [a₁, inv_mul_cancel₀ hi₀]
  let w' : Fin n → F := w - (a₁ ⬝ᵥ w) • v
  have hw' : w' ≠ 0 := sub_ne_zero.mpr (hvw (a₁ ⬝ᵥ w))
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hw'
  let b : Fin n → F := Pi.single i₁ (w' i₁)⁻¹
  have hbw' : b ⬝ᵥ w' = 1 := by simp [b, inv_mul_cancel₀ hi₁]
  let a₂ : Fin n → F := b - (b ⬝ᵥ v) • a₁
  have ha₂v : a₂ ⬝ᵥ v = 0 := by
    simp [a₂, sub_dotProduct, smul_dotProduct, ha₁v]
  have ha₂w : a₂ ⬝ᵥ w = 1 := by
    have hw_eq : b ⬝ᵥ w - (b ⬝ᵥ v) * (a₁ ⬝ᵥ w) = b ⬝ᵥ w' := by
      simp [w', dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    simpa [a₂, sub_dotProduct, smul_dotProduct, hw_eq] using hbw'
  exact ⟨a₁, a₂, ha₁v, ha₂v, ha₂w⟩

private lemma finrank_range_rowDotPair_of_not_smul {n : ℕ} {F : Type*} [Field F]
    {v w : Fin n → F} (hv : v ≠ 0) (hvw : ∀ c : F, w ≠ c • v) :
    Module.finrank F (LinearMap.range (rowDotPair v w)) = 2 := by
  obtain ⟨a₁, a₂, ha₁v, ha₂v, ha₂w⟩ := exists_dual_pair_of_not_smul hv hvw
  have htop : LinearMap.range (rowDotPair v w) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨α, β⟩
    refine ⟨α • a₁ + (β - α * (a₁ ⬝ᵥ w)) • a₂, ?_⟩
    ext
    · simp [rowDotPair, add_dotProduct, smul_dotProduct, ha₁v, ha₂v]
    · simp [rowDotPair, add_dotProduct, smul_dotProduct, ha₂w]
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self]

private lemma card_filter_mulVec_pair_of_exists {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (v w y₁ y₂ : Fin n → F) (hb : ∃ b : Matrix (Fin n) (Fin n) F, b *ᵥ v = y₁ ∧ b *ᵥ w = y₂) :
    (by
      classical
      exact (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
        A *ᵥ v = y₁ ∧ A *ᵥ w = y₂).card) =
      Fintype.card F ^ ((n - Module.finrank F (LinearMap.range (rowDotPair v w))) * n) := by
  classical
  obtain ⟨b, hb1, hb2⟩ := hb
  let e : { A : Matrix (Fin n) (Fin n) F // A *ᵥ v = y₁ ∧ A *ᵥ w = y₂ } ≃
      (Fin n → LinearMap.ker (rowDotPair v w)) :=
    { toFun := fun ⟨A, hA1, hA2⟩ i ↦
        ⟨fun j ↦ A i j - b i j, LinearMap.mem_ker.mpr (by
          ext
          · simp only [rowDotPair, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, sub_mul,
              Finset.sum_sub_distrib]
            change (A *ᵥ v) i - (b *ᵥ v) i = 0
            rw [hA1, hb1, sub_self]
          · simp only [rowDotPair, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, sub_mul,
              Finset.sum_sub_distrib]
            change (A *ᵥ w) i - (b *ᵥ w) i = 0
            rw [hA2, hb2, sub_self])⟩
      invFun := fun f ↦
        ⟨Matrix.of fun i j ↦ b i j + (f i).1 j, by
          constructor
          · ext i
            have hf1 : (f i).1 ⬝ᵥ v = 0 := by
              simpa [rowDotPair] using congrArg Prod.fst (LinearMap.mem_ker.mp (f i).2)
            simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, add_mul, Finset.sum_add_distrib]
            change (b *ᵥ v) i + (f i).1 ⬝ᵥ v = y₁ i
            rw [hb1, hf1, add_zero]
          · ext i
            have hf2 : (f i).1 ⬝ᵥ w = 0 := by
              simpa [rowDotPair] using congrArg Prod.snd (LinearMap.mem_ker.mp (f i).2)
            simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, add_mul, Finset.sum_add_distrib]
            change (b *ᵥ w) i + (f i).1 ⬝ᵥ w = y₂ i
            rw [hb2, hf2, add_zero]⟩
      left_inv := fun ⟨A, _, _⟩ ↦ by ext i j; simp
      right_inv := fun f ↦ by ext i j; simp }
  let := Fintype.ofFinite (LinearMap.ker (rowDotPair v w))
  have hcard_sub :
      (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
        A *ᵥ v = y₁ ∧ A *ᵥ w = y₂).card =
        Fintype.card { A : Matrix (Fin n) (Fin n) F // A *ᵥ v = y₁ ∧ A *ᵥ w = y₂ } :=
    (Fintype.card_subtype _).symm
  rw [hcard_sub, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card,
    Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (rowDotPair v w)), ← pow_mul]
  congr 2
  have hrk := (rowDotPair v w).finrank_range_add_finrank_ker
  have hr2 : Module.finrank F (Fin n → F) = n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

private lemma card_filter_mulVec_pair_of_not_exists {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (v w y₁ y₂ : Fin n → F)
    (hnb : ¬ ∃ b : Matrix (Fin n) (Fin n) F, b *ᵥ v = y₁ ∧ b *ᵥ w = y₂) :
    (by
      classical
      exact (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
        A *ᵥ v = y₁ ∧ A *ᵥ w = y₂).card) = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hA
  exact hnb ⟨A, hA⟩

private lemma exists_mulVec_zero_left {n : ℕ} {F : Type*} [Field F]
    {w : Fin n → F} (hw : w ≠ 0) (y₂ : Fin n → F) :
    ∃ b : Matrix (Fin n) (Fin n) F, b *ᵥ 0 = 0 ∧ b *ᵥ w = y₂ := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
  refine ⟨Matrix.of fun i j ↦ if j = j₀ then y₂ i * (w j₀)⁻¹ else 0, by simp, ?_⟩
  ext i
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single j₀]
  · simp [mul_assoc, inv_mul_cancel₀ hj₀]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h

private lemma exists_mulVec_pair_of_not_smul {n : ℕ} {F : Type*} [Field F]
    {v w : Fin n → F} (hv : v ≠ 0) (hvw : ∀ c : F, w ≠ c • v) (y₁ y₂ : Fin n → F) :
    ∃ b : Matrix (Fin n) (Fin n) F, b *ᵥ v = y₁ ∧ b *ᵥ w = y₂ := by
  obtain ⟨a₁, a₂, ha₁v, ha₂v, ha₂w⟩ := exists_dual_pair_of_not_smul hv hvw
  refine ⟨Matrix.of fun i j ↦ (y₁ i • a₁ + (y₂ i - y₁ i * (a₁ ⬝ᵥ w)) • a₂) j, ?_, ?_⟩
  · ext i
    change (y₁ i • a₁ + (y₂ i - y₁ i * (a₁ ⬝ᵥ w)) • a₂) ⬝ᵥ v = y₁ i
    simp [add_dotProduct, smul_dotProduct, ha₁v, ha₂v]
  · ext i
    change (y₁ i • a₁ + (y₂ i - y₁ i * (a₁ ⬝ᵥ w)) • a₂) ⬝ᵥ w = y₂ i
    simp [add_dotProduct, smul_dotProduct, ha₂w]

private lemma sum_kerCard_uniform {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F] :
    (∑ A : Matrix (Fin n) (Fin n) F, (kerCard n F A : ℝ)) =
      2 * (Fintype.card F : ℝ) ^ (n * n) - (Fintype.card F : ℝ) ^ ((n - 1) * n) := by
  classical
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  simp_rw [kerCard_eq_sum_ite]
  rw [Finset.sum_comm]
  have hterm : ∀ v : Fin n → F,
      (∑ A : Matrix (Fin n) (Fin n) F, if A *ᵥ v = 0 then (1 : ℝ) else 0) =
        if v = 0 then q ^ (n * n) else q ^ ((n - 1) * n) := fun v ↦ by
    have heq_pair : ∀ A : Matrix (Fin n) (Fin n) F,
        (A *ᵥ v = 0) ↔ (A *ᵥ v = 0 ∧ A *ᵥ 0 = 0) := fun A ↦ by simp
    have hcard_eq :
        (∑ A : Matrix (Fin n) (Fin n) F, if A *ᵥ v = 0 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
            A *ᵥ v = 0 ∧ A *ᵥ 0 = 0).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [if_congr (heq_pair A) rfl rfl]
    rw [hcard_eq]
    by_cases hv : v = 0
    · subst hv
      rw [ite_eq_left rfl, card_filter_mulVec_pair_of_exists 0 0 0 0 ⟨0, by simp⟩,
        finrank_range_rowDotPair_zero_zero, Nat.sub_zero]
      push_cast
      rfl
    · rw [ite_eq_right hv, card_filter_mulVec_pair_of_exists v 0 0 0 ⟨0, by simp⟩]
      have hfr : Module.finrank F (LinearMap.range (rowDotPair v 0)) = 1 := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
        have hrange : LinearMap.range (rowDotPair v 0) = LinearMap.range (LinearMap.inl F F F) := by
          apply le_antisymm
          · rintro _ ⟨a, rfl⟩
            exact ⟨a ⬝ᵥ v, by ext <;> simp [rowDotPair]⟩
          · rintro _ ⟨c, rfl⟩
            refine ⟨Pi.single j₀ (c * (v j₀)⁻¹), ?_⟩
            ext
            · simp [rowDotPair, mul_assoc, inv_mul_cancel₀ hj₀]
            · simp [rowDotPair]
        rw [hrange, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
      rw [hfr]
      push_cast
      rfl
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → F)), ite_eq_left rfl]
  have hrest : (∑ v ∈ Finset.univ.erase (0 : Fin n → F),
      if v = 0 then q ^ (n * n) else q ^ ((n - 1) * n)) =
      (q ^ n - 1) * q ^ ((n - 1) * n) := by
    have hcongr : (∑ v ∈ Finset.univ.erase (0 : Fin n → F),
        if v = 0 then q ^ (n * n) else q ^ ((n - 1) * n)) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin n → F), q ^ ((n - 1) * n) :=
      Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.mem_erase.mp hv).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n (Fintype.card F) Fintype.card_pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hexp : n + (n - 1) * n = n * n := by
    zify [hn]
    ring
  have hpow_nn : q ^ n * q ^ ((n - 1) * n) = q ^ (n * n) := by
    rw [← pow_add, hexp]
  rw [hrest, sub_mul, one_mul, hpow_nn]
  change q ^ (n * n) + (q ^ (n * n) - q ^ ((n - 1) * n)) =
    2 * q ^ (n * n) - q ^ ((n - 1) * n)
  ring

private lemma sum_kerCard_mul_add_uniform {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F] [Fintype F]
    (K : Matrix (Fin n) (Fin n) F) :
    (∑ A : Matrix (Fin n) (Fin n) F, (kerCard n F A : ℝ) * (kerCard n F (A + K) : ℝ)) =
      (Fintype.card F : ℝ) ^ ((n - 2) * n) *
        (4 * (Fintype.card F : ℝ) ^ (2 * n) -
          2 * ((Fintype.card F : ℝ) + 1) * (Fintype.card F : ℝ) ^ n +
          (Fintype.card F : ℝ) +
          ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (2 * n - K.rank)) := by
  classical
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hn1 : 1 ≤ n := by omega
  have hpow_n1 : q ^ ((n - 1) * n) = q ^ ((n - 2) * n) * q ^ n := by
    have hexp : (n - 2) * n + n = (n - 1) * n := by zify [hn, hn1]; ring
    rw [← pow_add, hexp]
  have hpow_nn : q ^ (n * n) = q ^ ((n - 2) * n) * q ^ (2 * n) := by
    have hexp : (n - 2) * n + 2 * n = n * n := by zify [hn]; ring
    rw [← pow_add, hexp]
  have heq_cond : ∀ (A : Matrix (Fin n) (Fin n) F) (v w : Fin n → F),
      (A *ᵥ v = 0 ∧ (A + K) *ᵥ w = 0) ↔ (A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w) := fun A v w ↦ by
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, add_eq_zero_iff_eq_neg]
  have hsum_swap :
      (∑ A : Matrix (Fin n) (Fin n) F, (kerCard n F A : ℝ) * (kerCard n F (A + K) : ℝ)) =
        ∑ v : Fin n → F, ∑ w : Fin n → F,
          ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
            A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w).card : ℝ) := by
    simp_rw [kerCard_eq_sum_ite]
    have h1 : ∀ A : Matrix (Fin n) (Fin n) F,
        (∑ v : Fin n → F, if A *ᵥ v = 0 then (1 : ℝ) else 0) *
          (∑ w : Fin n → F, if (A + K) *ᵥ w = 0 then (1 : ℝ) else 0) =
          ∑ v : Fin n → F, ∑ w : Fin n → F,
            if A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w then (1 : ℝ) else 0 := fun A ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hv : A *ᵥ v = 0 <;> by_cases hw : (A + K) *ᵥ w = 0
      · have hpair : A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w := (heq_cond A v w).mp ⟨hv, hw⟩
        simp [hv, hw, hpair]
      · have hpair : ¬ (A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w) :=
          fun h ↦ hw ((heq_cond A v w).mpr h).2
        rw [ite_eq_left hv, ite_eq_right hw, mul_zero, ite_eq_right hpair]
      · have hpair : ¬ (A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w) := fun h ↦ hv h.1
        rw [ite_eq_right hv, zero_mul, ite_eq_right hpair]
      · have hpair : ¬ (A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w) := fun h ↦ hv h.1
        rw [ite_eq_right hv, zero_mul, ite_eq_right hpair]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_boole]
  let term : (Fin n → F) → (Fin n → F) → ℝ := fun v w ↦
    ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦
      A *ᵥ v = 0 ∧ A *ᵥ w = -K *ᵥ w).card : ℝ)
  have hterm_zero_zero : term 0 0 = q ^ (n * n) := by
    dsimp only [term]
    rw [card_filter_mulVec_pair_of_exists 0 0 0 (-K *ᵥ 0) ⟨0, by simp⟩,
      finrank_range_rowDotPair_zero_zero, Nat.sub_zero]
    push_cast
    rfl
  have hterm_zero_left : ∀ {w : Fin n → F}, w ≠ 0 → term 0 w = q ^ ((n - 1) * n) := fun {w} hw ↦ by
    dsimp only [term]
    rw [card_filter_mulVec_pair_of_exists 0 w 0 (-K *ᵥ w) (exists_mulVec_zero_left hw (-K *ᵥ w)),
      finrank_range_rowDotPair_zero_left hw]
    push_cast
    rfl
  have hterm_smul : ∀ {v : Fin n → F}, v ≠ 0 → ∀ c : F,
      term v (c • v) = if c = 0 ∨ K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0 := fun {v} hv c ↦ by
    dsimp only [term]
    by_cases hc : c = 0 ∨ K *ᵥ v = 0
    · rw [ite_eq_left hc]
      have hb : ∃ b : Matrix (Fin n) (Fin n) F, b *ᵥ v = 0 ∧ b *ᵥ (c • v) = -K *ᵥ (c • v) := by
        refine ⟨0, by simp, ?_⟩
        rcases hc with rfl | hKv
        · simp
        · simp [Matrix.mulVec_smul, Matrix.neg_mulVec, hKv]
      rw [card_filter_mulVec_pair_of_exists v (c • v) 0 (-K *ᵥ (c • v)) hb,
        finrank_range_rowDotPair_smul hv c]
      push_cast
      rfl
    · rw [ite_eq_right hc]
      push Not at hc
      have hnb : ¬ ∃ b : Matrix (Fin n) (Fin n) F,
          b *ᵥ v = 0 ∧ b *ᵥ (c • v) = -K *ᵥ (c • v) := by
        rintro ⟨b, hb1, hb2⟩
        have h1 : b *ᵥ (c • v) = 0 := by rw [Matrix.mulVec_smul, hb1, smul_zero]
        have h2 : (-K *ᵥ (c • v)) = c • (-K *ᵥ v) := by rw [Matrix.mulVec_smul]
        rw [h1, h2] at hb2
        have h3 : (-K *ᵥ v) = 0 := (smul_eq_zero.mp hb2.symm).resolve_left hc.1
        have h4 : K *ᵥ v = 0 := by
          rw [Matrix.neg_mulVec, neg_eq_zero] at h3
          exact h3
        exact hc.2 h4
      rw [card_filter_mulVec_pair_of_not_exists v (c • v) 0 (-K *ᵥ (c • v)) hnb, Nat.cast_zero]
  have hterm_not_smul : ∀ {v w : Fin n → F}, v ≠ 0 → (∀ c : F, w ≠ c • v) →
      term v w = q ^ ((n - 2) * n) := fun {v w} hv hvw ↦ by
    dsimp only [term]
    rw [card_filter_mulVec_pair_of_exists v w 0 (-K *ᵥ w)
        (exists_mulVec_pair_of_not_smul hv hvw 0 (-K *ᵥ w)),
      finrank_range_rowDotPair_of_not_smul hv hvw]
    push_cast
    rfl
  have hsum_v0 : (∑ w : Fin n → F, term 0 w) =
      q ^ (n * n) + (q ^ n - 1) * q ^ ((n - 1) * n) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → F)), hterm_zero_zero]
    have hcongr : (∑ w ∈ Finset.univ.erase (0 : Fin n → F), term 0 w) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin n → F), q ^ ((n - 1) * n) :=
      Finset.sum_congr rfl fun w hw ↦ hterm_zero_left (Finset.mem_erase.mp hw).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n (Fintype.card F) Fintype.card_pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hsum_v_nz : ∀ {v : Fin n → F}, v ≠ 0 →
      (∑ w : Fin n → F, term v w) =
        q ^ ((n - 1) * n) + (q - 1) * (if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) +
          (q ^ n - q) * q ^ ((n - 2) * n) := by
    intro v hv
    let Sdep : Finset (Fin n → F) := Finset.univ.image fun c : F ↦ c • v
    have hinj : Function.Injective fun c : F ↦ c • v := smul_left_injective F hv
    rw [← Finset.sum_sdiff (Finset.subset_univ Sdep)]
    have hdep : (∑ w ∈ Sdep, term v w) =
        q ^ ((n - 1) * n) + (q - 1) * (if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      simp_rw [hterm_smul hv]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), ite_eq_left (Or.inl rfl)]
      have hcongr : (∑ c ∈ Finset.univ.erase (0 : F),
          if c = 0 ∨ K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) =
          ∑ _ ∈ Finset.univ.erase (0 : F), (if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) :=
        Finset.sum_congr rfl fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul]
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub h1, Nat.cast_one]
    have hind : (∑ w ∈ Finset.univ \ Sdep, term v w) = (q ^ n - q) * q ^ ((n - 2) * n) := by
      have hcongr : (∑ w ∈ Finset.univ \ Sdep, term v w) =
          ∑ _ ∈ Finset.univ \ Sdep, q ^ ((n - 2) * n) := by
        refine Finset.sum_congr rfl fun w hw ↦ hterm_not_smul hv fun c hc ↦ ?_
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
      have hqn_ge : Fintype.card F ≤ Fintype.card F ^ n :=
        Nat.le_self_pow (by omega : n ≠ 0) (Fintype.card F)
      rw [Nat.cast_sub hqn_ge, Nat.cast_pow]
    rw [hdep, hind]
    ring
  have hker_nz : (∑ v ∈ Finset.univ.erase (0 : Fin n → F),
      if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) =
      (q ^ (n - K.rank) - 1) * q ^ ((n - 1) * n) := by
    have hfull : (∑ v : Fin n → F, if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) =
        q ^ (n - K.rank) * q ^ ((n - 1) * n) := by
      have h1 : (∑ v : Fin n → F, if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0) =
          (∑ v : Fin n → F, if K *ᵥ v = 0 then (1 : ℝ) else 0) * q ^ ((n - 1) * n) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
      rw [h1, ← kerCard_eq_sum_ite, kerCard_eq_pow, Nat.cast_pow]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → F)),
      ite_eq_left (by simp)] at hfull
    linarith
  rw [hsum_swap]
  change (∑ v : Fin n → F, ∑ w : Fin n → F, term v w) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → F)), hsum_v0]
  have hsum_rest : (∑ v ∈ Finset.univ.erase (0 : Fin n → F), ∑ w : Fin n → F, term v w) =
      (q ^ n - 1) * (q ^ ((n - 1) * n) + (q ^ n - q) * q ^ ((n - 2) * n)) +
        (q - 1) * ((q ^ (n - K.rank) - 1) * q ^ ((n - 1) * n)) := by
    have hcongr : (∑ v ∈ Finset.univ.erase (0 : Fin n → F), ∑ w : Fin n → F, term v w) =
        ∑ v ∈ Finset.univ.erase (0 : Fin n → F),
          ((q ^ ((n - 1) * n) + (q ^ n - q) * q ^ ((n - 2) * n)) +
            (q - 1) * (if K *ᵥ v = 0 then q ^ ((n - 1) * n) else 0)) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hsum_v_nz (Finset.mem_erase.mp hv).1]
      ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hker_nz]
    have h1 : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow n (Fintype.card F) Fintype.card_pos
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hrk : K.rank ≤ n := K.rank_le_height
  have hexp_rk : (n - K.rank) + n = 2 * n - K.rank := by omega
  have hpow_rk : q ^ (n - K.rank) * q ^ n = q ^ (2 * n - K.rank) := by
    rw [← pow_add, hexp_rk]
  have hpow_2n : q ^ n * q ^ n = q ^ (2 * n) := by
    rw [← pow_add, ← two_mul]
  rw [hsum_rest]
  calc q ^ (n * n) + (q ^ n - 1) * q ^ ((n - 1) * n) +
        ((q ^ n - 1) * (q ^ ((n - 1) * n) + (q ^ n - q) * q ^ ((n - 2) * n)) +
          (q - 1) * ((q ^ (n - K.rank) - 1) * q ^ ((n - 1) * n)))
      = q ^ ((n - 2) * n) * (q ^ (2 * n) + 2 * (q ^ n - 1) * q ^ n +
          (q ^ n - 1) * (q ^ n - q) +
          (q - 1) * (q ^ (n - K.rank) * q ^ n - q ^ n)) := by
        rw [hpow_nn, hpow_n1]
        ring
    _ = q ^ ((n - 2) * n) *
          (4 * q ^ (2 * n) - 2 * (q + 1) * q ^ n + q + (q - 1) * q ^ (2 * n - K.rank)) := by
        rw [hpow_rk]
        linear_combination q ^ ((n - 2) * n) * (2 * hpow_2n)

end KernelCounting

/-! ### Section 3: Theorem 5 and Full-View Converse -/

section TheoremFive

/-- Elementary comparison $\frac{q^{-r}}{2} \le \frac{q^{2n-r} - 2q^n + 1}{(q^n - 1)^2}$ for any
finite field $F$ ($q = |F| \ge 2$) and parameters $r + 2 \le n$. -/
theorem converseLowerBound_le {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r + 2 ≤ n) :
    ((Fintype.card F : ℝ) ^ (-(r : ℤ)) / 2) ≤
      (((Fintype.card F : ℝ) ^ (2 * n - r) - 2 * (Fintype.card F : ℝ) ^ n + 1) /
        ((Fintype.card F : ℝ) ^ n - 1) ^ 2) := by
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hqn_gt : 1 < q ^ n := one_lt_pow₀ (by linarith) (by omega)
  have hden_pos : 0 < 2 * q ^ r * (q ^ n - 1) ^ 2 := by positivity
  have hpow1 : q ^ (-(r : ℤ)) * (2 * q ^ r * (q ^ n - 1) ^ 2) = 2 * (q ^ n - 1) ^ 2 := by
    rw [zpow_neg, zpow_natCast]
    have hqr : q ^ r ≠ 0 := pow_ne_zero r hq_ne
    field_simp
  have hpow2 : (q ^ (2 * n - r) - 2 * q ^ n + 1) * (2 * q ^ r) =
      2 * q ^ (2 * n) - 4 * q ^ (n + r) + 2 * q ^ r := by
    have hsub : 2 * n - r + r = 2 * n := by omega
    calc (q ^ (2 * n - r) - 2 * q ^ n + 1) * (2 * q ^ r)
        = 2 * (q ^ (2 * n - r) * q ^ r) - 4 * (q ^ n * q ^ r) + 2 * q ^ r := by ring
      _ = 2 * q ^ (2 * n) - 4 * q ^ (n + r) + 2 * q ^ r := by
          rw [← pow_add, hsub, ← pow_add]
  have h4_le : 4 * q ^ (n + r) ≤ q ^ (2 * n) := by
    have h4 : (4 : ℝ) ≤ q ^ (n - r) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ q ^ 2 := by gcongr
        _ ≤ q ^ (n - r) := pow_le_pow_right₀ (by linarith) (by omega)
    have hexp : n - r + (n + r) = 2 * n := by omega
    calc 4 * q ^ (n + r)
        ≤ q ^ (n - r) * q ^ (n + r) := by gcongr
      _ = q ^ (2 * n) := by rw [← pow_add, hexp]
  have hqn4 : (4 : ℝ) ≤ q ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ q ^ 2 := by gcongr
      _ ≤ q ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  have hqr1 : (1 : ℝ) ≤ q ^ r := one_le_pow₀ (by linarith)
  rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos (sub_pos.mpr hqn_gt))]
  have hdiff : 0 ≤ (q ^ (2 * n - r) - 2 * q ^ n + 1) * 2 - q ^ (-(r : ℤ)) * (q ^ n - 1) ^ 2 := by
    have hmul_qr : 0 ≤ ((q ^ (2 * n - r) - 2 * q ^ n + 1) * 2 -
        q ^ (-(r : ℤ)) * (q ^ n - 1) ^ 2) * q ^ r := by
      have hid : ((q ^ (2 * n - r) - 2 * q ^ n + 1) * 2 -
          q ^ (-(r : ℤ)) * (q ^ n - 1) ^ 2) * q ^ r =
          (q ^ (2 * n - r) - 2 * q ^ n + 1) * (2 * q ^ r) -
            (q ^ (-(r : ℤ)) * q ^ r) * (q ^ n - 1) ^ 2 := by ring
      have hinv : q ^ (-(r : ℤ)) * q ^ r = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_ne)]
      rw [hid, hpow2, hinv, one_mul]
      have hpoly : (2 * q ^ (2 * n) - 4 * q ^ (n + r) + 2 * q ^ r) - (q ^ n - 1) ^ 2 =
          (q ^ (2 * n) - 4 * q ^ (n + r)) + (2 * q ^ n - 1) + 2 * q ^ r := by
        rw [two_mul, pow_add]
        ring
      rw [hpoly]
      linarith
    exact nonneg_of_mul_nonneg_left hmul_qr (by positivity)
  linarith

/-- **Theorem 5 (`\label{thm:converse}`, Eq. `\eqref{eq:lower}`)**: Let $A$ be uniform over
$F^{n \times n}$ and let $X = L_1 (A + K) L_2$, where $(L_1, L_2, K) \sim p_{L_1, L_2, K}$ is
independent of $A$, $L_1$ and $L_2$ are invertible (`IsUnit`), and $\mathrm{rank}(K) \le r \le n -
2$
almost surely. Then
$$\rho_{\mathrm{m}}(A; X) \ge \frac{q^{2n - r} - 2 q^n + 1}{(q^n - 1)^2},$$
where $q = |F|$. -/
theorem maxCorr_transformedUpload_ge {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r + 2 ≤ n)
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F))
    (hsupp : ∀ l12k ∈ pL12K.support,
      IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ r) :
    (((Fintype.card F : ℝ) ^ (2 * n - r) - 2 * (Fintype.card F : ℝ) ^ n + 1) /
      ((Fintype.card F : ℝ) ^ n - 1) ^ 2) ≤
      maxCorr (transformedUploadJointPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pL12K) := by
  classical
  let q : ℝ := Fintype.card F
  let N : ℝ := q ^ n
  have hq2 : (2 : ℝ) ≤ q := by
    change (2 : ℝ) ≤ (Fintype.card F : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hN_gt : 1 < N := one_lt_pow₀ (by linarith) (by omega)
  have hN_pos : 0 < N := by linarith
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let pUnif : PMF (Matrix (Fin n) (Fin n) F) := PMF.uniformFintype (Matrix (Fin n) (Fin n) F)
  let pAX := transformedUploadJointPMF pUnif pL12K
  let g : Matrix (Fin n) (Fin n) F → ℝ := fun M ↦ (kerCard n F M : ℝ)
  have hcard_mat : (Fintype.card (Matrix (Fin n) (Fin n) F) : ℝ) = q ^ (n * n) := by
    have hc : Fintype.card (Matrix (Fin n) (Fin n) F) = Fintype.card F ^ (n * n) := by
      change Fintype.card (Fin n → Fin n → F) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    rw [hc, Nat.cast_pow]
  have hpow_n1_N : q ^ (n * n) = N * q ^ ((n - 1) * n) := by
    have hexp : n + (n - 1) * n = n * n := by zify [hn1]; ring
    dsimp only [N]
    rw [← pow_add, hexp]
  have hpow_n2_N : q ^ (n * n) = q ^ ((n - 2) * n) * N ^ 2 := by
    have hexp : (n - 2) * n + 2 * n = n * n := by zify [hn2]; ring
    dsimp only [N]
    rw [← pow_mul, mul_comm n 2, ← pow_add, hexp]
  have hpUnif_val : ∀ A : Matrix (Fin n) (Fin n) F, (pUnif A).toReal = (q ^ (n * n))⁻¹ := fun A ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_mat]
  have hE_A : (∑ ω, (pAX ω).toReal * g ω.1) = 2 - N⁻¹ := by
    rw [sum_toReal_transformedUpload]
    have hinner : (∑ a, (pUnif a).toReal * g a) = 2 - N⁻¹ := by
      simp_rw [hpUnif_val, ← Finset.mul_sum]
      change (q ^ (n * n))⁻¹ * (∑ a : Matrix (Fin n) (Fin n) F, (kerCard n F a : ℝ)) = 2 - N⁻¹
      rw [sum_kerCard_uniform hn1]
      change (q ^ (n * n))⁻¹ * (2 * q ^ (n * n) - q ^ ((n - 1) * n)) = 2 - N⁻¹
      rw [hpow_n1_N]
      have hsub_ne : q ^ ((n - 1) * n) ≠ 0 := pow_ne_zero _ hq_ne
      field_simp [hN_ne, hsub_ne]
    simp_rw [hinner, ← Finset.sum_mul, sum_toReal_pmf pL12K, one_mul]
  have hbij_L : ∀ (L₁ L₂ K : Matrix (Fin n) (Fin n) F) (hL₁ : IsUnit L₁) (hL₂ : IsUnit L₂)
      (u : Matrix (Fin n) (Fin n) F → ℝ),
      (∑ a, u (L₁ * (a + K) * L₂)) = ∑ a, u a := fun L₁ L₂ K hL₁ hL₂ u ↦ by
    obtain ⟨u₁, rfl⟩ := hL₁
    obtain ⟨u₂, rfl⟩ := hL₂
    let e : Matrix (Fin n) (Fin n) F ≃ Matrix (Fin n) (Fin n) F :=
      { toFun := fun a ↦ u₁.val * (a + K) * u₂.val
        invFun := fun x ↦ u₁⁻¹.val * x * u₂⁻¹.val - K
        left_inv := fun a ↦ by
          simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
            add_sub_cancel_right]
        right_inv := fun x ↦ by
          dsimp only
          rw [sub_add_cancel]
          simp only [Matrix.mul_assoc, ← Units.val_mul]
          rw [← Matrix.mul_assoc u₁.val, ← Units.val_mul, mul_inv_cancel, inv_mul_cancel,
            Units.val_one, Matrix.one_mul, Matrix.mul_one] }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hE_X : (∑ ω, (pAX ω).toReal * g ω.2) = 2 - N⁻¹ := by
    rw [sum_toReal_transformedUpload]
    have hterm : ∀ l12k, (pL12K l12k).toReal *
        (∑ a, (pUnif a).toReal * g (l12k.1 * (a + l12k.2.2) * l12k.2.1)) =
        (pL12K l12k).toReal * (2 - N⁻¹) := fun l12k ↦ by
      by_cases hp : pL12K l12k = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]
      · obtain ⟨hL₁, hL₂, _⟩ := hsupp l12k ((PMF.mem_support_iff pL12K l12k).mpr hp)
        congr 1
        simp_rw [hpUnif_val, ← Finset.mul_sum, hbij_L l12k.1 l12k.2.1 l12k.2.2 hL₁ hL₂ g]
        change (q ^ (n * n))⁻¹ * (∑ a : Matrix (Fin n) (Fin n) F, (kerCard n F a : ℝ)) = 2 - N⁻¹
        rw [sum_kerCard_uniform hn1]
        change (q ^ (n * n))⁻¹ * (2 * q ^ (n * n) - q ^ ((n - 1) * n)) = 2 - N⁻¹
        rw [hpow_n1_N]
        have hsub_ne : q ^ ((n - 1) * n) ≠ 0 := pow_ne_zero _ hq_ne
        field_simp [hN_ne, hsub_ne]
    simp_rw [hterm, ← Finset.sum_mul, sum_toReal_pmf pL12K, one_mul]
  have hE_A2 : (∑ ω, (pAX ω).toReal * g ω.1 ^ 2) =
      4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) := by
    rw [sum_toReal_transformedUpload]
    have hinner : (∑ a, (pUnif a).toReal * g a ^ 2) =
        4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) := by
      simp_rw [hpUnif_val, ← Finset.mul_sum]
      have hsq : ∀ a, g a ^ 2 = (kerCard n F a : ℝ) * (kerCard n F (a + 0) : ℝ) := fun a ↦ by
        rw [sq, add_zero]
      simp_rw [hsq, sum_kerCard_mul_add_uniform hn2 0, Matrix.rank_zero, Nat.sub_zero]
      have hN2_eq : q ^ (2 * n) = N ^ 2 := by
        dsimp only [N]; rw [← pow_mul, mul_comm n 2]
      change (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) *
        (4 * q ^ (2 * n) - 2 * (q + 1) * N + q + (q - 1) * q ^ (2 * n))) = _
      rw [hpow_n2_N, hN2_eq]
      have hsub_ne : q ^ ((n - 2) * n) ≠ 0 := pow_ne_zero _ hq_ne
      field_simp [hN_ne, hsub_ne]
    simp_rw [hinner, ← Finset.sum_mul, sum_toReal_pmf pL12K, one_mul]
  have hE_X2 : (∑ ω, (pAX ω).toReal * g ω.2 ^ 2) =
      4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) := by
    rw [sum_toReal_transformedUpload]
    have hterm : ∀ l12k, (pL12K l12k).toReal *
        (∑ a, (pUnif a).toReal * g (l12k.1 * (a + l12k.2.2) * l12k.2.1) ^ 2) =
        (pL12K l12k).toReal * (4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1)) := fun l12k ↦ by
      by_cases hp : pL12K l12k = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]
      · obtain ⟨hL₁, hL₂, _⟩ := hsupp l12k ((PMF.mem_support_iff pL12K l12k).mpr hp)
        congr 1
        simp_rw [hpUnif_val, ← Finset.mul_sum,
          hbij_L l12k.1 l12k.2.1 l12k.2.2 hL₁ hL₂ (fun a ↦ g a ^ 2)]
        have hsq : ∀ a, g a ^ 2 = (kerCard n F a : ℝ) * (kerCard n F (a + 0) : ℝ) := fun a ↦ by
          rw [sq, add_zero]
        simp_rw [hsq, sum_kerCard_mul_add_uniform hn2 0, Matrix.rank_zero, Nat.sub_zero]
        have hN2_eq : q ^ (2 * n) = N ^ 2 := by
          dsimp only [N]; rw [← pow_mul, mul_comm n 2]
        change (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) *
          (4 * q ^ (2 * n) - 2 * (q + 1) * N + q + (q - 1) * q ^ (2 * n))) = _
        rw [hpow_n2_N, hN2_eq]
        have hsub_ne : q ^ ((n - 2) * n) ≠ 0 := pow_ne_zero _ hq_ne
        field_simp [hN_ne, hsub_ne]
    simp_rw [hterm, ← Finset.sum_mul, sum_toReal_pmf pL12K, one_mul]
  have hV_val : (4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1)) - (2 - N⁻¹) ^ 2 =
      (q - 1) * (1 - N⁻¹) ^ 2 := by ring
  have hVA : @ProbabilityTheory.variance _ ⊤ (fun ω ↦ g ω.1) (@PMF.toMeasure _ ⊤ pAX) =
      (q - 1) * (1 - N⁻¹) ^ 2 := by
    rw [variance_pmf_top, hE_A2, hE_A, hV_val]
  have hVX : @ProbabilityTheory.variance _ ⊤ (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ pAX) =
      (q - 1) * (1 - N⁻¹) ^ 2 := by
    rw [variance_pmf_top, hE_X2, hE_X, hV_val]
  have hV_pos : 0 < (q - 1) * (1 - N⁻¹) ^ 2 := by
    have h1 : 0 < q - 1 := by linarith
    have h2 : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN_gt
    positivity
  have hE_AX : 4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ)) ≤
      ∑ ω, (pAX ω).toReal * (g ω.1 * g ω.2) := by
    rw [sum_toReal_transformedUpload]
    have hterm : ∀ l12k,
        (pL12K l12k).toReal *
          (4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ))) ≤
        (pL12K l12k).toReal *
          ∑ a, (pUnif a).toReal * (g a * g (l12k.1 * (a + l12k.2.2) * l12k.2.1)) := fun l12k ↦ by
      by_cases hp : pL12K l12k = 0
      · rw [hp, ENNReal.toReal_zero, zero_mul, zero_mul]
      · obtain ⟨hL₁, hL₂, hK_rk⟩ := hsupp l12k ((PMF.mem_support_iff pL12K l12k).mpr hp)
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hinv_eq : ∀ a, g (l12k.1 * (a + l12k.2.2) * l12k.2.1) = g (a + l12k.2.2) := fun a ↦ by
          dsimp only [g]
          rw [kerCard_mul_isUnit n F hL₁ hL₂]
        simp_rw [hinv_eq, hpUnif_val, ← Finset.mul_sum]
        change _ ≤ (q ^ (n * n))⁻¹ *
          ∑ a : Matrix (Fin n) (Fin n) F, (kerCard n F a : ℝ) * (kerCard n F (a + l12k.2.2) : ℝ)
        rw [sum_kerCard_mul_add_uniform hn2 l12k.2.2]
        have hpow_le : q ^ (-(r : ℤ)) * N ^ 2 ≤ q ^ (2 * n - l12k.2.2.rank) := by
          have hexp : 2 * n - r ≤ 2 * n - l12k.2.2.rank := Nat.sub_le_sub_left hK_rk (2 * n)
          have hnat : Fintype.card F ^ (2 * n - r) ≤ Fintype.card F ^ (2 * n - l12k.2.2.rank) :=
            Nat.pow_le_pow_right Fintype.card_pos hexp
          have hreal : q ^ (2 * n - r) ≤ q ^ (2 * n - l12k.2.2.rank) := by
            dsimp only [q]
            exact_mod_cast hnat
          have hqr_eq : q ^ (-(r : ℤ)) * N ^ 2 = q ^ (2 * n - r) := by
            have hsub : 2 * n - r + r = 2 * n := by omega
            calc q ^ (-(r : ℤ)) * N ^ 2
                = q ^ (-(r : ℤ)) * (q ^ (2 * n - r) * q ^ r) := by
                    change q ^ (-(r : ℤ)) * (q ^ n) ^ 2 = _
                    rw [← pow_mul, mul_comm n 2, ← pow_add, hsub]
              _ = q ^ (2 * n - r) * (q ^ (-(r : ℤ)) * q ^ r) := by ring
              _ = q ^ (2 * n - r) := by
                    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_ne), mul_one]
          exact hqr_eq ▸ hreal
        have hN2_eq : q ^ (2 * n) = N ^ 2 := by
          dsimp only [N]; rw [← pow_mul, mul_comm n 2]
        have hmul_le : (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) * (4 * N ^ 2 - 2 * (q + 1) * N + q +
            (q - 1) * (q ^ (-(r : ℤ)) * N ^ 2))) ≤
            (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) * (4 * N ^ 2 - 2 * (q + 1) * N + q +
              (q - 1) * q ^ (2 * n - l12k.2.2.rank))) := by
          gcongr
        have hlhs : 4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ)) =
            (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) * (4 * N ^ 2 - 2 * (q + 1) * N + q +
              (q - 1) * (q ^ (-(r : ℤ)) * N ^ 2))) := by
          rw [hpow_n2_N]
          have hsub_ne : q ^ ((n - 2) * n) ≠ 0 := pow_ne_zero _ hq_ne
          field_simp [hN_ne, hsub_ne]
        calc 4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ))
            = (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) * (4 * N ^ 2 - 2 * (q + 1) * N + q +
                (q - 1) * (q ^ (-(r : ℤ)) * N ^ 2))) := hlhs
          _ ≤ (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) * (4 * N ^ 2 - 2 * (q + 1) * N + q +
                (q - 1) * q ^ (2 * n - l12k.2.2.rank))) := hmul_le
          _ = _ := by
                change _ = (q ^ (n * n))⁻¹ * (q ^ ((n - 2) * n) *
                  (4 * q ^ (2 * n) - 2 * (q + 1) * N + q +
                    (q - 1) * q ^ (2 * n - l12k.2.2.rank)))
                rw [hN2_eq]
    calc 4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ))
        = ∑ l12k, (pL12K l12k).toReal *
            (4 - 2 * (q + 1) * N⁻¹ + q * N⁻¹ ^ 2 + (q - 1) * q ^ (-(r : ℤ))) := by
          rw [← Finset.sum_mul, sum_toReal_pmf pL12K, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun l12k _ ↦ hterm l12k
  have hcov : (q - 1) * (q ^ (-(r : ℤ)) - 2 * N⁻¹ + N⁻¹ ^ 2) ≤
      @ProbabilityTheory.covariance _ ⊤ (fun ω ↦ g ω.1) (fun ω ↦ g ω.2)
        (@PMF.toMeasure _ ⊤ pAX) := by
    rw [covariance_pmf_top, hE_A, hE_X]
    linarith
  have hcorr_le : ((q ^ (2 * n - r) - 2 * q ^ n + 1) / (q ^ n - 1) ^ 2) ≤
      |@ProbabilityTheory.pearsonCorr _ ⊤ (fun ω ↦ g ω.1) (fun ω ↦ g ω.2)
        (@PMF.toMeasure _ ⊤ pAX)| := by
    have hfrac : ((q ^ (2 * n - r) - 2 * q ^ n + 1) / (q ^ n - 1) ^ 2) =
        ((q - 1) * (q ^ (-(r : ℤ)) - 2 * N⁻¹ + N⁻¹ ^ 2)) / ((q - 1) * (1 - N⁻¹) ^ 2) := by
      have hsub : 2 * n - r + r = 2 * n := by omega
      have hqr_eq : q ^ (-(r : ℤ)) * q ^ (2 * n) = q ^ (2 * n - r) := by
        calc q ^ (-(r : ℤ)) * q ^ (2 * n)
            = q ^ (-(r : ℤ)) * (q ^ (2 * n - r) * q ^ r) := by rw [← pow_add, hsub]
          _ = q ^ (2 * n - r) * (q ^ (-(r : ℤ)) * q ^ r) := by ring
          _ = q ^ (2 * n - r) := by
                rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hq_ne), mul_one]
      have hqr2 : q ^ (-(r : ℤ)) * q ^ n * q ^ n = q ^ (2 * n - r) := by
        rw [mul_assoc, ← pow_add, ← two_mul, hqr_eq]
      have hq1_ne : q - 1 ≠ 0 := by linarith
      have hN1_ne : q ^ n - 1 ≠ 0 := by linarith
      field_simp [hq1_ne, hN1_ne, hN_ne]
      dsimp only [N]
      linear_combination -(q ^ n - 1) ^ 2 * hqr2
    have hsqrt : √((q - 1) * (1 - N⁻¹) ^ 2) * √((q - 1) * (1 - N⁻¹) ^ 2) =
        (q - 1) * (1 - N⁻¹) ^ 2 := Real.mul_self_sqrt hV_pos.le
    rw [ProbabilityTheory.pearsonCorr_def, hVA, hVX, hsqrt, hfrac]
    exact (div_le_div_of_nonneg_right hcov hV_pos.le).trans (le_abs_self _)
  exact hcorr_le.trans (abs_pearsonCorr_le_maxCorr pAX g g)

/-- **Theorem 5 (`\label{thm:converse}`, second inequality in Eq. `\eqref{eq:lower}`)**:
Under the hypotheses of `maxCorr_transformedUpload_ge`, $\rho_{\mathrm{m}}(A; X) \ge
\frac{q^{-r}}{2}$. -/
theorem maxCorr_transformedUpload_ge_half_pow {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r + 2 ≤ n)
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F))
    (hsupp : ∀ l12k ∈ pL12K.support,
      IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ r) :
    ((Fintype.card F : ℝ) ^ (-(r : ℤ)) / 2) ≤
      maxCorr (transformedUploadJointPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pL12K) :=
  (converseLowerBound_le n r hrn).trans (maxCorr_transformedUpload_ge n r hrn pL12K hsupp)

private lemma map_fst_uniformFintype_prod {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.fst = PMF.uniformFintype α := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformFintype_apply]
  have hrow : ∀ a' : α, (∑ b : β, if a = a' then
      (PMF.uniformFintype (α × β)) (a', b) else 0) =
      if a = a' then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := fun a' ↦ by
    by_cases ha : a = a'
    · subst ha
      simp only [↓reduceIte, PMF.uniformFintype_apply, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      have hα0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [ENNReal.mul_inv (Or.inl hα0) (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
        ENNReal.mul_inv_cancel hβ0 (ENNReal.natCast_ne_top _), mul_one]
    · simp [ha]
  simp_rw [hrow]
  simp

private lemma maxCorr_map_fst_le {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (pMT : PMF (α × β)) (π : α → γ) :
    maxCorr (pMT.map fun ω ↦ (π ω.1, ω.2)) ≤ maxCorr pMT := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  let qMT : PMF (γ × β) := pMT.map fun ω ↦ (π ω.1, ω.2)
  have hint : ∀ u : γ × β → ℝ,
      ∑ z, (qMT z).toReal * u z = ∑ ω, (pMT ω).toReal * u (π ω.1, ω.2) := fun u ↦
    sum_toReal_map_pmf pMT (fun ω ↦ (π ω.1, ω.2)) u
  rw [maxCorr_def]
  refine Real.sSup_le (fun r hr ↦ ?_) (maxCorr_nonneg pMT)
  rcases hr with ⟨f, g, _, _, rfl⟩
  have hVf : @ProbabilityTheory.variance (γ × β) ⊤ (fun z ↦ f z.1) (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ f (π ω.1)) (@PMF.toMeasure _ ⊤ pMT) := by
    rw [variance_pmf_top, variance_pmf_top, hint (fun z ↦ f z.1 ^ 2), hint (fun z ↦ f z.1)]
  have hVg : @ProbabilityTheory.variance (γ × β) ⊤ (fun z ↦ g z.2) (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.variance (α × β) ⊤ (fun ω ↦ g ω.2) (@PMF.toMeasure _ ⊤ pMT) := by
    rw [variance_pmf_top, variance_pmf_top, hint (fun z ↦ g z.2 ^ 2), hint (fun z ↦ g z.2)]
  have hcov : @ProbabilityTheory.covariance (γ × β) ⊤ (fun z ↦ f z.1) (fun z ↦ g z.2)
      (@PMF.toMeasure _ ⊤ qMT) =
      @ProbabilityTheory.covariance (α × β) ⊤ (fun ω ↦ f (π ω.1)) (fun ω ↦ g ω.2)
        (@PMF.toMeasure _ ⊤ pMT) := by
    rw [covariance_pmf_top, covariance_pmf_top, hint (fun z ↦ f z.1 * g z.2),
      hint (fun z ↦ f z.1), hint (fun z ↦ g z.2)]
  have hcorr : |@ProbabilityTheory.pearsonCorr (γ × β) ⊤ (fun z ↦ f z.1) (fun z ↦ g z.2)
      (@PMF.toMeasure _ ⊤ qMT)| =
      |@ProbabilityTheory.pearsonCorr (α × β) ⊤ (fun ω ↦ f (π ω.1)) (fun ω ↦ g ω.2)
        (@PMF.toMeasure _ ⊤ pMT)| := by
    rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def, hcov, hVf, hVg]
  rw [hcorr]
  exact abs_pearsonCorr_le_maxCorr pMT (fun a ↦ f (π a)) g

/-- **Full-view converse lower bound (`\label{thm:converse}`, Section 2.5)**: For independent
uniform
inputs $(A, B)$ over $F^{n \times n} \times F^{n \times n}$, observing the complete server view
$\mathcal{T} = (X, Y, X Y)$ with $X = L_1(A + K)L_2$ satisfies
$\rho_{\mathrm{m}}((A, B); \mathcal{T}) \ge \rho_{\mathrm{m}}(A; X) \ge
\frac{q^{2n-r} - 2q^n + 1}{(q^n - 1)^2} \ge \frac{q^{-r}}{2}$ whenever $L_1, L_2$ are invertible
and $\mathrm{rank}(K) \le r \le n - 2$ almost surely. -/
theorem maxCorr_transformedFullView_ge {F : Type*} [Field F] [Fintype F]
    (n r : ℕ) (hrn : r + 2 ≤ n)
    (pL12K pM12S : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F))
    (hsupp : ∀ l12k ∈ pL12K.support,
      IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ r) :
    (((Fintype.card F : ℝ) ^ (2 * n - r) - 2 * (Fintype.card F : ℝ) ^ n + 1) /
      ((Fintype.card F : ℝ) ^ n - 1) ^ 2) ≤
      maxCorr (transformedFullViewPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F))
        pL12K pM12S) := by
  let M := Matrix (Fin n) (Fin n) F
  let pAB := PMF.uniformFintype (M × M)
  let pFull := transformedFullViewPMF pAB pL12K pM12S
  have hproj : ((pFull.map fun ω ↦ (ω.1, ω.2.1)).map fun ω ↦ (ω.1.1, ω.2)) =
      transformedUploadJointPMF (PMF.uniformFintype M) pL12K := by
    have h1 : pFull.map (fun ω ↦ (ω.1.1, ω.2.1)) =
        (pAB.map Prod.fst).bind fun a ↦ pL12K.map fun l12k ↦
          (a, l12k.1 * (a + l12k.2.2) * l12k.2.1) := by
      dsimp only [pFull, transformedFullViewPMF]
      rw [PMF.map_bind, PMF.bind_map]
      refine congrArg (pAB.bind ·) (funext fun ab ↦ ?_)
      rw [PMF.map_bind]
      refine congrArg (pL12K.bind ·) (funext fun l12k ↦ ?_)
      rw [PMF.map_comp]
      exact PMF.map_const pM12S (ab.1, l12k.1 * (ab.1 + l12k.2.2) * l12k.2.1)
    rw [PMF.map_comp]
    change pFull.map (fun ω ↦ (ω.1.1, ω.2.1)) = _
    rw [h1, map_fst_uniformFintype_prod, transformedUploadJointPMF_def]
  have hmono : maxCorr (transformedUploadJointPMF (PMF.uniformFintype M) pL12K) ≤
      maxCorr pFull := by
    rw [← hproj]
    exact (maxCorr_map_fst_le _ Prod.fst).trans (maxCorr_map_snd_le pFull Prod.fst)
  exact (maxCorr_transformedUpload_ge n r hrn pL12K hsupp).trans hmono

/-- **Factor-of-two near-optimality (Section 2.5)**: For $1 \le r$ and $r + 2 \le n$, the maximal
correlation $\rho_{\mathrm{m}}(A; A + R)$ of either Low-Rank Ball or Low-Rank Factors masking is at
most twice the maximal correlation of any input-independent additive mask of rank at most $r$ with
secret invertible transformations. -/
theorem maxCorr_single_le_two_mul_transformedUpload (method : MaskSamplingMethod)
    {F : Type*} [Field F] [Fintype F] (n r : ℕ) (hr1 : 1 ≤ r) (hrn : r + 2 ≤ n)
    (pL12K : PMF (Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F ×
      Matrix (Fin n) (Fin n) F))
    (hsupp : ∀ l12k ∈ pL12K.support,
      IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ r) :
    maxCorr (singleUploadJointPMF (PMF.uniformFintype (Matrix (Fin n) (Fin n) F))
        (maskPMF n n F r method)) ≤
      2 * maxCorr (transformedUploadJointPMF
        (PMF.uniformFintype (Matrix (Fin n) (Fin n) F)) pL12K) := by
  have hup := maxCorr_single_le method (F := F) n r hr1 (by omega)
  have hlow := maxCorr_transformedUpload_ge_half_pow n r hrn pL12K hsupp
  linarith

end TheoremFive

/-! ### Section 4: Concrete Intended-Domain Witness over $\mathbb{F}_2$ -/

section Witness

/-- Concrete intended-domain witness over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ for $n = 3$ and
$r = 1$: with $L_1 = L_2 = I_3$ and deterministic rank-$1$ additive mask $K = E_{00}$, the converse
lower bound evaluates to $17 / 49 \ge 1 / 4$. -/
theorem witness_converse_zmodTwo :
    let K₀ : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.single 0 0 1
    let pL12K := PMF.pure ((1 : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)), K₀)
    1 + 2 ≤ 3 ∧
      (∀ l12k ∈ pL12K.support, IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ 1) ∧
      (17 / 49 : ℝ) ≤ maxCorr (transformedUploadJointPMF
        (PMF.uniformFintype (Matrix (Fin 3) (Fin 3) (ZMod 2))) pL12K) ∧
      (1 / 4 : ℝ) ≤ maxCorr (transformedUploadJointPMF
        (PMF.uniformFintype (Matrix (Fin 3) (Fin 3) (ZMod 2))) pL12K) := by
  intro K₀ pL12K
  have hsupp : ∀ l12k ∈ pL12K.support,
      IsUnit l12k.1 ∧ IsUnit l12k.2.1 ∧ l12k.2.2.rank ≤ 1 := by
    intro l12k hl
    rw [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨isUnit_one, isUnit_one, ?_⟩
    have hvv : K₀ = Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [K₀, Matrix.vecMulVec_apply, hi, hj, eq_comm]
    rw [hvv]
    exact Matrix.rank_vecMulVec_le _ _
  have h1 := maxCorr_transformedUpload_ge (F := ZMod 2) 3 1 (by omega) pL12K hsupp
  have h2 := maxCorr_transformedUpload_ge_half_pow (F := ZMod 2) 3 1 (by omega) pL12K hsupp
  have hv1 : (((Fintype.card (ZMod 2) : ℝ) ^ (2 * 3 - 1) -
      2 * (Fintype.card (ZMod 2) : ℝ) ^ 3 + 1) /
      ((Fintype.card (ZMod 2) : ℝ) ^ 3 - 1) ^ 2) = 17 / 49 := by
    rw [ZMod.card]; norm_num
  have hv2 : ((Fintype.card (ZMod 2) : ℝ) ^ (-((1 : ℕ) : ℤ)) / 2) = 1 / 4 := by
    rw [ZMod.card]; norm_num
  rw [hv1] at h1
  rw [hv2] at h2
  exact ⟨by omega, hsupp, h1, h2⟩

end Witness

end

end Papers.arxiv_2609_18876
