module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2602_14105.Defs
public import Papers.arxiv_2602_14105.TightBindingScattering

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic Eigenvalue Pencil, Completeness & Resolvent Expansion (`arXiv:2602.14105`)

Formalization of quadratic pencil reduction, companion linearization, biorthogonality, finite- and
Hilbert-space completeness (`eq1065`--`eq1070`), Table 1 instantiation, Appendix E.2 resolvent
expansion (`eq1160`), and errata (`L1308`, `L1555`) from Hatano and Ordonez (`arXiv:2602.14105v1`).

## Main declarations

* `generalEffectiveMatrix`, `QuadraticPencil.ofFeshbach`, `QuadraticPencil.eval_eq_eq865`,
  `effectiveMatrix_eigen_iff_ofTightBinding_eval`, `eq860_literal_refutation` (`eq850`--`eq865`).
* `pencilLift`, `linearization_pencilLift_iff`, `biorthogonal_eq980` (`eq870`--`eq980`).
* `matU`, `finite_completeness_sum`, `eqL1555_literal_refutation`, `tableOne_completeness`
  (`eq1065`--`eq1066`, `tab1`).
* `leadSineMode`, `leadTransform_parseval`, `splitHilbert_completeness`,
  `tableOne_splitHilbert_completeness` (`eq1070`).
* `matX`, `matY`, `eval_inv_eq_matC_mul_inv_mul_matD`, `resolvent_expansion_eq1160`
  (`eqE120`--`eq1160`).

## Source correspondence & errata

* `RMP-Hatano-Ordonez.tex`, Sec. 3.2 (`L1231`--`1607`), Sec. 3.3 (`eq1160`, `tab1`),
  App. E.2 (`L3026`--`3175`: `eqE120`--`eqE220b`).
* `L1308` (`eq860`): `Θ̂ = I_N - P H Q H P / W²`, not `/ W` (`eq860_literal_refutation`).
* `L1555`: `B C` (`2N × N`) and `Cᵀ B` (`N × 2N`) cannot equal `I_N`; valid identities are
  `B C = C`, `Cᵀ B = Cᵀ`, and `Cᵀ B C = I_N` (`eqL1555_literal_refutation`).
-/

public section

namespace Papers.arxiv_2602_14105

open scoped ENNReal InnerProductSpace Matrix ComplexConjugate

noncomputable section

/-! ### 1. General N-Site and Two-Site Quadratic Pencils (`eq820`–`eq865`) & Erratum `L1308` -/

/-- General `N`-site effective Hamiltonian `H_eff(λ) = H_PP - (λ / W) P H Q H P` (`eq865`). -/
def generalEffectiveMatrix {N : ℕ} (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W lam : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := H_PP - (lam / W) • PHQHP
theorem generalEffectiveMatrix_def {N : ℕ} (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W lam : ℂ) :
    generalEffectiveMatrix H_PP PHQHP W lam = H_PP - (lam / W) • PHQHP := by rfl
@[simp, grind =] theorem generalEffectiveMatrix_apply {N : ℕ}
    (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W lam : ℂ) (i j : Fin N) :
    generalEffectiveMatrix H_PP PHQHP W lam i j = H_PP i j - (lam / W) * PHQHP i j := by rfl
/-- `N`-site symmetric `QuadraticPencil` from `H_PP`, `P H Q H P`, and `W` (`eq860` corrected). -/
def QuadraticPencil.ofFeshbach {N : ℕ} (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W : ℂ)
    (hH : H_PP.IsSymm) (hQ : PHQHP.IsSymm) : QuadraticPencil N where
  thetaMat := 1 - (W⁻¹ ^ 2) • PHQHP
  hSys := W⁻¹ • H_PP
  thetaMat_symm := Matrix.isSymm_one.sub (hQ.smul _)
  hSys_symm := hH.smul _
@[simp] theorem QuadraticPencil.ofFeshbach_thetaMat {N : ℕ}
    (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W : ℂ) (hH : H_PP.IsSymm) (hQ : PHQHP.IsSymm) :
    (QuadraticPencil.ofFeshbach H_PP PHQHP W hH hQ).thetaMat = 1 - (W⁻¹ ^ 2) • PHQHP := by rfl
@[simp] theorem QuadraticPencil.ofFeshbach_hSys {N : ℕ}
    (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) (W : ℂ) (hH : H_PP.IsSymm) (hQ : PHQHP.IsSymm) :
    (QuadraticPencil.ofFeshbach H_PP PHQHP W hH hQ).hSys = W⁻¹ • H_PP := by rfl
/-- General `N`-site pencil-resolvent algebraic identity `eq865` (`L1316`). -/
theorem QuadraticPencil.eval_eq_eq865 {N : ℕ} (qp : QuadraticPencil N)
    (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) {W lam : ℂ} (hW : W ≠ 0) (hlam : lam ≠ 0)
    (hhSys : qp.hSys = W⁻¹ • H_PP) (htheta : qp.thetaMat = 1 - (W⁻¹ ^ 2) • PHQHP) :
    qp.eval lam = -(lam / W) •
      ((-W * (lam + lam⁻¹)) • 1 - generalEffectiveMatrix H_PP PHQHP W lam) := by
  ext i j; rw [QuadraticPencil.eval_def, hhSys, htheta, generalEffectiveMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> field_simp [hW, hlam] <;> ring
/-- Two-site system Hamiltonian matrix `H_PP` (`eq820`, `eq850`). -/
def tbH_PP (tb : TightBindingImpurity) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.V₀ : ℂ), -(tb.W₁ : ℂ); -(tb.W₁ : ℂ), (tb.V₀ : ℂ)]
/-- Two-site bath-coupling matrix `P H Q H P` (`eq850`, `eq860`). -/
def tbPHQHP (tb : TightBindingImpurity) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(tb.W₁ : ℂ) ^ 2, 0; 0, (tb.W₁ : ℂ) ^ 2]
theorem tbH_PP_def (tb : TightBindingImpurity) :
    tbH_PP tb = !![(tb.V₀ : ℂ), -(tb.W₁ : ℂ); -(tb.W₁ : ℂ), (tb.V₀ : ℂ)] := by rfl
theorem tbPHQHP_def (tb : TightBindingImpurity) :
    tbPHQHP tb = !![(tb.W₁ : ℂ) ^ 2, 0; 0, (tb.W₁ : ℂ) ^ 2] := by rfl
theorem tbH_PP_isSymm (tb : TightBindingImpurity) : (tbH_PP tb).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem tbPHQHP_isSymm (tb : TightBindingImpurity) : (tbPHQHP tb).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- Feshbach block operators `tbPHP`, `tbPHQ ∘ tbQHP` agree with `tbH_PP`, `tbPHQHP`. -/
theorem tbPHP_tbPHQ_comp_tbQHP (tb : TightBindingImpurity) (v : SystemVec) :
    (∀ i : Fin 2, tbPHP tb v i = (tbH_PP tb *ᵥ v.ofLp) i) ∧
      (∀ i : Fin 2, tbPHQ tb (tbQHP tb v) i = (tbPHQHP tb *ᵥ v.ofLp) i) := by
  constructor <;> intro i <;> fin_cases i <;> simp [tbH_PP_def, tbPHQHP_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, lp.single_apply, sub_eq_add_neg] <;> ring
/-- Two-site `ofTightBinding` is `ofFeshbach` for `tbH_PP` and `tbPHQHP`. -/
theorem ofTightBinding_eq_ofFeshbach (tb : TightBindingImpurity) :
    QuadraticPencil.ofTightBinding tb = QuadraticPencil.ofFeshbach (tbH_PP tb) (tbPHQHP tb)
      (tb.W : ℂ) (tbH_PP_isSymm tb) (tbPHQHP_isSymm tb) := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  ext i j <;>
    [rw [QuadraticPencil.ofTightBinding_thetaMat, QuadraticPencil.ofFeshbach_thetaMat, tbPHQHP_def];
     rw [QuadraticPencil.ofTightBinding_hSys, QuadraticPencil.ofFeshbach_hSys, tbH_PP_def]] <;>
    fin_cases i <;> fin_cases j <;> simp [TightBindingImpurity.theta_def,
      TightBindingImpurity.w₁_def, TightBindingImpurity.v₀_def] <;> field_simp [hW]
/-- `generalEffectiveMatrix` specializes on the two-site model to `tb.effectiveMatrix`. -/
theorem effectiveMatrix_eq_generalEffectiveMatrix (tb : TightBindingImpurity) (lam : ℂ) :
    tb.effectiveMatrix lam = generalEffectiveMatrix (tbH_PP tb) (tbPHQHP tb) (tb.W : ℂ) lam := by
  ext i j; rw [TightBindingImpurity.effectiveMatrix_def, generalEffectiveMatrix_def, tbH_PP_def,
    tbPHQHP_def]
  fin_cases i <;> fin_cases j <;> simp [TightBindingImpurity.selfEnergy_apply] <;> ring
/-- Two-site `eq865` identity relating `(ofTightBinding tb).eval lam` and `tb.effectiveMatrix`. -/
theorem ofTightBinding_eval_eq (tb : TightBindingImpurity) {lam : ℂ} (hlam : lam ≠ 0) :
    (QuadraticPencil.ofTightBinding tb).eval lam =
      -(lam / (tb.W : ℂ)) • (tb.energyOfLambda lam • 1 - tb.effectiveMatrix lam) := by
  have hW : (tb.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tb.hW.ne'
  have hqp := ofTightBinding_eq_ofFeshbach tb
  rw [(QuadraticPencil.ofTightBinding tb).eval_eq_eq865 (tbH_PP tb) (tbPHQHP tb) hW hlam
      (hqp ▸ QuadraticPencil.ofFeshbach_hSys _ _ _ _ _)
      (hqp ▸ QuadraticPencil.ofFeshbach_thetaMat _ _ _ _ _),
    effectiveMatrix_eq_generalEffectiveMatrix, TightBindingImpurity.energyOfLambda_apply]
/-- Equivalence `eq850` (`L1278`): for `λ ≠ 0`, `H_eff(λ) ψ = E(λ) ψ` iff `P(λ) ψ = 0`. -/
theorem effectiveMatrix_eigen_iff_ofTightBinding_eval (tb : TightBindingImpurity) {lam : ℂ}
    (hlam : lam ≠ 0) (ψ : Fin 2 → ℂ) : tb.effectiveMatrix lam *ᵥ ψ = tb.energyOfLambda lam • ψ ↔
      (QuadraticPencil.ofTightBinding tb).eval lam *ᵥ ψ = 0 := by
  have hfac : -(lam / (tb.W : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero hlam (Complex.ofReal_ne_zero.mpr tb.hW.ne'))
  rw [ofTightBinding_eval_eq tb hlam, Matrix.smul_mulVec, smul_eq_zero_iff_right hfac,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]
/-- Literal `L1308` definition `I_N - P H Q H P / W` (missing the square in `W²`). -/
def literalThetaMat {N : ℕ} (PHQHP : Matrix (Fin N) (Fin N) ℂ) (W : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := 1 - W⁻¹ • PHQHP
theorem literalThetaMat_def {N : ℕ} (PHQHP : Matrix (Fin N) (Fin N) ℂ) (W : ℂ) :
    literalThetaMat PHQHP W = 1 - W⁻¹ • PHQHP := by rfl
/-- Witness configuration `W = 2, W₁ = 1, V₀ = 0, a = 1` for refuting `L1308`. -/
def erratumL1308Config : TightBindingImpurity := ⟨2, 1, 0, 1, by norm_num, zero_lt_one, zero_lt_one⟩
/-- **Erratum `L1308` (`eq860`)**: on `W = 2, W₁ = 1, V₀ = 0`, `1 - PHQHP / W` yields `1 / 2`
instead of `tb.theta = 3 / 4` and violates `eq850`/`eq865` at `λ = 2`, whereas `/ W²` holds. -/
theorem eq860_literal_refutation :
    let tb := erratumL1308Config; let PHQHP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
    let H_PP : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; -1, 0]; let lam : ℂ := 2
    literalThetaMat PHQHP (tb.W : ℂ) 0 0 = 1 / 2 ∧
      (QuadraticPencil.ofTightBinding tb).thetaMat 0 0 = 3 / 4 ∧
      literalThetaMat PHQHP (tb.W : ℂ) ≠ (QuadraticPencil.ofTightBinding tb).thetaMat ∧
      (lam ^ 2 • literalThetaMat PHQHP (tb.W : ℂ) + lam • ((tb.W : ℂ)⁻¹ • H_PP) + 1) ≠
        -(lam / (tb.W : ℂ)) • (tb.energyOfLambda lam • 1 - tb.effectiveMatrix lam) ∧
      (1 - ((tb.W : ℂ)⁻¹ ^ 2) • PHQHP) = (QuadraticPencil.ofTightBinding tb).thetaMat := by
  dsimp only
  have h1 : literalThetaMat !![(1 : ℂ), 0; 0, 1] (erratumL1308Config.W : ℂ) 0 0 = 1 / 2 := by
    simp [literalThetaMat_def, erratumL1308Config]; norm_num
  have h2 : (QuadraticPencil.ofTightBinding erratumL1308Config).thetaMat 0 0 = 3 / 4 := by
    simp [QuadraticPencil.ofTightBinding_thetaMat, TightBindingImpurity.theta_def,
      TightBindingImpurity.w₁_def, erratumL1308Config]; norm_num
  refine ⟨h1, h2, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h0 := congrFun (congrFun h 0) 0; rw [h1, h2] at h0; norm_num at h0
  · rw [← ofTightBinding_eval_eq erratumL1308Config (by norm_num)] at h
    have h0 := congrFun (congrFun h 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
      QuadraticPencil.eval_def, QuadraticPencil.ofTightBinding_hSys, Matrix.of_apply,
      Matrix.cons_val_zero, TightBindingImpurity.v₀_def] at h0
    rw [h1, h2] at h0; norm_num [erratumL1308Config] at h0
  · ext i j; fin_cases i <;> fin_cases j <;> simp [QuadraticPencil.ofTightBinding_thetaMat,
      TightBindingImpurity.theta_def, TightBindingImpurity.w₁_def, erratumL1308Config]

/-! ### 2. Companion Linearization, Determinant & Biorthogonality (`eq870`–`eq980`) -/

/-- Companion lift `|Ψ⟩ = [|ψ⟩; λ |ψ⟩]` in `ℂ^N ⊕ ℂ^N` (`eq870`–`eq900`). -/
def pencilLift {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) : Fin N ⊕ Fin N → ℂ := Sum.elim ψ (lam • ψ)
theorem pencilLift_def {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) :
    pencilLift lam ψ = Sum.elim ψ (lam • ψ) := by rfl
@[simp, grind =] theorem pencilLift_inl {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) (i : Fin N) :
    pencilLift lam ψ (Sum.inl i) = ψ i := by rfl
@[simp, grind =] theorem pencilLift_inr {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) (i : Fin N) :
    pencilLift lam ψ (Sum.inr i) = lam * ψ i := by rfl
@[simp] theorem matC_transpose_mulVec_pencilLift {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) :
    (QuadraticPencil.matC N)ᵀ *ᵥ pencilLift lam ψ = ψ := by
  ext i; simp [Matrix.mulVec, dotProduct, QuadraticPencil.matC_def, Fintype.sum_sum_type]
@[simp] theorem matD_transpose_mulVec_pencilLift {N : ℕ} (lam : ℂ) (ψ : Fin N → ℂ) :
    (QuadraticPencil.matD N)ᵀ *ᵥ pencilLift lam ψ = lam • ψ := by
  ext i; simp [Matrix.mulVec, dotProduct, QuadraticPencil.matD_def, Fintype.sum_sum_type]
/-- Block action `(A - λ B) *ᵥ (Sum.elim u v)` (`eq870`). -/
theorem matA_sub_smul_matB_mulVec {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) (u v : Fin N → ℂ) :
    (qp.matA - lam • qp.matB) *ᵥ Sum.elim u v =
      Sum.elim (v - lam • u) (u + qp.hSys *ᵥ v + (lam • qp.thetaMat) *ᵥ v) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, QuadraticPencil.matA_def, QuadraticPencil.matB_def,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  ext x; rcases x with i | i <;> simp [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, sub_eq_add_neg, add_assoc]
/-- Companion linearization `eq870`–`eq890`: `(A - λ B) [ψ; λ ψ] = 0 ↔ P(λ) ψ = 0`. -/
theorem linearization_pencilLift_iff {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) (ψ : Fin N → ℂ) :
    (qp.matA - lam • qp.matB) *ᵥ pencilLift lam ψ = 0 ↔ qp.eval lam *ᵥ ψ = 0 := by
  rw [pencilLift_def, matA_sub_smul_matB_mulVec, sub_self]
  have heq : ψ + qp.hSys *ᵥ (lam • ψ) + (lam • qp.thetaMat) *ᵥ (lam • ψ) = qp.eval lam *ᵥ ψ := by
    rw [QuadraticPencil.eval_def]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.one_mulVec, smul_smul, ← sq]; abel
  rw [← heq]; exact ⟨fun h ↦ congrArg (· ∘ Sum.inr) h,
    fun h ↦ by ext x; cases x with | inl i => rfl | inr i => exact congrFun h i⟩
/-- General companion equivalence: `(A - λ B) Ψ = 0` iff `Ψ = [ψ; λ ψ]` with `P(λ) ψ = 0`. -/
theorem linearization_general_iff {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (Ψ : Fin N ⊕ Fin N → ℂ) : (qp.matA - lam • qp.matB) *ᵥ Ψ = 0 ↔
      Ψ = pencilLift lam (Ψ ∘ Sum.inl) ∧ qp.eval lam *ᵥ (Ψ ∘ Sum.inl) = 0 := by
  have hΨ : Ψ = Sum.elim (Ψ ∘ Sum.inl) (Ψ ∘ Sum.inr) := by ext x; rcases x with i | i <;> rfl
  refine ⟨fun h ↦ ?_, fun ⟨hl, hev⟩ ↦ by rwa [hl, linearization_pencilLift_iff]⟩
  have h' := h; rw [hΨ, matA_sub_smul_matB_mulVec] at h'
  have hinl : Ψ ∘ Sum.inr = lam • (Ψ ∘ Sum.inl) := by
    simpa [sub_eq_zero] using congrArg (fun f ↦ f ∘ Sum.inl) h'
  have hlift : Ψ = pencilLift lam (Ψ ∘ Sum.inl) := by
    ext x; cases x with | inl i => rfl | inr i => exact congrFun hinl i
  exact ⟨hlift, (linearization_pencilLift_iff qp lam _).mp (hlift ▸ h)⟩
/-- Generalized eigenvalue form `eq890`–`eq900`: `A [ψ; λ ψ] = λ B [ψ; λ ψ] ↔ P(λ) ψ = 0`. -/
theorem matA_mulVec_eq_smul_matB_iff {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) (ψ : Fin N → ℂ) :
    qp.matA *ᵥ pencilLift lam ψ = lam • (qp.matB *ᵥ pencilLift lam ψ) ↔ qp.eval lam *ᵥ ψ = 0 := by
  rw [← sub_eq_zero, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec, linearization_pencilLift_iff]
/-- Two-site characteristic determinant factorizes into even and odd factors (`L1463`, `eq530`). -/
theorem ofTightBinding_eval_det_factors (tb : TightBindingImpurity) (lam : ℂ) :
    ((QuadraticPencil.ofTightBinding tb).eval lam).det =
      tbEvenFactor tb lam * tbOddFactor tb lam := by
  rw [ofTightBinding_eval_det, tbPoly_def, mul_comm]
/-- Left eigenvector property (`L1520`): by symmetry of `A` and `B`, `Ψ ᵥ* A = λ (Ψ ᵥ* B)`. -/
theorem vecMul_matA_eq_smul_vecMul_matB {N : ℕ} (qp : QuadraticPencil N) {lam : ℂ}
    {Ψ : Fin N ⊕ Fin N → ℂ} (hEig : qp.matA *ᵥ Ψ = lam • (qp.matB *ᵥ Ψ)) :
    Ψ ᵥ* qp.matA = lam • (Ψ ᵥ* qp.matB) := by
  rwa [← qp.matA_transpose, ← Matrix.mulVec_transpose,
    ← qp.matB_transpose, ← Matrix.mulVec_transpose]
/-- Biorthogonality (`eq980`): `λ₁ ≠ λ₂` implies `⟨Ψ̃₁ | B | Ψ₂⟩ = 0`. -/
theorem biorthogonal_matB_eq_zero {N : ℕ} (qp : QuadraticPencil N) {lam₁ lam₂ : ℂ}
    {Ψ₁ Ψ₂ : Fin N ⊕ Fin N → ℂ} (h1 : qp.matA *ᵥ Ψ₁ = lam₁ • (qp.matB *ᵥ Ψ₁))
    (h2 : qp.matA *ᵥ Ψ₂ = lam₂ • (qp.matB *ᵥ Ψ₂)) (hne : lam₁ ≠ lam₂) :
    Ψ₁ ⬝ᵥ (qp.matB *ᵥ Ψ₂) = 0 := by
  have hl1 : Ψ₁ ⬝ᵥ (qp.matA *ᵥ Ψ₂) = lam₁ * (Ψ₁ ⬝ᵥ (qp.matB *ᵥ Ψ₂)) := by
    rw [Matrix.dotProduct_mulVec, vecMul_matA_eq_smul_vecMul_matB qp h1, smul_dotProduct,
      ← Matrix.dotProduct_mulVec, smul_eq_mul]
  have hr2 : Ψ₁ ⬝ᵥ (qp.matA *ᵥ Ψ₂) = lam₂ * (Ψ₁ ⬝ᵥ (qp.matB *ᵥ Ψ₂)) := by
    rw [h2, dotProduct_smul, smul_eq_mul]
  by_contra hz; exact hne (mul_right_cancel₀ hz (hl1.symm.trans hr2))
theorem biorthogonal_matA_eq_zero {N : ℕ} (qp : QuadraticPencil N) {lam₁ lam₂ : ℂ}
    {Ψ₁ Ψ₂ : Fin N ⊕ Fin N → ℂ} (h1 : qp.matA *ᵥ Ψ₁ = lam₁ • (qp.matB *ᵥ Ψ₁))
    (h2 : qp.matA *ᵥ Ψ₂ = lam₂ • (qp.matB *ᵥ Ψ₂)) (hne : lam₁ ≠ lam₂) :
    Ψ₁ ⬝ᵥ (qp.matA *ᵥ Ψ₂) = 0 := by
  rw [h2, dotProduct_smul, smul_eq_mul, biorthogonal_matB_eq_zero qp h1 h2 hne, mul_zero]
/-- Full Kronecker-delta biorthogonality (`eq980a`, `eq980b`) for distinct eigenvalues. -/
theorem biorthogonal_eq980 {N M : ℕ} (qp : QuadraticPencil N) (lam : Fin M → ℂ)
    (Ψ : Fin M → (Fin N ⊕ Fin N → ℂ)) (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam n • (qp.matB *ᵥ Ψ n))
    (hInj : Function.Injective lam) (hNorm : ∀ n, Ψ n ⬝ᵥ (qp.matB *ᵥ Ψ n) = 1) :
    (∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) ∧
      (∀ m n, Ψ m ⬝ᵥ (qp.matA *ᵥ Ψ n) = if m = n then lam n else 0) := by
  have hB : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0 := fun m n ↦ by
    split_ifs with hmn
    · subst hmn; exact hNorm m
    · exact biorthogonal_matB_eq_zero qp (hEig m) (hEig n) (fun h ↦ hmn (hInj h))
  refine ⟨hB, fun m n ↦ ?_⟩; rw [hEig n, dotProduct_smul, smul_eq_mul, hB m n]; split_ifs <;> simp

/-! ### 3. Finite Completeness (`eq1065`–`eq1066`), Erratum `L1555` & Table 1 Instantiation -/

/-- Diagonalizing eigenvector matrix `U` with columns `|Ψ_n⟩` (`eqE190a`). -/
def matU {N : ℕ} (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ)) :
    Matrix (Fin N ⊕ Fin N) (Fin (2 * N)) ℂ := Matrix.of fun i n ↦ Ψ n i
theorem matU_def {N : ℕ} (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ)) :
    matU Ψ = Matrix.of fun i n ↦ Ψ n i := by rfl
@[simp, grind =] theorem matU_apply {N : ℕ} (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (i : Fin N ⊕ Fin N) (n : Fin (2 * N)) : matU Ψ i n = Ψ n i := by rfl
theorem matU_mul_matU_transpose_eq_sum {N : ℕ} (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ)) :
    matU Ψ * (matU Ψ)ᵀ = ∑ n : Fin (2 * N), Matrix.vecMulVec (Ψ n) (Ψ n) := by
  ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Matrix biorthogonality `Uᵀ B U = I_{2N}` (`eq980b`, `eqE190`). -/
theorem matU_transpose_mul_matB_mul_matU {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    (matU Ψ)ᵀ * qp.matB * matU Ψ = 1 := by
  ext m n; rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply, matU_apply]
  have hsum : ∑ x, (∑ j, Ψ m j * qp.matB j x) * Ψ n x = Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) := by
    rw [Matrix.dotProduct_mulVec]; simp [Matrix.vecMul, dotProduct]
  rw [hsum, hOrth m n, Matrix.one_apply]
/-- Companion completeness `U Uᵀ B = I_{2N}` (`L1550`). -/
theorem matU_mul_matU_transpose_mul_matB {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    matU Ψ * (matU Ψ)ᵀ * qp.matB = 1 := by
  have hc : Fintype.card (Fin (2 * N)) = Fintype.card (Fin N ⊕ Fin N) := by
    simp [Fintype.card_sum]; ring
  simpa [Matrix.mul_assoc] using (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hc).mp
    (matU_transpose_mul_matB_mul_matU qp Ψ hOrth)
/-- Symmetric companion completeness `B U Uᵀ = I_{2N}` (`L1550`). -/
theorem matB_mul_matU_mul_matU_transpose {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    qp.matB * matU Ψ * (matU Ψ)ᵀ = 1 := by
  have hT := congrArg Matrix.transpose (matU_mul_matU_transpose_mul_matB qp Ψ hOrth)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, qp.matB_transpose,
    Matrix.transpose_one] at hT; simpa [Matrix.mul_assoc] using hT
@[simp] theorem matB_mul_matC {N : ℕ} (qp : QuadraticPencil N) :
    qp.matB * QuadraticPencil.matC N = QuadraticPencil.matC N := by
  ext i j; rcases i with i | i <;> simp [Matrix.mul_apply, QuadraticPencil.matB_def,
    QuadraticPencil.matC_def, Fintype.sum_sum_type, Matrix.one_apply]
@[simp] theorem matC_transpose_mul_matB {N : ℕ} (qp : QuadraticPencil N) :
    (QuadraticPencil.matC N)ᵀ * qp.matB = (QuadraticPencil.matC N)ᵀ := by
  have h := congrArg Matrix.transpose (matB_mul_matC qp)
  rwa [Matrix.transpose_mul, qp.matB_transpose] at h
@[simp] theorem matC_transpose_mul_matC (N : ℕ) :
    (QuadraticPencil.matC N)ᵀ * QuadraticPencil.matC N = 1 := by
  ext i j; simp [Matrix.mul_apply, QuadraticPencil.matC_def, Fintype.sum_sum_type,
    Matrix.one_apply, eq_comm]
theorem matC_transpose_mul_matB_mul_matC {N : ℕ} (qp : QuadraticPencil N) :
    (QuadraticPencil.matC N)ᵀ * qp.matB * QuadraticPencil.matC N = 1 := by
  rw [matC_transpose_mul_matB, matC_transpose_mul_matC]
/-- **Erratum `L1555`**: literal `B * C` (`4 × 2`) and `Cᵀ * B` (`2 × 4`) are rectangular and
cannot equal `I₂` or `I₄`, while `B * C = C`, `Cᵀ * B = Cᵀ`, and `Cᵀ * B * C = I₂` hold. -/
theorem eqL1555_literal_refutation :
    let qp := QuadraticPencil.ofTightBinding tableOneConfig; let B := qp.matB
    let C := QuadraticPencil.matC 2
    Fintype.card (Fin 2 ⊕ Fin 2) = 4 ∧ Fintype.card (Fin 2) = 2 ∧
      Fintype.card (Fin 2 ⊕ Fin 2) ≠ Fintype.card (Fin 2) ∧ B * C = C ∧ Cᵀ * B = Cᵀ ∧
      Cᵀ * B * C = 1 ∧ (B * C * Cᵀ) (Sum.inr 0) (Sum.inr 0) = 0 ∧
      (C * (Cᵀ * B)) (Sum.inr 0) (Sum.inr 0) = 0 ∧ B * C * Cᵀ ≠ 1 ∧ C * (Cᵀ * B) ≠ 1 := by
  dsimp only; refine ⟨by decide, by decide, by decide, matB_mul_matC _,
    matC_transpose_mul_matB _, matC_transpose_mul_matB_mul_matC _, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  all_goals try (have h0 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0))
  all_goals simp [Matrix.mul_apply, QuadraticPencil.matC_def, Fintype.sum_sum_type] at *
/-- Matrix finite completeness `Cᵀ U Uᵀ C = I_N` (`eq1065`–`eq1066`). -/
theorem finite_completeness_matrix {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    (QuadraticPencil.matC N)ᵀ * matU Ψ * (matU Ψ)ᵀ * QuadraticPencil.matC N = 1 := by
  have hM := congrArg (fun M ↦ (QuadraticPencil.matC N)ᵀ * M * QuadraticPencil.matC N)
    (matB_mul_matU_mul_matU_transpose qp Ψ hOrth)
  simpa only [Matrix.mul_one, matC_transpose_mul_matC, ← Matrix.mul_assoc,
    matC_transpose_mul_matB] using hM
/-- Outer-product completeness `∑_{n=1}^{2N} |ψ_n⟩⟨ψ̃_n| = I_N` (`eq1065`, `eq1066`). -/
theorem finite_completeness_sum {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    let ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
    ∑ n : Fin (2 * N), Matrix.vecMulVec (ψ n) (ψ n) = 1 := by
  dsimp only; rw [← finite_completeness_matrix qp Ψ hOrth]; ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, QuadraticPencil.matC_def, Fintype.sum_sum_type]
  simp [matU_apply]
private lemma vecMulVec_mulVec {m n : Type*} [Fintype n] (a : m → ℂ) (b v : n → ℂ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm,
    mul_left_comm]
/-- Vector and Hilbert-space completeness `eq1066`: `v = ∑ n, ⟨ψ̃_n | v⟩ ψ_n` and
`⟪u, v⟫ = ∑ n, ⟪u, ψ_n⟩ ⟨ψ̃_n | v⟩`. -/
theorem finite_completeness_vec {N : ℕ} (qp : QuadraticPencil N)
    (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    let ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
    (∀ v : Fin N → ℂ, ∑ n : Fin (2 * N), (ψ n ⬝ᵥ v) • ψ n = v) ∧
      (∀ u v : EuclideanSpace ℂ (Fin N), ⟪u, v⟫_ℂ = ∑ n : Fin (2 * N),
        ⟪u, (WithLp.equiv 2 (Fin N → ℂ)).symm (ψ n)⟫_ℂ * (ψ n ⬝ᵥ v.ofLp)) := by
  dsimp only; set ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
  have hvec : ∀ v : Fin N → ℂ, ∑ n : Fin (2 * N), (ψ n ⬝ᵥ v) • ψ n = v := fun v ↦ by
    have hv := congrArg (· *ᵥ v) (finite_completeness_sum qp Ψ hOrth)
    rw [Matrix.one_mulVec, Matrix.sum_mulVec] at hv; simpa only [vecMulVec_mulVec] using hv
  refine ⟨hvec, fun u v ↦ ?_⟩
  have hv' : ∀ i : Fin N, v i = ∑ n : Fin (2 * N), (ψ n ⬝ᵥ v.ofLp) * ψ n i := fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun (hvec v.ofLp) i).symm
  rw [PiLp.inner_apply]; simp_rw [hv', RCLike.inner_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, WithLp.equiv_symm_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Table 1 eigenvalues `(λ₁, λ₂, λ₃, λ₄)` indexed by `Fin 4`. -/
def tableOneLams : Fin 4 → ℂ
  | 0 => tableOneLam₁ | 1 => tableOneLam₂ | 2 => tableOneLam₃ | 3 => tableOneLam₄
/-- Unnormalized parity vectors `![1, 1]` (even) and `![1, -1]` (odd) for Table 1. -/
def tableOneParityVec : Fin 4 → (Fin 2 → ℂ)
  | 0 => ![1, 1] | 1 => ![1, 1] | 2 => ![1, -1] | 3 => ![1, -1]
/-- Normalization squared factor `c_n² = (2 (1 - (3 / 4) λ_n²))⁻¹` for Table 1 (`eq980b`). -/
def tableOneNormSq (n : Fin 4) : ℂ := (2 * (1 - (3 / 4 : ℂ) * tableOneLams n ^ 2))⁻¹
/-- Normalization factor `c_n` with `c_n² = (2 (1 - (3 / 4) λ_n²))⁻¹`. -/
def tableOneNormFactor (n : Fin 4) : ℂ := Complex.exp (Complex.log (tableOneNormSq n) / 2)
/-- Normalized system eigenvectors `ψ_n = c_n • v_n` for Table 1 (`eq1065`). -/
def tableOnePsiSmall (n : Fin 4) : Fin 2 → ℂ := tableOneNormFactor n • tableOneParityVec n
/-- Normalized companion eigenvectors `Ψ_n = pencilLift λ_n ψ_n` for Table 1 (`eq980`). -/
def tableOnePsi (n : Fin 4) : Fin 2 ⊕ Fin 2 → ℂ :=
  pencilLift (tableOneLams n) (tableOnePsiSmall n)
private lemma tableOneLams_props : (∀ n, 2 * (1 - (3 / 4 : ℂ) * tableOneLams n ^ 2) ≠ 0) ∧
    (∀ n, tableOneLams n ≠ 0) ∧ Function.Injective tableOneLams := by
  have hl : ∀ {p s : ℝ} {lam : ℂ}, lam = resonanceRoot tableOneConfig p s → p ^ 2 = 1 →
      lam.re = -p / 3 ∧ lam.im = s * Real.sqrt (11 / 4) / (3 / 2) := fun {p s lam} h hp ↦ by
    rw [h]; simp only [resonanceRoot_re, resonanceRoot_im, tableOneConfig_v₀,
      tableOneConfig_w₁, tableOneConfig_theta]
    have hrad : 4 * (3 / 4 : ℝ) - (0 + p * (1 / 2)) ^ 2 = 11 / 4 := by
      linear_combination -(hp / 4)
    rw [hrad]; exact ⟨by ring, by ring⟩
  have h0 := hl tableOneBenchmark_row1.1 (by norm_num)
  have h1 := hl tableOneBenchmark_row2.1 (by norm_num)
  have h2 := hl tableOneBenchmark_row3.1 (by norm_num)
  have h3 := hl tableOneBenchmark_row4.1 (by norm_num)
  have hsq : 0 < Real.sqrt (11 / 4) / (3 / 2) := by positivity
  refine ⟨fun n hc ↦ ?_, fun n h ↦ ?_, fun m n h ↦ ?_⟩
  · have him := congrArg Complex.im hc
    simp only [Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.zero_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im, sq] at him
    fin_cases n <;> simp only [tableOneLams, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1,
      h3.2] at him <;> linarith
  · have hre := congrArg Complex.re h; rw [Complex.zero_re] at hre
    fin_cases n <;> dsimp [tableOneLams] at hre <;> linarith [h0.1, h1.1, h2.1, h3.1]
  · have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    fin_cases m <;> fin_cases n <;> first | rfl |
      (simp only [tableOneLams, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2] at hre him;
       linarith)
/-- Table 1 eigenvectors satisfy `A Ψ_n = λ_n B Ψ_n` on `ofTightBinding tableOneConfig`. -/
theorem tableOnePsi_eigen (n : Fin 4) :
    (QuadraticPencil.ofTightBinding tableOneConfig).matA *ᵥ tableOnePsi n =
      tableOneLams n • ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ tableOnePsi n) := by
  rw [tableOnePsi, matA_mulVec_eq_smul_matB_iff, tableOnePsiSmall, Matrix.mulVec_smul]
  suffices h : (QuadraticPencil.ofTightBinding tableOneConfig).eval (tableOneLams n) *ᵥ
      tableOneParityVec n = 0 by rw [h, smul_zero]
  rw [← effectiveMatrix_eigen_iff_ofTightBinding_eval tableOneConfig (tableOneLams_props.2.1 n)]
  fin_cases n <;> first
    | exact tableOneBenchmark_row1.2.2.1 ▸ tableOneBenchmark_row1.2.2.2.1
    | exact tableOneBenchmark_row2.2.2.1 ▸ tableOneBenchmark_row2.2.2.2.1
    | exact tableOneBenchmark_row3.2.2.1 ▸ tableOneBenchmark_row3.2.2.2.1
    | exact tableOneBenchmark_row4.2.2.1 ▸ tableOneBenchmark_row4.2.2.2.1
/-- Table 1 eigenvectors satisfy exact Kronecker-delta biorthogonality (`eq980b`). -/
theorem tableOnePsi_biorthogonal (m n : Fin 4) :
    tableOnePsi m ⬝ᵥ ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ tableOnePsi n) =
      if m = n then 1 else 0 := by
  refine (biorthogonal_eq980 (QuadraticPencil.ofTightBinding tableOneConfig)
    tableOneLams tableOnePsi tableOnePsi_eigen tableOneLams_props.2.2 fun k ↦ ?_).1 m n
  have hθ : (tableOneConfig.theta : ℂ) = 3 / 4 := by rw [tableOneConfig_theta]; norm_num
  have hsq : tableOneNormFactor k ^ 2 = tableOneNormSq k := by
    rw [tableOneNormFactor, sq, ← Complex.exp_add, add_halves, tableOneNormSq,
      Complex.exp_log (inv_ne_zero (tableOneLams_props.1 k))]
  have h1 : tableOnePsi k ⬝ᵥ
      ((QuadraticPencil.ofTightBinding tableOneConfig).matB *ᵥ tableOnePsi k) =
      tableOneNormFactor k ^ 2 * (2 * (1 - (3 / 4 : ℂ) * tableOneLams k ^ 2)) := by
    rw [QuadraticPencil.matB_def, QuadraticPencil.ofTightBinding_thetaMat, hθ]
    fin_cases k <;> simp [tableOnePsi, tableOnePsiSmall, tableOneParityVec, dotProduct,
      Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> ring
  rw [h1, hsq]; exact inv_mul_cancel₀ (tableOneLams_props.1 k)
/-- Concrete **Table 1 completeness** (`eq1065`) on `tableOneConfig`. -/
theorem tableOne_completeness :
    ∑ n : Fin 4, Matrix.vecMulVec (tableOnePsiSmall n) (tableOnePsiSmall n) = 1 := by
  have hc : ∀ n, (QuadraticPencil.matC 2)ᵀ *ᵥ tableOnePsi n = tableOnePsiSmall n :=
    fun n ↦ matC_transpose_mulVec_pencilLift _ _
  simpa only [hc] using finite_completeness_sum (QuadraticPencil.ofTightBinding tableOneConfig)
    tableOnePsi tableOnePsi_biorthogonal

/-! ### 4. Hilbert-Space Completeness on Leads + System (`eq1070`) -/

/-- Dirichlet standing-wave lead mode `φ_n(k) = sin((n + 1) k) / √π` on `[-π, π]` (`eq1070`). -/
def leadSineMode (k : ℝ) (n : ℕ) : ℂ :=
  (Real.sin (((n : ℝ) + 1) * k) : ℂ) / (Real.sqrt Real.pi : ℂ)
theorem leadSineMode_def : leadSineMode = fun (k : ℝ) (n : ℕ) ↦
    (Real.sin (((n : ℝ) + 1) * k) : ℂ) / (Real.sqrt Real.pi : ℂ) := by rfl
@[simp, grind =] theorem leadSineMode_apply (k : ℝ) (n : ℕ) :
    leadSineMode k n = (Real.sin (((n : ℝ) + 1) * k) : ℂ) / (Real.sqrt Real.pi : ℂ) := by rfl

private lemma integral_cos_int_mul_neg_pi_pi (j : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Real.cos ((j : ℝ) * k) = if j = 0 then 2 * Real.pi else 0 := by
  by_cases hj : j = 0
  · subst hj; simp; ring
  · have hneg : (j : ℝ) * (-Real.pi) = ((-j : ℤ) : ℝ) * Real.pi := by push_cast; ring
    simp only [hj, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hj),
      integral_cos, hneg, Real.sin_int_mul_pi, Real.sin_int_mul_pi, sub_self, smul_zero]

/-- Real orthogonality of Dirichlet standing-wave modes on `[-π, π]`. -/
theorem integral_sin_mul_sin_neg_pi_pi (m n : ℕ) :
    ∫ k in (-Real.pi)..Real.pi, Real.sin (((m : ℝ) + 1) * k) * Real.sin (((n : ℝ) + 1) * k) =
      if m = n then Real.pi else 0 := by
  have htrig (k : ℝ) : Real.sin (((m : ℝ) + 1) * k) * Real.sin (((n : ℝ) + 1) * k) =
      Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * k) / 2 -
        Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * k) / 2 := by
    have h := Real.two_mul_sin_mul_sin (((m : ℝ) + 1) * k) (((n : ℝ) + 1) * k)
    have h1 : ((m : ℝ) + 1) * k - ((n : ℝ) + 1) * k = (((m : ℤ) - n : ℤ) : ℝ) * k := by
      push_cast; ring
    have h2 : ((m : ℝ) + 1) * k + ((n : ℝ) + 1) * k = (((m + n + 2 : ℕ) : ℤ) : ℝ) * k := by
      push_cast; ring
    rw [h1, h2] at h; linarith
  simp_rw [htrig]; rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul_neg_pi_pi, integral_cos_int_mul_neg_pi_pi]
  have hne : ((m + n + 2 : ℕ) : ℤ) ≠ 0 := by omega
  have hsub : ((m : ℤ) - (n : ℤ) = 0) ↔ m = n := by omega
  simp only [hsub, hne, ↓reduceIte]; split_ifs <;> ring

/-- Exact orthonormality `∫_{-π}^{π} φ_m(k) φ_n(k)* dk = δ_{mn}` (`eq1070`). -/
theorem leadSineMode_orthonormal (m n : ℕ) :
    ∫ k in (-Real.pi)..Real.pi, leadSineMode k m * star (leadSineMode k n) =
      if m = n then 1 else 0 := by
  have hsq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hfun : (fun k : ℝ ↦ leadSineMode k m * star (leadSineMode k n)) = fun k : ℝ ↦
      ((Real.sin (((m : ℝ) + 1) * k) * Real.sin (((n : ℝ) + 1) * k) / Real.pi : ℝ) : ℂ) := by
    ext k; simp only [leadSineMode_apply, Complex.star_def, map_div₀, Complex.conj_ofReal,
      Complex.ofReal_div, Complex.ofReal_mul]; rw [div_mul_div_comm, hsq, ← Complex.ofReal_mul]
  rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
    integral_sin_mul_sin_neg_pi_pi]; split_ifs <;> simp [Real.pi_ne_zero]

private def intSplitEquiv : ℤ ≃ ℕ ⊕ ℕ where
  toFun | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
  invFun | Sum.inl n => Int.ofNat n | Sum.inr n => Int.negSucc n
  left_inv k := by rcases k with n | n <;> rfl
  right_inv y := by rcases y with n | n <;> rfl

private def oddSeqFun (f : ℕ → ℂ) : ℤ → ℂ
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => (1 / (Complex.I * (Real.sqrt 2 : ℂ))) * f n
  | Int.negSucc n => -(1 / (Complex.I * (Real.sqrt 2 : ℂ))) * f n

private lemma norm_inv_I_sqrt_two_sq : ‖(1 : ℂ) / (Complex.I * (Real.sqrt 2 : ℂ))‖ ^ 2 = 1 / 2 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div, inv_pow, Real.sq_sqrt (by norm_num),
    one_div]

private lemma oddSeqFun_norm_tsum (f : LeadSeq) :
    Summable (fun k : ℤ ↦ ‖oddSeqFun f k‖ ^ (2 : ℝ)) ∧
      ∑' k : ℤ, ‖oddSeqFun f k‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 := by
  have hs : Summable fun n : ℕ ↦ ‖f n‖ ^ 2 := by
    simpa [Real.rpow_two] using f.2.summable (by norm_num)
  have h12 : Summable fun n : ℕ ↦ (1 / 2 : ℝ) * ‖f n‖ ^ 2 := hs.mul_left (1 / 2)
  let g1 : ℕ → ℝ := fun | 0 => 0 | n + 1 => (1 / 2 : ℝ) * ‖f n‖ ^ 2
  let g2 : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ‖f n‖ ^ 2
  have hg1 : Summable g1 := (summable_nat_add_iff 1).mp h12
  have hmatch : (fun k : ℤ ↦ ‖oddSeqFun f k‖ ^ 2) = Sum.elim g1 g2 ∘ intSplitEquiv := by
    ext k; rcases k with (_ | n) | n
    · simp [oddSeqFun, intSplitEquiv, g1]
    · change ‖_ * f n‖ ^ 2 = _; rw [norm_mul, mul_pow, norm_inv_I_sqrt_two_sq]; rfl
    · change ‖-_ * f n‖ ^ 2 = _
      rw [neg_mul, norm_neg, norm_mul, mul_pow, norm_inv_I_sqrt_two_sq]; rfl
  refine ⟨by simpa [Real.rpow_two] using
    (hmatch ▸ (Equiv.summable_iff intSplitEquiv).mpr (Summable.sum _ hg1 h12)), ?_⟩
  rw [hmatch]; change ∑' k : ℤ, Sum.elim g1 g2 (intSplitEquiv k) = _
  rw [intSplitEquiv.tsum_eq (Sum.elim g1 g2), Summable.tsum_sum hg1 h12]
  simp only [Sum.elim_inl, Sum.elim_inr]; rw [hg1.tsum_eq_zero_add]; simp only [g1, zero_add]
  change ∑' n : ℕ, (1 / 2 : ℝ) * ‖f n‖ ^ 2 + ∑' n : ℕ, (1 / 2 : ℝ) * ‖f n‖ ^ 2 = _
  rw [tsum_mul_left]; ring

/-- Odd Fourier extension `ℓ²(ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(ℤ, ℂ)` preserving norms and inner products. -/
def oddLeadSeq : LeadSeq →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun f := ⟨oddSeqFun f, (memℓp_gen_iff (by norm_num)).mpr (oddSeqFun_norm_tsum f).1⟩
  map_add' f g := by
    ext k; simp only [lp.coeFn_add, Pi.add_apply]; rcases k with (_ | n) | n <;>
      simp [oddSeqFun, mul_add]
  map_smul' c f := by
    ext k; rcases k with (_ | n) | n
    · simp [oddSeqFun]
    · change oddSeqFun (c • f) (Int.ofNat (n + 1)) = c * oddSeqFun f (Int.ofNat (n + 1))
      simp [oddSeqFun]; ring
    · change oddSeqFun (c • f) (Int.negSucc n) = c * oddSeqFun f (Int.negSucc n)
      simp [oddSeqFun]; ring
  norm_map' f := by
    let y : lp (fun _ : ℤ ↦ ℂ) 2 :=
      ⟨oddSeqFun f, (memℓp_gen_iff (by norm_num)).mpr (oddSeqFun_norm_tsum f).1⟩
    have hL := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y
    have hR := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hL hR
    change ‖y‖ = ‖f‖; rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (norm_nonneg f),
      hL, hR, (oddSeqFun_norm_tsum f).2]

@[simp] private lemma oddLeadSeq_apply (f : LeadSeq) (k : ℤ) : oddLeadSeq f k = oddSeqFun f k := rfl

/-- Isometry mapping `f ∈ ℓ²(ℕ, ℂ)` to the odd `L²` standing wave on `AddCircle (2 * π)`. -/
def leadWave :
    let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    LeadSeq →ₗᵢ[ℂ] MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
  let : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  (fourierBasis (T := 2 * Real.pi)).repr.symm.toLinearIsometry.comp oddLeadSeq

/-- Sine transform `(leadTransform f)(k)` on `[-π, π]` representing `f ∈ LeadSeq` (`eq1070`). -/
def leadTransform (f : LeadSeq) (k : ℝ) : ℂ := ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
    (leadWave f : AddCircle (2 * Real.pi) → ℂ) (k : AddCircle (2 * Real.pi))
theorem leadTransform_def : leadTransform = fun (f : LeadSeq) (k : ℝ) ↦
    ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      (leadWave f : AddCircle (2 * Real.pi) → ℂ) (k : AddCircle (2 * Real.pi)) := by rfl
@[simp, grind =] theorem leadTransform_apply (f : LeadSeq) (k : ℝ) : leadTransform f k =
    ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      (leadWave f : AddCircle (2 * Real.pi) → ℂ) (k : AddCircle (2 * Real.pi)) := by rfl

/-- On basis vectors `e_n = lp.single 2 n 1`, `leadTransform` matches `leadSineMode` a.e. -/
theorem leadTransform_single_ae (n : ℕ) :
    ∀ᵐ k ∂(MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      leadTransform (lp.single 2 n (1 : ℂ)) k = leadSineMode k n := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let c : ℂ := 1 / (Complex.I * (Real.sqrt 2 : ℂ))
  have hodd : oddLeadSeq (lp.single 2 n (1 : ℂ)) =
      c • (lp.single 2 ((n : ℤ) + 1) (1 : ℂ) - lp.single 2 (-((n : ℤ) + 1)) (1 : ℂ)) := by
    ext k; simp only [oddLeadSeq_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, c]
    rcases k with (_ | m) | m <;> simp only [oddSeqFun, Int.ofNat_eq_natCast, Int.negSucc_eq,
      lp.single_apply, Pi.single_apply] <;> split_ifs <;> first | (exfalso; omega) | simp
  let flp := fourierLp (T := 2 * Real.pi) 2
  have hae_haar : ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 2 * Real.pi)),
      (leadWave (lp.single 2 n (1 : ℂ)) : AddCircle (2 * Real.pi) → ℂ) t =
        c * (fourier ((n : ℤ) + 1) t - fourier (-((n : ℤ) + 1)) t) := by
    have hw : leadWave (lp.single 2 n (1 : ℂ)) =
        c • (flp ((n : ℤ) + 1) - flp (-((n : ℤ) + 1))) := by
      simp [leadWave, hodd, coe_fourierBasis, flp]
    rw [hw]
    filter_upwards [MeasureTheory.Lp.coeFn_smul c (flp ((n : ℤ) + 1) - flp (-((n : ℤ) + 1))),
      MeasureTheory.Lp.coeFn_sub (flp ((n : ℤ) + 1)) (flp (-((n : ℤ) + 1))),
      coeFn_fourierLp (T := 2 * Real.pi) 2 ((n : ℤ) + 1),
      coeFn_fourierLp (T := 2 * Real.pi) 2 (-((n : ℤ) + 1))] with t h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
  have hae_vol : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure (AddCircle (2 * Real.pi))),
      (leadWave (lp.single 2 n (1 : ℂ)) : AddCircle (2 * Real.pi) → ℂ) t =
        c * (fourier ((n : ℤ) + 1) t - fourier (-((n : ℤ) + 1)) t) := by
    rwa [AddCircle.volume_eq_smul_haarAddCircle, MeasureTheory.ae_iff, smul_apply, smul_eq_mul,
      mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne',
      ← MeasureTheory.ae_iff]
  have hmp := (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)).quasiMeasurePreserving.ae
    hae_vol
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi] at hmp; filter_upwards [hmp] with k hk
  have hf (j : ℤ) : fourier (T := 2 * Real.pi) j (k : AddCircle (2 * Real.pi)) =
      Complex.exp (((j : ℝ) * k : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  have hneg : (((-((n : ℤ) + 1) : ℤ) : ℝ) : ℂ) * (k : ℂ) =
      -((((n : ℝ) + 1) * k : ℝ) : ℂ) := by push_cast; ring
  have hpos : ((((n : ℤ) + 1 : ℤ) : ℝ) : ℂ) * (k : ℂ) =
      ((((n : ℝ) + 1) * k : ℝ) : ℂ) := by push_cast; ring
  have hsq :
      (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt 2 : ℂ) = 2 * (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast (by rw [Real.sqrt_mul (by norm_num), mul_assoc, mul_comm (Real.sqrt Real.pi),
      ← mul_assoc, Real.mul_self_sqrt (by norm_num)] :
      Real.sqrt (2 * Real.pi) * Real.sqrt 2 = 2 * Real.sqrt Real.pi)
  rw [leadTransform_apply, hk, hf, hf, hneg, hpos, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, leadSineMode_apply, Complex.ofReal_sin]
  have hne : ∀ {r : ℝ}, 0 < r → (r : ℂ) ≠ 0 := fun h ↦ Complex.ofReal_ne_zero.mpr h.ne'
  dsimp only [c]; field_simp [hne (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
    hne (Real.sqrt_pos.mpr Real.two_pi_pos), hne (Real.sqrt_pos.mpr Real.pi_pos)]
  rw [mul_right_comm _ Complex.I, hsq]; push_cast; ring

/-- Full `ℓ²(ℕ, ℂ)` lead Parseval completeness (`eq1070` `Q`-subspace). -/
theorem leadTransform_parseval (f g : LeadSeq) :
    ∫ k in (-Real.pi)..Real.pi, star (leadTransform f k) * leadTransform g k = ⟪f, g⟫_ℂ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsqC : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      (2 * Real.pi : ℂ) := by exact_mod_cast Real.mul_self_sqrt Real.two_pi_pos.le
  have hfun : (fun k : ℝ ↦ star (leadTransform f k) * leadTransform g k) = fun k : ℝ ↦
      ((2 * Real.pi : ℂ))⁻¹ * (star ((leadWave f : AddCircle (2 * Real.pi) → ℂ) k) *
        (leadWave g : AddCircle (2 * Real.pi) → ℂ) k) := by
    ext k; simp only [leadTransform_apply, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    rw [mul_assoc, mul_left_comm ((starRingEnd ℂ) _),
      ← mul_assoc _ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹, ← mul_inv, hsqC]
  have hint := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
    (fun t : AddCircle (2 * Real.pi) ↦ star ((leadWave f : AddCircle (2 * Real.pi) → ℂ) t) *
      (leadWave g : AddCircle (2 * Real.pi) → ℂ) t)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi] at hint; rw [hfun, intervalIntegral.integral_const_mul, hint]
  have hsmul : ((2 * Real.pi : ℂ))⁻¹ * ∫ b : AddCircle (2 * Real.pi),
      star ((leadWave f : AddCircle (2 * Real.pi) → ℂ) b) *
        (leadWave g : AddCircle (2 * Real.pi) → ℂ) b =
      ∫ b : AddCircle (2 * Real.pi), inner ℂ ((leadWave f : AddCircle (2 * Real.pi) → ℂ) b)
        ((leadWave g : AddCircle (2 * Real.pi) → ℂ) b) ∂AddCircle.haarAddCircle := by
    simp_rw [RCLike.inner_apply, mul_comm, Complex.star_def]
    rw [AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm (Real.pi : ℂ) 2]
  rw [hsmul, ← MeasureTheory.L2.inner_def, leadWave.inner_map_map]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ k in a..b, ∑ i ∈ s, f i k = ∑ i ∈ s, ∫ k in a..b, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp [intervalIntegral.integral_zero]
  | insert x s hx ih =>
    have hsum : (fun k ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, f i := by ext k; simp
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (hsum ▸ IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finite-support Parseval completeness directly in terms of `leadSineMode` on `[-π, π]`. -/
theorem leadSineMode_finite_parseval (s : Finset ℕ) (f g : ℕ → ℂ) :
    ∫ k in (-Real.pi)..Real.pi,
        star (∑ m ∈ s, f m * leadSineMode k m) * (∑ n ∈ s, g n * leadSineMode k n) =
      ∑ n ∈ s, star (f n) * g n := by
  have hint : ∀ m n : ℕ, IntervalIntegrable
      (fun k ↦ (star (f m) * g n) * (leadSineMode k n * star (leadSineMode k m)))
      MeasureTheory.volume (-Real.pi) Real.pi := fun m n ↦
    Continuous.intervalIntegrable (by simp only [leadSineMode_def]; fun_prop) _ _
  have hfun : (fun k : ℝ ↦
      star (∑ m ∈ s, f m * leadSineMode k m) * (∑ n ∈ s, g n * leadSineMode k n)) =
      fun k ↦ ∑ m ∈ s, ∑ n ∈ s,
        (star (f m) * g n) * (leadSineMode k n * star (leadSineMode k m)) := by
    ext k; simp only [Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [map_mul]; ring
  rw [hfun, intervalIntegral_finset_sum s _ fun m _ ↦ ?_]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral_finset_sum s _ fun n _ ↦ hint m n]
    simp_rw [intervalIntegral.integral_const_mul, leadSineMode_orthonormal, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq' s m (fun n ↦ star (f m) * g n)]; simp [hm]
  · have hsum : (fun k ↦ ∑ n ∈ s, (star (f m) * g n) *
        (leadSineMode k n * star (leadSineMode k m))) =
        ∑ n ∈ s, fun k ↦ (star (f m) * g n) *
          (leadSineMode k n * star (leadSineMode k m)) := by ext k; simp
    exact hsum ▸ IntervalIntegrable.sum _ fun n _ ↦ hint m n

/-- Full **Hilbert-space completeness `eq1070`** on `SplitHilbert`. -/
theorem splitHilbert_completeness (qp : QuadraticPencil 2)
    (Ψ : Fin 4 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) (u v : SplitHilbert) :
    let ψ : Fin 4 → (Fin 2 → ℂ) := fun n ↦ (QuadraticPencil.matC 2)ᵀ *ᵥ Ψ n
    ⟪u, v⟫_ℂ = (∑ n : Fin 4, ⟪u.ofLp.1, (WithLp.equiv 2 (Fin 2 → ℂ)).symm (ψ n)⟫_ℂ *
          (ψ n ⬝ᵥ v.ofLp.1.ofLp)) +
        (∫ k in (-Real.pi)..Real.pi,
          star (leadTransform u.ofLp.2.ofLp.1 k) * leadTransform v.ofLp.2.ofLp.1 k) +
        (∫ k in (-Real.pi)..Real.pi,
          star (leadTransform u.ofLp.2.ofLp.2 k) * leadTransform v.ofLp.2.ofLp.2 k) := by
  dsimp only; rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    (finite_completeness_vec qp Ψ hOrth).2 u.ofLp.1 v.ofLp.1,
    leadTransform_parseval, leadTransform_parseval]; ring

/-- Concrete **`eq1070` completeness** for `tableOneConfig` on `SplitHilbert`. -/
theorem tableOne_splitHilbert_completeness (u v : SplitHilbert) :
    ⟪u, v⟫_ℂ = (∑ n : Fin 4,
          ⟪u.ofLp.1, (WithLp.equiv 2 (Fin 2 → ℂ)).symm (tableOnePsiSmall n)⟫_ℂ *
            (tableOnePsiSmall n ⬝ᵥ v.ofLp.1.ofLp)) +
        (∫ k in (-Real.pi)..Real.pi,
          star (leadTransform u.ofLp.2.ofLp.1 k) * leadTransform v.ofLp.2.ofLp.1 k) +
        (∫ k in (-Real.pi)..Real.pi,
          star (leadTransform u.ofLp.2.ofLp.2 k) * leadTransform v.ofLp.2.ofLp.2 k) := by
  have hc : ∀ n, (QuadraticPencil.matC 2)ᵀ *ᵥ tableOnePsi n = tableOnePsiSmall n :=
    fun n ↦ matC_transpose_mulVec_pencilLift _ _
  simpa only [hc] using splitHilbert_completeness (QuadraticPencil.ofTightBinding tableOneConfig)
    tableOnePsi tableOnePsi_biorthogonal u v

/-! ### 5. Appendix E.2: Block Diagonalization & Resolvent (`eqE120`–`eqE220b`, `eq1160`) -/

/-- Left block-diagonalizing matrix `X(λ)` (`eqE120`). -/
def matX {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (-qp.hSys - lam • qp.thetaMat) 1 1 0
/-- Right block-diagonalizing matrix `Y(λ)` (`eqE120`). -/
def matY (N : ℕ) (lam : ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 1 0 (lam • 1) 1
/-- Block-diagonal matrix `Z(λ) = diag(P(λ), I_N)` (`eqE120`). -/
def matZ {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.fromBlocks (qp.eval lam) 0 0 1
/-- Explicit inverse `X(λ)⁻¹` (`eqE170a`). -/
def matXInv {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 0 1 1 (qp.hSys + lam • qp.thetaMat)
/-- Explicit inverse `Y(λ)⁻¹` (`eqE170b`). -/
def matYInv (N : ℕ) (lam : ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks 1 0 (-(lam • 1)) 1

theorem matX_def {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matX qp lam = Matrix.fromBlocks (-qp.hSys - lam • qp.thetaMat) 1 1 0 := by rfl
theorem matY_def (N : ℕ) (lam : ℂ) : matY N lam = Matrix.fromBlocks 1 0 (lam • 1) 1 := by rfl
theorem matZ_def {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matZ qp lam = Matrix.fromBlocks (qp.eval lam) 0 0 1 := by rfl
theorem matXInv_def {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matXInv qp lam = Matrix.fromBlocks 0 1 1 (qp.hSys + lam • qp.thetaMat) := by rfl
theorem matYInv_def (N : ℕ) (lam : ℂ) :
    matYInv N lam = Matrix.fromBlocks 1 0 (-(lam • 1)) 1 := by rfl

@[simp] theorem matXInv_mul_matX {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matXInv qp lam * matX qp lam = 1 := by
  rw [matXInv_def, matX_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
@[simp] theorem matX_mul_matXInv {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matX qp lam * matXInv qp lam = 1 := by
  rw [matX_def, matXInv_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
@[simp] theorem matYInv_mul_matY (N : ℕ) (lam : ℂ) : matYInv N lam * matY N lam = 1 := by
  rw [matYInv_def, matY_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
@[simp] theorem matY_mul_matYInv (N : ℕ) (lam : ℂ) : matY N lam * matYInv N lam = 1 := by
  rw [matY_def, matYInv_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

/-- Block diagonalization `X(λ) (A - λ B) Y(λ) = Z(λ)` (`eqE120`). -/
theorem matX_mul_sub_mul_matY {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matX qp lam * (qp.matA - lam • qp.matB) * matY N lam = matZ qp lam := by
  have hsub : qp.matA - lam • qp.matB =
      Matrix.fromBlocks (-(lam • 1)) 1 1 (qp.hSys + lam • qp.thetaMat) := by
    rw [QuadraticPencil.matA_def, QuadraticPencil.matB_def, Matrix.fromBlocks_smul]
    ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [sub_eq_add_neg]
  rw [matX_def, hsub, matY_def, matZ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  refine ⟨?_, by simp, by simp, by simp⟩
  ext i j; simp only [QuadraticPencil.eval_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_neg, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, smul_smul, smul_add, smul_eq_mul]; ring

@[simp] theorem matXInv_mul_matC {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    matXInv qp lam * QuadraticPencil.matC N = QuadraticPencil.matD N := by
  ext i j; rcases i with i | i <;> simp [matXInv_def, QuadraticPencil.matC_def,
    QuadraticPencil.matD_def, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
@[simp] theorem matC_transpose_mul_matYInv {N : ℕ} (lam : ℂ) :
    (QuadraticPencil.matC N)ᵀ * matYInv N lam = (QuadraticPencil.matC N)ᵀ := by
  ext i j; rcases j with j | j <;> simp [matYInv_def, QuadraticPencil.matC_def,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Invertibility transfer from `qp.eval lam` to `qp.matA - lam • qp.matB` (`eqE120`). -/
theorem isUnit_matA_sub_smul_matB_of_isUnit_eval {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (hE : IsUnit (qp.eval lam)) : IsUnit (qp.matA - lam • qp.matB) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hE
  have hZ : IsUnit (matZ qp lam) :=
    ⟨⟨matZ qp lam, Matrix.fromBlocks (qp.eval lam)⁻¹ 0 0 1, by simp [matZ_def,
        Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hdet, Matrix.fromBlocks_one],
      by simp [matZ_def, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hdet,
        Matrix.fromBlocks_one]⟩, rfl⟩
  have hM : qp.matA - lam • qp.matB = matXInv qp lam * matZ qp lam * matYInv N lam := by
    rw [← matX_mul_sub_mul_matY]; simp only [Matrix.mul_assoc]
    rw [matY_mul_matYInv, Matrix.mul_one, ← Matrix.mul_assoc, matXInv_mul_matX, Matrix.one_mul]
  have hX : IsUnit (matXInv qp lam) :=
    ⟨⟨_, matX qp lam, matXInv_mul_matX _ _, matX_mul_matXInv _ _⟩, rfl⟩
  have hY : IsUnit (matYInv N lam) :=
    ⟨⟨_, matY N lam, matYInv_mul_matY _ _, matY_mul_matYInv _ _⟩, rfl⟩
  rw [hM]; exact (hX.mul hZ).mul hY

private lemma matC_transpose_mul_matZ {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ) :
    (QuadraticPencil.matC N)ᵀ * matZ qp lam = qp.eval lam * (QuadraticPencil.matC N)ᵀ := by
  ext i j; rcases j with j | j <;> simp [matZ_def, QuadraticPencil.matC_def,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma eval_mul_matC_transpose_mul_matD {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    {R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hR : (qp.matA - lam • qp.matB) * R = 1) :
    qp.eval lam * ((QuadraticPencil.matC N)ᵀ * R * QuadraticPencil.matD N) = 1 := by
  let Zinv := matYInv N lam * R * matXInv qp lam
  have hZ : matZ qp lam * Zinv = 1 := by
    rw [← matX_mul_sub_mul_matY]; simp only [Zinv, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matY N lam), matY_mul_matYInv, Matrix.one_mul,
      ← Matrix.mul_assoc (qp.matA - lam • qp.matB), hR, Matrix.one_mul, matX_mul_matXInv]
  have hCRD : (QuadraticPencil.matC N)ᵀ * Zinv * QuadraticPencil.matC N =
      (QuadraticPencil.matC N)ᵀ * R * QuadraticPencil.matD N := by
    simp only [Zinv, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (QuadraticPencil.matC N)ᵀ,
      matC_transpose_mul_matYInv, matXInv_mul_matC, ← Matrix.mul_assoc]
  rw [← hCRD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matC_transpose_mul_matZ,
    Matrix.mul_assoc _ (matZ qp lam), hZ, Matrix.mul_one, matC_transpose_mul_matC]

/-- Exact resolvent extraction `P(λ)⁻¹ = Cᵀ (A - λ B)⁻¹ D` (`eqE140`--`eqE180`). -/
theorem eval_inv_eq_matC_mul_inv_mul_matD {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (hE : IsUnit (qp.eval lam)) : (qp.eval lam)⁻¹ =
      (QuadraticPencil.matC N)ᵀ * (qp.matA - lam • qp.matB)⁻¹ * QuadraticPencil.matD N := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_matA_sub_smul_matB_of_isUnit_eval qp lam hE)
  exact Matrix.inv_eq_right_inv
    (eval_mul_matC_transpose_mul_matD qp lam (Matrix.mul_nonsing_inv _ hdet))

/-- Companion diagonalization `Uᵀ (A - λ B) U = diag(λ_n - λ)` (`eqE220b`). -/
theorem matU_transpose_mul_sub_mul_matU {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0) :
    (matU Ψ)ᵀ * (qp.matA - lam • qp.matB) * matU Ψ =
      Matrix.diagonal (fun n ↦ lam_n n - lam) := by
  ext m n; rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, Matrix.transpose_apply, matU_apply]
  have hrow : ∑ x, (∑ j, Ψ m j * (qp.matA - lam • qp.matB) j x) * Ψ n x =
      Ψ m ⬝ᵥ ((qp.matA - lam • qp.matB) *ᵥ Ψ n) := by
    rw [Matrix.dotProduct_mulVec]; simp [Matrix.vecMul, dotProduct]
  have hAct : Ψ m ⬝ᵥ ((qp.matA - lam • qp.matB) *ᵥ Ψ n) =
      if m = n then lam_n n - lam else 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hEig n, ← sub_smul, dotProduct_smul, smul_eq_mul,
      hOrth m n]; split_ifs <;> simp
  rw [hrow, hAct, Matrix.diagonal_apply]; split_ifs with h <;> first | (subst h; rfl) | rfl

private lemma spectral_sum_mul_matA_sub_smul_matB_eq_one {N : ℕ} (qp : QuadraticPencil N)
    (lam : ℂ) (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0)
    (hne : ∀ n, lam_n n ≠ lam) :
    (∑ n : Fin (2 * N), (lam_n n - lam)⁻¹ • Matrix.vecMulVec (Ψ n) (Ψ n)) *
        (qp.matA - lam • qp.matB) = 1 := by
  let Dinv := Matrix.diagonal (fun n : Fin (2 * N) ↦ (lam_n n - lam)⁻¹)
  let R := matU Ψ * Dinv * (matU Ψ)ᵀ
  have hD : Dinv * ((matU Ψ)ᵀ * (qp.matA - lam • qp.matB) * matU Ψ) = 1 := by
    rw [matU_transpose_mul_sub_mul_matU qp lam lam_n Ψ hEig hOrth, Matrix.diagonal_mul_diagonal]
    simp_rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hne _)), Matrix.diagonal_one]
  have hleft : R * (qp.matA - lam • qp.matB) = 1 := calc
    R * (qp.matA - lam • qp.matB) = (R * (qp.matA - lam • qp.matB)) *
        (matU Ψ * (matU Ψ)ᵀ * qp.matB) := by
      rw [matU_mul_matU_transpose_mul_matB qp Ψ hOrth, Matrix.mul_one]
    _ = (matU Ψ * (Dinv * ((matU Ψ)ᵀ * (qp.matA - lam • qp.matB) * matU Ψ))) *
          ((matU Ψ)ᵀ * qp.matB) := by simp only [R, Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one]; simpa [Matrix.mul_assoc] using
        matU_mul_matU_transpose_mul_matB qp Ψ hOrth
  have hsum : R = ∑ n : Fin (2 * N), (lam_n n - lam)⁻¹ • Matrix.vecMulVec (Ψ n) (Ψ n) := by
    ext i j; simp only [R, Dinv, Matrix.mul_apply, Matrix.transpose_apply, matU_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by simp; ring
  rwa [← hsum]

/-- Spectral resolvent expansion `(A - λ B)⁻¹ = ∑ n, (λ_n - λ)⁻¹ |Ψ_n⟩⟨Ψ̃_n|` (`eqE220b`). -/
theorem matA_sub_smul_matB_inv_eq_sum {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0)
    (hne : ∀ n, lam_n n ≠ lam) : (qp.matA - lam • qp.matB)⁻¹ =
      ∑ n : Fin (2 * N), (lam_n n - lam)⁻¹ • Matrix.vecMulVec (Ψ n) (Ψ n) :=
  Matrix.inv_eq_left_inv (spectral_sum_mul_matA_sub_smul_matB_eq_one qp lam lam_n Ψ hEig hOrth hne)

/-- Spectral inverse `P(λ)⁻¹ = ∑ n, (λ_n / (λ_n - λ)) |ψ_n⟩⟨ψ̃_n|` (`eqE180`, `eqE220b`). -/
theorem eval_inv_eq_sum {N : ℕ} (qp : QuadraticPencil N) (lam : ℂ)
    (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0)
    (hne : ∀ n, lam_n n ≠ lam) :
    let ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
    (qp.eval lam)⁻¹ =
      ∑ n : Fin (2 * N), (lam_n n / (lam_n n - lam)) • Matrix.vecMulVec (ψ n) (ψ n) := by
  dsimp only
  have hright := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp
    (spectral_sum_mul_matA_sub_smul_matB_eq_one qp lam lam_n Ψ hEig hOrth hne)
  rw [Matrix.inv_eq_right_inv (eval_mul_matC_transpose_mul_matD qp lam hright),
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hlift := ((linearization_general_iff qp (lam_n n) (Ψ n)).mp
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hEig n, sub_self])).1
  have hCD : (QuadraticPencil.matC N)ᵀ * Matrix.vecMulVec (Ψ n) (Ψ n) * QuadraticPencil.matD N =
      lam_n n • Matrix.vecMulVec ((QuadraticPencil.matC N)ᵀ *ᵥ Ψ n)
        ((QuadraticPencil.matC N)ᵀ *ᵥ Ψ n) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]
    conv_lhs => rw [hlift, matC_transpose_mulVec_pencilLift, matD_transpose_mulVec_pencilLift]
    conv_rhs => rw [hlift, matC_transpose_mulVec_pencilLift]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  rw [Matrix.mul_smul, Matrix.smul_mul, hCD, smul_smul, div_eq_mul_inv, mul_comm]

/-- **Resonant-state resolvent expansion `eq1160`** (`L1650`, `L3173`):
`(E I_N - H_eff(λ))⁻¹ = -(λ / W) P(λ)⁻¹ = (1 / W) ∑_{n=1}^{2N} (λ_n⁻¹ - λ⁻¹)⁻¹ |ψ_n⟩⟨ψ̃_n|`
for `E = -W (λ + λ⁻¹)`. -/
theorem resolvent_expansion_eq1160 {N : ℕ} (qp : QuadraticPencil N)
    (H_PP PHQHP : Matrix (Fin N) (Fin N) ℂ) {W lam : ℂ} (hW : W ≠ 0) (hlam : lam ≠ 0)
    (hhSys : qp.hSys = W⁻¹ • H_PP) (htheta : qp.thetaMat = 1 - (W⁻¹ ^ 2) • PHQHP)
    (lam_n : Fin (2 * N) → ℂ) (Ψ : Fin (2 * N) → (Fin N ⊕ Fin N → ℂ))
    (hEig : ∀ n, qp.matA *ᵥ Ψ n = lam_n n • (qp.matB *ᵥ Ψ n))
    (hOrth : ∀ m n, Ψ m ⬝ᵥ (qp.matB *ᵥ Ψ n) = if m = n then 1 else 0)
    (hne : ∀ n, lam_n n ≠ lam) (hn0 : ∀ n, lam_n n ≠ 0) :
    let ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
    let E : ℂ := -W * (lam + lam⁻¹)
    (-(lam / W) • (qp.eval lam)⁻¹ =
      (1 / W) • ∑ n : Fin (2 * N), ((lam_n n)⁻¹ - lam⁻¹)⁻¹ • Matrix.vecMulVec (ψ n) (ψ n)) ∧
    ((E • 1 - generalEffectiveMatrix H_PP PHQHP W lam)⁻¹ =
      (1 / W) • ∑ n : Fin (2 * N), ((lam_n n)⁻¹ - lam⁻¹)⁻¹ • Matrix.vecMulVec (ψ n) (ψ n)) := by
  dsimp only; set ψ : Fin (2 * N) → (Fin N → ℂ) := fun n ↦ (QuadraticPencil.matC N)ᵀ *ᵥ Ψ n
  have h1 : -(lam / W) • (qp.eval lam)⁻¹ =
      (1 / W) • ∑ n : Fin (2 * N), ((lam_n n)⁻¹ - lam⁻¹)⁻¹ • Matrix.vecMulVec (ψ n) (ψ n) := by
    rw [eval_inv_eq_sum qp lam lam_n Ψ hEig hOrth hne, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [smul_smul, smul_smul]; congr 1
    have hprod : ((lam_n n)⁻¹ - lam⁻¹) * (-(lam * lam_n n) / (lam_n n - lam)) = 1 := by
      field_simp [hn0 n, hlam, sub_ne_zero.mpr (hne n)]; ring
    rw [inv_eq_of_mul_eq_one_right hprod]; ring
  refine ⟨h1, ?_⟩; rw [← h1]
  have hmul := eval_mul_matC_transpose_mul_matD qp lam
    ((Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mp
      (spectral_sum_mul_matA_sub_smul_matB_eq_one qp lam lam_n Ψ hEig hOrth hne))
  have hPinv : qp.eval lam * (qp.eval lam)⁻¹ = 1 := by rwa [← Matrix.inv_eq_right_inv hmul] at hmul
  exact Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← qp.eval_eq_eq865 H_PP PHQHP hW hlam hhSys htheta,
      hPinv]

end

end Papers.arxiv_2602_14105
