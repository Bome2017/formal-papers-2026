module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.BalancedExtension
public import Papers.arxiv_2605_01387.StandardBricks

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-!
# Persistence of Transversality and Balanced Minimal Equality Bricks

Formalizes Sections 4.3.3 and 4.3.4 of Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, lines 1677--1801):

1. Injectivity of the enlarged `C`-map (`extendBalanced_C_inj`), block-diagonal base matrix
   `C^+_{w₀^+} = diag(2 M, 1, 1)` (`extendBalanced_Cmat_w₀`, `extendBalanced_M_inv`), and the
   diagonal nonvanishing witness `exists_quadForm_ne_zero` for symmetric nondegenerate forms.
2. The deformed functional `\Phi_t` (`extendBalanced_phi`), its Gram matrix `G_t`
   (`extendBalanced_Gmat_*`), and the polynomial determinant identity `extendBalanced_Gmat_det`.
3. Persistence of transversality (`transversality_persistence`,
   `exists_transverseCertificate_extendBalancedSystem`).
4. Existence of all balanced minimal equality bricks (`exists_balancedMatrixSystem_odd`,
   `isMinimalEqualityBrick_balanced_odd`, `balanced_minimal_bricks`), including the two-fold
   stack comparison for odd `k`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2605_01387

open _root_.Matrix
open scoped Matrix Polynomial

/-! ### 1. Injectivity of `C^+`, Base Vector `w₀^+`, and Nonvanishing Quadratic Form Witness -/

/-- Base vector `w₀^+ = p² + q²` in `W^+` (`Stack_simplified.tex`, line 1691). -/
def extendBalanced_w₀ (K : Type*) [Field K] (b k : ℕ) : Fin (b + 2 * k + 2) → K :=
  Pi.single (extWP2 b k) 1 + Pi.single (extWQ2 b k) 1

theorem extendBalanced_w₀_def (K : Type*) [Field K] (b k : ℕ) :
    extendBalanced_w₀ K b k = Pi.single (extWP2 b k) 1 + Pi.single (extWQ2 b k) 1 := by rfl

section BlockCAndForm

variable {K : Type*} [Field K]

/-- Injectivity of the enlarged `C`-map `\xi \mapsto C^+_\xi` (`Stack_simplified.tex`, line
1689). -/
theorem extendBalanced_C_inj (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    Function.Injective (extendBalancedSystem sys cert).Cmat := by
  have hzero : ∀ ξ : Fin (sys.b + 2 * sys.k + 2) → K,
      (extendBalancedSystem sys cert).Cmat ξ = 0 → ξ = 0 := by
    intro ξ hξ
    have hM := cert.M_inv
    have hmul_zero : ∀ v : Fin sys.k → K, sys.Cmat cert.w₀ *ᵥ v = 0 → v = 0 := fun v hv ↦ by
      have := congrArg ((sys.Cmat cert.w₀)⁻¹ *ᵥ ·) hv
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM] using this
    have ha : (fun i ↦ ξ (extWPV sys.b sys.k i)) = 0 := hmul_zero _ <| funext fun r ↦ by
      have h : (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVP sys.k) = 0 :=
        congrFun (congrFun hξ (extVOld sys.k r)) (extVP sys.k)
      rwa [extendBalancedSystem_Cmat_old_p] at h
    have hb : (fun i ↦ ξ (extWQV sys.b sys.k i)) = 0 := hmul_zero _ <| funext fun r ↦ by
      have h : (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVQ sys.k) = 0 :=
        congrFun (congrFun hξ (extVOld sys.k r)) (extVQ sys.k)
      rwa [extendBalancedSystem_Cmat_old_q] at h
    have hc : ξ (extWP2 sys.b sys.k) = 0 := by
      have h : (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) (extVP sys.k) = 0 :=
        congrFun (congrFun hξ (extVP sys.k)) (extVP sys.k)
      rwa [extendBalancedSystem_Cmat_p_p] at h
    have hd : ξ (extWQ2 sys.b sys.k) = 0 := by
      have h : (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) (extVQ sys.k) = 0 :=
        congrFun (congrFun hξ (extVQ sys.k)) (extVQ sys.k)
      rwa [extendBalancedSystem_Cmat_q_q] at h
    have hwC : sys.Cmat (fun i ↦ ξ (extWOld sys.b sys.k i)) = sys.Cmat 0 := by
      have h0 : sys.Cmat (0 : Fin sys.b → K) = 0 := by
        simpa [BalancedMatrixSystem.CmatLin_apply] using sys.CmatLin.map_zero
      rw [h0]; ext r c
      have h : (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k r) (extVOld sys.k c) = 0 :=
        congrFun (congrFun hξ (extVOld sys.k r)) (extVOld sys.k c)
      rw [extendBalancedSystem_Cmat_old_old, hc, hd, add_zero, zero_mul, add_zero] at h
      exact h
    have hw := cert.C_inj hwC
    ext w
    refine extW_cases (P := fun x ↦ ξ x = 0) (fun i ↦ congrFun hw i)
      (fun i ↦ congrFun ha i) (fun i ↦ congrFun hb i) hc hd w
  intro ξ₁ ξ₂ h
  apply sub_eq_zero.mp
  refine hzero (ξ₁ - ξ₂) ?_
  rw [← BalancedMatrixSystem.CmatLin_apply, map_sub, sub_eq_zero,
    BalancedMatrixSystem.CmatLin_apply, BalancedMatrixSystem.CmatLin_apply]
  exact h

section W0API
variable {b k : ℕ}

@[simp] theorem extendBalanced_w₀_old (i : Fin b) :
    extendBalanced_w₀ K b k (extWOld b k i) = 0 := by
  simp [extendBalanced_w₀_def, extWOld_ne_extWP2 i, extWOld_ne_extWQ2 i]

@[simp] theorem extendBalanced_w₀_pv (i : Fin k) :
    extendBalanced_w₀ K b k (extWPV b k i) = 0 := by
  simp [extendBalanced_w₀_def, extWPV_ne_extWP2 i, extWPV_ne_extWQ2 i]

@[simp] theorem extendBalanced_w₀_qv (i : Fin k) :
    extendBalanced_w₀ K b k (extWQV b k i) = 0 := by
  simp [extendBalanced_w₀_def, extWQV_ne_extWP2 i, extWQV_ne_extWQ2 i]

@[simp] theorem extendBalanced_w₀_p2 :
    extendBalanced_w₀ K b k (extWP2 b k) = 1 := by
  simp [extendBalanced_w₀_def, extWP2_ne_extWQ2]

@[simp] theorem extendBalanced_w₀_q2 :
    extendBalanced_w₀ K b k (extWQ2 b k) = 1 := by
  simp [extendBalanced_w₀_def, extWQ2_ne_extWP2]

end W0API

private lemma finSumFinEquiv_inl (k : ℕ) (i : Fin k) :
    finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin 2) = extVOld k i := rfl

private lemma finSumFinEquiv_inr0 (k : ℕ) :
    finSumFinEquiv (Sum.inr 0 : Fin k ⊕ Fin 2) = extVP k := Fin.ext rfl

private lemma finSumFinEquiv_inr1 (k : ℕ) :
    finSumFinEquiv (Sum.inr 1 : Fin k ⊕ Fin 2) = extVQ k := Fin.ext rfl

private lemma reindex_fromBlocks_apply {R : Type*} {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin 2) R) (C : Matrix (Fin 2) (Fin k) R)
    (D : Matrix (Fin 2) (Fin 2) R) (u v : Fin k ⊕ Fin 2) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
      (finSumFinEquiv u) (finSumFinEquiv v) = Matrix.fromBlocks A B C D u v := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]

/-- Block-diagonal form `C^+_{w₀^+} = diag(2 M, 1, 1)` (`Stack_simplified.tex`, line 1693). -/
theorem extendBalanced_Cmat_w₀ (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((2 : K) • sys.Cmat cert.w₀) 0 0 (1 : Matrix (Fin 2) (Fin 2) K)) := by
  have hw0 : (fun i ↦ extendBalanced_w₀ K sys.b sys.k (extWOld sys.b sys.k i)) = 0 := by
    ext i; simp
  have hC0 : sys.Cmat (0 : Fin sys.b → K) = 0 := by
    simpa [BalancedMatrixSystem.CmatLin_apply] using sys.CmatLin.map_zero
  refine Matrix.ext (extV_cases (fun r ↦ extV_cases (fun c ↦ ?_) ?_ ?_)
    (extV_cases (fun c ↦ ?_) ?_ ?_) (extV_cases (fun c ↦ ?_) ?_ ?_))
  · rw [extendBalancedSystem_Cmat_old_old, ← finSumFinEquiv_inl _ r, ← finSumFinEquiv_inl _ c,
      reindex_fromBlocks_apply, hw0, hC0, Matrix.zero_apply, zero_add, extendBalanced_w₀_p2,
      extendBalanced_w₀_q2]
    simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [extendBalancedSystem_Cmat_old_p, ← finSumFinEquiv_inl _ r, ← finSumFinEquiv_inr0,
      reindex_fromBlocks_apply]
    simp [Matrix.mulVec, dotProduct]
  · rw [extendBalancedSystem_Cmat_old_q, ← finSumFinEquiv_inl _ r, ← finSumFinEquiv_inr1,
      reindex_fromBlocks_apply]
    simp [Matrix.mulVec, dotProduct]
  · rw [extendBalancedSystem_Cmat_p_old, ← finSumFinEquiv_inr0, ← finSumFinEquiv_inl _ c,
      reindex_fromBlocks_apply]
    simp [Matrix.mulVec, dotProduct]
  · rw [extendBalancedSystem_Cmat_p_p, ← finSumFinEquiv_inr0, reindex_fromBlocks_apply]; simp
  · rw [extendBalancedSystem_Cmat_p_q, ← finSumFinEquiv_inr0, ← finSumFinEquiv_inr1,
      reindex_fromBlocks_apply, hw0]
    simp
  · rw [extendBalancedSystem_Cmat_q_old, ← finSumFinEquiv_inr1, ← finSumFinEquiv_inl _ c,
      reindex_fromBlocks_apply]
    simp [Matrix.mulVec, dotProduct]
  · rw [extendBalancedSystem_Cmat_q_p, ← finSumFinEquiv_inr1, ← finSumFinEquiv_inr0,
      reindex_fromBlocks_apply, hw0]
    simp
  · rw [extendBalancedSystem_Cmat_q_q, ← finSumFinEquiv_inr1, reindex_fromBlocks_apply]; simp

/-- Invertibility of `M^+ = C^+_{w₀^+}` whenever `(2 : K) ≠ 0` (`Stack_simplified.tex`, line
1694). -/
theorem extendBalanced_M_inv (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (h2 : (2 : K) ≠ 0) :
    IsUnit ((extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k)).det := by
  have hM : (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
      (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((2 : K) • sys.Cmat cert.w₀) 0 0
          (1 : Matrix (Fin 2) (Fin 2) K)) :=
    extendBalanced_Cmat_w₀ sys cert
  change IsUnit (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
    (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k)).det
  rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  exact ((Ne.isUnit h2).pow sys.k).mul cert.M_inv

private lemma reindex_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M N : Matrix α α K) :
    Matrix.reindex e e M * Matrix.reindex e e N = Matrix.reindex e e (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e _ _ fun _ ↦ by simp).symm

private lemma extendBalanced_M_inv_eq (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (h2 : (2 : K) ≠ 0) :
    (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
      (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k))⁻¹ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((2 : K)⁻¹ • (sys.Cmat cert.w₀)⁻¹) 0 0
          (1 : Matrix (Fin 2) (Fin 2) K)) := by
  let Mplus : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K :=
    (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k)
  have hmul : Mplus * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((2 : K)⁻¹ • (sys.Cmat cert.w₀)⁻¹) 0 0
        (1 : Matrix (Fin 2) (Fin 2) K)) = 1 := by
    rw [show Mplus = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((2 : K) • sys.Cmat cert.w₀) 0 0 (1 : Matrix (Fin 2) (Fin 2) K))
      from extendBalanced_Cmat_w₀ sys cert, reindex_mul_self, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul,
      Matrix.mul_nonsing_inv _ cert.M_inv]
    ext r c; simp [Matrix.one_apply]
  exact Matrix.inv_eq_right_inv hmul

end BlockCAndForm

/-- Over any field of characteristic `≠ 2`, a nondegenerate symmetric bilinear form on `K^k`
(`k ≥ 1`) takes a nonzero diagonal value `G(r, r) ≠ 0` (`Stack_simplified.tex`, line 1695). -/
theorem exists_quadForm_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (G : Matrix (Fin k) (Fin k) K) (hGsym : Gᵀ = G) (hGdet : IsUnit G.det) :
    ∃ r : Fin k → K, (r ⬝ᵥ (G *ᵥ r)) ≠ 0 := by
  by_contra h
  push Not at h
  have hdot : ∀ a b : Fin k, Pi.single a (1 : K) ⬝ᵥ (G *ᵥ Pi.single b 1) = G a b := fun a b ↦ by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hdiag : ∀ i : Fin k, G i i = 0 := fun i ↦ by simpa [hdot i i] using h (Pi.single i 1)
  have hentry : ∀ i j : Fin k, G i j = 0 := fun i j ↦ by
    have hij := h (Pi.single i 1 + Pi.single j 1)
    have hGji : G j i = G i j := congrFun (congrFun hGsym i) j
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hdot i i, hdot i j,
      hdot j i, hdot j j, hdiag i, hdiag j, hGji] at hij
    have h2G : (2 : K) * G i j = 0 := by linear_combination hij
    exact (mul_eq_zero.mp h2G).resolve_left h2
  have hG0 : G = 0 := Matrix.ext hentry
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [hG0, Matrix.det_zero] at hGdet
  exact not_isUnit_zero hGdet

section DeformedForm

variable {K : Type*} [Field K]

/-! ### 2. Enlarged Functional `\Phi_t` and Gram Matrix `G_t` (`\eqref{Gplus}`) -/

/-- Enlarged linear functional `\Phi_t \in (W^+)^*` (`Stack_simplified.tex`, lines 1696--1699). -/
def extendBalanced_phi (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) (t : K) : (Fin (sys.b + 2 * sys.k + 2) → K) →ₗ[K] K where
  toFun w := cert.φ (fun i ↦ w (extWOld sys.b sys.k i)) +
    t * (r ⬝ᵥ (sys.Gmat cert.φ *ᵥ fun i ↦ w (extWPV sys.b sys.k i))) +
    w (extWP2 sys.b sys.k) + w (extWQ2 sys.b sys.k)
  map_add' u v := by
    have hadd : (fun i ↦ (u + v) (extWOld sys.b sys.k i)) =
        (fun i ↦ u (extWOld sys.b sys.k i)) + (fun i ↦ v (extWOld sys.b sys.k i)) := rfl
    have hpv : (fun i ↦ (u + v) (extWPV sys.b sys.k i)) =
        (fun i ↦ u (extWPV sys.b sys.k i)) + (fun i ↦ v (extWPV sys.b sys.k i)) := rfl
    rw [hadd, map_add, hpv, Matrix.mulVec_add, dotProduct_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    have hsmul : (fun i ↦ (c • u) (extWOld sys.b sys.k i)) =
        c • (fun i ↦ u (extWOld sys.b sys.k i)) := rfl
    have hpv : (fun i ↦ (c • u) (extWPV sys.b sys.k i)) =
        c • (fun i ↦ u (extWPV sys.b sys.k i)) := rfl
    rw [hsmul, map_smul, hpv, Matrix.mulVec_smul, dotProduct_smul]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[grind =]
theorem extendBalanced_phi_apply (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) (t : K) (w : Fin (sys.b + 2 * sys.k + 2) → K) :
    extendBalanced_phi sys cert r t w = cert.φ (fun i ↦ w (extWOld sys.b sys.k i)) +
      t * (r ⬝ᵥ (sys.Gmat cert.φ *ᵥ fun i ↦ w (extWPV sys.b sys.k i))) +
      w (extWP2 sys.b sys.k) + w (extWQ2 sys.b sys.k) := by rfl

private lemma dotProduct_Gmat_single (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K)
    (r : Fin sys.k → K) (i : Fin sys.k) :
    r ⬝ᵥ (sys.Gmat φ *ᵥ Pi.single i 1) = (sys.Gmat φ *ᵥ r) i := by
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, sys.Gmat_symm φ j i]

@[simp] theorem extendBalanced_phi_extWLiftOld (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) (v : Fin sys.b → K) :
    extendBalanced_phi sys cert r t (extWLiftOld K sys.b sys.k v) = cert.φ v := by
  have h0 : (fun i ↦ extWLiftOld K sys.b sys.k v (extWOld sys.b sys.k i)) = v := by ext i; simp
  have hpv : (fun i ↦ extWLiftOld K sys.b sys.k v (extWPV sys.b sys.k i)) = 0 := by ext i; simp
  rw [extendBalanced_phi_apply, h0, hpv, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero]
  simp

@[simp] theorem extendBalanced_phi_single_pv (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) (i : Fin sys.k) :
    extendBalanced_phi sys cert r t (Pi.single (extWPV sys.b sys.k i) 1) =
      t * (sys.Gmat cert.φ *ᵥ r) i := by
  let w : Fin (sys.b + 2 * sys.k + 2) → K := Pi.single (extWPV sys.b sys.k i) 1
  have h1 : (fun m ↦ w (extWOld sys.b sys.k m)) = 0 := by ext m; simp [w]
  have h2 : (fun m ↦ w (extWPV sys.b sys.k m)) = Pi.single i 1 := by
    ext m; simp [w, Pi.single_apply]
  change extendBalanced_phi sys cert r t w = _
  rw [extendBalanced_phi_apply, h1, h2, map_zero, zero_add, dotProduct_Gmat_single]
  simp [w]

@[simp] theorem extendBalanced_phi_single_qv (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) (i : Fin sys.k) :
    extendBalanced_phi sys cert r t (Pi.single (extWQV sys.b sys.k i) 1) = 0 := by
  let w : Fin (sys.b + 2 * sys.k + 2) → K := Pi.single (extWQV sys.b sys.k i) 1
  have h1 : (fun m ↦ w (extWOld sys.b sys.k m)) = 0 := by ext m; simp [w]
  have h2 : (fun m ↦ w (extWPV sys.b sys.k m)) = 0 := by ext m; simp [w]
  change extendBalanced_phi sys cert r t w = 0
  rw [extendBalanced_phi_apply, h1, h2, map_zero, Matrix.mulVec_zero, dotProduct_zero]
  simp [w]

@[simp] theorem extendBalanced_phi_single_p2 (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    extendBalanced_phi sys cert r t (Pi.single (extWP2 sys.b sys.k) 1) = 1 := by
  let w : Fin (sys.b + 2 * sys.k + 2) → K := Pi.single (extWP2 sys.b sys.k) 1
  have h1 : (fun m ↦ w (extWOld sys.b sys.k m)) = 0 := by ext m; simp [w]
  have h2 : (fun m ↦ w (extWPV sys.b sys.k m)) = 0 := by ext m; simp [w]
  change extendBalanced_phi sys cert r t w = 1
  rw [extendBalanced_phi_apply, h1, h2, map_zero, Matrix.mulVec_zero, dotProduct_zero]
  simp [w]

@[simp] theorem extendBalanced_phi_single_q2 (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    extendBalanced_phi sys cert r t (Pi.single (extWQ2 sys.b sys.k) 1) = 1 := by
  let w : Fin (sys.b + 2 * sys.k + 2) → K := Pi.single (extWQ2 sys.b sys.k) 1
  have h1 : (fun m ↦ w (extWOld sys.b sys.k m)) = 0 := by ext m; simp [w]
  have h2 : (fun m ↦ w (extWPV sys.b sys.k m)) = 0 := by ext m; simp [w]
  change extendBalanced_phi sys cert r t w = 1
  rw [extendBalanced_phi_apply, h1, h2, map_zero, Matrix.mulVec_zero, dotProduct_zero]
  simp [w]

@[simp] theorem extendBalanced_phi_w₀ (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    extendBalanced_phi sys cert r t (extendBalanced_w₀ K sys.b sys.k) = 2 := by
  have h1 : (fun m ↦ extendBalanced_w₀ K sys.b sys.k (extWOld sys.b sys.k m)) = 0 := by
    ext m; simp
  have h2 : (fun m ↦ extendBalanced_w₀ K sys.b sys.k (extWPV sys.b sys.k m)) = 0 := by
    ext m; simp
  rw [extendBalanced_phi_apply, h1, h2, map_zero, Matrix.mulVec_zero, dotProduct_zero]
  simp; norm_num

/-- Nonvanishing `\Phi_t(w₀^+) = 2 ≠ 0` when `(2 : K) ≠ 0` (`Stack_simplified.tex`, line 1705). -/
theorem extendBalanced_phi_w₀_ne (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) (t : K) (h2 : (2 : K) ≠ 0) :
    extendBalanced_phi sys cert r t (extendBalanced_w₀ K sys.b sys.k) ≠ 0 := by
  rw [extendBalanced_phi_w₀]; exact h2

section GmatBlocks
variable (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
  (r : Fin sys.k → K) (t : K)

@[simp] theorem extendBalanced_Gmat_old_old (i j : Fin sys.k) :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVOld sys.k i) (extVOld sys.k j) = sys.Gmat cert.φ i j :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVOld sys.k i) (extVOld sys.k j)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_old_old sys cert i j)).trans
      ((extendBalanced_phi_extWLiftOld sys cert r t _).trans
        (BalancedMatrixSystem.Gmat_apply sys cert.φ i j).symm))

@[simp] theorem extendBalanced_Gmat_old_p (i : Fin sys.k) :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVOld sys.k i) (extVP sys.k) = t * (sys.Gmat cert.φ *ᵥ r) i :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVOld sys.k i) (extVP sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_old_p sys cert i)).trans
      (extendBalanced_phi_single_pv sys cert r t i))

@[simp] theorem extendBalanced_Gmat_p_old (j : Fin sys.k) :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVP sys.k) (extVOld sys.k j) = t * (sys.Gmat cert.φ *ᵥ r) j :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVP sys.k) (extVOld sys.k j)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_p_old sys cert j)).trans
      (extendBalanced_phi_single_pv sys cert r t j))

@[simp] theorem extendBalanced_Gmat_old_q (i : Fin sys.k) :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVOld sys.k i) (extVQ sys.k) = 0 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVOld sys.k i) (extVQ sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_old_q sys cert i)).trans
      (extendBalanced_phi_single_qv sys cert r t i))

@[simp] theorem extendBalanced_Gmat_q_old (j : Fin sys.k) :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVQ sys.k) (extVOld sys.k j) = 0 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVQ sys.k) (extVOld sys.k j)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_q_old sys cert j)).trans
      (extendBalanced_phi_single_qv sys cert r t j))

@[simp] theorem extendBalanced_Gmat_p_p :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVP sys.k) (extVP sys.k) = 1 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVP sys.k) (extVP sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_p_p sys cert)).trans
      (extendBalanced_phi_single_p2 sys cert r t))

@[simp] theorem extendBalanced_Gmat_p_q :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVP sys.k) (extVQ sys.k) = 0 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVP sys.k) (extVQ sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_p_q sys cert)).trans
      (extendBalanced_phi sys cert r t).map_zero)

@[simp] theorem extendBalanced_Gmat_q_p :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVQ sys.k) (extVP sys.k) = 0 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVQ sys.k) (extVP sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_q_p sys cert)).trans
      (extendBalanced_phi sys cert r t).map_zero)

@[simp] theorem extendBalanced_Gmat_q_q :
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
      (extVQ sys.k) (extVQ sys.k) = 1 :=
  (BalancedMatrixSystem.Gmat_apply (extendBalancedSystem sys cert)
    (extendBalanced_phi sys cert r t) (extVQ sys.k) (extVQ sys.k)).trans
    ((congrArg (extendBalanced_phi sys cert r t)
      (extendBalancedSystem_A_mulVec_q_q sys cert)).trans
      (extendBalanced_phi_single_q2 sys cert r t))

end GmatBlocks

private def extendBalanced_GmatCols (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    Matrix (Fin sys.k) (Fin 2) K :=
  Matrix.of fun i j ↦ if j = 0 then t * (sys.Gmat cert.φ *ᵥ r) i else 0

private def extendBalanced_GmatRows (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    Matrix (Fin 2) (Fin sys.k) K :=
  Matrix.of fun i j ↦ if i = 0 then t * (sys.Gmat cert.φ *ᵥ r) j else 0

private lemma extendBalanced_Gmat_eq_fromBlocks (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
      (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (sys.Gmat cert.φ) (extendBalanced_GmatCols sys cert r t)
          (extendBalanced_GmatRows sys cert r t) (1 : Matrix (Fin 2) (Fin 2) K)) := by
  refine Matrix.ext (extV_cases (fun a ↦ extV_cases (fun b ↦ ?_) ?_ ?_)
    (extV_cases (fun b ↦ ?_) ?_ ?_) (extV_cases (fun b ↦ ?_) ?_ ?_))
  · rw [extendBalanced_Gmat_old_old, ← finSumFinEquiv_inl _ a, ← finSumFinEquiv_inl _ b,
      reindex_fromBlocks_apply]; simp
  · rw [extendBalanced_Gmat_old_p, ← finSumFinEquiv_inl _ a, ← finSumFinEquiv_inr0,
      reindex_fromBlocks_apply]; simp [extendBalanced_GmatCols]
  · rw [extendBalanced_Gmat_old_q, ← finSumFinEquiv_inl _ a, ← finSumFinEquiv_inr1,
      reindex_fromBlocks_apply]; simp [extendBalanced_GmatCols]
  · rw [extendBalanced_Gmat_p_old, ← finSumFinEquiv_inr0, ← finSumFinEquiv_inl _ b,
      reindex_fromBlocks_apply]; simp [extendBalanced_GmatRows]
  · rw [extendBalanced_Gmat_p_p, ← finSumFinEquiv_inr0, reindex_fromBlocks_apply]; simp
  · rw [extendBalanced_Gmat_p_q, ← finSumFinEquiv_inr0, ← finSumFinEquiv_inr1,
      reindex_fromBlocks_apply]; simp
  · rw [extendBalanced_Gmat_q_old, ← finSumFinEquiv_inr1, ← finSumFinEquiv_inl _ b,
      reindex_fromBlocks_apply]; simp [extendBalanced_GmatRows]
  · rw [extendBalanced_Gmat_q_p, ← finSumFinEquiv_inr1, ← finSumFinEquiv_inr0,
      reindex_fromBlocks_apply]; simp
  · rw [extendBalanced_Gmat_q_q, ← finSumFinEquiv_inr1, reindex_fromBlocks_apply]; simp

/-- The Gram matrix `G_t` lifted to a polynomial matrix over `K[X]` (`\eqref{Gplus}`). -/
noncomputable def extendBalanced_GmatPoly (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) :
    Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K[X] :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((sys.Gmat cert.φ).map Polynomial.C)
      (Matrix.of fun i j ↦ if j = 0 then Polynomial.X * Polynomial.C ((sys.Gmat cert.φ *ᵥ r) i)
        else 0)
      (Matrix.of fun i j ↦ if i = 0 then Polynomial.X * Polynomial.C ((sys.Gmat cert.φ *ᵥ r) j)
        else 0)
      (1 : Matrix (Fin 2) (Fin 2) K[X]))

/-- Evaluating `extendBalanced_GmatPoly` at `t : K` recovers `G_t`. -/
theorem extendBalanced_GmatPoly_eval (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) (t : K) :
    (extendBalanced_GmatPoly sys cert r).map (Polynomial.eval t) =
      (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t) := by
  change _ = show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
  rw [extendBalanced_Gmat_eq_fromBlocks]
  ext a b
  simp only [extendBalanced_GmatPoly, Matrix.map_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm a with i | i <;> rcases h' : finSumFinEquiv.symm b with j | j
  · simp
  · fin_cases j
    · simp [extendBalanced_GmatCols]; ring
    · simp [extendBalanced_GmatCols]
  · fin_cases i
    · simp [extendBalanced_GmatRows]; ring
    · simp [extendBalanced_GmatRows]
  · fin_cases i <;> fin_cases j <;> simp

/-- Determinant formula `\det G_t = \det G \cdot (1 - t^2 G(r, r))` (`\eqref{Gplus}`, line
1703). -/
theorem extendBalanced_Gmat_det (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) (t : K) :
    ((extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)).det =
      (sys.Gmat cert.φ).det * (1 - t ^ 2 * (r ⬝ᵥ (sys.Gmat cert.φ *ᵥ r))) := by
  let G := sys.Gmat cert.φ
  have : Invertible G.det := cert.G_nondeg.invertible
  let : Invertible G := Matrix.invertibleOfDetInvertible G
  change (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)).det = _
  rw [extendBalanced_Gmat_eq_fromBlocks, Matrix.det_reindex_self, Matrix.det_fromBlocks₁₁]
  congr 1
  have hGB : ⅟G * extendBalanced_GmatCols sys cert r t =
      Matrix.of fun i j ↦ if j = 0 then t * r i else 0 := by
    ext i j
    fin_cases j
    · simp only [Matrix.mul_apply, extendBalanced_GmatCols, Matrix.of_apply]
      have hmul : ∑ m : Fin sys.k, (⅟G) i m * (t * (G *ᵥ r) m) =
          t * ((⅟G *ᵥ (G *ᵥ r)) i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      change (∑ m : Fin sys.k, (⅟G) i m * (t * (G *ᵥ r) m)) = t * r i
      rw [hmul, Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
    · simp [Matrix.mul_apply, extendBalanced_GmatCols]
  have hschur : (1 : Matrix (Fin 2) (Fin 2) K) -
      extendBalanced_GmatRows sys cert r t * (⅟G * extendBalanced_GmatCols sys cert r t) =
      !![1 - t ^ 2 * (r ⬝ᵥ (G *ᵥ r)), 0; 0, 1] := by
    rw [hGB]
    ext a b
    fin_cases a <;> fin_cases b
    · simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply,
        extendBalanced_GmatRows, Matrix.of_apply]
      have hdot : ∑ m : Fin sys.k, t * (G *ᵥ r) m * (t * r m) =
          t ^ 2 * (r ⬝ᵥ (G *ᵥ r)) := by
        simp only [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      change (1 - ∑ m : Fin sys.k, t * (G *ᵥ r) m * (t * r m)) = _
      rw [hdot]; rfl
    · simp [Matrix.sub_apply, Matrix.mul_apply, extendBalanced_GmatRows]
    · simp [Matrix.sub_apply, Matrix.mul_apply, extendBalanced_GmatRows]
    · simp [Matrix.sub_apply, Matrix.mul_apply, extendBalanced_GmatRows]
  rw [Matrix.mul_assoc, hschur]
  simp [Matrix.det_fin_two, G]

/-- At `t = 0`, the determinant polynomial of `G_t` evaluates to `\det G ≠ 0`. -/
theorem extendBalanced_GmatPoly_det_eval_zero (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K) :
    (extendBalanced_GmatPoly sys cert r).det.eval 0 = (sys.Gmat cert.φ).det := by
  change (Polynomial.evalRingHom (0 : K)) (extendBalanced_GmatPoly sys cert r).det = _
  rw [RingHom.map_det]
  have hmap : (Polynomial.evalRingHom (0 : K)).mapMatrix (extendBalanced_GmatPoly sys cert r) =
      (extendBalanced_GmatPoly sys cert r).map (Polynomial.eval 0) := rfl
  rw [hmap, extendBalanced_GmatPoly_eval]
  have hdet := extendBalanced_Gmat_det sys cert r 0
  change (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r 0)).det = _ at hdet
  rw [hdet]
  ring

end DeformedForm

section Persistence

variable {K : Type*} [Field K]

/-! ### 3. Persistence of Transversality -/

private noncomputable def quoMap (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    LinearMap.ker cert.φ →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K ⧸ sys.SGsub cert.φ :=
  (sys.SGsub cert.φ).mkQ.comp ((sys.Tmap cert.w₀).comp (LinearMap.ker cert.φ).subtype)

private lemma quoMap_injective (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    Function.Injective (quoMap sys cert) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hmemSG : sys.Tmap cert.w₀ w.1 ∈ sys.SGsub cert.φ :=
    (Submodule.Quotient.mk_eq_zero _).mp hw
  have hmemE : sys.Tmap cert.w₀ w.1 ∈ sys.Esub cert.w₀ :=
    (BalancedMatrixSystem.mem_Esub_iff _ _ _).mpr ⟨w.1,
      (BalancedMatrixSystem.Tmap_apply _ _ _).symm⟩
  obtain ⟨c, hc⟩ := cert.trans (sys.Tmap cert.w₀ w.1) hmemE hmemSG
  have hcT : sys.Tmap cert.w₀ w.1 = sys.Tmap cert.w₀ (c • cert.w₀) := by
    rw [hc, map_smul, BalancedMatrixSystem.Tmap_apply, Matrix.nonsing_inv_mul _ cert.M_inv]
  have hwC : sys.Cmat w.1 = sys.Cmat (c • cert.w₀) := by
    have h1 := congrArg (sys.Cmat cert.w₀ * ·) hcT
    simp only [BalancedMatrixSystem.Tmap_apply, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ cert.M_inv, Matrix.one_mul] at h1
    exact h1
  have hwc := cert.C_inj hwC
  have hphi : (0 : K) = c * cert.φ cert.w₀ := by
    have hwker := w.2
    rw [LinearMap.mem_ker] at hwker
    rw [← hwker, hwc, map_smul, smul_eq_mul]
  have hc0 : c = 0 := (mul_eq_zero.mp hphi.symm).resolve_right cert.φ_w₀_ne
  ext i
  simp [hwc, hc0]

private lemma quoMap_surjective (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    Function.Surjective (quoMap sys cert) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H X =>
    have htop : X ∈ sys.Esub cert.w₀ ⊔ sys.SGsub cert.φ := by
      rw [cert.Esub_sup_SGsub_eq_top]; trivial
    obtain ⟨T, hT, S, hS, hX⟩ := Submodule.mem_sup.mp htop
    obtain ⟨u, hu⟩ := (BalancedMatrixSystem.mem_Esub_iff _ _ _).mp hT
    rw [← BalancedMatrixSystem.Tmap_apply] at hu
    subst hu
    let c : K := cert.φ u / cert.φ cert.w₀
    let w : Fin sys.b → K := u - c • cert.w₀
    have hwker : w ∈ LinearMap.ker cert.φ := by
      rw [LinearMap.mem_ker]
      simp [w, c, map_sub, map_smul, div_mul_cancel₀ _ cert.φ_w₀_ne]
    refine ⟨⟨w, hwker⟩, ?_⟩
    rw [quoMap, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.eq, ← hX]
    have hdiff : sys.Tmap cert.w₀ w - (sys.Tmap cert.w₀ u + S) = -(c • 1 + S) := by
      simp only [w, map_sub, map_smul, BalancedMatrixSystem.Tmap_apply,
        Matrix.nonsing_inv_mul _ cert.M_inv]
      abel
    rw [hdiff]
    exact (sys.SGsub cert.φ).neg_mem
      ((sys.SGsub cert.φ).add_mem ((sys.SGsub cert.φ).smul_mem c (sys.one_mem_SGsub cert.φ)) hS)

private noncomputable def quoEquiv (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    LinearMap.ker cert.φ ≃ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K ⧸ sys.SGsub cert.φ :=
  LinearEquiv.ofBijective (quoMap sys cert) ⟨quoMap_injective sys cert, quoMap_surjective sys cert⟩

private def R_map (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) : (Fin sys.k → K) →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K where
  toFun b := Matrix.of fun i j ↦ r i * (sys.Gmat cert.φ *ᵥ b) j
  map_add' b₁ b₂ := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mulVec_add, Pi.add_apply]; ring
  map_smul' c b := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private noncomputable def L_map (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) : (Fin sys.k → K) →ₗ[K] LinearMap.ker cert.φ :=
  (quoEquiv sys cert).symm.toLinearMap.comp
    ((-2 : K) • ((sys.SGsub cert.φ).mkQ.comp (R_map sys cert r)))

private lemma L_map_spec (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r b : Fin sys.k → K) :
    sys.Tmap cert.w₀ (L_map sys cert r b : Fin sys.b → K) + (2 : K) • R_map sys cert r b ∈
      sys.SGsub cert.φ := by
  have hq : quoMap sys cert (L_map sys cert r b) =
      (-2 : K) • (sys.SGsub cert.φ).mkQ (R_map sys cert r b) :=
    (quoEquiv sys cert).apply_symm_apply _
  change (sys.SGsub cert.φ).mkQ (sys.Tmap cert.w₀ (L_map sys cert r b : Fin sys.b → K)) =
    (sys.SGsub cert.φ).mkQ ((-2 : K) • R_map sys cert r b) at hq
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
  simpa [sub_eq_add_neg, neg_smul] using hq

private noncomputable def Tadj (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    (Fin sys.b → K) →ₗ[K] Matrix (Fin sys.k) (Fin sys.k) K where
  toFun w := (sys.Gmat cert.φ)⁻¹ * (sys.Tmap cert.w₀ w)ᵀ * sys.Gmat cert.φ
  map_add' u v := by
    simp only [map_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c u := by
    simp only [map_smul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private lemma Gmat_mulVec_Tadj (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (w : Fin sys.b → K) (v : Fin sys.k → K) :
    sys.Gmat cert.φ *ᵥ (Tadj sys cert w *ᵥ v) =
      (sys.Tmap cert.w₀ w)ᵀ *ᵥ (sys.Gmat cert.φ *ᵥ v) := by
  simp only [Tadj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ cert.G_nondeg,
    Matrix.one_mul]

private noncomputable def K_op (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)
    (r : Fin sys.k → K) : (Fin sys.k → K) →ₗ[K] (Fin sys.k → K) where
  toFun b := ((2 : K) / 3) •
    (((r ⬝ᵥ (sys.Gmat cert.φ *ᵥ (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r))) /
      (r ⬝ᵥ (sys.Gmat cert.φ *ᵥ r))) • r -
      (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r))
  map_add' b₁ b₂ := by
    ext i
    simp only [map_add, Submodule.coe_add, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    ring
  map_smul' c b := by
    ext i
    simp only [map_smul, Submodule.coe_smul_of_tower, Matrix.smul_mulVec, Matrix.mulVec_smul,
      dotProduct_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

section TmapBlockEntries
variable (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys)

private lemma Tmap_ext_apply (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (u v : Fin (sys.k + 2)) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ u v =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((2 : K)⁻¹ • (sys.Cmat cert.w₀)⁻¹) 0 0
          (1 : Matrix (Fin 2) (Fin 2) K)) *
        (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
          (extendBalancedSystem sys cert).Cmat ξ)) u v := by
  let Mplus : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K :=
    (extendBalancedSystem sys cert).Cmat (extendBalanced_w₀ K sys.b sys.k)
  let Cxi : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K :=
    (extendBalancedSystem sys cert).Cmat ξ
  have hT : (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ =
      Mplus⁻¹ * Cxi := BalancedMatrixSystem.Tmap_apply _ _ _
  rw [hT, extendBalanced_M_inv_eq sys cert h2]

private lemma Tmap_ext_old_col (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (r : Fin sys.k) (v : Fin (sys.k + 2)) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVOld sys.k r) v =
      ∑ i : Fin sys.k, (2 : K)⁻¹ * (sys.Cmat cert.w₀)⁻¹ r i *
        (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k i) v := by
  let invB := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((2 : K)⁻¹ • (sys.Cmat cert.w₀)⁻¹) 0 0
      (1 : Matrix (Fin 2) (Fin 2) K))
  have hp0 : invB (extVOld sys.k r) (extVP sys.k) = 0 := by
    rw [← finSumFinEquiv_inl sys.k r, ← finSumFinEquiv_inr0 sys.k]
    dsimp only [invB]
    rw [reindex_fromBlocks_apply]
    simp
  have hq0 : invB (extVOld sys.k r) (extVQ sys.k) = 0 := by
    rw [← finSumFinEquiv_inl sys.k r, ← finSumFinEquiv_inr1 sys.k]
    dsimp only [invB]
    rw [reindex_fromBlocks_apply]
    simp
  rw [Tmap_ext_apply sys cert h2, Matrix.mul_apply, sum_extV]
  change (∑ x : Fin sys.k, invB (extVOld sys.k r) (extVOld sys.k x) *
      (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k x) v) +
      invB (extVOld sys.k r) (extVP sys.k) *
        (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) v +
      invB (extVOld sys.k r) (extVQ sys.k) *
        (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) v = _
  rw [hp0, hq0, zero_mul, zero_mul, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcell : invB (extVOld sys.k r) (extVOld sys.k i) =
      (2 : K)⁻¹ * (sys.Cmat cert.w₀)⁻¹ r i := by
    rw [← finSumFinEquiv_inl sys.k r, ← finSumFinEquiv_inl sys.k i]
    dsimp only [invB]
    rw [reindex_fromBlocks_apply]
    simp
  rw [hcell]

private lemma Tmap_ext_old_col_mulVec (h2 : (2 : K) ≠ 0)
    (ξ : Fin (sys.b + 2 * sys.k + 2) → K) (r : Fin sys.k) (v : Fin (sys.k + 2))
    (vec : Fin sys.k → K)
    (hC : ∀ i : Fin sys.k, (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k i) v =
      (sys.Cmat cert.w₀ *ᵥ vec) i) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVOld sys.k r) v = (2 : K)⁻¹ * vec r := by
  rw [Tmap_ext_old_col sys cert h2]
  simp_rw [hC]
  have hmul : ∑ i : Fin sys.k, (2 : K)⁻¹ * (sys.Cmat cert.w₀)⁻¹ r i *
      (sys.Cmat cert.w₀ *ᵥ vec) i =
      (2 : K)⁻¹ * (((sys.Cmat cert.w₀)⁻¹ *ᵥ (sys.Cmat cert.w₀ *ᵥ vec)) r) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ cert.M_inv, Matrix.one_mulVec]

private lemma Tmap_ext_inr_row (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (j : Fin 2) (v : Fin (sys.k + 2)) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (finSumFinEquiv (Sum.inr j)) v =
      (extendBalancedSystem sys cert).Cmat ξ (finSumFinEquiv (Sum.inr j)) v := by
  rw [Tmap_ext_apply sys cert h2, Matrix.mul_apply, sum_extV]
  have hold : ∑ i : Fin sys.k, (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((2 : K)⁻¹ • (sys.Cmat cert.w₀)⁻¹) 0 0
        (1 : Matrix (Fin 2) (Fin 2) K)))
      (finSumFinEquiv (Sum.inr j)) (extVOld sys.k i) *
      (extendBalancedSystem sys cert).Cmat ξ (extVOld sys.k i) v = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [← finSumFinEquiv_inl sys.k i, reindex_fromBlocks_apply]; simp
  rw [hold, zero_add, ← finSumFinEquiv_inr0 sys.k, ← finSumFinEquiv_inr1 sys.k,
    reindex_fromBlocks_apply, reindex_fromBlocks_apply]
  fin_cases j <;> simp

private lemma Tmap_ext_old_old (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (r c : Fin sys.k) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVOld sys.k r) (extVOld sys.k c) =
      (2 : K)⁻¹ * sys.Tmap cert.w₀ (fun i ↦ ξ (extWOld sys.b sys.k i)) r c +
        (2 : K)⁻¹ * (ξ (extWP2 sys.b sys.k) + ξ (extWQ2 sys.b sys.k)) *
          (1 : Matrix (Fin sys.k) (Fin sys.k) K) r c := by
  rw [Tmap_ext_old_col sys cert h2]
  simp_rw [extendBalancedSystem_Cmat_old_old sys cert ξ _ c, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin sys.k, (2 : K)⁻¹ * (sys.Cmat cert.w₀)⁻¹ r i *
      sys.Cmat (fun j ↦ ξ (extWOld sys.b sys.k j)) i c =
      (2 : K)⁻¹ * sys.Tmap cert.w₀ (fun j ↦ ξ (extWOld sys.b sys.k j)) r c := by
    rw [BalancedMatrixSystem.Tmap_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2' : ∑ i : Fin sys.k, (2 : K)⁻¹ * (sys.Cmat cert.w₀)⁻¹ r i *
      ((ξ (extWP2 sys.b sys.k) + ξ (extWQ2 sys.b sys.k)) * sys.Cmat cert.w₀ i c) =
      (2 : K)⁻¹ * (ξ (extWP2 sys.b sys.k) + ξ (extWQ2 sys.b sys.k)) *
        (1 : Matrix (Fin sys.k) (Fin sys.k) K) r c := by
    have hid := congrFun (congrFun (Matrix.nonsing_inv_mul _ cert.M_inv) r) c
    rw [Matrix.mul_apply] at hid
    rw [← hid, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2']; ring

private lemma Tmap_ext_old_p (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (r : Fin sys.k) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVOld sys.k r) (extVP sys.k) = (2 : K)⁻¹ * ξ (extWPV sys.b sys.k r) :=
  Tmap_ext_old_col_mulVec sys cert h2 ξ r (extVP sys.k) _
    (extendBalancedSystem_Cmat_old_p sys cert ξ)

private lemma Tmap_ext_old_q (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (r : Fin sys.k) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVOld sys.k r) (extVQ sys.k) = (2 : K)⁻¹ * ξ (extWQV sys.b sys.k r) :=
  Tmap_ext_old_col_mulVec sys cert h2 ξ r (extVQ sys.k) _
    (extendBalancedSystem_Cmat_old_q sys cert ξ)

private lemma Tmap_ext_p_row (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (v : Fin (sys.k + 2)) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVP sys.k) v = (extendBalancedSystem sys cert).Cmat ξ (extVP sys.k) v := by
  rw [← finSumFinEquiv_inr0 sys.k]
  exact Tmap_ext_inr_row sys cert h2 ξ 0 v

private lemma Tmap_ext_q_row (h2 : (2 : K) ≠ 0) (ξ : Fin (sys.b + 2 * sys.k + 2) → K)
    (v : Fin (sys.k + 2)) :
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
      (extVQ sys.k) v = (extendBalancedSystem sys cert).Cmat ξ (extVQ sys.k) v := by
  rw [← finSumFinEquiv_inr1 sys.k]
  exact Tmap_ext_inr_row sys cert h2 ξ 1 v

end TmapBlockEntries

private lemma dotProduct_Gmat_comm (sys : BalancedMatrixSystem K) (φ : (Fin sys.b → K) →ₗ[K] K)
    (r b : Fin sys.k → K) : r ⬝ᵥ (sys.Gmat φ *ᵥ b) = (sys.Gmat φ *ᵥ r) ⬝ᵥ b := by
  simp only [dotProduct, Matrix.mulVec]
  have h1 : ∀ i : Fin sys.k, r i * ∑ j, sys.Gmat φ i j * b j =
      ∑ j, r i * (sys.Gmat φ i j * b j) := fun i ↦ Finset.mul_sum _ _ _
  have h2 : ∀ j : Fin sys.k, (∑ i, sys.Gmat φ j i * r i) * b j =
      ∑ i, sys.Gmat φ j i * r i * b j := fun j ↦ Finset.sum_mul _ _ _
  simp_rw [h1, h2]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [sys.Gmat_symm φ i j]; ring

private lemma trans_of_nonzero_dets [CharZero K] (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) (r : Fin sys.k → K)
    (hr : r ⬝ᵥ (sys.Gmat cert.φ *ᵥ r) ≠ 0) (t : K) (ht : t ≠ 0)
    (hKdet : IsUnit (1 - t ^ 2 • LinearMap.toMatrix' (K_op sys cert r)).det) :
    ∀ T, T ∈ (extendBalancedSystem sys cert).Esub (extendBalanced_w₀ K sys.b sys.k) →
      T ∈ (extendBalancedSystem sys cert).SGsub (extendBalanced_phi sys cert r t) →
      ∃ c : K, T = c • (1 : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  intro T hE hS
  obtain ⟨ξ', hTξ⟩ := (BalancedMatrixSystem.mem_Esub_iff _ _ _).mp hE
  let ξ : Fin (sys.b + 2 * sys.k + 2) → K := ξ'
  have hTξ' : (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ = T :=
    (BalancedMatrixSystem.Tmap_apply _ _ _).trans hTξ
  subst hTξ'
  obtain ⟨ψ', hψ'⟩ := (BalancedMatrixSystem.mem_SGsub_iff _ _ _).mp hS
  let ψ : (Fin (sys.b + 2 * sys.k + 2) → K) →ₗ[K] K := ψ'
  let Gmat_ext : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K :=
    (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)
  let G := sys.Gmat cert.φ
  let That : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K :=
    (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k) ξ
  let w : Fin sys.b → K := fun i ↦ ξ (extWOld sys.b sys.k i)
  let a : Fin sys.k → K := fun i ↦ ξ (extWPV sys.b sys.k i)
  let b : Fin sys.k → K := fun i ↦ ξ (extWQV sys.b sys.k i)
  let cξ : K := ξ (extWP2 sys.b sys.k)
  let dξ : K := ξ (extWQ2 sys.b sys.k)
  have hGtT : ∀ u v : Fin (sys.k + 2),
      (Gmat_ext * That) u v = ψ ((extendBalancedSystem sys cert).A u *ᵥ Pi.single v 1) := hψ'
  -- (q, p) and (p, q) entries give φ(w) = 0 and G(r, b) = 0
  have hphi_w : cert.φ w = 0 := by
    have hqp : (Gmat_ext * That) (extVQ sys.k) (extVP sys.k) = 0 :=
      (hGtT (extVQ sys.k) (extVP sys.k)).trans
        ((congrArg ψ (extendBalancedSystem_A_mulVec_q_p sys cert)).trans ψ.map_zero)
    rw [Matrix.mul_apply, sum_extV] at hqp
    simpa [Gmat_ext, That, Tmap_ext_q_row sys cert h2, extendBalancedSystem_Cmat_q_p] using hqp
  have hGrb : r ⬝ᵥ (G *ᵥ b) = 0 := by
    have hpq : (Gmat_ext * That) (extVP sys.k) (extVQ sys.k) = 0 :=
      (hGtT (extVP sys.k) (extVQ sys.k)).trans
        ((congrArg ψ (extendBalancedSystem_A_mulVec_p_q sys cert)).trans ψ.map_zero)
    rw [Matrix.mul_apply, sum_extV] at hpq
    have hphi_w' : cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i)) = 0 := hphi_w
    have hsum : ∑ i : Fin sys.k, t * (G *ᵥ r) i * ((2 : K)⁻¹ * b i) = 0 := by
      simpa [Gmat_ext, That, Tmap_ext_old_q sys cert h2, Tmap_ext_p_row sys cert h2,
        extendBalancedSystem_Cmat_p_q, hphi_w'] using hpq
    have hmul : t * (2 : K)⁻¹ * (r ⬝ᵥ (G *ᵥ b)) = 0 := by
      rw [dotProduct_Gmat_comm sys cert.φ r b, dotProduct, Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ht (inv_ne_zero h2))
  -- (x, q) vs (q, x) symmetry gives a = (2 : K)⁻¹ • b
  have ha_eq : a = (2 : K)⁻¹ • b := by
    have hphi_w' : cert.φ (fun i ↦ ξ (extWOld sys.b sys.k i)) = 0 := hphi_w
    have hGa : G *ᵥ a = G *ᵥ ((2 : K)⁻¹ • b) := funext fun x ↦ by
      have heq : (Gmat_ext * That) (extVOld sys.k x) (extVQ sys.k) =
          (Gmat_ext * That) (extVQ sys.k) (extVOld sys.k x) :=
        (hGtT (extVOld sys.k x) (extVQ sys.k)).trans
          ((congrArg ψ ((extendBalancedSystem_A_mulVec_old_q sys cert x).trans
            (extendBalancedSystem_A_mulVec_q_old sys cert x).symm)).trans
            (hGtT (extVQ sys.k) (extVOld sys.k x)).symm)
      rw [Matrix.mul_apply, sum_extV, Matrix.mul_apply, sum_extV] at heq
      simp only [Gmat_ext, That, extendBalanced_Gmat_old_old, extendBalanced_Gmat_old_p,
        extendBalanced_Gmat_old_q, extendBalanced_Gmat_q_old, extendBalanced_Gmat_q_p,
        extendBalanced_Gmat_q_q, Tmap_ext_old_q sys cert h2, Tmap_ext_p_row sys cert h2,
        Tmap_ext_q_row sys cert h2, extendBalancedSystem_Cmat_p_q,
        extendBalancedSystem_Cmat_q_old, hphi_w', mul_zero, zero_mul, Finset.sum_const_zero,
        zero_add, add_zero, one_mul] at heq
      have hL : (G *ᵥ a) x = ∑ i : Fin sys.k, G x i * ((2 : K)⁻¹ * b i) := heq.symm
      rw [hL, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have := congrArg (G⁻¹ *ᵥ ·) hGa
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G cert.G_nondeg] using this
  -- (x, y) restriction to V ⊗ V gives (2⁻¹ • T_w + t • R_b) ∈ SGsub and w = t • L(b)
  have hSG_comb : (2 : K)⁻¹ • sys.Tmap cert.w₀ w + t • R_map sys cert r b ∈ sys.SGsub cert.φ := by
    let ψ_old : (Fin sys.b → K) →ₗ[K] K := ψ.comp (extWLiftOld K sys.b sys.k)
    have hfull : (2 : K)⁻¹ • sys.Tmap cert.w₀ w + t • R_map sys cert r b +
        ((2 : K)⁻¹ * (cξ + dξ)) • (1 : Matrix (Fin sys.k) (Fin sys.k) K) ∈
        sys.SGsub cert.φ := by
      refine (BalancedMatrixSystem.mem_SGsub_iff _ _ _).mpr ⟨ψ_old, fun x y ↦ ?_⟩
      have hxy : (Gmat_ext * That) (extVOld sys.k x) (extVOld sys.k y) =
          ψ_old (sys.A x *ᵥ Pi.single y 1) :=
        (hGtT (extVOld sys.k x) (extVOld sys.k y)).trans
          (congrArg ψ (extendBalancedSystem_A_mulVec_old_old sys cert x y))
      rw [Matrix.mul_apply, sum_extV] at hxy
      simp only [Gmat_ext, That, extendBalanced_Gmat_old_old, extendBalanced_Gmat_old_p,
        extendBalanced_Gmat_old_q, zero_mul, add_zero, Tmap_ext_old_old sys cert h2,
        Tmap_ext_p_row sys cert h2, extendBalancedSystem_Cmat_p_old] at hxy
      have hG1 : ∑ m : Fin sys.k, G x m * ((2 : K)⁻¹ * (cξ + dξ) *
          (1 : Matrix (Fin sys.k) (Fin sys.k) K) m y) = (2 : K)⁻¹ * (cξ + dξ) * G x y := by
        have hid : (G * (1 : Matrix (Fin sys.k) (Fin sys.k) K)) x y = G x y := by
          rw [Matrix.mul_one]
        rw [← hid, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hGT : ∑ m : Fin sys.k, G x m * ((2 : K)⁻¹ * sys.Tmap cert.w₀ w m y) =
          (2 : K)⁻¹ * ∑ m : Fin sys.k, G x m * sys.Tmap cert.w₀ w m y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hGR : (G * R_map sys cert r b) x y = (G *ᵥ r) x * (G *ᵥ b) y := by
        simp only [Matrix.mul_apply, R_map, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        have hmul : ∀ j : Fin sys.k, G x j * (r j * (G *ᵥ b) y) =
            (G x j * r j) * (G *ᵥ b) y := fun j ↦ (mul_assoc _ _ _).symm
        dsimp only [G] at hmul ⊢
        simp_rw [hmul]
        rw [← Finset.sum_mul]; rfl
      have hsplit : ∑ m : Fin sys.k, G x m * ((2 : K)⁻¹ * sys.Tmap cert.w₀ w m y +
            (2 : K)⁻¹ * (cξ + dξ) * (1 : Matrix (Fin sys.k) (Fin sys.k) K) m y) =
          (2 : K)⁻¹ * (∑ m : Fin sys.k, G x m * sys.Tmap cert.w₀ w m y) +
            (2 : K)⁻¹ * (cξ + dξ) * G x y := by
        dsimp only [G] at hG1 hGT ⊢
        rw [← hGT, ← hG1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hxy' : (2 : K)⁻¹ * (∑ m : Fin sys.k, G x m * sys.Tmap cert.w₀ w m y) +
          (2 : K)⁻¹ * (cξ + dξ) * G x y + t * (G *ᵥ r) x * (G *ᵥ b) y =
          ψ_old (sys.A x *ᵥ Pi.single y 1) := by
        dsimp only [G, w, b, cξ, dξ] at hxy hsplit ⊢
        rwa [hsplit] at hxy
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hGR, Matrix.mul_apply, ← hxy']
      dsimp only [G]
      ring
    have hsub := (sys.SGsub cert.φ).sub_mem hfull
      ((sys.SGsub cert.φ).smul_mem ((2 : K)⁻¹ * (cξ + dξ)) (sys.one_mem_SGsub cert.φ))
    simpa [add_sub_cancel_right] using hsub
  have hw_eq : w = t • (L_map sys cert r b : Fin sys.b → K) := by
    have hcomb2 : sys.Tmap cert.w₀ w + (2 * t) • R_map sys cert r b ∈ sys.SGsub cert.φ := by
      have := (sys.SGsub cert.φ).smul_mem (2 : K) hSG_comb
      simpa [smul_add, smul_smul, mul_inv_cancel₀ h2] using this
    have hL2 := (sys.SGsub cert.φ).smul_mem t (L_map_spec sys cert r b)
    have hdiff : sys.Tmap cert.w₀ (w - t • (L_map sys cert r b : Fin sys.b → K)) ∈
        sys.SGsub cert.φ := by
      rw [map_sub, map_smul]
      have : sys.Tmap cert.w₀ w - t • sys.Tmap cert.w₀ (L_map sys cert r b : Fin sys.b → K) =
          (sys.Tmap cert.w₀ w + (2 * t) • R_map sys cert r b) -
            t • (sys.Tmap cert.w₀ (L_map sys cert r b : Fin sys.b → K) +
              (2 : K) • R_map sys cert r b) := by
        simp only [smul_add, smul_smul, mul_comm t 2]
        abel
      rw [this]
      exact (sys.SGsub cert.φ).sub_mem hcomb2 hL2
    have hker_diff : w - t • (L_map sys cert r b : Fin sys.b → K) ∈ LinearMap.ker cert.φ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hphi_w,
        LinearMap.mem_ker.mp (L_map sys cert r b).2, smul_zero, sub_zero]
    have hq0 : quoMap sys cert ⟨w - t • (L_map sys cert r b : Fin sys.b → K), hker_diff⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hdiff
    have hinj := quoMap_injective sys cert (hq0.trans (map_zero _).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val hinj)
  -- (x, p) vs (p, x) symmetry gives (3/4) • b = t • (λ • r - 2⁻¹ • T_w^* r)
  let lam : K := (cξ - dξ) / 2
  have hxp : (3 / 4 : K) • b = t • (lam • r - (2 : K)⁻¹ • (Tadj sys cert w *ᵥ r)) := by
    have hGeq : G *ᵥ ((3 / 4 : K) • b) =
        G *ᵥ (t • (lam • r - (2 : K)⁻¹ • (Tadj sys cert w *ᵥ r))) := funext fun x ↦ by
      have heq : (Gmat_ext * That) (extVOld sys.k x) (extVP sys.k) =
          (Gmat_ext * That) (extVP sys.k) (extVOld sys.k x) :=
        (hGtT (extVOld sys.k x) (extVP sys.k)).trans
          ((congrArg ψ ((extendBalancedSystem_A_mulVec_old_p sys cert x).trans
            (extendBalancedSystem_A_mulVec_p_old sys cert x).symm)).trans
            (hGtT (extVP sys.k) (extVOld sys.k x)).symm)
      rw [Matrix.mul_apply, sum_extV, Matrix.mul_apply, sum_extV] at heq
      simp only [Gmat_ext, That, extendBalanced_Gmat_old_old, extendBalanced_Gmat_old_p,
        extendBalanced_Gmat_old_q, extendBalanced_Gmat_p_old, extendBalanced_Gmat_p_p,
        extendBalanced_Gmat_p_q, Tmap_ext_old_p sys cert h2, Tmap_ext_p_row sys cert h2,
        Tmap_ext_q_row sys cert h2, extendBalancedSystem_Cmat_p_p,
        extendBalancedSystem_Cmat_q_p, extendBalancedSystem_Cmat_p_old,
        Tmap_ext_old_old sys cert h2, zero_mul, add_zero, one_mul] at heq
      have hGa_b : ∑ m : Fin sys.k, G x m * ((2 : K)⁻¹ * a m) = (4 : K)⁻¹ * (G *ᵥ b) x := by
        simp only [ha_eq, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h4 : (2 : K)⁻¹ * (2 : K)⁻¹ = (4 : K)⁻¹ := by norm_num
        calc G x m * ((2 : K)⁻¹ * ((2 : K)⁻¹ * b m))
            = (G x m * b m) * ((2 : K)⁻¹ * (2 : K)⁻¹) := by ring
          _ = (4 : K)⁻¹ * (G x m * b m) := by rw [h4]; ring
      have hTadj_x : (G *ᵥ (Tadj sys cert w *ᵥ r)) x =
          ∑ m : Fin sys.k, (G *ᵥ r) m * sys.Tmap cert.w₀ w m x := by
        rw [Gmat_mulVec_Tadj]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hsum_xp : ∑ m : Fin sys.k, t * (G *ᵥ r) m * ((2 : K)⁻¹ * sys.Tmap cert.w₀ w m x +
            (2 : K)⁻¹ * (cξ + dξ) * (1 : Matrix (Fin sys.k) (Fin sys.k) K) m x) =
          t * (2 : K)⁻¹ * (G *ᵥ (Tadj sys cert w *ᵥ r)) x +
            t * (2 : K)⁻¹ * (cξ + dξ) * (G *ᵥ r) x := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [hTadj_x, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        · simp [Matrix.one_apply, mul_ite]; ring
      rw [hGa_b, hsum_xp] at heq
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination heq.symm
    have := congrArg (G⁻¹ *ᵥ ·) hGeq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G cert.G_nondeg] using this
  -- Solve for λ and deduce (I - t^2 K_op) b = 0
  have hTw_adj :
      Tadj sys cert w *ᵥ r = t • (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r) := by
    rw [hw_eq, map_smul, Matrix.smul_mulVec]
  have hlam : lam =
      (t / (2 * (r ⬝ᵥ (G *ᵥ r)))) *
        (r ⬝ᵥ (G *ᵥ (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r))) := by
    have hdot := congrArg (fun v ↦ r ⬝ᵥ (G *ᵥ v)) hxp
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, dotProduct_smul, dotProduct_sub,
      smul_eq_mul, hGrb, mul_zero, hTw_adj] at hdot
    have h0 : t * (lam * (r ⬝ᵥ (G *ᵥ r)) -
        (t / 2) * (r ⬝ᵥ (G *ᵥ (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r)))) = 0 := by
      linear_combination -hdot
    have h0' : lam * (r ⬝ᵥ (G *ᵥ r)) =
        (t / 2) * (r ⬝ᵥ (G *ᵥ (Tadj sys cert (L_map sys cert r b : Fin sys.b → K) *ᵥ r))) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ht)
    rw [← mul_div_cancel_right₀ lam hr, h0']
    dsimp only [G]
    field_simp
  have hb_eq : (1 - t ^ 2 • LinearMap.toMatrix' (K_op sys cert r)) *ᵥ b = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec,
      sub_eq_zero]
    ext i
    have hi := congrFun hxp i
    rw [hTw_adj, hlam] at hi
    simp only [K_op, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      at hi ⊢
    linear_combination (4 / 3 : K) * hi
  have hb0 : b = 0 := by
    have := congrArg ((1 - t ^ 2 • LinearMap.toMatrix' (K_op sys cert r))⁻¹ *ᵥ ·) hb_eq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKdet] using this
  have ha0 : a = 0 := by simp [ha_eq, hb0]
  have hw0 : w = 0 := by simp [hw_eq, hb0]
  have hlam0 : lam = 0 := by
    have htr : t • (lam • r) = 0 := by
      have h0 : Tadj sys cert w = 0 := by rw [hw0, map_zero]
      simpa [hb0, h0] using hxp.symm
    have hlr : lam • r = 0 := by
      ext i
      have hi := congrFun htr i
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      exact (mul_eq_zero.mp hi).resolve_left ht
    have hrne : r ≠ 0 := fun hr0 ↦ by simp [hr0] at hr
    by_contra hne
    apply hrne
    ext i
    have hi := congrFun hlr i
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hne
  have hcd : cξ = dξ := by
    have : (cξ - dξ) / 2 = 0 := hlam0
    linear_combination 2 * this
  have hξ_eq : ξ = cξ • extendBalanced_w₀ K sys.b sys.k := by
    ext u
    refine extW_cases (P := fun x ↦ ξ x = (cξ • extendBalanced_w₀ K sys.b sys.k) x)
      (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) ?_ ?_ u
    · change w i = _; simp [hw0]
    · change a i = _; simp [ha0]
    · change b i = _; simp [hb0]
    · change cξ = _; simp
    · change dξ = _; simp [hcd]
  have h1 : (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k)
      (extendBalanced_w₀ K sys.b sys.k) = (1 : Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K) :=
    (BalancedMatrixSystem.Tmap_apply _ _ _).trans
      (Matrix.nonsing_inv_mul _ (extendBalanced_M_inv sys cert h2))
  have hsmul : (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k)
      (cξ • extendBalanced_w₀ K sys.b sys.k) =
      cξ • (extendBalancedSystem sys cert).Tmap (extendBalanced_w₀ K sys.b sys.k)
        (extendBalanced_w₀ K sys.b sys.k) := map_smul _ cξ _
  refine ⟨cξ, ?_⟩
  change That = cξ • 1
  dsimp only [That]
  rw [hξ_eq, hsmul, h1]
  rfl

/-- Given `r` with `G(r, r) ≠ 0`, construct a concrete parameter `t : { t : K // t ≠ 0 }`
such that `(w₀^+, \Phi_t)` is a `TransverseCertificate` for `extendBalancedSystem sys cert`. -/
theorem exists_transverseCertificate_extendBalancedSystem_of_quadForm [CharZero K]
    (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) (r : Fin sys.k → K)
    (hr : r ⬝ᵥ (sys.Gmat cert.φ *ᵥ r) ≠ 0) :
    ∃ t : { t : K // t ≠ 0 },
      ∃ cert' : TransverseCertificate (extendBalancedSystem sys cert),
        cert'.w₀ = extendBalanced_w₀ K sys.b sys.k ∧
        cert'.φ = extendBalanced_phi sys cert r t.1 := by
  classical
  let pG : K[X] := (extendBalanced_GmatPoly sys cert r).det
  let MK : Matrix (Fin sys.k) (Fin sys.k) K[X] :=
    (1 : Matrix (Fin sys.k) (Fin sys.k) K[X]) -
      (Polynomial.X : K[X]) ^ 2 • (LinearMap.toMatrix' (K_op sys cert r)).map Polynomial.C
  let pK : K[X] := MK.det
  have hpG_ne : pG ≠ 0 := fun h ↦ by
    have h0 : pG.eval 0 = 0 := by rw [h, Polynomial.eval_zero]
    dsimp only [pG] at h0
    rw [extendBalanced_GmatPoly_det_eval_zero] at h0
    exact cert.G_nondeg.ne_zero h0
  have hpK_eval : ∀ t : K, pK.eval t =
      (1 - t ^ 2 • LinearMap.toMatrix' (K_op sys cert r)).det := fun t ↦ by
    change (Polynomial.evalRingHom t) MK.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [MK, hij] <;> ring
  have hpK_ne : pK ≠ 0 := fun h ↦ by
    have h0 : pK.eval 0 = 0 := by rw [h, Polynomial.eval_zero]
    rw [hpK_eval 0, zero_pow two_ne_zero, zero_smul, sub_zero, Matrix.det_one] at h0
    exact one_ne_zero h0
  let p : K[X] := Polynomial.X * pG * pK
  have hp_ne : p ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpG_ne) hpK_ne
  obtain ⟨t, ht_notMem⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  have ht_eval : p.eval t ≠ 0 := fun hev ↦
    ht_notMem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hev))
  simp only [p, Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht_eval
  rcases ht_eval with ⟨⟨ht_ne, hpG_t⟩, hpK_t⟩
  have hGdet_t : IsUnit
      ((extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)).det := by
    have hev : pG.eval t = (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
        (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)).det := by
      change (Polynomial.evalRingHom t) (extendBalanced_GmatPoly sys cert r).det = _
      rw [RingHom.map_det]
      have hmap : (Polynomial.evalRingHom t).mapMatrix (extendBalanced_GmatPoly sys cert r) =
          (extendBalanced_GmatPoly sys cert r).map (Polynomial.eval t) := rfl
      rw [hmap, extendBalanced_GmatPoly_eval]
    change IsUnit (show Matrix (Fin (sys.k + 2)) (Fin (sys.k + 2)) K from
      (extendBalancedSystem sys cert).Gmat (extendBalanced_phi sys cert r t)).det
    rw [← hev]
    exact hpG_t.isUnit
  have hKdet_t : IsUnit (1 - t ^ 2 • LinearMap.toMatrix' (K_op sys cert r)).det := by
    rw [← hpK_eval t]
    exact hpK_t.isUnit
  refine ⟨⟨t, ht_ne⟩, ⟨extendBalanced_w₀ K sys.b sys.k, extendBalanced_phi sys cert r t,
    extendBalanced_C_inj sys cert, extendBalanced_M_inv sys cert two_ne_zero, hGdet_t,
    extendBalanced_phi_w₀_ne sys cert r t two_ne_zero,
    trans_of_nonzero_dets sys cert r hr t ht_ne hKdet_t⟩, rfl, rfl⟩

/-- Concrete witness form of `\label{prop:transversality-persistence}` returning
`t : { t : K // t ≠ 0 }` and `r : Fin sys.k → K` such that `(w₀^+, \Phi_t)` is a transverse
certificate for `extendBalancedSystem sys cert`. -/
theorem exists_transverseCertificate_extendBalancedSystem [CharZero K]
    (sys : BalancedMatrixSystem K) (cert : TransverseCertificate sys) :
    ∃ (t : { t : K // t ≠ 0 }) (r : Fin sys.k → K),
      ∃ cert' : TransverseCertificate (extendBalancedSystem sys cert),
        cert'.w₀ = extendBalanced_w₀ K sys.b sys.k ∧
        cert'.φ = extendBalanced_phi sys cert r t.1 := by
  obtain ⟨r, hr⟩ := exists_quadForm_ne_zero two_ne_zero sys.hk (sys.Gmat cert.φ)
    (sys.Gmat_transpose cert.φ) cert.G_nondeg
  obtain ⟨t, cert', hw, hφ⟩ :=
    exists_transverseCertificate_extendBalancedSystem_of_quadForm sys cert r hr
  exact ⟨t, r, cert', hw, hφ⟩

/-- **Proposition `\ref{prop:transversality-persistence}` (Persistence of transversality)**:
in characteristic zero, `extendBalancedSystem sys cert` admits a `TransverseCertificate`. -/
theorem transversality_persistence [CharZero K] (sys : BalancedMatrixSystem K)
    (cert : TransverseCertificate sys) :
    Nonempty (TransverseCertificate (extendBalancedSystem sys cert)) := by
  obtain ⟨_, _, cert', _⟩ := exists_transverseCertificate_extendBalancedSystem sys cert
  exact ⟨cert'⟩

end Persistence

section MinimalBricks

/-! ### 4. Existence of All Balanced Roots -/

/-- For every `m : ℕ`, there exists a rigid certified `BalancedMatrixSystem` of dimension
`k = 2 * m + 3` over any field `K` of characteristic zero (`Stack_simplified.tex`, lines
1789--1797). -/
theorem exists_balancedMatrixSystem_odd (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    ∃ sys : BalancedMatrixSystem K, sys.k = 2 * m + 3 ∧ Nonempty (TransverseCertificate sys) := by
  induction m with
  | zero => exact ⟨E33_sys K, E33_sys_k K, ⟨E33_cert K⟩⟩
  | succ m ih =>
    obtain ⟨sys, hk, ⟨cert⟩⟩ := ih
    refine ⟨extendBalancedSystem sys cert, ?_, transversality_persistence sys cert⟩
    rw [extendBalancedSystem_k, hk]
    ring

/-- Realizability of the minimal balanced equality brick `E_{k,k}` of parameter type
`(k, (k^2 + 1) / 2, k; k)` for every odd integer `k ≥ 3` over any field `K` of characteristic
zero. -/
theorem isMinimalEqualityBrick_balanced_odd (K : Type*) [Field K] [CharZero K] {k : ℕ}
    (hk3 : 3 ≤ k) (hkodd : Odd k) : IsMinimalEqualityBrick K k k := by
  obtain ⟨n, rfl⟩ := hkodd
  have hn : 1 ≤ n := by omega
  obtain ⟨sys, hsysk, _⟩ := exists_balancedMatrixSystem_odd K (n - 1)
  have hkeq : sys.k = 2 * n + 1 := by omega
  have hbeq : sys.b = minBrickB0 (2 * n + 1) (2 * n + 1) := by
    have hnot : ¬ Even (2 * n + 1) := by simp
    rw [minBrickB0_balanced, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    have h2b := sys.hb
    rw [hkeq] at h2b
    omega
  have hdeq : 2 * n + 1 = minBrickD0 (2 * n + 1) (2 * n + 1) := by
    have hnot : ¬ Even (2 * n + 1) := by simp
    simp [minBrickD0_balanced, hnot]
  have hreal := sys.isRealizable
  rw [hkeq, hbeq] at hreal
  rw [isMinimalEqualityBrick_iff, ← hdeq]
  exact hreal

/-- **Theorem `\ref{thm:balanced-minimal-bricks}` (Balanced minimal equality bricks)**:
over every field `K` of characteristic zero and for every `k ≥ 2`, the minimal balanced equality
brick `E_{k,k}` exists; moreover, for odd `k`, the two-fold stack of `E_{k,k}` has the same
parameter type `(k, k^2 + 1, k; 2 k)` as the standard brick `B_{k,k}`. -/
theorem balanced_minimal_bricks (K : Type*) [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    IsMinimalEqualityBrick K k k ∧
      (Odd k → IsRealizableParamType K k (k ^ 2 + 1) k (2 * k) ∧
        (2 * minBrickB0 k k = k ^ 2 + 1 ∧ 2 * minBrickD0 k k = 2 * k)) := by
  have hmin : IsMinimalEqualityBrick K k k := by
    rcases Nat.even_or_odd k with hev | hodd
    · exact isMinimalEqualityBrick_of_gcd_eq_one K (by omega) (by omega) (by simp [hev])
    · have hk3 : 3 ≤ k := by obtain ⟨m, rfl⟩ := hodd; omega
      exact isMinimalEqualityBrick_balanced_odd K hk3 hodd
  refine ⟨hmin, fun hodd ↦ ?_⟩
  have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
  have hb2 : 2 * minBrickB0 k k = k ^ 2 + 1 := by
    rw [minBrickB0_balanced, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    obtain ⟨m, rfl⟩ := hodd
    have hdvd : 2 ∣ (2 * m + 1) ^ 2 + 1 := ⟨2 * m ^ 2 + 2 * m + 1, by ring⟩
    exact Nat.mul_div_cancel' hdvd
  have hd2 : 2 * minBrickD0 k k = 2 * k := by
    rw [minBrickD0_balanced, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  have hstack := ((isMinimalEqualityBrick_iff K k k).mp hmin).pow_stack (by omega : 1 ≤ 2)
  rw [hb2, hd2] at hstack
  exact ⟨hstack, hb2, hd2⟩

end MinimalBricks

end Papers.arxiv_2605_01387
