module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Siqi Na, "Differentiable
   Conditional Mutual Information for Multi-Terminal Linear Gaussian Wireless Networks",
   arXiv:2606.22301 (v1), https://arxiv.org/abs/2606.22301v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22301.WirtingerGradient
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form MIMO Precoder Conditional Mutual Information and Wirtinger Gradient

Formalization of the Appendix C (`app:symbolic_dag`, `eq:symbolic_gradient`) rectangular MIMO
precoder Gaussian DAG `V_Y = H F V_{X_0} + V_{X_1} + V_N` for Wadayama and Na
(`arXiv:2606.22301v1`), proved under standard Lean axioms.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_22301

open TauCeti
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius InnerProductSpace Topology

/-- Node dimension vector `![d_0, d_y, d_y]` for the 3-node MIMO precoder DAG
(`X_0 = 0`, `X_1 = 1`, `Y = 2`). -/
@[expose] def mimoNodeDim (d_0 d_y : ℕ) : Fin 3 → ℕ := ![d_0, d_y, d_y]

theorem mimoNodeDim_def (d_0 d_y : ℕ) : mimoNodeDim d_0 d_y = ![d_0, d_y, d_y] := (rfl)
@[simp] theorem mimoNodeDim_zero (d_0 d_y : ℕ) : mimoNodeDim d_0 d_y 0 = d_0 := (rfl)
@[simp] theorem mimoNodeDim_one (d_0 d_y : ℕ) : mimoNodeDim d_0 d_y 1 = d_y := (rfl)
@[simp] theorem mimoNodeDim_two (d_0 d_y : ℕ) : mimoNodeDim d_0 d_y 2 = d_y := (rfl)

private def mimoPrecoderParents (j : Fin 3) : Finset (Fin 3) :=
  if j.val < 2 then ∅ else {0, 1}

private def mimoPrecoderRootCov {d_0 d_y : ℕ}
    (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ) (S_1 : Matrix (Fin d_y) (Fin d_y) ℂ)
    (r r' : Fin 3) (_hr : r.val < 2) (_hr' : r'.val < 2) :
    Matrix (Fin (mimoNodeDim d_0 d_y r)) (Fin (mimoNodeDim d_0 d_y r')) ℂ :=
  match r, r' with | ⟨0, _⟩, ⟨0, _⟩ => S_0 | ⟨1, _⟩, ⟨1, _⟩ => S_1 | _, _ => 0

private def mimoPrecoderNoiseCov {d_0 d_y : ℕ}
    (R : Matrix (Fin d_y) (Fin d_y) ℂ) (j : Fin 3) (hj : 2 ≤ j.val) :
    Matrix (Fin (mimoNodeDim d_0 d_y j)) (Fin (mimoNodeDim d_0 d_y j)) ℂ :=
  match j, hj with
  | ⟨2, _⟩, _ => R
  | ⟨0, _⟩, h => False.elim (Nat.not_le_of_lt (by decide : 0 < 2) h)
  | ⟨1, _⟩, h => False.elim (Nat.not_le_of_lt (by decide : 1 < 2) h)

private def mimoPrecoderFactors {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) (F : Matrix (Fin d_t) (Fin d_0) ℂ) (j i : Fin 3) :
    EdgeFactorChain (mimoNodeDim d_0 d_y j) (mimoNodeDim d_0 d_y i) :=
  match j, i with
  | ⟨2, _⟩, ⟨0, _⟩ => relayOutgoingFactorization H F
  | ⟨2, _⟩, ⟨1, _⟩ => EdgeFactorChain.single (1 : Matrix (Fin d_y) (Fin d_y) ℂ)
  | _, _ => EdgeFactorChain.single 0

/-- 3-node rectangular linear Gaussian DAG modeling `V_Y = H F V_{X_0} + V_{X_1} + V_N`
with independent roots `X_0, X_1` of covariances `S_0, S_1`, additive noise covariance `R`,
and edge `(2, 0)` factored via `relayOutgoingFactorization H F`. -/
def mimoPrecoderDAG {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ)
    (S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ)
    (hS0 : S_0.IsHermitian) (hS1 : S_1.IsHermitian) (hR : R.IsHermitian)
    (F : Matrix (Fin d_t) (Fin d_0) ℂ) : LinearGaussianDAG 3 2 (mimoNodeDim d_0 d_y) where
  hK := by decide
  parents := mimoPrecoderParents
  parents_root {r} hr := ite_eq_left_iff.mpr fun h => absurd hr h
  parents_lt {j} hj i hi := by
    fin_cases j <;> fin_cases i <;> simp [mimoPrecoderParents] at hj hi ⊢
  rootCov := mimoPrecoderRootCov S_0 S_1
  rootCov_herm r r' hr hr' := by
    fin_cases r <;> fin_cases r' <;>
      first | exact absurd hr (by decide) | exact absurd hr' (by decide) |
        exact hS0.eq | exact hS1.eq | exact Matrix.conjTranspose_zero
  edgeMat j i := (mimoPrecoderFactors H F j i).eval
  edgeMat_eq_zero_of_not_mem {j i} hij := by
    fin_cases j <;> fin_cases i <;>
      simp [mimoPrecoderParents, mimoPrecoderFactors] at hij ⊢
  noiseCov := mimoPrecoderNoiseCov R
  noiseCov_herm j hj := by fin_cases j <;> first | exact absurd hj (by decide) | exact hR

section DAGSimpLemmas
variable {d_0 d_t d_y : ℕ} (H : Matrix (Fin d_y) (Fin d_t) ℂ)
  (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ) (S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ)
  (hS0 : S_0.IsHermitian) (hS1 : S_1.IsHermitian) (hR : R.IsHermitian)
  (F : Matrix (Fin d_t) (Fin d_0) ℂ)
@[simp] theorem mimoPrecoderDAG_parents_zero :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).parents 0 = ∅ := (rfl)
@[simp] theorem mimoPrecoderDAG_parents_one :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).parents 1 = ∅ := (rfl)
@[simp] theorem mimoPrecoderDAG_parents_two :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).parents 2 = {0, 1} := (rfl)
theorem mimoPrecoderDAG_edgeMat_two_zero_eq_factor :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).edgeMat 2 0 =
      (relayOutgoingFactorization H F).eval := (rfl)
@[simp] theorem mimoPrecoderDAG_edgeMat_two_zero :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).edgeMat 2 0 = H * F :=
  relayOutgoingFactorization_eval H F
@[simp] theorem mimoPrecoderDAG_edgeMat_two_one :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).edgeMat 2 1 =
      (1 : Matrix (Fin d_y) (Fin d_y) ℂ) := EdgeFactorChain.eval_single _
@[simp] theorem mimoPrecoderDAG_rootCov_zero_zero (h0 h0' : (0 : Fin 3).val < 2) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).rootCov 0 0 h0 h0' = S_0 := (rfl)
@[simp] theorem mimoPrecoderDAG_rootCov_one_one (h1 h1' : (1 : Fin 3).val < 2) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).rootCov 1 1 h1 h1' = S_1 := (rfl)
@[simp] theorem mimoPrecoderDAG_rootCov_zero_one (h0 : (0 : Fin 3).val < 2)
    (h1 : (1 : Fin 3).val < 2) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).rootCov 0 1 h0 h1 = 0 := (rfl)
@[simp] theorem mimoPrecoderDAG_rootCov_one_zero (h1 : (1 : Fin 3).val < 2)
    (h0 : (0 : Fin 3).val < 2) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).rootCov 1 0 h1 h0 = 0 := (rfl)
@[simp] theorem mimoPrecoderDAG_noiseCov_two (h2 : 2 ≤ (2 : Fin 3).val) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).noiseCov 2 h2 = R := (rfl)
end DAGSimpLemmas

private def mimoStackedRootEquiv (d_0 d_y : ℕ) :
    (Σ r : {r : Fin 3 // r.val < 2}, Fin (mimoNodeDim d_0 d_y r.1)) ≃ Fin d_0 ⊕ Fin d_y where
  toFun
    | ⟨⟨⟨0, _⟩, _⟩, i⟩ => Sum.inl (Fin.cast (mimoNodeDim_zero d_0 d_y) i)
    | ⟨⟨⟨1, _⟩, _⟩, i⟩ => Sum.inr (Fin.cast (mimoNodeDim_one d_0 d_y) i)
    | ⟨⟨⟨_ + 2, _⟩, hlt⟩, _⟩ => False.elim (Nat.not_le_of_lt hlt (Nat.le_add_left 2 _))
  invFun
    | Sum.inl i => ⟨⟨0, by decide⟩, Fin.cast (mimoNodeDim_zero d_0 d_y).symm i⟩
    | Sum.inr i => ⟨⟨1, by decide⟩, Fin.cast (mimoNodeDim_one d_0 d_y).symm i⟩
  left_inv u := by
    rcases u with ⟨⟨⟨_ | _ | k, hk⟩, hlt⟩, i⟩ <;>
      first | rfl | (simp only at hlt; exact absurd hlt (by omega))
  right_inv v := by rcases v with i | i <;> rfl

private theorem mimoPrecoderDAG_stackedRootCov_posDef {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.IsHermitian) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR F).stackedRootCov.PosDef := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR F
  have hsub : G.stackedRootCov =
      (Matrix.fromBlocks S_0 (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1).submatrix
        (mimoStackedRootEquiv d_0 d_y) (mimoStackedRootEquiv d_0 d_y) := by
    ext ⟨⟨⟨_ | _ | k, hk⟩, hr⟩, i⟩ ⟨⟨⟨_ | _ | k', hk'⟩, hr'⟩, j⟩ <;> simp only at hr hr' <;>
      first | omega | simp [G, LinearGaussianDAG.stackedRootCov_apply, mimoStackedRootEquiv,
        Matrix.submatrix_apply]
    all_goals rfl
  have hdiag : (Matrix.fromBlocks S_0 (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1).PosDef := by
    rw [← show (0 : Matrix (Fin d_0) (Fin d_y) ℂ)ᴴ = 0 from Matrix.conjTranspose_zero,
      Matrix.fromBlocks_posDef_iff_posDef_schurComplement]
    exact ⟨hS1, by simpa [Matrix.schurComplement_zero_left] using hS0⟩
  rw [hsub]; exact hdiag.submatrix (mimoStackedRootEquiv d_0 d_y).injective

/-- Global covariance positive definiteness for `mimoPrecoderDAG` whenever `S_0, S_1, R ≻ 0`. -/
theorem mimoPrecoderDAG_globalCov_posDef {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.PosDef) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian
      F).globalCov.PosDef := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian F
  refine G.globalCov_posDef (G.globalNoiseCov_posDef_of_blocks
    (mimoPrecoderDAG_stackedRootCov_posDef H hS0 hS1 hR.isHermitian F) fun j hj => ?_)
  fin_cases j <;> first | exact absurd hj (by decide) | exact hR

private def unitFinCast {m n : ℕ} (h : m = n) : (Σ _ : Unit, Fin m) ≃ Fin n :=
  ⟨fun u => Fin.cast h u.2, fun i => ⟨(), Fin.cast h.symm i⟩, fun _ => rfl, fun _ => rfl⟩

private def finCastEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ => rfl, fun _ => rfl⟩

private def pairUnitFinEquiv (d_0 d_y : ℕ) :
    (Σ u : Unit ⊕ Unit, Fin (mimoNodeDim d_0 d_y (Sum.elim (fun _ => 0) (fun _ => 1) u))) ≃
      Fin d_0 ⊕ Fin d_y where
  toFun | ⟨Sum.inl (), i⟩ => Sum.inl (Fin.cast (mimoNodeDim_zero d_0 d_y) i)
        | ⟨Sum.inr (), i⟩ => Sum.inr (Fin.cast (mimoNodeDim_one d_0 d_y) i)
  invFun | Sum.inl i => ⟨Sum.inl (), Fin.cast (mimoNodeDim_zero d_0 d_y).symm i⟩
         | Sum.inr i => ⟨Sum.inr (), Fin.cast (mimoNodeDim_one d_0 d_y).symm i⟩
  left_inv u := by rcases u with ⟨⟨⟩ | ⟨⟩, _⟩ <;> rfl
  right_inv v := by rcases v with _ | _ <;> rfl

section KBlockHelpers
variable {d_0 d_t d_y : ℕ} (H : Matrix (Fin d_y) (Fin d_t) ℂ)
  (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ) (S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ)
  (hS0 : S_0.IsHermitian) (hS1 : S_1.IsHermitian) (hR : R.IsHermitian)
  (F : Matrix (Fin d_t) (Fin d_0) ℂ)
private theorem mimo_k00 (a b : Fin (mimoNodeDim d_0 d_y 0)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 0 0 a b =
      S_0 (Fin.cast (mimoNodeDim_zero d_0 d_y) a) (Fin.cast (mimoNodeDim_zero d_0 d_y) b) := by
  rw [LinearGaussianDAG.kBlock_root _ (by decide) (by decide), mimoPrecoderDAG_rootCov_zero_zero]
  rfl
private theorem mimo_k11 (a b : Fin (mimoNodeDim d_0 d_y 1)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 1 1 a b =
      S_1 (Fin.cast (mimoNodeDim_one d_0 d_y) a) (Fin.cast (mimoNodeDim_one d_0 d_y) b) := by
  rw [LinearGaussianDAG.kBlock_root _ (by decide) (by decide), mimoPrecoderDAG_rootCov_one_one]; rfl
private theorem mimo_k01 (a : Fin (mimoNodeDim d_0 d_y 0)) (b : Fin (mimoNodeDim d_0 d_y 1)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 0 1 a b = 0 := by
  rw [LinearGaussianDAG.kBlock_root _ (by decide) (by decide), mimoPrecoderDAG_rootCov_zero_one]
  rfl
private theorem mimo_k10 (a : Fin (mimoNodeDim d_0 d_y 1)) (b : Fin (mimoNodeDim d_0 d_y 0)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 1 0 a b = 0 := by
  rw [LinearGaussianDAG.kBlock_root _ (by decide) (by decide), mimoPrecoderDAG_rootCov_one_zero]
  rfl
private theorem mimo_e20 (a : Fin (mimoNodeDim d_0 d_y 2)) (b : Fin (mimoNodeDim d_0 d_y 0)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).edgeMat 2 0 a b =
      (H * F) (Fin.cast (mimoNodeDim_two d_0 d_y) a) (Fin.cast (mimoNodeDim_zero d_0 d_y) b) := by
  change (relayOutgoingFactorization H F).eval a b = _; rw [relayOutgoingFactorization_eval]; rfl
private theorem mimo_e21 (a : Fin (mimoNodeDim d_0 d_y 2)) (b : Fin (mimoNodeDim d_0 d_y 1)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).edgeMat 2 1 a b =
      (1 : Matrix (Fin d_y) (Fin d_y) ℂ)
        (Fin.cast (mimoNodeDim_two d_0 d_y) a) (Fin.cast (mimoNodeDim_one d_0 d_y) b) := by
  change (EdgeFactorChain.single (1 : Matrix (Fin d_y) (Fin d_y) ℂ)).eval a b = _
  rw [EdgeFactorChain.eval_single]; rfl
private theorem mimo_k20 (i : Fin (mimoNodeDim d_0 d_y 2)) (j : Fin (mimoNodeDim d_0 d_y 0)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 2 0 i j =
      (H * F * S_0) (Fin.cast (mimoNodeDim_two d_0 d_y) i)
        (Fin.cast (mimoNodeDim_zero d_0 d_y) j) := by
  rw [LinearGaussianDAG.kBlock_lt _ (by decide) (by decide), mimoPrecoderDAG_parents_two,
    Matrix.sum_apply, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Matrix.mul_apply, mimo_k10, mimo_k00, mimo_e20, mul_zero,
    Finset.sum_const_zero, add_zero]
  exact Fintype.sum_equiv (finCastEquiv (mimoNodeDim_zero d_0 d_y)) _ _ fun _ => rfl
private theorem mimo_k21 (i : Fin (mimoNodeDim d_0 d_y 2)) (j : Fin (mimoNodeDim d_0 d_y 1)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 2 1 i j =
      S_1 (Fin.cast (mimoNodeDim_two d_0 d_y) i) (Fin.cast (mimoNodeDim_one d_0 d_y) j) := by
  rw [LinearGaussianDAG.kBlock_lt _ (by decide) (by decide), mimoPrecoderDAG_parents_two,
    Matrix.sum_apply, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Matrix.mul_apply, mimo_k01, mimo_k11, mimo_e21, mul_zero,
    Finset.sum_const_zero, zero_add, Matrix.one_apply]
  rw [Fintype.sum_eq_single (Fin.cast (mimoNodeDim_one d_0 d_y).symm
      (Fin.cast (mimoNodeDim_two d_0 d_y) i))]
  · simp
  · intro k hk; simp only [ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro heq; exact absurd (Fin.ext (congrArg Fin.val heq).symm) hk
private theorem mimo_k22 (i j : Fin (mimoNodeDim d_0 d_y 2)) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F).kBlock 2 2 i j =
      (R + H * F * S_0 * Fᴴ * Hᴴ + S_1) (Fin.cast (mimoNodeDim_two d_0 d_y) i)
        (Fin.cast (mimoNodeDim_two d_0 d_y) j) := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0 hS1 hR F
  have hR2 : G.noiseCov 2 (by decide) i j =
      R (Fin.cast (mimoNodeDim_two d_0 d_y) i) (Fin.cast (mimoNodeDim_two d_0 d_y) j) := rfl
  have h01 : (G.edgeMat 2 0 * G.kBlock 0 1 * (G.edgeMat 2 1)ᴴ) i j = 0 := by
    simp_rw [Matrix.mul_apply, G, mimo_k01]; simp
  have h10 : (G.edgeMat 2 1 * G.kBlock 1 0 * (G.edgeMat 2 0)ᴴ) i j = 0 := by
    simp_rw [Matrix.mul_apply, G, mimo_k10]; simp
  have h00 : (G.edgeMat 2 0 * G.kBlock 0 0 * (G.edgeMat 2 0)ᴴ) i j =
      (H * F * S_0 * Fᴴ * Hᴴ) (Fin.cast (mimoNodeDim_two d_0 d_y) i)
        (Fin.cast (mimoNodeDim_two d_0 d_y) j) := by
    calc (G.edgeMat 2 0 * G.kBlock 0 0 * (G.edgeMat 2 0)ᴴ) i j
        = ((H * F) * S_0 * (H * F)ᴴ) (Fin.cast (mimoNodeDim_two d_0 d_y) i)
            (Fin.cast (mimoNodeDim_two d_0 d_y) j) := by
          simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, G, mimo_e20, mimo_k00]
          exact Fintype.sum_equiv (finCastEquiv (mimoNodeDim_zero d_0 d_y)) _ _ fun _ => rfl
      _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h11 : (G.edgeMat 2 1 * G.kBlock 1 1 * (G.edgeMat 2 1)ᴴ) i j =
      S_1 (Fin.cast (mimoNodeDim_two d_0 d_y) i) (Fin.cast (mimoNodeDim_two d_0 d_y) j) := by
    calc (G.edgeMat 2 1 * G.kBlock 1 1 * (G.edgeMat 2 1)ᴴ) i j
        = ((1 : Matrix (Fin d_y) (Fin d_y) ℂ) * S_1 * (1 : Matrix (Fin d_y) (Fin d_y) ℂ)ᴴ)
            (Fin.cast (mimoNodeDim_two d_0 d_y) i) (Fin.cast (mimoNodeDim_two d_0 d_y) j) := by
          simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, G, mimo_e21, mimo_k11]
          exact Fintype.sum_equiv (finCastEquiv (mimoNodeDim_one d_0 d_y)) _ _ fun _ => rfl
      _ = _ := by simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  change G.kBlock 2 2 i j = _
  rw [LinearGaussianDAG.kBlock_self _ (by decide), mimoPrecoderDAG_parents_two]
  simp only [Matrix.add_apply, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.sum_singleton, hR2, h01, h10, h00, h11, add_zero, zero_add]; ring
end KBlockHelpers

private theorem mimoPrecoderDAG_condCov_two_one {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.IsHermitian) (hS1 : S_1.PosDef)
    (hR : R.IsHermitian) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    (mimoPrecoderDAG H S_0 S_1 R hS0 hS1.isHermitian hR F).condCov
        (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3)) =
      (R + H * F * S_0 * Fᴴ * Hᴴ).submatrix
        (unitFinCast (mimoNodeDim_two d_0 d_y)) (unitFinCast (mimoNodeDim_two d_0 d_y)) := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0 hS1.isHermitian hR F
  let e1 := unitFinCast (mimoNodeDim_one d_0 d_y); let e2 := unitFinCast (mimoNodeDim_two d_0 d_y)
  have h11 : G.blockExtract (fun _ : Unit => (1 : Fin 3)) (fun _ : Unit => (1 : Fin 3)) =
      S_1.submatrix e1 e1 := by
        ext ⟨_, i⟩ ⟨_, j⟩; rw [LinearGaussianDAG.blockExtract_apply]; exact mimo_k11 ..
  have h21 : G.blockExtract (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3)) =
      S_1.submatrix e2 e1 := by
        ext ⟨_, i⟩ ⟨_, j⟩; rw [LinearGaussianDAG.blockExtract_apply]; exact mimo_k21 ..
  have h12 : G.blockExtract (fun _ : Unit => (1 : Fin 3)) (fun _ : Unit => (2 : Fin 3)) =
      S_1.submatrix e1 e2 := by
    ext ⟨_, i⟩ ⟨_, j⟩; rw [LinearGaussianDAG.blockExtract_apply]
    refine (congrFun (congrFun (G.kBlock_conjTranspose 2 1).symm i) j).trans ?_
    rw [Matrix.conjTranspose_apply, mimo_k21]; exact congrFun (congrFun hS1.isHermitian.eq _) _
  have h22 : G.blockExtract (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (2 : Fin 3)) =
      (R + H * F * S_0 * Fᴴ * Hᴴ + S_1).submatrix e2 e2 := by
    ext ⟨_, i⟩ ⟨_, j⟩; rw [LinearGaussianDAG.blockExtract_apply]; exact mimo_k22 ..
  change G.condCov (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3)) = _
  rw [LinearGaussianDAG.condCov_def, h22, h21, h11, h12, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.mul_nonsing_inv S_1 ((Matrix.isUnit_iff_isUnit_det S_1).mp hS1.isUnit), Matrix.one_mul]
  ext ⟨_, i⟩ ⟨_, j⟩; simp [Matrix.sub_apply, Matrix.submatrix_apply, e2]

private theorem mimoPrecoderDAG_condCov_two_zero_one {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.IsHermitian) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR F).condCov
        (fun _ : Unit => (2 : Fin 3))
        (Sum.elim (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (1 : Fin 3))) =
      R.submatrix (unitFinCast (mimoNodeDim_two d_0 d_y))
        (unitFinCast (mimoNodeDim_two d_0 d_y)) := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR F
  let f2 : Unit → Fin 3 := fun _ => 2; let f01 := Sum.elim (fun _ : Unit => (0 : Fin 3))
    (fun _ : Unit => (1 : Fin 3))
  let e2 := unitFinCast (mimoNodeDim_two d_0 d_y); let e01 := pairUnitFinEquiv d_0 d_y
  let B01 := Matrix.fromBlocks S_0 (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1
  let B2_01 : Matrix (Fin d_y) (Fin d_0 ⊕ Fin d_y) ℂ :=
    Matrix.of fun i u => Sum.elim ((H * F * S_0) i) (S_1 i) u
  let B01_2 : Matrix (Fin d_0 ⊕ Fin d_y) (Fin d_y) ℂ :=
    Matrix.of fun u j => Sum.elim (fun a => (S_0 * Fᴴ * Hᴴ) a j) (fun b => S_1 b j) u
  have h22 : G.blockExtract f2 f2 = (R + H * F * S_0 * Fᴴ * Hᴴ + S_1).submatrix e2 e2 := by
    ext ⟨_, i⟩ ⟨_, j⟩; rw [LinearGaussianDAG.blockExtract_apply]; exact mimo_k22 ..
  have h01 : G.blockExtract f01 f01 = B01.submatrix e01 e01 := by
    ext ⟨⟨⟩ | ⟨⟩, i⟩ ⟨⟨⟩ | ⟨⟩, j⟩ <;> rw [LinearGaussianDAG.blockExtract_apply] <;>
      dsimp only [f01, Sum.elim_inl, Sum.elim_inr] at i j
    exacts [mimo_k00 .., mimo_k01 .., mimo_k10 .., mimo_k11 ..]
  have h2_01 : G.blockExtract f2 f01 = B2_01.submatrix e2 e01 := by
    ext ⟨_, i⟩ ⟨⟨⟩ | ⟨⟩, j⟩ <;> rw [LinearGaussianDAG.blockExtract_apply]
    exacts [mimo_k20 .., mimo_k21 ..]
  have h01_2 : G.blockExtract f01 f2 = B01_2.submatrix e01 e2 := by
    ext ⟨⟨⟩ | ⟨⟩, i⟩ ⟨_, j⟩ <;> rw [LinearGaussianDAG.blockExtract_apply] <;>
      dsimp only [f01, f2, Sum.elim_inl, Sum.elim_inr] at i j
    · refine (congrFun (congrFun (G.kBlock_conjTranspose 2 0).symm i) j).trans ?_
      rw [Matrix.conjTranspose_apply, mimo_k20, ← Matrix.conjTranspose_apply]
      have hHerm : (H * F * S_0)ᴴ = S_0 * Fᴴ * Hᴴ := by
        simp [Matrix.conjTranspose_mul, hS0.isHermitian.eq, Matrix.mul_assoc]
      exact congrFun (congrFun hHerm _) _
    · refine (congrFun (congrFun (G.kBlock_conjTranspose 2 1).symm i) j).trans ?_
      rw [Matrix.conjTranspose_apply, mimo_k21]; exact congrFun (congrFun hS1.isHermitian.eq _) _
  have hB01_inv : B01⁻¹ = Matrix.fromBlocks S_0⁻¹ (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show B01 * Matrix.fromBlocks S_0⁻¹ (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1⁻¹ =
        Matrix.fromBlocks (S_0 * S_0⁻¹) (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 (S_1 * S_1⁻¹) by
      ext (i | i) (j | j) <;> simp [B01, Matrix.mul_apply, Fintype.sum_sum_type],
      Matrix.mul_nonsing_inv S_0 ((Matrix.isUnit_iff_isUnit_det S_0).mp hS0.isUnit),
      Matrix.mul_nonsing_inv S_1 ((Matrix.isUnit_iff_isUnit_det S_1).mp hS1.isUnit)]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hquad : B2_01 * B01⁻¹ * B01_2 = H * F * S_0 * Fᴴ * Hᴴ + S_1 := by
    rw [hB01_inv]; ext i j
    have hcalc : (B2_01 * Matrix.fromBlocks S_0⁻¹ (0 : Matrix (Fin d_0) (Fin d_y) ℂ) 0 S_1⁻¹ *
        B01_2) i j = (H * F * S_0 * S_0⁻¹ * (S_0 * Fᴴ * Hᴴ) + S_1 * S_1⁻¹ * S_1) i j := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply]; congr 1 <;>
        · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [B2_01, B01_2, Matrix.mul_apply]
    rw [hcalc, Matrix.add_apply, Matrix.mul_nonsing_inv_cancel_right S_0 (H * F)
        ((Matrix.isUnit_iff_isUnit_det _).mp hS0.isUnit),
      Matrix.mul_nonsing_inv S_1 ((Matrix.isUnit_iff_isUnit_det _).mp hS1.isUnit), Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
  change G.condCov f2 f01 = _
  rw [LinearGaussianDAG.condCov_def, h22, h2_01, h01, h01_2, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hquad]
  ext ⟨_, i⟩ ⟨_, j⟩; simp [Matrix.sub_apply, Matrix.submatrix_apply, e2]

/-- Closed-form conditional mutual information of the rectangular MIMO precoder Gaussian DAG
(Appendix C, equation `(22)`):
`I(V_{X_0}; V_Y | V_{X_1}) = log det (R + H F S_0 Fᴴ Hᴴ) - log det R`. -/
theorem mimoPrecoderDAG_condMutualInfo_eq {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.PosDef) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian F).condMutualInfo
        (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (2 : Fin 3))
        (fun _ : Unit => (1 : Fin 3)) =
      logDetHPD (R + H * F * S_0 * Fᴴ * Hᴴ) - logDetHPD R := by
  let G := mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian F
  have hsupp : (G.blockExtract
      (Sum.elim (fun _ : Unit => (0 : Fin 3))
        (Sum.elim (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3))))
      (Sum.elim (fun _ : Unit => (0 : Fin 3))
        (Sum.elim (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3))))).PosDef :=
    G.supportCov_posDef (mimoPrecoderDAG_globalCov_posDef H hS0 hS1 hR F)
      (by rintro (_ | (_ | _)) (_ | (_ | _)) h <;> simp at h ⊢)
  change G.condMutualInfo _ _ _ = _
  rw [G.condMutualInfo_comm hsupp, G.condMutualInfo_def,
    mimoPrecoderDAG_condCov_two_one H hS0.isHermitian hS1 hR.isHermitian F,
    mimoPrecoderDAG_condCov_two_zero_one H hS0 hS1 hR.isHermitian F]
  simp only [logDetHPD_def]; rw [Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self]

/-- Continuous `ℝ`-linear trace functional `Δ ↦ 2 Re tr(Gᴴ Δ)` on `Matrix p q ℂ`. -/
noncomputable def twoReConjMulTraceCLM {p q : Type*} [Fintype p] [Fintype q]
    (G : Matrix p q ℂ) : Matrix p q ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun Δ => 2 * (Gᴴ * Δ).trace.re
       map_add' := fun Δ₁ Δ₂ => by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_add]
       map_smul' := fun r Δ => by
         simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
           Complex.re_ofReal_mul, smul_eq_mul]; ring } : Matrix p q ℂ →ₗ[ℝ] ℝ)
    (2 * ‖G‖) fun Δ => by
      rw [Real.norm_eq_abs]; change |2 * (Gᴴ * Δ).trace.re| ≤ 2 * ‖G‖ * ‖Δ‖
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        ← frobenius_real_inner_eq_re_trace_conjTranspose_mul G Δ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm G Δ) (by norm_num)

@[simp] theorem twoReConjMulTraceCLM_apply {p q : Type*} [Fintype p] [Fintype q]
    (G Δ : Matrix p q ℂ) : twoReConjMulTraceCLM G Δ = 2 * (Gᴴ * Δ).trace.re := (rfl)

private theorem frobenius_norm_mul5 {a b c d e f : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype e] [Fintype f]
    (A : Matrix a b ℂ) (B : Matrix b c ℂ) (C : Matrix c d ℂ) (D : Matrix d e ℂ)
    (E : Matrix e f ℂ) : ‖A * B * C * D * E‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ * ‖E‖ :=
  (Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul_of_nonneg_right
      ((Matrix.frobenius_norm_mul _ _).trans <| mul_le_mul_of_nonneg_right
        (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)

private noncomputable def mimoOutputCovFDerivCLM {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ)
    (F : Matrix (Fin d_t) (Fin d_0) ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun Δ => H * Δ * S_0 * Fᴴ * Hᴴ + H * F * S_0 * Δᴴ * Hᴴ
       map_add' := fun Δ₁ Δ₂ => by
         simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add]; abel
       map_smul' := fun r Δ => by
         simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
           star_trivial, smul_add]; rfl } :
      Matrix (Fin d_t) (Fin d_0) ℂ →ₗ[ℝ] Matrix (Fin d_y) (Fin d_y) ℂ)
    (‖H‖ * ‖S_0‖ * ‖Fᴴ‖ * ‖Hᴴ‖ + ‖H‖ * ‖F‖ * ‖S_0‖ * ‖Hᴴ‖)
    fun Δ => by
      have h1 : ‖H * Δ * S_0 * Fᴴ * Hᴴ‖ ≤ ‖H‖ * ‖S_0‖ * ‖Fᴴ‖ * ‖Hᴴ‖ * ‖Δ‖ :=
        (frobenius_norm_mul5 H Δ S_0 Fᴴ Hᴴ).trans_eq (by ring)
      have h2 : ‖H * F * S_0 * Δᴴ * Hᴴ‖ ≤ ‖H‖ * ‖F‖ * ‖S_0‖ * ‖Hᴴ‖ * ‖Δ‖ :=
        (frobenius_norm_mul5 H F S_0 Δᴴ Hᴴ).trans_eq
          (by rw [Matrix.frobenius_norm_conjTranspose]; ring)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem hasFDerivAt_mimoOutputCov {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) (S_0 : Matrix (Fin d_0) (Fin d_0) ℂ)
    (R : Matrix (Fin d_y) (Fin d_y) ℂ) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    HasFDerivAt (fun X : Matrix (Fin d_t) (Fin d_0) ℂ => R + H * X * S_0 * Xᴴ * Hᴴ)
      (mimoOutputCovFDerivCLM H S_0 F) F := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  rw [show (fun Δ : Matrix (Fin d_t) (Fin d_0) ℂ =>
      (R + H * (F + Δ) * S_0 * (F + Δ)ᴴ * Hᴴ) - (R + H * F * S_0 * Fᴴ * Hᴴ) -
        mimoOutputCovFDerivCLM H S_0 F Δ) = fun Δ => H * Δ * S_0 * Δᴴ * Hᴴ by
    funext Δ; dsimp [mimoOutputCovFDerivCLM]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_add]; abel,
    Asymptotics.isLittleO_iff]
  intro c hc; set C : ℝ := ‖H‖ * ‖S_0‖ * ‖Hᴴ‖; have hC : 0 ≤ C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin d_t) (Fin d_0) ℂ)
    (div_pos hc (add_pos_of_nonneg_of_pos hC zero_lt_one))] with Δ hΔ
  rw [mem_ball_zero_iff] at hΔ
  have hnorm : ‖H * Δ * S_0 * Δᴴ * Hᴴ‖ ≤ C * ‖Δ‖ * ‖Δ‖ :=
    (frobenius_norm_mul5 H Δ S_0 Δᴴ Hᴴ).trans_eq
      (by rw [Matrix.frobenius_norm_conjTranspose]; dsimp [C]; ring)
  exact hnorm.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hΔ.le hC).trans
    ((by ring : C * (c / (C + 1)) = c * (C / (C + 1))) ▸
      mul_le_of_le_one_right hc.le ((div_le_one (by linarith : 0 < C + 1)).mpr
        (by linarith)))) (norm_nonneg _))

/-- Real Fréchet derivative of the rectangular MIMO precoder conditional mutual information
with respect to the precoder matrix `F` (Appendix C, equation `(22)`). -/
theorem hasFDerivAt_mimoPrecoderDAG_condMutualInfo {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.PosDef) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    let Q := R + H * F * S_0 * Fᴴ * Hᴴ
    HasFDerivAt (fun X : Matrix (Fin d_t) (Fin d_0) ℂ =>
        (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian
          X).condMutualInfo (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (2 : Fin 3))
          (fun _ : Unit => (1 : Fin 3)))
      (twoReConjMulTraceCLM (Hᴴ * Q⁻¹ * H * F * S_0)) F := by
  intro Q
  have hQ : Q.PosDef := hR.add_posSemidef (by
    simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
      hS0.posSemidef.mul_mul_conjTranspose_same (H * F))
  simp_rw [mimoPrecoderDAG_condMutualInfo_eq H hS0 hS1 hR]
  refine (((hasFDerivAt_logDetHPD hQ).comp F (hasFDerivAt_mimoOutputCov H S_0 R F)).sub_const
    (logDetHPD R)).congr_fderiv (ContinuousLinearMap.ext fun Δ => ?_)
  erw [ContinuousLinearMap.comp_apply, reMulTraceCLM_apply, twoReConjMulTraceCLM_apply]
  change (Q⁻¹ * (H * Δ * S_0 * Fᴴ * Hᴴ + H * F * S_0 * Δᴴ * Hᴴ)).trace.re = _
  set G_grad : Matrix (Fin d_t) (Fin d_0) ℂ := Hᴴ * Q⁻¹ * H * F * S_0
  have hQinv_herm : (Q⁻¹)ᴴ = Q⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hQ.isHermitian.eq]
  have hG_conj : G_gradᴴ = S_0 * Fᴴ * Hᴴ * Q⁻¹ * H := by
    simp only [G_grad, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS0.isHermitian.eq, hQinv_herm, Matrix.mul_assoc]
  have htr1 : (Q⁻¹ * (H * Δ * S_0 * Fᴴ * Hᴴ)).trace = (G_gradᴴ * Δ).trace := by
    calc (Q⁻¹ * (H * Δ * S_0 * Fᴴ * Hᴴ)).trace
        = ((Q⁻¹ * H) * (Δ * (S_0 * Fᴴ * Hᴴ))).trace := by simp only [Matrix.mul_assoc]
      _ = (Δ * G_gradᴴ).trace := by
        rw [Matrix.trace_mul_comm, hG_conj]; simp only [Matrix.mul_assoc]
      _ = (G_gradᴴ * Δ).trace := Matrix.trace_mul_comm _ _
  have htr2 : ((Q⁻¹ * (H * F * S_0 * Δᴴ * Hᴴ)).trace).re = (G_gradᴴ * Δ).trace.re := by
    have hmat : Q⁻¹ * (H * F * S_0 * Δᴴ * Hᴴ) = (H * (Δ * (S_0 * Fᴴ * Hᴴ * Q⁻¹)))ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS0.isHermitian.eq,
        hQinv_herm, Matrix.mul_assoc]
    rw [hmat, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]; congr 1
    rw [Matrix.trace_mul_comm, show (Δ * (S_0 * Fᴴ * Hᴴ * Q⁻¹)) * H = Δ * G_gradᴴ by
      rw [hG_conj]; simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, htr1, htr2, two_mul]

/-- Closed-form conjugate-side Wirtinger gradient `∇_{F*} I(V_{X_0}; V_Y | V_{X_1})` of the
rectangular MIMO precoder Gaussian DAG (Appendix C, equation `(22)`):
`Hᴴ (R + H F S_0 Fᴴ Hᴴ)⁻¹ H F S_0`. -/
theorem wirtingerConjDeriv_mimoPrecoderDAG_condMutualInfo {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.PosDef) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    wirtingerConjDeriv (fun X : Matrix (Fin d_t) (Fin d_0) ℂ =>
        (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian
          X).condMutualInfo (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (2 : Fin 3))
          (fun _ : Unit => (1 : Fin 3))) F =
      Hᴴ * (R + H * F * S_0 * Fᴴ * Hᴴ)⁻¹ * H * F * S_0 := by
  refine wirtingerConjDeriv_eq_of_two_inner
    (hasFDerivAt_mimoPrecoderDAG_condMutualInfo H hS0 hS1 hR F) fun Δ => ?_
  rw [twoReConjMulTraceCLM_apply, frobenius_real_inner_eq_re_trace_conjTranspose_mul]

/-- Closed-form conjugate Wirtinger partial derivative `∂I/∂F*` of the rectangular MIMO precoder
Gaussian DAG (Appendix C, equation `(22)`): `Hᴴ (R + H F S_0 Fᴴ Hᴴ)⁻¹ H F S_0`. -/
theorem wirtingerConjPartial_mimoPrecoderDAG_condMutualInfo {d_0 d_t d_y : ℕ}
    (H : Matrix (Fin d_y) (Fin d_t) ℂ) {S_0 : Matrix (Fin d_0) (Fin d_0) ℂ}
    {S_1 R : Matrix (Fin d_y) (Fin d_y) ℂ} (hS0 : S_0.PosDef) (hS1 : S_1.PosDef)
    (hR : R.PosDef) (F : Matrix (Fin d_t) (Fin d_0) ℂ) :
    wirtingerConjPartial (fun X : Matrix (Fin d_t) (Fin d_0) ℂ =>
        (mimoPrecoderDAG H S_0 S_1 R hS0.isHermitian hS1.isHermitian hR.isHermitian
          X).condMutualInfo (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (2 : Fin 3))
          (fun _ : Unit => (1 : Fin 3))) F =
      Hᴴ * (R + H * F * S_0 * Fᴴ * Hᴴ)⁻¹ * H * F * S_0 := by
  rw [← wirtingerConjDeriv_eq_wirtingerConjPartial,
    wirtingerConjDeriv_mimoPrecoderDAG_condMutualInfo H hS0 hS1 hR F]

/-- Concrete rectangular (`d_0 = 1, d_t = 2, d_y = 1`) MIMO precoder witness verifying
non-vacuous positive definiteness and exact Wirtinger gradient evaluation `!![1 / 2; 1 / 2]`. -/
theorem mimoPrecoderDAG_witness :
    let H : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
    let F : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let S_0 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S_1 : Matrix (Fin 1) (Fin 1) ℂ := 1
    let R : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G := mimoPrecoderDAG H S_0 S_1 R Matrix.isHermitian_one Matrix.isHermitian_one
      Matrix.isHermitian_one F
    G.globalCov.PosDef ∧
      G.condMutualInfo (fun _ : Unit => (0 : Fin 3)) (fun _ : Unit => (2 : Fin 3))
        (fun _ : Unit => (1 : Fin 3)) = Real.log 2 ∧
      wirtingerConjDeriv (fun X : Matrix (Fin 2) (Fin 1) ℂ =>
          (mimoPrecoderDAG H S_0 S_1 R Matrix.isHermitian_one Matrix.isHermitian_one
            Matrix.isHermitian_one X).condMutualInfo (fun _ : Unit => (0 : Fin 3))
            (fun _ : Unit => (2 : Fin 3)) (fun _ : Unit => (1 : Fin 3))) F = !![1 / 2; 1 / 2] := by
  intro H F S_0 S_1 R G
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := Matrix.PosDef.one
  have hQ : R + H * F * S_0 * Fᴴ * Hᴴ = !![(2 : ℂ)] := by
    ext i j; fin_cases i; fin_cases j; dsimp only [H, F, S_0, R]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  refine ⟨mimoPrecoderDAG_globalCov_posDef H h1 h1 h1 F, ?_, ?_⟩
  · change (mimoPrecoderDAG H S_0 S_1 R h1.isHermitian h1.isHermitian h1.isHermitian
      F).condMutualInfo _ _ _ = _
    rw [mimoPrecoderDAG_condMutualInfo_eq H h1 h1 h1 F, hQ]; simp [logDetHPD_def]
  · rw [wirtingerConjDeriv_mimoPrecoderDAG_condMutualInfo H h1 h1 h1 F, hQ,
      show (!![(2 : ℂ)])⁻¹ = !![(1 / 2 : ℂ)] from
        Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)]
    ext i j; fin_cases i <;> fin_cases j <;>
      · dsimp only [H, F, S_0]
        simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num

end Papers.arxiv_2606_22301
