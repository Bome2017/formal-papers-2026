module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Optimization.Conic.SymmetricSDP
public import Papers.arxiv_2609_38375.Canonicalization
public import Papers.arxiv_2609_38375.Model

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.RCLike.Basic

/-!
# Performance-Estimation SDP, Strong Duality, and Gram Realization

Formalizes Appendix `\ref{app-pep-duality}` (`\eqref{app-eq-primal-full}`,
`\eqref{app-eq-dual-full}`, Lemma `\ref{app-lem-duality}`) from `arXiv:2609.38375v1`
(`appendix_proofs.tex`), under standard Lean axioms.

-/

public section
noncomputable section
open scoped RealInnerProductSpace Matrix Pointwise
namespace Papers.arxiv_2609_38375
private local instance instStarOrderedRingRealPep : StarOrderedRing ℝ := RCLike.toStarOrderedRing

section IndicesAndMatrices
/-- Index in `Fin (m + 2)` corresponding to retained oracle reply `r : Fin m`. -/
def pointIdxReply {m : ℕ} (r : Fin m) : Fin (m + 2) := ⟨r.1 + 1, by omega⟩
@[simp] lemma pointIdxReply_val {m : ℕ} (r : Fin m) : (pointIdxReply r).1 = r.1 + 1 := by rfl
@[simp] lemma pointIdxReply_ne_zero {m : ℕ} (r : Fin m) : pointIdxReply r ≠ 0 := by
  simp [Fin.ext_iff]
/-- Index in `Fin (m + 2)` corresponding to the comparator point `★`. -/
def pointIdxStar (m : ℕ) : Fin (m + 2) := ⟨m + 1, by omega⟩
@[simp] lemma pointIdxStar_val (m : ℕ) : (pointIdxStar m).1 = m + 1 := by rfl
@[simp] lemma pointIdxStar_ne_zero (m : ℕ) : pointIdxStar m ≠ 0 := by simp [Fin.ext_iff]
@[simp] lemma pointIdxReply_ne_star {m : ℕ} (r : Fin m) : pointIdxReply r ≠ pointIdxStar m := by
  simp [Fin.ext_iff]; omega
/-- Point coordinate basis vector `e_j ∈ ℝ^{m+1}` (`0` for `j = 0`, else `Pi.single (j-1) 1`). -/
def pointBasisVec (m : ℕ) (j : Fin (m + 2)) : Fin (m + 1) → ℝ :=
  fun k ↦ if j.1 = k.1 + 1 then 1 else 0
lemma pointBasisVec_apply (m : ℕ) (j : Fin (m + 2)) (k : Fin (m + 1)) :
    pointBasisVec m j k = if j.1 = k.1 + 1 then 1 else 0 := by rfl
@[simp] lemma pointBasisVec_zero (m : ℕ) : pointBasisVec m 0 = 0 := by ext k; simp [pointBasisVec]
@[simp] lemma pointBasisVec_reply {m : ℕ} (r : Fin m) :
    pointBasisVec m (pointIdxReply r) = Pi.single r.castSucc 1 := by
  ext k; simp [pointBasisVec, Pi.single_apply, Fin.ext_iff, eq_comm]
@[simp] lemma pointBasisVec_star (m : ℕ) :
    pointBasisVec m (pointIdxStar m) = Pi.single (Fin.last m) 1 := by
  ext k; simp [pointBasisVec, Pi.single_apply, Fin.ext_iff, eq_comm]
variable {T : ℕ}
/-- Augmented previous-output query matrix `B̄ = [B, 0] ∈ ℝ^{m × (m + 1)}`. -/
def pepBbar (R : ReducedScheme T) : Matrix (Fin R.m) (Fin (R.m + 1)) ℝ :=
  Matrix.of fun r ↦ Fin.snoc (R.B r) 0
@[simp] lemma pepBbar_castSucc (R : ReducedScheme T) (r j : Fin R.m) :
    pepBbar R r j.castSucc = R.B r j := by simp [pepBbar]
@[simp] lemma pepBbar_last (R : ReducedScheme T) (r : Fin R.m) :
    pepBbar R r (Fin.last R.m) = 0 := by simp [pepBbar]
/-- Augmented decision-comparator matrix `H = [Γ, -1] ∈ ℝ^{T × (m + 1)}`. -/
def pepH (R : ReducedScheme T) : Matrix (Fin T) (Fin (R.m + 1)) ℝ :=
  Matrix.of fun t ↦ Fin.snoc (R.Gamma t) (-1)
@[simp] lemma pepH_castSucc (R : ReducedScheme T) (t : Fin T) (r : Fin R.m) :
    pepH R t r.castSucc = R.Gamma t r := by simp [pepH]
@[simp] lemma pepH_last (R : ReducedScheme T) (t : Fin T) :
    pepH R t (Fin.last R.m) = -1 := by simp [pepH]
/-- Point-block embedding `ι : ℝ^{m + 1} → ℝ^N` padding `T` initial zeros. -/
def pepIota (R : ReducedScheme T) (z : Fin (R.m + 1) → ℝ) : Fin (T + (R.m + 1)) → ℝ :=
  Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) z
@[simp] lemma pepIota_castAdd (R : ReducedScheme T) (z : Fin (R.m + 1) → ℝ) (t : Fin T) :
    pepIota R z (Fin.castAdd (R.m + 1) t) = 0 := by simp [pepIota]
@[simp] lemma pepIota_natAdd (R : ReducedScheme T) (z : Fin (R.m + 1) → ℝ) (k : Fin (R.m + 1)) :
    pepIota R z (Fin.natAdd T k) = z k := by simp [pepIota]
/-- Formal query coefficient vector `ϑ_r = (E_{r,:}, B̄_{r,:}) ∈ ℝ^N`. -/
def pepVartheta (R : ReducedScheme T) (r : Fin R.m) : Fin (T + (R.m + 1)) → ℝ :=
  Fin.addCases (motive := fun _ ↦ ℝ) (R.E r) (pepBbar R r)
@[simp] lemma pepVartheta_castAdd (R : ReducedScheme T) (r : Fin R.m) (t : Fin T) :
    pepVartheta R r (Fin.castAdd (R.m + 1) t) = R.E r t := by simp [pepVartheta]
@[simp] lemma pepVartheta_natAdd (R : ReducedScheme T) (r : Fin R.m) (k : Fin (R.m + 1)) :
    pepVartheta R r (Fin.natAdd T k) = pepBbar R r k := by simp [pepVartheta]
/-- Symmetric objective matrix with `H / 2` in `(g, p)` and `Hᵀ / 2` in `(p, g)`. -/
def pepCostMat (R : ReducedScheme T) : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ :=
  Matrix.of (Fin.addCases (motive := fun _ ↦ Fin (T + (R.m + 1)) → ℝ)
    (fun t ↦ Fin.addCases (motive := fun _ ↦ ℝ) 0 fun k ↦ (1 / 2 : ℝ) * pepH R t k)
    (fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ) (fun t ↦ (1 / 2 : ℝ) * pepH R t k) 0))
@[simp] lemma pepCostMat_castAdd_castAdd (R : ReducedScheme T) (t₁ t₂ : Fin T) :
    pepCostMat R (Fin.castAdd (R.m + 1) t₁) (Fin.castAdd (R.m + 1) t₂) = 0 := by simp [pepCostMat]
@[simp] lemma pepCostMat_castAdd_natAdd (R : ReducedScheme T) (t : Fin T) (k : Fin (R.m + 1)) :
    pepCostMat R (Fin.castAdd (R.m + 1) t) (Fin.natAdd T k) = (1 / 2 : ℝ) * pepH R t k := by
  simp [pepCostMat]
@[simp] lemma pepCostMat_natAdd_castAdd (R : ReducedScheme T) (k : Fin (R.m + 1)) (t : Fin T) :
    pepCostMat R (Fin.natAdd T k) (Fin.castAdd (R.m + 1) t) = (1 / 2 : ℝ) * pepH R t k := by
  simp [pepCostMat]
@[simp] lemma pepCostMat_natAdd_natAdd (R : ReducedScheme T) (k₁ k₂ : Fin (R.m + 1)) :
    pepCostMat R (Fin.natAdd T k₁) (Fin.natAdd T k₂) = 0 := by simp [pepCostMat]
lemma isSymm_pepCostMat (R : ReducedScheme T) : (pepCostMat R).IsSymm := by
  ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;>
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp
/-- Primal PEP objective `Φ(G) = ⟨H, G_{gp}⟩_F = tr(pepCostMat R * G)`. -/
def pepPrimalObj (R : ReducedScheme T)
    (G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ) : ℝ :=
  Matrix.symmTraceInner (pepCostMat R) G
lemma pepPrimalObj_def (R : ReducedScheme T)
    (G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ) :
    pepPrimalObj R G = Matrix.symmTraceInner (pepCostMat R) G := by rfl
@[simp] lemma pepPrimalObj_zero (R : ReducedScheme T) : pepPrimalObj R 0 = 0 := by
  simp [pepPrimalObj_def]
/-- For symmetric `G`, `pepPrimalObj R G` equals the Frobenius pairing `⟨H, G_{gp}⟩_F`. -/
theorem pepPrimalObj_eq_frobenius (R : ReducedScheme T)
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} (hG : G.IsSymm) :
    pepPrimalObj R G = ∑ t : Fin T, ∑ k : Fin (R.m + 1),
      pepH R t k * G (Fin.castAdd (R.m + 1) t) (Fin.natAdd T k) := by
  rw [pepPrimalObj_def, Matrix.symmTraceInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_add (a := T),
    pepCostMat_castAdd_castAdd, pepCostMat_castAdd_natAdd, pepCostMat_natAdd_castAdd,
    pepCostMat_natAdd_natAdd, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [hG.apply (Fin.natAdd T k) (Fin.castAdd (R.m + 1) t)]; ring
end IndicesAndMatrices

section PrimalPEP
variable {T : ℕ}
/-- Finite constraint index type for the primal PEP (`\eqref{app-eq-primal-full}`). -/
inductive PepConstraintIdx (R : ReducedScheme T) : Type
  | grad : Fin T → PepConstraintIdx R
  | dist : (i j : Fin (R.m + 2)) → i < j → PepConstraintIdx R
  | oracle : (r : Fin R.m) → (j : Fin (R.m + 2)) → j ≠ pointIdxReply r → PepConstraintIdx R
  deriving DecidableEq
/-- Equivalence unpacking `PepConstraintIdx R` into three finite sum components. -/
def pepConstraintIdxEquiv (R : ReducedScheme T) :
    PepConstraintIdx R ≃ Fin T ⊕ {p : Fin (R.m + 2) × Fin (R.m + 2) // p.1 < p.2} ⊕
      {p : Fin R.m × Fin (R.m + 2) // p.2 ≠ pointIdxReply p.1} where
  toFun | .grad t => .inl t | .dist i j h => .inr (.inl ⟨(i, j), h⟩)
        | .oracle r j h => .inr (.inr ⟨(r, j), h⟩)
  invFun | .inl t => .grad t | .inr (.inl ⟨(i, j), h⟩) => .dist i j h
         | .inr (.inr ⟨(r, j), h⟩) => .oracle r j h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with t | ⟨⟨i, j⟩, h⟩ | ⟨⟨r, j⟩, h⟩ <;> rfl
/-- Finite type instance for `PepConstraintIdx R`. -/
instance (R : ReducedScheme T) : Fintype (PepConstraintIdx R) :=
  Fintype.ofEquiv _ (pepConstraintIdxEquiv R).symm
/-- Split a sum over `PepConstraintIdx R` into gradient, distance, and oracle double sums. -/
theorem sum_pepConstraintIdx (R : ReducedScheme T) {M : Type*} [AddCommMonoid M]
    (f : PepConstraintIdx R → M) : (∑ l : PepConstraintIdx R, f l) = (∑ t : Fin T, f (.grad t)) +
      (∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), if h : i < j then f (.dist i j h) else 0) +
      (∑ r : Fin R.m, ∑ j : Fin (R.m + 2),
        if h : j = pointIdxReply r then 0 else f (.oracle r j h)) := by
  have hsub {α β : Type} [Fintype α] [Fintype β] (P : α × β → Prop) [DecidablePred P]
      (g : {p : α × β // P p} → M) :
      (∑ p, g p) = ∑ a, ∑ b, if h : P (a, b) then g ⟨(a, b), h⟩ else 0 := by
    rw [← Fintype.sum_prod_type (fun p ↦ if h : P p then g ⟨p, h⟩ else 0)]
    exact Fintype.sum_of_injective (Subtype.val : {p : α × β // P p} → α × β)
      Subtype.val_injective g (fun p ↦ if h : P p then g ⟨p, h⟩ else 0)
      (fun p hp ↦ dite_eq_right_iff.mpr fun h ↦ absurd ⟨⟨p, h⟩, rfl⟩ hp)
      fun p ↦ (dite_eq_left_iff.mpr fun h ↦ absurd p.2 h).symm
  rw [Fintype.sum_equiv (pepConstraintIdxEquiv R) f
    (fun s ↦ f ((pepConstraintIdxEquiv R).symm s)) fun _ ↦ by simp]
  simp only [Fintype.sum_sum_type, pepConstraintIdxEquiv, Equiv.coe_fn_symm_mk]
  rw [hsub _ (fun p ↦ f (.dist p.1.1 p.1.2 p.2)),
    hsub _ (fun p ↦ f (.oracle p.1.1 p.1.2 p.2)), add_assoc]
  congr 2; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : j = pointIdxReply r <;> simp [h]
/-- Constraint matrix `A_l ∈ ℝ^{N × N}` for each primal PEP inequality `l`. -/
def pepConstraintMat (R : ReducedScheme T) :
    PepConstraintIdx R → Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ
  | .grad t => let e := Pi.single (Fin.castAdd (R.m + 1) t) (1 : ℝ); Matrix.vecMulVec e e
  | .dist i j _ =>
      let v := pepIota R (pointBasisVec R.m i - pointBasisVec R.m j); Matrix.vecMulVec v v
  | .oracle r j _ => let θ := pepVartheta R r
      let w := pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j)
      (1 / 2 : ℝ) • (Matrix.vecMulVec θ w + Matrix.vecMulVec w θ)
@[simp] lemma pepConstraintMat_grad (R : ReducedScheme T) (t : Fin T) :
    pepConstraintMat R (.grad t) = Matrix.vecMulVec (Pi.single (Fin.castAdd (R.m + 1) t) 1)
      (Pi.single (Fin.castAdd (R.m + 1) t) 1) := by rfl
@[simp] lemma pepConstraintMat_dist (R : ReducedScheme T) (i j : Fin (R.m + 2)) (h : i < j) :
    pepConstraintMat R (.dist i j h) = Matrix.vecMulVec
      (pepIota R (pointBasisVec R.m i - pointBasisVec R.m j))
      (pepIota R (pointBasisVec R.m i - pointBasisVec R.m j)) := by rfl
lemma pepConstraintMat_oracle (R : ReducedScheme T) (r : Fin R.m) (j : Fin (R.m + 2))
    (h : j ≠ pointIdxReply r) : pepConstraintMat R (.oracle r j h) = (1 / 2 : ℝ) •
      (Matrix.vecMulVec (pepVartheta R r)
          (pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j)) +
        Matrix.vecMulVec (pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j))
          (pepVartheta R r)) := by rfl
lemma isSymm_pepConstraintMat (R : ReducedScheme T) (l : PepConstraintIdx R) :
    (pepConstraintMat R l).IsSymm := by
  cases l <;> simp [pepConstraintMat_oracle, Matrix.IsSymm, add_comm]
/-- Right-hand side `b_l` (`1` for `grad`/`dist`, `0` for `oracle`). -/
def pepRhs (R : ReducedScheme T) : PepConstraintIdx R → ℝ
  | .grad _ => 1 | .dist _ _ _ => 1 | .oracle _ _ _ => 0
@[simp] lemma pepRhs_grad (R : ReducedScheme T) (t : Fin T) : pepRhs R (.grad t) = 1 := by rfl
@[simp] lemma pepRhs_dist (R : ReducedScheme T) (i j : Fin (R.m + 2)) (h : i < j) :
    pepRhs R (.dist i j h) = 1 := by rfl
@[simp] lemma pepRhs_oracle (R : ReducedScheme T) (r : Fin R.m) (j : Fin (R.m + 2))
    (h : j ≠ pointIdxReply r) : pepRhs R (.oracle r j h) = 0 := by rfl
/-- Primal feasibility of `G` for `\eqref{app-eq-primal-full}`. -/
def IsPepPrimalFeasible (R : ReducedScheme T)
    (G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ) : Prop :=
  G.PosSemidef ∧ ∀ l, Matrix.symmTraceInner (pepConstraintMat R l) G ≤ pepRhs R l
lemma isPepPrimalFeasible_def (R : ReducedScheme T)
    (G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ) : IsPepPrimalFeasible R G =
      (G.PosSemidef ∧ ∀ l, Matrix.symmTraceInner (pepConstraintMat R l) G ≤ pepRhs R l) := by rfl
@[simp, grind =] lemma isPepPrimalFeasible_iff {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} : IsPepPrimalFeasible R G ↔
      (G.PosSemidef ∧ ∀ l, Matrix.symmTraceInner (pepConstraintMat R l) G ≤ pepRhs R l) := by rfl
lemma IsPepPrimalFeasible.posSemidef {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ}
    (hG : IsPepPrimalFeasible R G) : G.PosSemidef := hG.1
lemma IsPepPrimalFeasible.isSymm {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ}
    (hG : IsPepPrimalFeasible R G) : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hG.1.isHermitian
lemma isPepPrimalFeasible_zero (R : ReducedScheme T) : IsPepPrimalFeasible R 0 :=
  ⟨.zero, fun l ↦ by rw [Matrix.symmTraceInner_zero_right]; cases l <;> simp⟩
private lemma pepIota_dotProduct_mulVec (R : ReducedScheme T)
    (G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ) (z₁ z₂ : Fin (R.m + 1) → ℝ) :
    pepIota R z₁ ⬝ᵥ (G *ᵥ pepIota R z₂) =
      z₁ ⬝ᵥ ((Matrix.of fun k₁ k₂ ↦ G (Fin.natAdd T k₁) (Fin.natAdd T k₂)) *ᵥ z₂) := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_add (a := T)]
private lemma symmTraceInner_vecMulVec_of_isSymm {n : Type*} [Fintype n]
    {G : Matrix n n ℝ} (hG : G.IsSymm) (u v : n → ℝ) :
    Matrix.symmTraceInner (Matrix.vecMulVec u v) G = u ⬝ᵥ (G *ᵥ v) := by
  simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hG.apply j i]; ring
/-- Blockwise characterization of `IsPepPrimalFeasible` matching `\eqref{app-eq-primal-full}`. -/
theorem isPepPrimalFeasible_iff_blocks {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} :
    IsPepPrimalFeasible R G ↔ G.PosSemidef ∧
      (∀ t : Fin T, G (Fin.castAdd (R.m + 1) t) (Fin.castAdd (R.m + 1) t) ≤ 1) ∧
      (∀ (i j : Fin (R.m + 2)), i < j → (pointBasisVec R.m i - pointBasisVec R.m j) ⬝ᵥ
        ((Matrix.of fun k₁ k₂ ↦ G (Fin.natAdd T k₁) (Fin.natAdd T k₂)) *ᵥ
          (pointBasisVec R.m i - pointBasisVec R.m j)) ≤ 1) ∧
      (∀ (r : Fin R.m) (j : Fin (R.m + 2)), j ≠ pointIdxReply r → pepVartheta R r ⬝ᵥ
        (G *ᵥ pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j)) ≤ 0) := by
  rw [isPepPrimalFeasible_iff]; refine and_congr_right fun hpsd ↦ ?_
  have hs : G.IsSymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hg (t) : Matrix.symmTraceInner (pepConstraintMat R (.grad t)) G =
      G (Fin.castAdd (R.m + 1) t) (Fin.castAdd (R.m + 1) t) := by
    rw [pepConstraintMat_grad, symmTraceInner_vecMulVec_of_isSymm hs]; simp
  have hd (i j h) : Matrix.symmTraceInner (pepConstraintMat R (.dist i j h)) G =
      (pointBasisVec R.m i - pointBasisVec R.m j) ⬝ᵥ ((Matrix.of fun k₁ k₂ ↦ G (Fin.natAdd T k₁)
        (Fin.natAdd T k₂)) *ᵥ (pointBasisVec R.m i - pointBasisVec R.m j)) := by
    rw [pepConstraintMat_dist, symmTraceInner_vecMulVec_of_isSymm hs, pepIota_dotProduct_mulVec]
  have ho (r j h) : Matrix.symmTraceInner (pepConstraintMat R (.oracle r j h)) G =
      pepVartheta R r ⬝ᵥ (G *ᵥ pepIota R
        (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j)) := by
    rw [pepConstraintMat_oracle, Matrix.symmTraceInner_smul_left, Matrix.symmTraceInner_add_left,
      symmTraceInner_vecMulVec_of_isSymm hs, symmTraceInner_vecMulVec_of_isSymm hs,
      show pepIota R (pointBasisVec R.m (pointIdxReply r) - pointBasisVec R.m j) ⬝ᵥ
        (G *ᵥ pepVartheta R r) = _ by conv_lhs => rw [← hs.eq, Matrix.dotProduct_transpose_mulVec]]
    ring
  refine ⟨fun hall ↦ ⟨fun t ↦ hg t ▸ hall (.grad t), fun i j h ↦ hd i j h ▸ hall (.dist i j h),
    fun r j h ↦ ho r j h ▸ hall (.oracle r j h)⟩, fun ⟨h1, h2, h3⟩ ↦ fun
    | .grad t => hg t ▸ h1 t | .dist i j h => hd i j h ▸ h2 i j h
    | .oracle r j h => ho r j h ▸ h3 r j h⟩
/-- Optimal value `V = sSup {Φ(G) | G feasible}` of the primal PEP `\eqref{app-eq-primal-full}`. -/
def pepPrimalValue (R : ReducedScheme T) : ℝ :=
  sSup (pepPrimalObj R '' {G | IsPepPrimalFeasible R G})
lemma pepPrimalValue_def (R : ReducedScheme T) :
    pepPrimalValue R = sSup (pepPrimalObj R '' {G | IsPepPrimalFeasible R G}) := by rfl
end PrimalPEP

section DualPEP
variable {T : ℕ}
/-- Gradient multiplier `λ_t` extracted from `y : PepConstraintIdx R → ℝ`. -/
def pepDualLambda {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (t : Fin T) : ℝ := y (.grad t)
@[simp] lemma pepDualLambda_apply {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (t : Fin T) :
    pepDualLambda y t = y (.grad t) := by rfl
/-- Distance multiplier `μ_{ij}` extracted from `y` (`0` unless `i < j`). -/
def pepDualMu {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (i j : Fin (R.m + 2)) : ℝ :=
  if h : i < j then y (.dist i j h) else 0
@[simp] lemma pepDualMu_of_lt {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ)
    {i j : Fin (R.m + 2)} (h : i < j) : pepDualMu y i j = y (.dist i j h) := by simp [pepDualMu, h]
@[simp] lemma pepDualMu_of_not_lt {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ)
    {i j : Fin (R.m + 2)} (h : ¬ i < j) : pepDualMu y i j = 0 := by simp [pepDualMu, h]
/-- Oracle multiplier `α_{rj}` extracted from `y` (`α_{r, reply r} = 0`). -/
def pepDualAlpha {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (r : Fin R.m)
    (j : Fin (R.m + 2)) : ℝ := if h : j = pointIdxReply r then 0 else y (.oracle r j h)
@[simp] lemma pepDualAlpha_self {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (r : Fin R.m) :
    pepDualAlpha y r (pointIdxReply r) = 0 := by simp [pepDualAlpha]
@[simp] lemma pepDualAlpha_of_ne {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) (r : Fin R.m)
    {j : Fin (R.m + 2)} (h : j ≠ pointIdxReply r) :
    pepDualAlpha y r j = y (.oracle r j h) := by simp [pepDualAlpha, h]
/-- Dual oracle matrix `Q ∈ ℝ^{m × (m + 1)}` with row `r` equal to `∑ j, α_{rj} (e_r - e_j)ᵀ`. -/
def pepDualQ (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    Matrix (Fin R.m) (Fin (R.m + 1)) ℝ := Matrix.of fun r k ↦ ∑ j : Fin (R.m + 2),
  pepDualAlpha y r j * (pointBasisVec R.m (pointIdxReply r) k - pointBasisVec R.m j k)
lemma pepDualQ_apply (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) (r : Fin R.m)
    (k : Fin (R.m + 1)) : pepDualQ R y r k = ∑ j : Fin (R.m + 2), pepDualAlpha y r j *
      (pointBasisVec R.m (pointIdxReply r) k - pointBasisVec R.m j k) := by rfl
/-- Dual distance matrix `P_μ = ∑_{i < j} μ_{ij} (e_i - e_j)(e_i - e_j)ᵀ`. -/
def pepDualP (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    Matrix (Fin (R.m + 1)) (Fin (R.m + 1)) ℝ :=
  Matrix.of fun k₁ k₂ ↦ ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j *
    ((pointBasisVec R.m i k₁ - pointBasisVec R.m j k₁) *
     (pointBasisVec R.m i k₂ - pointBasisVec R.m j k₂))
lemma pepDualP_apply (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) (k₁ k₂ : Fin (R.m + 1)) :
    pepDualP R y k₁ k₂ = ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j *
      ((pointBasisVec R.m i k₁ - pointBasisVec R.m j k₁) *
       (pointBasisVec R.m i k₂ - pointBasisVec R.m j k₂)) := by rfl
/-- Dual matrix `M` from `\eqref{app-eq-dual-full}`. -/
def pepDualMatrix (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ :=
  Matrix.of (Fin.addCases (motive := fun _ ↦ Fin (T + (R.m + 1)) → ℝ)
    (fun t ↦ Fin.addCases (motive := fun _ ↦ ℝ) (Matrix.diagonal (pepDualLambda y) t)
      (((1 / 2 : ℝ) • ((R.E)ᵀ * pepDualQ R y - pepH R)) t))
    (fun k ↦ Fin.addCases (motive := fun _ ↦ ℝ)
      (((1 / 2 : ℝ) • ((pepDualQ R y)ᵀ * R.E - (pepH R)ᵀ)) k)
      ((pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
        (pepDualQ R y)ᵀ * pepBbar R)) k)))
lemma pepDualMatrix_castAdd_castAdd (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (t₁ t₂ : Fin T) : pepDualMatrix R y (Fin.castAdd (R.m + 1) t₁) (Fin.castAdd (R.m + 1) t₂) =
      Matrix.diagonal (pepDualLambda y) t₁ t₂ := by simp [pepDualMatrix]
lemma pepDualMatrix_castAdd_natAdd (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (t : Fin T) (k : Fin (R.m + 1)) : pepDualMatrix R y (Fin.castAdd (R.m + 1) t) (Fin.natAdd T k) =
      ((1 / 2 : ℝ) • ((R.E)ᵀ * pepDualQ R y - pepH R)) t k := by simp [pepDualMatrix]
lemma pepDualMatrix_natAdd_castAdd (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k : Fin (R.m + 1)) (t : Fin T) : pepDualMatrix R y (Fin.natAdd T k) (Fin.castAdd (R.m + 1) t) =
      ((1 / 2 : ℝ) • ((pepDualQ R y)ᵀ * R.E - (pepH R)ᵀ)) k t := by simp [pepDualMatrix]
lemma pepDualMatrix_natAdd_natAdd (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k₁ k₂ : Fin (R.m + 1)) : pepDualMatrix R y (Fin.natAdd T k₁) (Fin.natAdd T k₂) =
      (pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
        (pepDualQ R y)ᵀ * pepBbar R)) k₁ k₂ := by simp [pepDualMatrix]
/-- Lagrangian matrix identity: `M = (∑ l, y_l • A_l) - pepCostMat R`. -/
theorem pepDualMatrix_eq (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    pepDualMatrix R y = (∑ l : PepConstraintIdx R, y l • pepConstraintMat R l) - pepCostMat R := by
  ext i j; simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_pepConstraintIdx]
  let qrow (r : Fin R.m) : Fin (T + (R.m + 1)) → ℝ :=
    Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (pepDualQ R y r)
  have hoterm (c d) : (∑ r, ∑ z, if h : z = pointIdxReply r then 0 else y (.oracle r z h) *
      (pepVartheta R r c * pepIota R (pointBasisVec R.m (pointIdxReply r) -
        pointBasisVec R.m z) d)) = ∑ r, pepVartheta R r c * qrow r d :=
    Fin.addCases (fun _ ↦ by simp [qrow]) (fun k ↦ Finset.sum_congr rfl fun r _ ↦ by
      simp only [qrow, Fin.addCases_right, pepIota_natAdd, Pi.sub_apply, pepDualQ_apply,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases h : z = pointIdxReply r <;> simp [h]; ring) d
  have hoall (a b) : (∑ r, ∑ z, if h : z = pointIdxReply r then 0 else y (.oracle r z h) *
      pepConstraintMat R (.oracle r z h) a b) = (1 / 2 : ℝ) *
      ((∑ r, pepVartheta R r a * qrow r b) + ∑ r, pepVartheta R r b * qrow r a) := by
    rw [← hoterm a b, ← hoterm b a, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases h : z = pointIdxReply r <;>
      [simp [h]; (simp [h, pepConstraintMat_oracle, Matrix.vecMulVec_apply]; ring)]
  have hg0 {a b} (h : (∃ k, a = Fin.natAdd T k) ∨ (∃ k, b = Fin.natAdd T k)) :
      (∑ t : Fin T, y (.grad t) * pepConstraintMat R (.grad t) a b) = 0 := by
    rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact Finset.sum_eq_zero fun t _ ↦ by
      simp [pepConstraintMat_grad, Matrix.vecMulVec_apply,
        show Fin.natAdd T k ≠ Fin.castAdd (R.m + 1) t from by simp [Fin.ext_iff]; omega]
  have hd0 {a b} (h : (∃ t, a = Fin.castAdd (R.m + 1) t) ∨ (∃ t, b = Fin.castAdd (R.m + 1) t)) :
      (∑ x : Fin (R.m + 2), ∑ z : Fin (R.m + 2), if h : x < z then y (.dist x z h) *
        pepConstraintMat R (.dist x z h) a b else 0) = 0 := by
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> exact Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [Matrix.vecMulVec_apply]
  rw [hoall]; refine Fin.addCases (fun t₁ ↦ ?_) (fun k₁ ↦ ?_) i <;>
    refine Fin.addCases (fun t₂ ↦ ?_) (fun k₂ ↦ ?_) j
  · rw [hd0 (.inl ⟨t₁, rfl⟩), pepDualMatrix_castAdd_castAdd, Finset.sum_eq_single t₁ (fun _ _ ht ↦
      by simp [pepConstraintMat_grad, Matrix.vecMulVec_apply, Ne.symm ht]) (by simp)]
    by_cases h : t₁ = t₂ <;> simp [h, eq_comm, qrow, pepConstraintMat_grad, Matrix.vecMulVec_apply]
  · rw [hg0 (.inr ⟨k₂, rfl⟩), hd0 (.inl ⟨t₁, rfl⟩), pepDualMatrix_castAdd_natAdd]
    simp [qrow, Matrix.mul_apply]; ring
  · rw [hg0 (.inl ⟨k₁, rfl⟩), hd0 (.inr ⟨t₂, rfl⟩), pepDualMatrix_natAdd_castAdd]
    simp [qrow, Matrix.mul_apply, mul_comm (pepDualQ R y _ k₁)]; ring
  · rw [hg0 (.inl ⟨k₁, rfl⟩), pepDualMatrix_natAdd_natAdd, show (∑ x : Fin (R.m + 2),
        ∑ z : Fin (R.m + 2), if h : x < z then y (.dist x z h) * pepConstraintMat R
          (.dist x z h) (Fin.natAdd T k₁) (Fin.natAdd T k₂) else 0) = pepDualP R y k₁ k₂ by
      rw [pepDualP_apply]; exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_congr rfl fun z _ ↦ by by_cases h : x < z <;> simp [h, Matrix.vecMulVec_apply]]
    simp [qrow, Matrix.mul_apply, mul_comm (pepDualQ R y _ k₁)]; ring
lemma isSymm_pepDualMatrix (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    (pepDualMatrix R y).IsSymm := by
  rw [pepDualMatrix_eq, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sum,
    (isSymm_pepCostMat R).eq]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Matrix.transpose_smul, (isSymm_pepConstraintMat R l).eq]
/-- Dual objective `Λ + Υ = ∑ l, b_l y_l`. -/
def pepDualObj (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) : ℝ :=
  ∑ l : PepConstraintIdx R, pepRhs R l * y l
lemma pepDualObj_def (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    pepDualObj R y = ∑ l : PepConstraintIdx R, pepRhs R l * y l := by rfl
/-- Explicit expansion `pepDualObj R y = ∑ λ_t + ∑_{i < j} μ_{ij}`. -/
lemma pepDualObj_eq_sum (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    pepDualObj R y = (∑ t : Fin T, pepDualLambda y t) +
      ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j := by
  rw [pepDualObj_def, sum_pepConstraintIdx]; simp [pepDualMu]
/-- Dual feasibility for `\eqref{app-eq-dual-full}`: `y ≥ 0` and `pepDualMatrix R y succeq 0`. -/
def IsPepDualFeasible (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) : Prop :=
  (∀ l, 0 ≤ y l) ∧ (pepDualMatrix R y).PosSemidef
lemma isPepDualFeasible_def (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    IsPepDualFeasible R y = ((∀ l, 0 ≤ y l) ∧ (pepDualMatrix R y).PosSemidef) := by rfl
@[simp, grind =] lemma isPepDualFeasible_iff {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ} :
    IsPepDualFeasible R y ↔ ((∀ l, 0 ≤ y l) ∧ (pepDualMatrix R y).PosSemidef) := by rfl
/-- Dual optimal value `sInf {Λ + Υ | y dual feasible}`. -/
def pepDualValue (R : ReducedScheme T) : ℝ := sInf (pepDualObj R '' {y | IsPepDualFeasible R y})
lemma pepDualValue_def (R : ReducedScheme T) :
    pepDualValue R = sInf (pepDualObj R '' {y | IsPepDualFeasible R y}) := by rfl
end DualPEP

section SlackSDPAndDuality
variable {T : ℕ}
/-- Standard-form symmetric SDP embedding of `\eqref{app-eq-primal-full}` with nonnegative
diagonal slack variables on `PepConstraintIdx R`. -/
def pepSymmSDP (R : ReducedScheme T) :
    Optimization.SymmSDP (PepConstraintIdx R) (Fin (T + (R.m + 1)) ⊕ PepConstraintIdx R) where
  cost := Matrix.fromBlocks (-pepCostMat R) 0 0 0
  constraint l := Matrix.fromBlocks (pepConstraintMat R l) 0 0
    (Matrix.of fun i j ↦ if i = l ∧ j = l then (1 : ℝ) else 0)
  rhs := pepRhs R
lemma pepSymmSDP_isSymm (R : ReducedScheme T) : (pepSymmSDP R).IsSymm :=
  ⟨.fromBlocks (isSymm_pepCostMat R).neg (by simp) Matrix.isSymm_zero, fun l ↦ .fromBlocks
    (isSymm_pepConstraintMat R l) (by simp) (by ext i j; simp [and_comm])⟩

private lemma fromBlocks_diag_quad {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m m ℝ)
    (D : Matrix n n ℝ) (x : m ⊕ n → ℝ) : star x ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
  simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n] {A : Matrix m m ℝ}
    {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  refine .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hD.isHermitian) fun x ↦
    fromBlocks_diag_quad A D x ▸
      add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)
private lemma symmTraceInner_fromBlocks_diag_left {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) (X : Matrix (m ⊕ n) (m ⊕ n) ℝ) :
    Matrix.symmTraceInner (Matrix.fromBlocks A 0 0 D) X =
      Matrix.symmTraceInner A (X.submatrix Sum.inl Sum.inl) +
        Matrix.symmTraceInner D (X.submatrix Sum.inr Sum.inr) := by
  simp [Matrix.symmTraceInner_def, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type]
private lemma symmTraceInner_diagUnit {n : Type*} [Fintype n] [DecidableEq n] (l : n)
    (D : Matrix n n ℝ) :
    Matrix.symmTraceInner (Matrix.of fun i j ↦ if i = l ∧ j = l then (1 : ℝ) else 0) D = D l l := by
  rw [Matrix.symmTraceInner_def, Matrix.trace]; simp [Matrix.mul_apply, ite_and, Finset.sum_ite_eq']
private lemma pepSymmSDP_isPrimalFeasible_of_pep {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} (hG : IsPepPrimalFeasible R G) :
    ∃ X, (pepSymmSDP R).IsPrimalFeasible X ∧
      (pepSymmSDP R).primalObjective X = -pepPrimalObj R G := by
  let X := Matrix.fromBlocks G 0 0
    (Matrix.diagonal fun l ↦ pepRhs R l - Matrix.symmTraceInner (pepConstraintMat R l) G)
  refine ⟨X, ⟨posSemidef_fromBlocks_diag hG.1 (.diagonal fun l ↦ sub_nonneg.mpr (hG.2 l)),
    fun l ↦ ?_⟩, ?_⟩ <;> simp [Optimization.SymmSDP.primalObjective_def, pepSymmSDP,
      symmTraceInner_fromBlocks_diag_left, symmTraceInner_diagUnit, pepPrimalObj_def, X,
      show X.submatrix Sum.inl Sum.inl = G from rfl]
private lemma isPepPrimalFeasible_of_pepSymmSDP {R : ReducedScheme T}
    {X : Matrix (Fin (T + (R.m + 1)) ⊕ PepConstraintIdx R)
        (Fin (T + (R.m + 1)) ⊕ PepConstraintIdx R) ℝ}
    (hX : (pepSymmSDP R).IsPrimalFeasible X) : IsPepPrimalFeasible R (X.submatrix Sum.inl Sum.inl) ∧
      pepPrimalObj R (X.submatrix Sum.inl Sum.inl) = -(pepSymmSDP R).primalObjective X := by
  refine ⟨⟨hX.1.submatrix Sum.inl, fun l ↦ ?_⟩, by simp [Optimization.SymmSDP.primalObjective_def,
    pepSymmSDP, symmTraceInner_fromBlocks_diag_left, pepPrimalObj_def]⟩
  have hl := hX.2 l; simp only [pepSymmSDP, symmTraceInner_fromBlocks_diag_left,
    symmTraceInner_diagUnit, Matrix.submatrix_apply] at hl
  linarith [show 0 ≤ X (Sum.inr l) (Sum.inr l) from hX.1.diag_nonneg]
private lemma pepSymmSDP_dualSlack_neg (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) :
    (pepSymmSDP R).dualSlack (-y) =
      Matrix.fromBlocks (pepDualMatrix R y) 0 0 (Matrix.diagonal y) := by
  ext i j; rw [Optimization.SymmSDP.dualSlack_apply, pepSymmSDP]
  rcases i with a | a <;> rcases j with b | b <;> try (simp; done)
  · have h := congrFun (congrFun (pepDualMatrix_eq R y) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    simp [Matrix.fromBlocks_apply₁₁]; linarith
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib, zero_sub, neg_neg, Matrix.diagonal_apply, Matrix.of_apply, hab,
        ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hab, mul_zero]
private lemma pepSymmSDP_isDualFeasible_iff {R : ReducedScheme T} (y : PepConstraintIdx R → ℝ) :
    (pepSymmSDP R).IsDualFeasible (-y) ↔ IsPepDualFeasible R y := by
  rw [Optimization.SymmSDP.isDualFeasible_iff, pepSymmSDP_dualSlack_neg]
  exact ⟨fun h ↦ ⟨Matrix.posSemidef_diagonal_iff.mp (by convert h.submatrix Sum.inr; ext; rfl),
      by convert h.submatrix Sum.inl; ext; rfl⟩,
    fun ⟨hy, hM⟩ ↦ posSemidef_fromBlocks_diag hM (Matrix.posSemidef_diagonal_iff.mpr hy)⟩
private lemma pepSymmSDP_strictlyDual_exists (R : ReducedScheme T) :
    ∃ y : PepConstraintIdx R → ℝ,
      IsPepDualFeasible R y ∧ (pepSymmSDP R).IsStrictlyDualFeasible (-y) := by
  let M₀ := pepDualMatrix R (fun _ ↦ 1); let ζ : ℝ := 1 + ∑ a, ∑ b, |M₀ a b|
  let δ : PepConstraintIdx R → ℝ := fun
    | .grad _ => ζ | .dist i _ _ => if i = 0 then ζ else 0 | .oracle _ _ _ => 0
  let y : PepConstraintIdx R → ℝ := fun l ↦ 1 + δ l
  have hy_pos (l : PepConstraintIdx R) : 0 < y l := by
    cases l <;> dsimp [y, δ, ζ] <;> [positivity; (split_ifs <;> positivity); norm_num]
  have hM_eq : pepDualMatrix R y = M₀ + ∑ l, δ l • pepConstraintMat R l := by
    simp only [M₀, pepDualMatrix_eq, y, add_smul, Finset.sum_add_distrib]; abel
  have hquad (x : Fin (T + (R.m + 1)) → ℝ) :
      x ⬝ᵥ ((∑ l : PepConstraintIdx R, δ l • pepConstraintMat R l) *ᵥ x) = ζ * (x ⬝ᵥ x) := by
    have hvec (v : Fin (T + (R.m + 1)) → ℝ) :
        x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      rw [Matrix.vecMulVec_mulVec]; simp [dotProduct_comm, sq]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [sum_pepConstraintIdx, Finset.sum_eq_zero (fun (r : Fin R.m) _ ↦ Finset.sum_eq_zero
      fun j _ ↦ by split_ifs <;> simp [δ]), add_zero, dotProduct, Fin.sum_univ_add (a := T),
      mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by
        rw [pepConstraintMat_grad, hvec, single_one_dotProduct]; simp [δ, sq]
    · rw [Finset.sum_eq_single (0 : Fin (R.m + 2)) (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦
          by split_ifs <;> simp [δ, hi]) (by simp), Fin.sum_univ_succ]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Fin.succ_pos k, δ, pepConstraintMat_dist, hvec, sq,
        show pepIota R (-pointBasisVec R.m k.succ) ⬝ᵥ x = -x (Fin.natAdd T k) by
          simp [dotProduct, Fin.sum_univ_add (a := T), pointBasisVec_apply, Fin.val_inj]]
  have hM_pd : (pepDualMatrix R y).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_pepDualMatrix R y)) fun x hx ↦ ?_
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩
    have hbound : -(∑ a, ∑ b, |M₀ a b|) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M₀ *ᵥ x) := by
      have h1 (c) : |x c| ^ 2 ≤ x ⬝ᵥ x := sq_abs (x c) ▸ sq (x c) ▸
        Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ c)
      rw [show x ⬝ᵥ (M₀ *ᵥ x) = ∑ a, ∑ b, x a * (M₀ a b * x b) by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]]
      simp only [Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
      have habs : |x a * (M₀ a b * x b)| ≤ |M₀ a b| * (x ⬝ᵥ x) := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (M₀ a b), two_mul_le_add_sq |x a| |x b|, h1 a, h1 b]
      linarith [neg_abs_le (x a * (M₀ a b * x b))]
    rw [star_trivial, hM_eq, Matrix.add_mulVec, dotProduct_add, hquad x]; dsimp only [ζ]; nlinarith
  let hD := Matrix.PosDef.diagonal hy_pos
  refine ⟨y, ⟨fun l ↦ (hy_pos l).le, hM_pd.posSemidef⟩, ?_⟩
  rw [Optimization.SymmSDP.isStrictlyDualFeasible_iff, pepSymmSDP_dualSlack_neg]
  refine .of_dotProduct_mulVec_pos (hM_pd.isHermitian.fromBlocks (by simp) hD.isHermitian)
    fun z hz ↦ ?_
  rw [fromBlocks_diag_quad]; by_cases h1 : z ∘ Sum.inl = 0
  · rw [h1, star_zero, zero_dotProduct, zero_add]
    exact hD.dotProduct_mulVec_pos fun h ↦ hz (funext <| Sum.rec (congrFun h1) (congrFun h))
  · exact add_pos_of_pos_of_nonneg (hM_pd.dotProduct_mulVec_pos h1)
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
/-- Weak duality for the PEP pair: `pepPrimalObj R G ≤ pepDualObj R y`. -/
theorem pepWeakDuality {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} {y : PepConstraintIdx R → ℝ}
    (hG : IsPepPrimalFeasible R G) (hy : IsPepDualFeasible R y) :
    pepPrimalObj R G ≤ pepDualObj R y := by
  obtain ⟨X, hX, hXobj⟩ := pepSymmSDP_isPrimalFeasible_of_pep hG
  have hw := Optimization.SymmSDP.weak_duality hX ((pepSymmSDP_isDualFeasible_iff y).mpr hy)
  rw [Optimization.SymmSDP.dualObjective_neg, hXobj] at hw
  change -pepDualObj R y ≤ -pepPrimalObj R G at hw; linarith
private lemma pepSDP_values_eq_neg (R : ReducedScheme T) :
    pepPrimalValue R = -(pepSymmSDP R).primalValue ∧
    pepDualValue R = -(pepSymmSDP R).dualValue := by
  have hp : (pepSymmSDP R).primalObjectiveSet =
      -(pepPrimalObj R '' {G | IsPepPrimalFeasible R G}) := by
    ext r; simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred,
      Optimization.SymmSDP.mem_primalObjectiveSet_iff]
    exact ⟨fun ⟨_, hX, h⟩ ↦
        let ⟨hG, _⟩ := isPepPrimalFeasible_of_pepSymmSDP hX; ⟨_, hG, by linarith⟩,
      fun ⟨_, hG, h⟩ ↦
        let ⟨X, hX, _⟩ := pepSymmSDP_isPrimalFeasible_of_pep hG; ⟨X, hX, by linarith⟩⟩
  have hd : (pepSymmSDP R).dualObjectiveSet = -(pepDualObj R '' {y | IsPepDualFeasible R y}) := by
    ext r; simp only [Set.mem_neg, Set.mem_image, Set.mem_ofPred,
      Optimization.SymmSDP.mem_dualObjectiveSet_iff]
    refine ⟨fun ⟨z, hz, h⟩ ↦ ⟨-z, (pepSymmSDP_isDualFeasible_iff (-z)).mp (by simpa), ?_⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨-y, (pepSymmSDP_isDualFeasible_iff y).mpr hy, ?_⟩⟩ <;>
    · rw [Optimization.SymmSDP.dualObjective_def, pepDualObj_def] at *
      simp [pepSymmSDP, Finset.sum_neg_distrib] at *; linarith
  exact ⟨by rw [pepPrimalValue_def, Optimization.SymmSDP.primalValue_def, hp, Real.sInf_neg,
      neg_neg],
    by rw [pepDualValue_def, Optimization.SymmSDP.dualValue_def, hd, Real.sSup_neg, neg_neg]⟩
/-- Strong duality (`\ref{app-lem-duality}`): `pepPrimalValue R = pepDualValue R`. -/
theorem pepPrimalValue_eq_pepDualValue (R : ReducedScheme T) :
    pepPrimalValue R = pepDualValue R := by
  obtain ⟨X₀, hX₀, _⟩ := pepSymmSDP_isPrimalFeasible_of_pep (isPepPrimalFeasible_zero R)
  obtain ⟨y₀, _, hy₀⟩ := pepSymmSDP_strictlyDual_exists R
  obtain ⟨heq, _⟩ := Optimization.SymmSDP.dualValue_eq_primalValue_of_slater
    (pepSymmSDP_isSymm R) hX₀ hy₀
  rw [(pepSDP_values_eq_neg R).1, (pepSDP_values_eq_neg R).2, heq]
/-- Finite attained primal optimum (`\ref{app-lem-duality}`). -/
theorem exists_pepPrimalOptimal (R : ReducedScheme T) :
    ∃ G_opt : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ,
      IsPepPrimalFeasible R G_opt ∧ pepPrimalObj R G_opt = pepPrimalValue R ∧
      ∀ G, IsPepPrimalFeasible R G → pepPrimalObj R G ≤ pepPrimalObj R G_opt := by
  obtain ⟨X₀, hX₀, _⟩ := pepSymmSDP_isPrimalFeasible_of_pep (isPepPrimalFeasible_zero R)
  obtain ⟨y₀, _, hy₀⟩ := pepSymmSDP_strictlyDual_exists R
  obtain ⟨_, X, hX, hXval⟩ := Optimization.SymmSDP.dualValue_eq_primalValue_of_slater
    (pepSymmSDP_isSymm R) hX₀ hy₀
  obtain ⟨hG, hobj⟩ := isPepPrimalFeasible_of_pepSymmSDP hX
  refine ⟨_, hG, by linarith [(pepSDP_values_eq_neg R).1], fun G hG' ↦ ?_⟩
  obtain ⟨X', hX', _⟩ := pepSymmSDP_isPrimalFeasible_of_pep hG'
  linarith [Optimization.SymmSDP.primalValue_le_of_mem
    (Optimization.SymmSDP.bddBelow_primalObjectiveSet hy₀.isDualFeasible) hX']
/-- Every primal feasible matrix has objective at most `pepPrimalValue R`. -/
theorem pepPrimalObj_le_pepPrimalValue {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ}
    (hG : IsPepPrimalFeasible R G) : pepPrimalObj R G ≤ pepPrimalValue R := by
  obtain ⟨_, _, hval, hmax⟩ := exists_pepPrimalOptimal R; exact hval ▸ hmax G hG

/-- `pepDualValue R` is at most the dual objective of any dual-feasible multiplier `y`. -/
theorem pepDualValue_le_pepDualObj {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : IsPepDualFeasible R y) : pepDualValue R ≤ pepDualObj R y :=
  csInf_le ⟨pepPrimalObj R 0, fun _ ⟨_, hy', h⟩ ↦
    h ▸ pepWeakDuality (isPepPrimalFeasible_zero R) hy'⟩ ⟨y, hy, rfl⟩
/-- Any universal dual lower bound lower-bounds `pepPrimalValue R`. -/
theorem le_pepPrimalValue_of_forall_dual {R : ReducedScheme T} {r : ℝ}
    (h : ∀ y : PepConstraintIdx R → ℝ, IsPepDualFeasible R y → r ≤ pepDualObj R y) :
    r ≤ pepPrimalValue R := by
  rw [pepPrimalValue_eq_pepDualValue, pepDualValue_def]
  obtain ⟨y₀, hy₀, _⟩ := pepSymmSDP_strictlyDual_exists R
  exact le_csInf ⟨pepDualObj R y₀, y₀, hy₀, rfl⟩ fun _ ⟨y, hy, h'⟩ ↦ h' ▸ h y hy
end SlackSDPAndDuality

section VectorRealization
/-- Finite point family `(0, v_0, ..., v_{m-1}, u)` indexed by `Fin (m + 2)`. -/
def pepPointFamily {E : Type*} [Zero E] {m : ℕ} (v : Fin m → E) (u : E) : Fin (m + 2) → E :=
  Fin.cons 0 (Fin.snoc v u)
@[simp] lemma pepPointFamily_zero {E : Type*} [Zero E] {m : ℕ} (v : Fin m → E) (u : E) :
    pepPointFamily v u 0 = 0 := by simp [pepPointFamily]
@[simp] lemma pepPointFamily_reply {E : Type*} [Zero E] {m : ℕ} (v : Fin m → E) (u : E)
    (r : Fin m) : pepPointFamily v u (pointIdxReply r) = v r := by
  rw [pepPointFamily, show pointIdxReply r = r.castSucc.succ from Fin.ext rfl]; simp
@[simp] lemma pepPointFamily_star {E : Type*} [Zero E] {m : ℕ} (v : Fin m → E) (u : E) :
    pepPointFamily v u (pointIdxStar m) = u := by
  rw [pepPointFamily, show pointIdxStar m = (Fin.last m).succ from Fin.ext rfl]; simp
/-- Combined transcript family `(g_0, ..., g_{T-1}, v_0, ..., v_{m-1}, u)` in `Fin N → E`. -/
def pepVecFamily {E : Type*} {T : ℕ} (R : ReducedScheme T) (g : Fin T → E) (v : Fin R.m → E)
    (u : E) : Fin (T + (R.m + 1)) → E := Fin.addCases (motive := fun _ ↦ E) g (Fin.snoc v u)
@[simp] lemma pepVecFamily_castAdd {E : Type*} {T : ℕ} (R : ReducedScheme T) (g : Fin T → E)
    (v : Fin R.m → E) (u : E) (t : Fin T) :
    pepVecFamily R g v u (Fin.castAdd (R.m + 1) t) = g t := by simp [pepVecFamily]
@[simp] lemma pepVecFamily_natAdd_castSucc {E : Type*} {T : ℕ} (R : ReducedScheme T)
    (g : Fin T → E) (v : Fin R.m → E) (u : E) (r : Fin R.m) :
    pepVecFamily R g v u (Fin.natAdd T r.castSucc) = v r := by simp [pepVecFamily]
lemma pepVecFamily_natAdd_last {E : Type*} {T : ℕ} (R : ReducedScheme T) (g : Fin T → E)
    (v : Fin R.m → E) (u : E) : pepVecFamily R g v u (Fin.natAdd T (Fin.last R.m)) = u := by
  rw [pepVecFamily, Fin.addCases_right, Fin.snoc_last]
@[simp] lemma pepVecFamily_last {E : Type*} {T : ℕ} (R : ReducedScheme T) (g : Fin T → E)
    (v : Fin R.m → E) (u : E) : pepVecFamily R g v u (Fin.last (T + R.m)) = u :=
  (Fin.ext (by simp) : Fin.last (T + R.m) = Fin.natAdd T (Fin.last R.m)) ▸
    pepVecFamily_natAdd_last R g v u
/-- Gram matrix of `(g, v, u)` ordered as `pepVecFamily R g v u`. -/
def pepGramMatrix {E : Type*} [Inner ℝ E] {T : ℕ} (R : ReducedScheme T) (g : Fin T → E)
    (v : Fin R.m → E) (u : E) : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ :=
  Matrix.gram ℝ (pepVecFamily R g v u)
@[simp] lemma pepGramMatrix_apply {E : Type*} [Inner ℝ E] {T : ℕ} (R : ReducedScheme T)
    (g : Fin T → E) (v : Fin R.m → E) (u : E) (i j : Fin (T + (R.m + 1))) :
    pepGramMatrix R g v u i j = inner ℝ (pepVecFamily R g v u i) (pepVecFamily R g v u j) := by
  simp [pepGramMatrix]
private lemma pepPoint_sum_basis {E : Type*} [AddCommGroup E] [Module ℝ E] {T : ℕ}
    (R : ReducedScheme T) (g : Fin T → E) (v : Fin R.m → E) (u : E) (j : Fin (R.m + 2)) :
    (∑ k : Fin (R.m + 1), pointBasisVec R.m j k • pepVecFamily R g v u (Fin.natAdd T k)) =
      pepPointFamily v u j := by
  refine Fin.cases (by simp) (Fin.lastCases ?_ fun r ↦ ?_) j
  · rw [show (Fin.last R.m).succ = pointIdxStar R.m from Fin.ext rfl]; simp
  · rw [show r.castSucc.succ = pointIdxReply r from Fin.ext rfl]; simp
private lemma dotProduct_mulVec_gram {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E) (w₁ w₂ : ι → ℝ) : w₁ ⬝ᵥ (Matrix.gram ℝ f *ᵥ w₂) =
      inner ℝ (∑ i, w₁ i • f i) (∑ j, w₂ j • f j) := by
  rw [sum_inner]; simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct,
    Matrix.mulVec, Matrix.gram_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma pepGramMatrix_evals {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ} (R : ReducedScheme T) (g : Fin T → E) (v : Fin R.m → E) (u : E) :
    (∀ t, pepGramMatrix R g v u (Fin.castAdd (R.m + 1) t) (Fin.castAdd (R.m + 1) t) =
      ‖g t‖ ^ 2) ∧ (∀ i j, (pointBasisVec R.m i - pointBasisVec R.m j) ⬝ᵥ
        ((Matrix.of fun k₁ k₂ ↦ pepGramMatrix R g v u (Fin.natAdd T k₁) (Fin.natAdd T k₂)) *ᵥ
          (pointBasisVec R.m i - pointBasisVec R.m j)) =
      ‖pepPointFamily v u i - pepPointFamily v u j‖ ^ 2) ∧
    (∀ r j, pepVartheta R r ⬝ᵥ (pepGramMatrix R g v u *ᵥ pepIota R (pointBasisVec R.m
        (pointIdxReply r) - pointBasisVec R.m j)) = inner ℝ ((∑ t, R.E r t • g t) +
      ∑ k, R.B r k • v k) (v r - pepPointFamily v u j)) ∧ pepPrimalObj R (pepGramMatrix R g v u) =
      regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u := by
  have hiota (z : Fin (R.m + 1) → ℝ) : (∑ i, pepIota R z i • pepVecFamily R g v u i) =
      ∑ k, z k • pepVecFamily R g v u (Fin.natAdd T k) := by rw [Fin.sum_univ_add (a := T)]; simp
  refine ⟨fun t ↦ by rw [pepGramMatrix_apply, pepVecFamily_castAdd, real_inner_self_eq_norm_sq],
    fun i j ↦ ?_, fun r j ↦ ?_, ?_⟩
  · rw [← pepIota_dotProduct_mulVec, pepGramMatrix, dotProduct_mulVec_gram, hiota,
      ← real_inner_self_eq_norm_sq]
    congr 1 <;> simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, pepPoint_sum_basis]
  · rw [pepGramMatrix, dotProduct_mulVec_gram, hiota, show (∑ i, pepVartheta R r i •
        pepVecFamily R g v u i) = (∑ t, R.E r t • g t) + ∑ k, R.B r k • v k by
      rw [Fin.sum_univ_add (a := T)]; simp [Fin.sum_univ_castSucc]]
    congr 1; simp_rw [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, pepPoint_sum_basis,
      pepPointFamily_reply]
  · rw [pepPrimalObj_eq_frobenius R (show (pepGramMatrix R g v u).IsSymm from
      Matrix.isHermitian_iff_isSymm.mp (Matrix.posSemidef_gram (𝕜 := ℝ) _).isHermitian),
      regretAgainst_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Fin.sum_univ_castSucc]
    simp only [pepH_castSucc, pepH_last, pepGramMatrix_apply, pepVecFamily_castAdd,
      pepVecFamily_natAdd_castSucc, pepVecFamily_natAdd_last, inner_sub_right, inner_sum,
      real_inner_smul_right]; ring
/-- **Forward vector realization (`\ref{app-lem-duality}`)**: every primal feasible `G` admits
vectors `g, v, u` in `EuclideanSpace ℝ (Fin N)` realizing `G` with gradient norm `≤ 1`,
hull diameter `≤ 1`, exact oracle comparisons on `C`, and `regretAgainst = pepPrimalObj R G`. -/
theorem pepPrimalFeasible_realization {T : ℕ} {R : ReducedScheme T}
    {G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ} (hG : IsPepPrimalFeasible R G) :
    ∃ (g : Fin T → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (v : Fin R.m → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
      (u : EuclideanSpace ℝ (Fin (T + (R.m + 1)))),
      let C := convexHull ℝ (Set.range (pepPointFamily v u)); IsAdmissibleGradientSeq 1 g ∧
      IsAdmissibleDomain 1 C ∧ 0 ∈ C ∧ (∀ r : Fin R.m, v r ∈ C) ∧ u ∈ C ∧
      (∀ (r : Fin R.m), ∀ w ∈ C,
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) (v r) ≤
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) w) ∧
      regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u = pepPrimalObj R G := by
  let vec : Fin (T + (R.m + 1)) → EuclideanSpace ℝ (Fin (T + (R.m + 1))) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ hG.1.choleskyLower i j)
  let g : Fin T → _ := fun t ↦ vec (Fin.castAdd (R.m + 1) t)
  let v : Fin R.m → _ := fun r ↦ vec (Fin.natAdd T r.castSucc)
  let u := vec (Fin.natAdd T (Fin.last R.m))
  have hvec : pepVecFamily R g v u = vec := by
    ext i a; refine Fin.addCases (fun t ↦ ?_) (Fin.lastCases ?_ fun r ↦ ?_) i <;> simp [g, v, u]
  have hgram : pepGramMatrix R g v u = G := by
    ext i j; rw [pepGramMatrix_apply, hvec, PiLp.inner_apply,
      ← Matrix.PosSemidef.transpose_choleskyLower_mul_self hG.1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [vec, Matrix.transpose_apply, mul_comm]
  obtain ⟨hg_ev, hd_ev, ho_ev, hobj_ev⟩ := pepGramMatrix_evals R g v u
  rw [hgram] at hg_ev hd_ev ho_ev hobj_ev
  obtain ⟨_, hg_b, hd_b, ho_b⟩ := isPepPrimalFeasible_iff_blocks.mp hG
  let C := convexHull ℝ (Set.range (pepPointFamily v u))
  have h0C : (0 : EuclideanSpace ℝ (Fin (T + (R.m + 1)))) ∈ C :=
    subset_convexHull ℝ _ ⟨0, pepPointFamily_zero v u⟩
  refine ⟨g, v, u, fun t ↦ by nlinarith [norm_nonneg (g t), hg_ev t ▸ hg_b t], ⟨⟨0, h0C⟩,
      (Set.finite_range _).isCompact_convexHull ℝ, convex_convexHull ℝ _, by
        rw [convexHull_diam]; refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [dist_eq_norm]
        have hsq : ‖pepPointFamily v u i - pepPointFamily v u j‖ ^ 2 ≤ 1 := by
          rcases lt_trichotomy i j with h | rfl | h <;> [exact hd_ev i j ▸ hd_b i j h; simp;
            (rw [norm_sub_rev]; exact hd_ev j i ▸ hd_b j i h)]
        nlinarith [norm_nonneg (pepPointFamily v u i - pepPointFamily v u j)]⟩, h0C,
    fun r ↦ subset_convexHull ℝ _ ⟨pointIdxReply r, pepPointFamily_reply v u r⟩,
    subset_convexHull ℝ _ ⟨pointIdxStar R.m, pepPointFamily_star v u⟩, fun r w hw ↦
      convexHull_min (Set.range_subset_iff.mpr fun j ↦ by
        rw [Set.mem_ofPred_eq]; by_cases hj : j = pointIdxReply r
        · subst hj; simp
        · have hle := ho_ev r j ▸ ho_b r j hj; rw [inner_sub_right] at hle; linarith)
        (convex_halfSpace_ge ⟨fun _ _ ↦ inner_add_right _ _ _,
          fun _ _ ↦ real_inner_smul_right _ _ _⟩ _) hw, hobj_ev.symm⟩
/-- **Converse Gram realization (`\ref{app-lem-duality}`)**: any admissible transcript and
comparator point yield a primal feasible Gram matrix with `pepPrimalObj = regretAgainst`. -/
theorem pepGramMatrix_isPepPrimalFeasible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : ℕ} (R : ReducedScheme T) {C : Set E}
    (hC : IsAdmissibleDomain 1 C) (h0 : (0 : E) ∈ C) {g : Fin T → E} {v : Fin R.m → E} {u : E}
    (hv : ∀ r : Fin R.m, v r ∈ C) (hu : u ∈ C) (hg : IsAdmissibleGradientSeq 1 g)
    (hor : ∀ (r : Fin R.m), ∀ w ∈ C,
      inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) (v r) ≤
      inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) w) :
    IsPepPrimalFeasible R (pepGramMatrix R g v u) ∧ pepPrimalObj R (pepGramMatrix R g v u) =
      regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u := by
  obtain ⟨hg_ev, hd_ev, ho_ev, hobj_ev⟩ := pepGramMatrix_evals R g v u
  have hp_mem : ∀ j, pepPointFamily v u j ∈ C := Fin.cases (by simp [h0]) (Fin.lastCases
    (by rw [show (Fin.last R.m).succ = pointIdxStar R.m from Fin.ext rfl]; simp [hu])
    fun r ↦ by rw [show r.castSucc.succ = pointIdxReply r from Fin.ext rfl]; simp [hv r])
  refine ⟨isPepPrimalFeasible_iff_blocks.mpr ⟨Matrix.posSemidef_gram (𝕜 := ℝ) _, fun t ↦ ?_,
      fun i j _ ↦ ?_, fun r j _ ↦ ?_⟩, hobj_ev⟩
  · rw [hg_ev t]; nlinarith [norm_nonneg (g t), hg t]
  · rw [hd_ev i j, ← dist_eq_norm]; nlinarith [dist_nonneg (x := pepPointFamily v u i)
      (y := pepPointFamily v u j), (Metric.dist_le_diam_of_mem hC.2.1.isBounded (hp_mem i)
      (hp_mem j)).trans hC.2.2.2]
  · rw [ho_ev r j, inner_sub_right]; linarith [hor r (pepPointFamily v u j) (hp_mem j)]

/-- **Lemma `\ref{app-lem-duality}` (Gram realization and strong duality)**. -/
theorem lemma_pep_duality.{u_univ} {T : ℕ} (R : ReducedScheme T) :
    (∃ G_opt : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ,
      IsPepPrimalFeasible R G_opt ∧ pepPrimalObj R G_opt = pepPrimalValue R ∧
      ∀ G, IsPepPrimalFeasible R G → pepPrimalObj R G ≤ pepPrimalObj R G_opt) ∧
    (pepPrimalValue R = pepDualValue R) ∧
    (∀ G : Matrix (Fin (T + (R.m + 1))) (Fin (T + (R.m + 1))) ℝ, IsPepPrimalFeasible R G →
      ∃ (g : Fin T → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
        (v : Fin R.m → EuclideanSpace ℝ (Fin (T + (R.m + 1))))
        (u : EuclideanSpace ℝ (Fin (T + (R.m + 1)))),
        let C := convexHull ℝ (Set.range (pepPointFamily v u)); IsAdmissibleGradientSeq 1 g ∧
        IsAdmissibleDomain 1 C ∧ 0 ∈ C ∧ (∀ r : Fin R.m, v r ∈ C) ∧ u ∈ C ∧ (∀ r w, w ∈ C →
          inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) (v r) ≤
          inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) w) ∧
        regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u = pepPrimalObj R G) ∧
    (∀ {E : Type u_univ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {C : Set E} {g : Fin T → E} {v : Fin R.m → E} {u : E},
      IsAdmissibleDomain 1 C → (0 : E) ∈ C → (∀ r : Fin R.m, v r ∈ C) → u ∈ C →
      IsAdmissibleGradientSeq 1 g → (∀ r w, w ∈ C →
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) (v r) ≤
        inner ℝ ((∑ t : Fin T, R.E r t • g t) + ∑ k : Fin R.m, R.B r k • v k) w) →
      IsPepPrimalFeasible R (pepGramMatrix R g v u) ∧ pepPrimalObj R (pepGramMatrix R g v u) =
        regretAgainst g (fun t ↦ ∑ r : Fin R.m, R.Gamma t r • v r) u) :=
  ⟨exists_pepPrimalOptimal R, pepPrimalValue_eq_pepDualValue R,
    fun _ hG ↦ pepPrimalFeasible_realization hG,
    fun hC h0 hv hu hg hor ↦ pepGramMatrix_isPepPrimalFeasible R hC h0 hv hu hg hor⟩
end VectorRealization

end Papers.arxiv_2609_38375
