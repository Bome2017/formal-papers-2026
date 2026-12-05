module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Alberto Padoan, Ivan
   Markovsky, Florian Dörfler, "Gaussian behaviors and stochastic data-driven control",
   arXiv:2607.15949 (v1), https://arxiv.org/abs/2607.15949. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2607_15949.Preliminaries

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Preliminaries: Deterministic Behaviors, Trajectory Partitioning, SPC, and DeePC

This module formalizes Subsections 2.3 and 2.4 of András Sasfi, Alberto Padoan, Ivan
Markovsky, and Florian Dörfler, *"Gaussian behaviors and stochastic data-driven control"*
(`arXiv:2607.15949v1`), under standard Lean axioms:

1. **Deterministic finite-horizon LTI behaviors**: `DeterministicBehavior`, `trajPrefix`,
   `trajShift`, `IsShiftInvariantBehavior`, `HasDataMatrixRepr`, `stateSpaceDeterministicBehavior`,
   and `isShiftInvariantBehavior_stateSpaceDeterministicBehavior`.
2. **Trajectory partitioning, SPC, and DeePC**: `trajectorySplitEquiv`, `pastDataBlock`,
   `futureInputDataBlock`, `futureOutputDataBlock`, `combineTrajectory`, `predictiveControlCost`,
   SPC (`subspacePredictor`, `IsSPCFeasible`, `IsSPCMinimizer`, `unique_isSPCMinimizer`), and
   DeePC (`IsDeePCFeasible`, `deepcProjReg`, `deepcObjective`, `IsDeePCMinimizer`,
   `isSPCFeasible_iff_exists_isDeePCFeasible_of_mulVec_injective`).
3. **Non-vacuity witnesses**: `benchmarkStochasticSystem`,
   `isShiftInvariantBehavior_benchmark`, and `benchmark_sigmaXi_weightedSqNorm_pos`.

## Source correspondence (`main.tex`)

- Subsection 2.3 (behavioral systems theory for deterministic LTI systems):
  `DeterministicBehavior`, `trajPrefix`, `trajShift`, `IsShiftInvariantBehavior`,
  `HasDataMatrixRepr`, `stateSpaceDeterministicBehavior`,
  `isShiftInvariantBehavior_stateSpaceDeterministicBehavior`.
- Subsection 2.4 (data-driven predictive control formulations: SPC, DeePC, and projection
  regularizer): `trajectorySplitEquiv`, `pastDataBlock`, `futureInputDataBlock`,
  `futureOutputDataBlock`, `combineTrajectory`, `predictiveControlCost`, `subspacePredictor`,
  `IsSPCFeasible`, `IsSPCMinimizer`, `IsDeePCFeasible`, `deepcProjReg`, `deepcObjective`,
  `IsDeePCMinimizer`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15949

open Matrix
open scoped InnerProductSpace MatrixOrder

private lemma convexOn_univ_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  change ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2; linarith

/-! ### 1. Deterministic Finite-Horizon LTI Behaviors -/

section DeterministicBehaviors

/-- Restricted deterministic finite-horizon behavior $\mathcal{B}_L \subseteq \mathbb{R}^{q L}$. -/
abbrev DeterministicBehavior (q L : ℕ) : Type := Submodule ℝ (EuclideanSpace ℝ (Fin (q * L)))

/-- Definitional unfolding of `DeterministicBehavior`. -/
theorem deterministicBehavior_def (q L : ℕ) :
    DeterministicBehavior q L = Submodule ℝ (EuclideanSpace ℝ (Fin (q * L))) := rfl

/-- Prefix restriction map $w_{[0, L]} \mapsto w_{[0, L-1]}$. -/
def trajPrefixLinearMap (q L : ℕ) :
    EuclideanSpace ℝ (Fin (q * (L + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q * L)) where
  toFun w := WithLp.toLp 2 fun k ↦ w (Fin.castLE (Nat.mul_le_mul_left q (Nat.le_succ L)) k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Prefix window $w_{[0, L-1]}$ of a length-$(L + 1)$ trajectory $w$. -/
def trajPrefix {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1)))) :
    EuclideanSpace ℝ (Fin (q * L)) := trajPrefixLinearMap q L w

/-- Definitional unfolding of `trajPrefix`. -/
theorem trajPrefix_def {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1)))) :
    trajPrefix w = trajPrefixLinearMap q L w := rfl

/-- Entrywise evaluation of `trajPrefix`. -/
@[simp, grind =] lemma trajPrefix_apply {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1))))
    (k : Fin (q * L)) :
    trajPrefix w k = w (Fin.castLE (Nat.mul_le_mul_left q (Nat.le_succ L)) k) := rfl

/-- Shifted window map $w_{[0, L]} \mapsto w_{[1, L]}$. -/
def trajShiftLinearMap (q L : ℕ) :
    EuclideanSpace ℝ (Fin (q * (L + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q * L)) where
  toFun w := WithLp.toLp 2 fun k ↦ w ⟨q + k.1, by have hk := k.2; nlinarith⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shifted window $w_{[1, L]}$ of a length-$(L + 1)$ trajectory $w$. -/
def trajShift {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1)))) :
    EuclideanSpace ℝ (Fin (q * L)) := trajShiftLinearMap q L w

/-- Definitional unfolding of `trajShift`. -/
theorem trajShift_def {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1)))) :
    trajShift w = trajShiftLinearMap q L w := rfl

/-- Entrywise evaluation of `trajShift`. -/
@[simp, grind =] lemma trajShift_apply {q L : ℕ} (w : EuclideanSpace ℝ (Fin (q * (L + 1))))
    (k : Fin (q * L)) : trajShift w k = w ⟨q + k.1, by have hk := k.2; nlinarith⟩ := rfl

/-- Shift-invariance predicate on a family of finite-horizon behaviors. -/
def IsShiftInvariantBehavior {q : ℕ} (B : (L : ℕ) → DeterministicBehavior q L) : Prop :=
  ∀ (L : ℕ) (w : EuclideanSpace ℝ (Fin (q * (L + 1)))),
    w ∈ B (L + 1) → trajPrefix w ∈ B L ∧ trajShift w ∈ B L

/-- Definitional unfolding of `IsShiftInvariantBehavior`. -/
theorem isShiftInvariantBehavior_def {q : ℕ} (B : (L : ℕ) → DeterministicBehavior q L) :
    IsShiftInvariantBehavior B ↔ ∀ (L : ℕ) (w : EuclideanSpace ℝ (Fin (q * (L + 1)))),
      w ∈ B (L + 1) → trajPrefix w ∈ B L ∧ trajShift w ∈ B L := Iff.rfl

/-- Data-matrix representation $\mathcal{B}_L = \mathrm{im}(W)$ of $\mathcal{B}_L$. -/
def HasDataMatrixRepr {q L D : ℕ} (B : DeterministicBehavior q L)
    (W : Matrix (Fin (q * L)) (Fin D) ℝ) : Prop := LinearMap.range W.toEuclideanLin = B

/-- Definitional unfolding of `HasDataMatrixRepr`. -/
theorem hasDataMatrixRepr_def {q L D : ℕ} (B : DeterministicBehavior q L)
    (W : Matrix (Fin (q * L)) (Fin D) ℝ) :
    HasDataMatrixRepr B W ↔ LinearMap.range W.toEuclideanLin = B := Iff.rfl

/-- Membership characterization for `LinearMap.range W.toEuclideanLin`. -/
theorem mem_range_toEuclideanLin_iff {M N : ℕ} (W : Matrix (Fin M) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    w ∈ LinearMap.range W.toEuclideanLin ↔
      ∃ g : EuclideanSpace ℝ (Fin N), W *ᵥ g.ofLp = w.ofLp := by
  simp only [LinearMap.mem_range, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg WithLp.ofLp hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, WithLp.ofLp_injective 2 hg⟩⟩

/-- Deterministic discrete-time state rollout $x_{t+1} = A x_t + B u_t$. -/
def detStateSeq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ detStateSeq A B x₀ u t + B *ᵥ u t

private lemma detStateSeq_add {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : ℕ → Fin m → ℝ) (t : ℕ) :
    detStateSeq A B (x₁ + x₂) (u₁ + u₂) t =
      detStateSeq A B x₁ u₁ t + detStateSeq A B x₂ u₂ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [detStateSeq, ih, Pi.add_apply, mulVec_add]; abel

private lemma detStateSeq_smul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (c : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    detStateSeq A B (c • x₀) (c • u) t = c • detStateSeq A B x₀ u t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [detStateSeq, ih, Pi.smul_apply, mulVec_smul, smul_add]

/-- Joint time-and-channel coordinate equivalence `Fin L × (Fin m ⊕ Fin p) ≃ Fin ((m + p) * L)`. -/
def stepJointEquiv (m p L : ℕ) : Fin L × (Fin m ⊕ Fin p) ≃ Fin ((m + p) * L) :=
  (Equiv.prodCongr (Equiv.refl (Fin L)) finSumFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm L (m + p))))

private lemma stepJointEquiv_apply_val (m p L : ℕ) (t : Fin L) (s : Fin m ⊕ Fin p) :
    (stepJointEquiv m p L (t, s)).1 = finSumFinEquiv s + (m + p) * t.1 := rfl

/-- Linear trajectory rollout map $(x_0, u) \mapsto w_{[0, L-1]}$ for $(A, B, C, D)$. -/
def stateSpaceTrajMap {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ) :
    ((Fin n → ℝ) × (ℕ → Fin m → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin ((m + p) * L)) where
  toFun xu := WithLp.toLp 2 fun k ↦
    let ts := (stepJointEquiv m p L).symm k
    Sum.elim (xu.2 ts.1.1)
      (fun i ↦ (C *ᵥ detStateSeq A B xu.1 xu.2 ts.1.1 + D *ᵥ xu.2 ts.1.1) i) ts.2
  map_add' xu₁ xu₂ := by
    ext k; rcases hts : (stepJointEquiv m p L).symm k with ⟨t, i | j⟩
    · simp [hts]
    · simp only [hts, WithLp.ofLp_add, Pi.add_apply, Sum.elim_inr,
        Prod.fst_add, Prod.snd_add, detStateSeq_add, mulVec_add]; ring
  map_smul' c xu := by
    ext k; rcases hts : (stepJointEquiv m p L).symm k with ⟨t, i | j⟩
    · simp [hts]
    · simp only [hts, WithLp.ofLp_smul, Sum.elim_inr, Prod.smul_fst, Prod.smul_snd,
        detStateSeq_smul, Pi.smul_apply, mulVec_smul, Pi.add_apply, smul_eq_mul,
        RingHom.id_apply, mul_add]

/-- Finite-horizon deterministic LTI behavior induced by $(A, B, C, D)$. -/
def stateSpaceDeterministicBehavior {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ) : DeterministicBehavior (m + p) L :=
  LinearMap.range (stateSpaceTrajMap A B C D L)

/-- Definitional unfolding of `stateSpaceDeterministicBehavior`. -/
theorem stateSpaceDeterministicBehavior_def {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (L : ℕ) :
    stateSpaceDeterministicBehavior A B C D L = LinearMap.range (stateSpaceTrajMap A B C D L) :=
  rfl

private lemma stepJointEquiv_symm_castLE (m p L : ℕ) (k : Fin ((m + p) * L)) :
    (stepJointEquiv m p (L + 1)).symm
        (Fin.castLE (Nat.mul_le_mul_left (m + p) (Nat.le_succ L)) k) =
      ⟨Fin.castLE (Nat.le_succ L) ((stepJointEquiv m p L).symm k).1,
        ((stepJointEquiv m p L).symm k).2⟩ := by
  refine (stepJointEquiv m p (L + 1)).injective ?_; rw [Equiv.apply_symm_apply]
  have hL := congrArg Fin.val (Equiv.apply_symm_apply (stepJointEquiv m p L) k)
  ext; rw [stepJointEquiv_apply_val, Fin.val_castLE, ← hL, stepJointEquiv_apply_val, Fin.val_castLE]

private lemma stepJointEquiv_symm_shift (m p L : ℕ) (k : Fin ((m + p) * L))
    (hk : m + p + k.1 < (m + p) * (L + 1)) :
    (stepJointEquiv m p (L + 1)).symm ⟨m + p + k.1, hk⟩ =
      ⟨((stepJointEquiv m p L).symm k).1.succ, ((stepJointEquiv m p L).symm k).2⟩ := by
  refine (stepJointEquiv m p (L + 1)).injective ?_; rw [Equiv.apply_symm_apply]
  have hL := congrArg Fin.val (Equiv.apply_symm_apply (stepJointEquiv m p L) k)
  rw [stepJointEquiv_apply_val] at hL
  ext; rw [stepJointEquiv_apply_val, Fin.val_succ]; dsimp only; linarith

/-- Any state-space trajectory family `stateSpaceDeterministicBehavior` is shift-invariant. -/
theorem isShiftInvariantBehavior_stateSpaceDeterministicBehavior {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsShiftInvariantBehavior (stateSpaceDeterministicBehavior A B C D) := by
  intro L w hw; rcases hw with ⟨⟨x₀, u⟩, rfl⟩
  refine ⟨⟨⟨x₀, u⟩, ?_⟩, ⟨⟨A *ᵥ x₀ + B *ᵥ u 0, fun t ↦ u (t + 1)⟩, ?_⟩⟩
  · ext k; simp only [trajPrefix_apply, stateSpaceTrajMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, stepJointEquiv_symm_castLE, Fin.val_castLE]
  · ext k
    have hstate : ∀ t : ℕ, detStateSeq A B (A *ᵥ x₀ + B *ᵥ u 0) (fun s ↦ u (s + 1)) t =
        detStateSeq A B x₀ u (t + 1) := by
      intro t; induction t with | zero => rfl | succ t ih => simp only [detStateSeq, ih]
    symm; rw [trajShift_apply]
    simp only [stateSpaceTrajMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      stepJointEquiv_symm_shift]
    rcases ((stepJointEquiv m p L).symm k).2 with i | j <;> simp [hstate]

end DeterministicBehaviors

/-! ### 2. Trajectory Partitioning and Predictive Control Formulations -/

section PredictiveControl

/-- Trajectory-partition equivalence into $(w_{\mathrm{ini}}, u_{\mathrm{f}}, y_{\mathrm{f}})$. -/
def trajectorySplitEquiv (m p Tini Tf : ℕ) :
    (Fin Tini × (Fin m ⊕ Fin p)) ⊕ (Fin Tf × Fin m) ⊕ (Fin Tf × Fin p) ≃
      Fin ((m + p) * (Tini + Tf)) :=
  let ePast : Fin Tini × (Fin m ⊕ Fin p) ≃ Fin (Tini * (m + p)) :=
    (Equiv.prodCongr (Equiv.refl (Fin Tini)) finSumFinEquiv).trans finProdFinEquiv
  let eFut : (Fin Tf × Fin m) ⊕ (Fin Tf × Fin p) ≃ Fin (Tf * m + Tf * p) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  ((Equiv.sumCongr ePast eFut).trans finSumFinEquiv).trans (finCongr (by ring))

/-- Definitional unfolding of `trajectorySplitEquiv`. -/
theorem trajectorySplitEquiv_def (m p Tini Tf : ℕ) :
    trajectorySplitEquiv m p Tini Tf =
      ((Equiv.sumCongr
        ((Equiv.prodCongr (Equiv.refl (Fin Tini)) finSumFinEquiv).trans finProdFinEquiv)
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv).trans (finCongr (by ring)) := rfl

/-- Index formula on past input coordinates under `trajectorySplitEquiv`. -/
@[simp, grind =] lemma trajectorySplitEquiv_inl_inl (m p Tini Tf : ℕ) (t : Fin Tini) (i : Fin m) :
    (trajectorySplitEquiv m p Tini Tf (Sum.inl (t, Sum.inl i))).1 = t.1 * (m + p) + i.1 := by
  simp [trajectorySplitEquiv]; ring

/-- Index formula on past output coordinates under `trajectorySplitEquiv`. -/
@[simp, grind =] lemma trajectorySplitEquiv_inl_inr (m p Tini Tf : ℕ) (t : Fin Tini) (j : Fin p) :
    (trajectorySplitEquiv m p Tini Tf (Sum.inl (t, Sum.inr j))).1 =
      t.1 * (m + p) + (m + j.1) := by
  simp [trajectorySplitEquiv]; ring

/-- Index formula on future input coordinates under `trajectorySplitEquiv`. -/
@[simp, grind =] lemma trajectorySplitEquiv_inr_inl (m p Tini Tf : ℕ) (t : Fin Tf) (i : Fin m) :
    (trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inl (t, i)))).1 =
      Tini * (m + p) + (t.1 * m + i.1) := by simp [trajectorySplitEquiv]; ring

/-- Index formula on future output coordinates under `trajectorySplitEquiv`. -/
@[simp, grind =] lemma trajectorySplitEquiv_inr_inr (m p Tini Tf : ℕ) (t : Fin Tf) (j : Fin p) :
    (trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inr (t, j)))).1 =
      Tini * (m + p) + (Tf * m + (t.1 * p + j.1)) := by simp [trajectorySplitEquiv]; ring

/-- Row index equivalence between `Fin Tini × (Fin m ⊕ Fin p)` and `Fin ((m + p) * Tini)`. -/
def pastRowEquiv (m p Tini : ℕ) : Fin Tini × (Fin m ⊕ Fin p) ≃ Fin ((m + p) * Tini) :=
  (Equiv.prodCongr (Equiv.refl (Fin Tini)) finSumFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm Tini (m + p))))

/-- Row index equivalence between `Fin Tf × Fin m` and `Fin (m * Tf)`. -/
def futureInputRowEquiv (m Tf : ℕ) : Fin Tf × Fin m ≃ Fin (m * Tf) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm Tf m))

/-- Row index equivalence between `Fin Tf × Fin p` and `Fin (p * Tf)`. -/
def futureOutputRowEquiv (p Tf : ℕ) : Fin Tf × Fin p ≃ Fin (p * Tf) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm Tf p))

/-- Row embedding of past trajectory indices into full trajectory indices. -/
def pastRowEmbedding (m p Tini Tf : ℕ) :
    Fin ((m + p) * Tini) ↪ Fin ((m + p) * (Tini + Tf)) where
  toFun k := trajectorySplitEquiv m p Tini Tf (Sum.inl ((pastRowEquiv m p Tini).symm k))
  inj' _ _ h := (pastRowEquiv m p Tini).symm.injective
    (Sum.inl.inj ((trajectorySplitEquiv m p Tini Tf).injective h))

/-- Entrywise evaluation of `pastRowEmbedding`. -/
@[grind =] lemma pastRowEmbedding_apply (m p Tini Tf : ℕ) (k : Fin ((m + p) * Tini)) :
    pastRowEmbedding m p Tini Tf k =
      trajectorySplitEquiv m p Tini Tf (Sum.inl ((pastRowEquiv m p Tini).symm k)) := rfl

/-- Row embedding of future input indices into full trajectory indices. -/
def futureInputRowEmbedding (m p Tini Tf : ℕ) :
    Fin (m * Tf) ↪ Fin ((m + p) * (Tini + Tf)) where
  toFun k :=
    trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inl ((futureInputRowEquiv m Tf).symm k)))
  inj' _ _ h := (futureInputRowEquiv m Tf).symm.injective
    (Sum.inl.inj (Sum.inr.inj ((trajectorySplitEquiv m p Tini Tf).injective h)))

/-- Entrywise evaluation of `futureInputRowEmbedding`. -/
@[grind =] lemma futureInputRowEmbedding_apply (m p Tini Tf : ℕ) (k : Fin (m * Tf)) :
    futureInputRowEmbedding m p Tini Tf k =
      trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inl ((futureInputRowEquiv m Tf).symm k))) :=
  rfl

/-- Row embedding of future output indices into full trajectory indices. -/
def futureOutputRowEmbedding (m p Tini Tf : ℕ) :
    Fin (p * Tf) ↪ Fin ((m + p) * (Tini + Tf)) where
  toFun k :=
    trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inr ((futureOutputRowEquiv p Tf).symm k)))
  inj' _ _ h := (futureOutputRowEquiv p Tf).symm.injective
    (Sum.inr.inj (Sum.inr.inj ((trajectorySplitEquiv m p Tini Tf).injective h)))

/-- Entrywise evaluation of `futureOutputRowEmbedding`. -/
@[grind =] lemma futureOutputRowEmbedding_apply (m p Tini Tf : ℕ) (k : Fin (p * Tf)) :
    futureOutputRowEmbedding m p Tini Tf k =
      trajectorySplitEquiv m p Tini Tf (Sum.inr (Sum.inr ((futureOutputRowEquiv p Tf).symm k))) :=
  rfl

/-- Past trajectory data block $W_{\mathrm{p}} \in \mathbb{R}^{(m + p) T_{\mathrm{ini}} \times
      D}$. -/
def pastDataBlock {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    Matrix (Fin ((m + p) * Tini)) (Fin D) ℝ := W.submatrix (pastRowEmbedding m p Tini Tf) id

/-- Definitional unfolding of `pastDataBlock`. -/
theorem pastDataBlock_def {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    pastDataBlock W = W.submatrix (pastRowEmbedding m p Tini Tf) id := rfl

/-- Entrywise evaluation of `pastDataBlock`. -/
@[simp, grind =] lemma pastDataBlock_apply {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (k : Fin ((m + p) * Tini)) (j : Fin D) :
    pastDataBlock W k j = W (pastRowEmbedding m p Tini Tf k) j := rfl

/-- Future input data block $U_{\mathrm{f}} \in \mathbb{R}^{m T_{\mathrm{f}} \times D}$. -/
def futureInputDataBlock {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    Matrix (Fin (m * Tf)) (Fin D) ℝ := W.submatrix (futureInputRowEmbedding m p Tini Tf) id

/-- Definitional unfolding of `futureInputDataBlock`. -/
theorem futureInputDataBlock_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    futureInputDataBlock W = W.submatrix (futureInputRowEmbedding m p Tini Tf) id := rfl

/-- Entrywise evaluation of `futureInputDataBlock`. -/
@[simp, grind =] lemma futureInputDataBlock_apply {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (k : Fin (m * Tf)) (j : Fin D) :
    futureInputDataBlock W k j = W (futureInputRowEmbedding m p Tini Tf k) j := rfl

/-- Future output data block $Y_{\mathrm{f}} \in \mathbb{R}^{p T_{\mathrm{f}} \times D}$. -/
def futureOutputDataBlock {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    Matrix (Fin (p * Tf)) (Fin D) ℝ := W.submatrix (futureOutputRowEmbedding m p Tini Tf) id

/-- Definitional unfolding of `futureOutputDataBlock`. -/
theorem futureOutputDataBlock_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    futureOutputDataBlock W = W.submatrix (futureOutputRowEmbedding m p Tini Tf) id := rfl

/-- Entrywise evaluation of `futureOutputDataBlock`. -/
@[simp, grind =] lemma futureOutputDataBlock_apply {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (k : Fin (p * Tf)) (j : Fin D) :
    futureOutputDataBlock W k j = W (futureOutputRowEmbedding m p Tini Tf k) j := rfl

/-- Vertical block concatenation of two matrices sharing the same column index type. -/
def stackRows {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₁ ⊕ m₂) n ℝ := Matrix.of (Sum.elim A B)

/-- Definitional unfolding of `stackRows`. -/
theorem stackRows_def {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    stackRows A B = Matrix.of (Sum.elim A B) := rfl

/-- Entrywise evaluation of `stackRows` on the top block. -/
@[simp, grind =] lemma stackRows_apply_inl {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ)
    (B : Matrix m₂ n ℝ) (i : m₁) (j : n) : stackRows A B (Sum.inl i) j = A i j := rfl

/-- Entrywise evaluation of `stackRows` on the bottom block. -/
@[simp, grind =] lemma stackRows_apply_inr {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ)
    (B : Matrix m₂ n ℝ) (i : m₂) (j : n) : stackRows A B (Sum.inr i) j = B i j := rfl

/-- Action of `stackRows A B` on a column vector `x`. -/
lemma stackRows_mulVec {m₁ m₂ n : Type*} [Fintype n] (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (x : n → ℝ) : stackRows A B *ᵥ x = Sum.elim (A *ᵥ x) (B *ᵥ x) := by ext (i | i) <;> rfl

/-- Concatenated trajectory vector
$w = [w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top \ y_{\mathrm{f}}^\top]^\top$. -/
def combineTrajectory {m p Tini Tf : ℕ} (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) :
    EuclideanSpace ℝ (Fin ((m + p) * (Tini + Tf))) :=
  WithLp.toLp 2 fun k ↦
    match (trajectorySplitEquiv m p Tini Tf).symm k with
    | Sum.inl idx => wi (pastRowEquiv m p Tini idx)
    | Sum.inr (Sum.inl idx) => uf (futureInputRowEquiv m Tf idx)
    | Sum.inr (Sum.inr idx) => yf (futureOutputRowEquiv p Tf idx)

/-- Definitional unfolding of `combineTrajectory`. -/
theorem combineTrajectory_def {m p Tini Tf : ℕ} (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) :
    combineTrajectory wi uf yf =
      WithLp.toLp 2 fun k ↦
        match (trajectorySplitEquiv m p Tini Tf).symm k with
        | Sum.inl idx => wi (pastRowEquiv m p Tini idx)
        | Sum.inr (Sum.inl idx) => uf (futureInputRowEquiv m Tf idx)
        | Sum.inr (Sum.inr idx) => yf (futureOutputRowEquiv p Tf idx) := rfl

/-- Past block extraction from `combineTrajectory` recovers $w_{\mathrm{ini}}$. -/
@[simp, grind =] lemma combineTrajectory_past {m p Tini Tf : ℕ}
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini))) (uf : EuclideanSpace ℝ (Fin (m * Tf)))
    (yf : EuclideanSpace ℝ (Fin (p * Tf))) (k : Fin ((m + p) * Tini)) :
    combineTrajectory wi uf yf (pastRowEmbedding m p Tini Tf k) = wi k := by
  simp [combineTrajectory_def, pastRowEmbedding_apply]

/-- Future input block extraction from `combineTrajectory` recovers $u_{\mathrm{f}}$. -/
@[simp, grind =] lemma combineTrajectory_futureInput {m p Tini Tf : ℕ}
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini))) (uf : EuclideanSpace ℝ (Fin (m * Tf)))
    (yf : EuclideanSpace ℝ (Fin (p * Tf))) (k : Fin (m * Tf)) :
    combineTrajectory wi uf yf (futureInputRowEmbedding m p Tini Tf k) = uf k := by
  simp [combineTrajectory_def, futureInputRowEmbedding_apply]

/-- Future output block extraction from `combineTrajectory` recovers $y_{\mathrm{f}}$. -/
@[simp, grind =] lemma combineTrajectory_futureOutput {m p Tini Tf : ℕ}
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini))) (uf : EuclideanSpace ℝ (Fin (m * Tf)))
    (yf : EuclideanSpace ℝ (Fin (p * Tf))) (k : Fin (p * Tf)) :
    combineTrajectory wi uf yf (futureOutputRowEmbedding m p Tini Tf k) = yf k := by
  simp [combineTrajectory_def, futureOutputRowEmbedding_apply]

/-- Block-row equivalence
$W g = [w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top \ y_{\mathrm{f}}^\top]^\top$
if and only if $W_{\mathrm{p}} g = w_{\mathrm{ini}}$, $U_{\mathrm{f}} g = u_{\mathrm{f}}$, and
$Y_{\mathrm{f}} g = y_{\mathrm{f}}$. -/
theorem mulVec_eq_combineTrajectory_iff {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) :
    W *ᵥ g.ofLp = (combineTrajectory wi uf yf).ofLp ↔
      pastDataBlock W *ᵥ g.ofLp = wi.ofLp ∧
        futureInputDataBlock W *ᵥ g.ofLp = uf.ofLp ∧
        futureOutputDataBlock W *ᵥ g.ofLp = yf.ofLp := by
  constructor
  · intro h
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · have hk := congrFun h (pastRowEmbedding m p Tini Tf k)
      rw [combineTrajectory_past] at hk; exact hk
    · have hk := congrFun h (futureInputRowEmbedding m p Tini Tf k)
      rw [combineTrajectory_futureInput] at hk; exact hk
    · have hk := congrFun h (futureOutputRowEmbedding m p Tini Tf k)
      rw [combineTrajectory_futureOutput] at hk; exact hk
  · rintro ⟨hp, hu, hy⟩; ext k
    have hk : k = trajectorySplitEquiv m p Tini Tf
        ((trajectorySplitEquiv m p Tini Tf).symm k) := (Equiv.apply_symm_apply _ k).symm
    rcases hsplit : (trajectorySplitEquiv m p Tini Tf).symm k with idx | idx | idx
    · have hk' : k = pastRowEmbedding m p Tini Tf (pastRowEquiv m p Tini idx) := by
        rw [pastRowEmbedding_apply, Equiv.symm_apply_apply, ← hsplit]; exact hk
      rw [hk', combineTrajectory_past]; exact congrFun hp _
    · have hk' : k = futureInputRowEmbedding m p Tini Tf (futureInputRowEquiv m Tf idx) := by
        rw [futureInputRowEmbedding_apply, Equiv.symm_apply_apply, ← hsplit]; exact hk
      rw [hk', combineTrajectory_futureInput]; exact congrFun hu _
    · have hk' : k = futureOutputRowEmbedding m p Tini Tf (futureOutputRowEquiv p Tf idx) := by
        rw [futureOutputRowEmbedding_apply, Equiv.symm_apply_apply, ← hsplit]; exact hk
      rw [hk', combineTrajectory_futureOutput]; exact congrFun hy _

/-- Quadratic tracking cost
$J(u_{\mathrm{f}}, y_{\mathrm{f}}) = \|u_{\mathrm{f}} - u_{\mathrm{ref}}\|_R^2 +
\|y_{\mathrm{f}} - y_{\mathrm{ref}}\|_Q^2$. -/
noncomputable def predictiveControlCost {mTf pTf : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) : ℝ :=
  weightedSqNorm R (uf - ur) + weightedSqNorm Q (yf - yr)

/-- Definitional unfolding of `predictiveControlCost`. -/
theorem predictiveControlCost_def {mTf pTf : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) :
    predictiveControlCost ur yr R Q uf yf =
      weightedSqNorm R (uf - ur) + weightedSqNorm Q (yf - yr) := rfl

/-- Nonnegativity of `predictiveControlCost` for $R \succeq 0$ and $Q \succeq 0$. -/
theorem predictiveControlCost_nonneg {mTf pTf : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (hR : R.PosSemidef)
    (Q : Matrix (Fin pTf) (Fin pTf) ℝ) (hQ : Q.PosSemidef)
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf)) :
    0 ≤ predictiveControlCost ur yr R Q uf yf :=
  add_nonneg (weightedSqNorm_nonneg R hR _) (weightedSqNorm_nonneg Q hQ _)

private lemma affine_sub_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₁ x₂ r : E) {a b : ℝ} (hab : a + b = 1) :
    a • x₁ + b • x₂ - r = a • (x₁ - r) + b • (x₂ - r) := by
  rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]

/-- Joint convexity of $(u_{\mathrm{f}}, y_{\mathrm{f}}) \mapsto J(u_{\mathrm{f}}, y_{\mathrm{f}})$
for $R \succeq 0$ and $Q \succeq 0$. -/
theorem convexOn_predictiveControlCost {mTf pTf : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (hR : R.PosSemidef)
    (Q : Matrix (Fin pTf) (Fin pTf) ℝ) (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin mTf) × EuclideanSpace ℝ (Fin pTf) ↦
        predictiveControlCost ur yr R Q w.1 w.2) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp only [predictiveControlCost_def, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, affine_sub_convex_comb w₁.1 w₂.1 ur hab, affine_sub_convex_comb w₁.2 w₂.2 yr hab]
  have hU := (convexOn_weightedSqNorm R hR).2
    (Set.mem_univ (w₁.1 - ur)) (Set.mem_univ (w₂.1 - ur)) ha hb hab
  have hY := (convexOn_weightedSqNorm Q hQ).2
    (Set.mem_univ (w₁.2 - yr)) (Set.mem_univ (w₂.2 - yr)) ha hb hab
  simp only [smul_eq_mul] at hU hY; linarith

/-- Joint strict convexity of
$(u_{\mathrm{f}}, y_{\mathrm{f}}) \mapsto J(u_{\mathrm{f}}, y_{\mathrm{f}})$ for $R \succ 0$ and
$Q \succ 0$. -/
theorem strictConvexOn_predictiveControlCost {mTf pTf : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (hR : R.PosDef)
    (Q : Matrix (Fin pTf) (Fin pTf) ℝ) (hQ : Q.PosDef) :
    StrictConvexOn ℝ Set.univ
      (fun w : EuclideanSpace ℝ (Fin mTf) × EuclideanSpace ℝ (Fin pTf) ↦
        predictiveControlCost ur yr R Q w.1 w.2) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hw a b ha hb hab ↦ ?_⟩
  simp only [predictiveControlCost_def, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul, affine_sub_convex_comb w₁.1 w₂.1 ur hab, affine_sub_convex_comb w₁.2 w₂.2 yr hab]
  by_cases h1 : w₁.1 = w₂.1
  · have h2 : w₁.2 - yr ≠ w₂.2 - yr := fun h ↦
      hw (Prod.ext h1 (by rw [← sub_add_cancel w₁.2 yr, h, sub_add_cancel]))
    have hU := (convexOn_weightedSqNorm R hR.posSemidef).2
      (Set.mem_univ (w₁.1 - ur)) (Set.mem_univ (w₂.1 - ur)) ha.le hb.le hab
    have hY := (strictConvexOn_weightedSqNorm Q hQ).2
      (Set.mem_univ (w₁.2 - yr)) (Set.mem_univ (w₂.2 - yr)) h2 ha hb hab
    simp only [smul_eq_mul] at hU hY; linarith
  · have h1' : w₁.1 - ur ≠ w₂.1 - ur := fun h ↦
      h1 (by rw [← sub_add_cancel w₁.1 ur, h, sub_add_cancel])
    have hU := (strictConvexOn_weightedSqNorm R hR).2
      (Set.mem_univ (w₁.1 - ur)) (Set.mem_univ (w₂.1 - ur)) h1' ha hb hab
    have hY := (convexOn_weightedSqNorm Q hQ.posSemidef).2
      (Set.mem_univ (w₁.2 - yr)) (Set.mem_univ (w₂.2 - yr)) ha.le hb.le hab
    simp only [smul_eq_mul] at hU hY; linarith

/-- Subspace predictor map
$(w_{\mathrm{ini}}, u_{\mathrm{f}}) \mapsto
Y_{\mathrm{f}} \begin{bmatrix} W_{\mathrm{p}} \\ U_{\mathrm{f}} \end{bmatrix}^\dagger
\begin{bmatrix} w_{\mathrm{ini}} \\ u_{\mathrm{f}} \end{bmatrix}$. -/
noncomputable def subspacePredictor {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) : EuclideanSpace ℝ (Fin (p * Tf)) :=
  WithLp.toLp 2 ((futureOutputDataBlock W *
    (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv) *ᵥ
      Sum.elim wi.ofLp uf.ofLp)

/-- Definitional unfolding of `subspacePredictor`. -/
theorem subspacePredictor_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini))) (uf : EuclideanSpace ℝ (Fin (m * Tf))) :
    subspacePredictor W wi uf = WithLp.toLp 2 ((futureOutputDataBlock W *
      (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv) *ᵥ
        Sum.elim wi.ofLp uf.ofLp) := rfl

/-- Feasibility predicate for Subspace Predictive Control (SPC): $u_{\mathrm{f}} \in \mathcal{U}$,
$y_{\mathrm{f}} \in \mathcal{Y}$, and
$y_{\mathrm{f}} = Y_{\mathrm{f}} [W_{\mathrm{p}}^\top \ U_{\mathrm{f}}^\top]^\top{}^\dagger
[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top]^\top$. -/
def IsSPCFeasible {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) : Prop :=
  uf ∈ Uset ∧ yf ∈ Yset ∧ yf = subspacePredictor W wi uf

/-- Definitional unfolding of `IsSPCFeasible`. -/
theorem isSPCFeasible_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) :
    IsSPCFeasible W wi Uset Yset uf yf ↔
      uf ∈ Uset ∧ yf ∈ Yset ∧ yf = subspacePredictor W wi uf := Iff.rfl

private lemma subspacePredictor_convex_comb {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin (m * Tf))) {a b : ℝ} (hab : a + b = 1) :
    subspacePredictor W wi (a • u₁ + b • u₂) =
      a • subspacePredictor W wi u₁ + b • subspacePredictor W wi u₂ := by
  ext k
  have hsum : Sum.elim wi.ofLp (a • u₁.ofLp + b • u₂.ofLp) =
      a • Sum.elim wi.ofLp u₁.ofLp + b • Sum.elim wi.ofLp u₂.ofLp := by
    ext (i | j)
    · simp only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      calc wi i = (a + b) * wi i := by rw [hab, one_mul]
        _ = a * wi i + b * wi i := add_mul a b (wi i)
    · simp
  simp only [subspacePredictor_def, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    hsum, mulVec_add, mulVec_smul]

/-- Convexity of the SPC feasible set when $\mathcal{U}$ and $\mathcal{Y}$ are convex. -/
theorem isSPCFeasible_convex {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    {Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))} (hU : Convex ℝ Uset)
    {Yset : Set (EuclideanSpace ℝ (Fin (p * Tf)))} (hY : Convex ℝ Yset) :
    Convex ℝ {w : EuclideanSpace ℝ (Fin (m * Tf)) × EuclideanSpace ℝ (Fin (p * Tf)) |
      IsSPCFeasible W wi Uset Yset w.1 w.2} := by
  rintro ⟨u₁, y₁⟩ ⟨hu₁, hy₁, hyEq₁⟩ ⟨u₂, y₂⟩ ⟨hu₂, hy₂, hyEq₂⟩ a b ha hb hab
  dsimp only at hu₁ hy₁ hyEq₁ hu₂ hy₂ hyEq₂
  change a • u₁ + b • u₂ ∈ Uset ∧ a • y₁ + b • y₂ ∈ Yset ∧
    a • y₁ + b • y₂ = subspacePredictor W wi (a • u₁ + b • u₂)
  refine ⟨hU hu₁ hu₂ ha hb hab, hY hy₁ hy₂ ha hb hab, ?_⟩
  rw [hyEq₁, hyEq₂, subspacePredictor_convex_comb W wi u₁ u₂ hab]

/-- Global optimality predicate for Subspace Predictive Control (SPC). -/
def IsSPCMinimizer {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) : Prop :=
  IsSPCFeasible W wi Uset Yset uf yf ∧
    ∀ uf' yf', IsSPCFeasible W wi Uset Yset uf' yf' →
      predictiveControlCost ur yr R Q uf yf ≤ predictiveControlCost ur yr R Q uf' yf'

/-- Definitional unfolding of `IsSPCMinimizer`. -/
theorem isSPCMinimizer_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf))) :
    IsSPCMinimizer W wi ur yr R Q Uset Yset uf yf ↔
      IsSPCFeasible W wi Uset Yset uf yf ∧
        ∀ uf' yf', IsSPCFeasible W wi Uset Yset uf' yf' →
          predictiveControlCost ur yr R Q uf yf ≤ predictiveControlCost ur yr R Q uf' yf' := Iff.rfl

/-- Uniqueness of the SPC minimizer when $\mathcal{U}, \mathcal{Y}$ are convex and
$R \succ 0, Q \succ 0$. -/
theorem unique_isSPCMinimizer {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (hR : R.PosDef)
    (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ) (hQ : Q.PosDef)
    {Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))} (hU : Convex ℝ Uset)
    {Yset : Set (EuclideanSpace ℝ (Fin (p * Tf)))} (hY : Convex ℝ Yset)
    {uf₁ uf₂ : EuclideanSpace ℝ (Fin (m * Tf))} {yf₁ yf₂ : EuclideanSpace ℝ (Fin (p * Tf))}
    (hmin₁ : IsSPCMinimizer W wi ur yr R Q Uset Yset uf₁ yf₁)
    (hmin₂ : IsSPCMinimizer W wi ur yr R Q Uset Yset uf₂ yf₂) :
    uf₁ = uf₂ ∧ yf₁ = yf₂ := by
  by_contra hne
  have hneProd : (uf₁, yf₁) ≠ (uf₂, yf₂) := fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hmid := (isSPCFeasible_convex W wi hU hY)
    (show (uf₁, yf₁) ∈ _ from hmin₁.1) (show (uf₂, yf₂) ∈ _ from hmin₂.1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsc := (strictConvexOn_predictiveControlCost ur yr R hR Q hQ).2
    (Set.mem_univ (uf₁, yf₁)) (Set.mem_univ (uf₂, yf₂)) hneProd
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle₁ := hmin₁.2 _ _ hmid
  have hle₂ := hmin₂.2 _ _ hmid
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hsc hle₁ hle₂
  linarith

/-- Feasibility predicate for Data-Enabled Predictive Control (DeePC):
$u_{\mathrm{f}} \in \mathcal{U}$, $y_{\mathrm{f}} \in \mathcal{Y}$, and
$[w_{\mathrm{ini}}^\top \ u_{\mathrm{f}}^\top \ y_{\mathrm{f}}^\top]^\top =
[W_{\mathrm{p}}^\top \ U_{\mathrm{f}}^\top \ Y_{\mathrm{f}}^\top]^\top g$. -/
def IsDeePCFeasible {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) : Prop :=
  uf ∈ Uset ∧ yf ∈ Yset ∧ pastDataBlock W *ᵥ g.ofLp = wi.ofLp ∧
    futureInputDataBlock W *ᵥ g.ofLp = uf.ofLp ∧ futureOutputDataBlock W *ᵥ g.ofLp = yf.ofLp

/-- Definitional unfolding of `IsDeePCFeasible`. -/
theorem isDeePCFeasible_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) :
    IsDeePCFeasible W wi Uset Yset uf yf g ↔
      uf ∈ Uset ∧ yf ∈ Yset ∧ pastDataBlock W *ᵥ g.ofLp = wi.ofLp ∧
        futureInputDataBlock W *ᵥ g.ofLp = uf.ofLp ∧
        futureOutputDataBlock W *ᵥ g.ofLp = yf.ofLp := Iff.rfl

/-- Full-trajectory characterization of `IsDeePCFeasible` via `combineTrajectory`. -/
theorem isDeePCFeasible_iff_combineTrajectory {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) :
    IsDeePCFeasible W wi Uset Yset uf yf g ↔
      uf ∈ Uset ∧ yf ∈ Yset ∧ W *ᵥ g.ofLp = (combineTrajectory wi uf yf).ofLp := by
  rw [isDeePCFeasible_def, mulVec_eq_combineTrajectory_iff]

/-- Convexity of the DeePC feasible set when $\mathcal{U}$ and $\mathcal{Y}$ are convex. -/
theorem isDeePCFeasible_convex {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    {Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))} (hU : Convex ℝ Uset)
    {Yset : Set (EuclideanSpace ℝ (Fin (p * Tf)))} (hY : Convex ℝ Yset) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin (m * Tf)) × EuclideanSpace ℝ (Fin (p * Tf)) ×
      EuclideanSpace ℝ (Fin D) | IsDeePCFeasible W wi Uset Yset z.1 z.2.1 z.2.2} := by
  rintro ⟨u₁, y₁, g₁⟩ ⟨hu₁, hy₁, hp₁, huf₁, hyf₁⟩
    ⟨u₂, y₂, g₂⟩ ⟨hu₂, hy₂, hp₂, huf₂, hyf₂⟩ a b ha hb hab
  change a • u₁ + b • u₂ ∈ Uset ∧ a • y₁ + b • y₂ ∈ Yset ∧
    pastDataBlock W *ᵥ (a • g₁ + b • g₂).ofLp = wi.ofLp ∧
    futureInputDataBlock W *ᵥ (a • g₁ + b • g₂).ofLp = (a • u₁ + b • u₂).ofLp ∧
    futureOutputDataBlock W *ᵥ (a • g₁ + b • g₂).ofLp = (a • y₁ + b • y₂).ofLp
  dsimp only at hp₁ huf₁ hyf₁ hp₂ huf₂ hyf₂
  refine ⟨hU hu₁ hu₂ ha hb hab, hY hy₁ hy₂ ha hb hab, ?_, ?_, ?_⟩
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
      mulVec_smul, hp₁, hp₂, ← add_smul, hab, one_smul]
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
      mulVec_smul, huf₁, huf₂]; rfl
  · rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
      mulVec_smul, hyf₁, hyf₂]; rfl

/-- Projection-based DeePC regularizer
$h(g) = \| (I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}) g \|_2^2$ where
$W_{\mathrm{pu}} = [W_{\mathrm{p}}^\top \ U_{\mathrm{f}}^\top]^\top$. -/
noncomputable def deepcProjReg {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) : ℝ :=
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  ‖((1 : Matrix (Fin D) (Fin D) ℝ) - Wpu.pinv * Wpu).toEuclideanLin g‖ ^ 2

/-- Definitional unfolding of `deepcProjReg`. -/
theorem deepcProjReg_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) :
    deepcProjReg W g = ‖((1 : Matrix (Fin D) (Fin D) ℝ) -
      (stackRows (pastDataBlock W) (futureInputDataBlock W)).pinv *
        stackRows (pastDataBlock W) (futureInputDataBlock W)).toEuclideanLin g‖ ^ 2 := rfl

/-- Nonnegativity of `deepcProjReg`. -/
theorem deepcProjReg_nonneg {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) :
    0 ≤ deepcProjReg W g := sq_nonneg _

/-- Quadratic form representation of `deepcProjReg` via the orthogonal projector
$P_\perp = I - W_{\mathrm{pu}}^\dagger W_{\mathrm{pu}}$. -/
theorem deepcProjReg_eq_weightedSqNorm {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) (g : EuclideanSpace ℝ (Fin D)) :
    let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
    let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
    deepcProjReg W g = weightedSqNorm Porth g := by
  intro Wpu Porth
  have hherm : Porth.IsHermitian := isHermitian_one.sub (Matrix.isHermitian_pinv_mul Wpu)
  have hidemp : Porth * Porth = Porth := by
    simp only [Porth, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]; abel
  have hsymm : Porth.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hherm
  rw [deepcProjReg_def, weightedSqNorm_def, ← real_inner_self_eq_norm_sq, hsymm _]
  congr 1
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hidemp]

/-- Convexity of the projection-based DeePC regularizer $g \mapsto h(g)$. -/
theorem convexOn_deepcProjReg {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ) :
    ConvexOn ℝ Set.univ (deepcProjReg W) := by
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  let Porth : Matrix (Fin D) (Fin D) ℝ := 1 - Wpu.pinv * Wpu
  rw [show deepcProjReg W = (fun u : EuclideanSpace ℝ (Fin D) ↦ ‖u‖ ^ 2) ∘ Porth.toEuclideanLin
    from funext (deepcProjReg_def W)]
  exact convexOn_univ_norm_sq.comp_linearMap Porth.toEuclideanLin

private lemma pinv_mul_self_eq_one_of_mulVec_injective {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] (A : Matrix M N ℝ) (hinj : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc]
  have hunit : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hinj
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- When $\begin{bmatrix} W_{\mathrm{p}} \\ U_{\mathrm{f}} \end{bmatrix}$ has full column rank,
the projection regularizer `deepcProjReg` vanishes identically. -/
theorem deepcProjReg_eq_zero_of_mulVec_injective {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (hinj : Function.Injective (stackRows (pastDataBlock W) (futureInputDataBlock W)).mulVec)
    (g : EuclideanSpace ℝ (Fin D)) : deepcProjReg W g = 0 := by
  simp [deepcProjReg_def, pinv_mul_self_eq_one_of_mulVec_injective _ hinj]

/-- Regularized DeePC objective $J(u_{\mathrm{f}}, y_{\mathrm{f}}) + \lambda_g \cdot h(g)$. -/
noncomputable def deepcObjective {mTf pTf D : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (lam : ℝ) (h : EuclideanSpace ℝ (Fin D) → ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf))
    (g : EuclideanSpace ℝ (Fin D)) : ℝ :=
  predictiveControlCost ur yr R Q uf yf + lam * h g

/-- Definitional unfolding of `deepcObjective`. -/
theorem deepcObjective_def {mTf pTf D : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (Q : Matrix (Fin pTf) (Fin pTf) ℝ)
    (lam : ℝ) (h : EuclideanSpace ℝ (Fin D) → ℝ)
    (uf : EuclideanSpace ℝ (Fin mTf)) (yf : EuclideanSpace ℝ (Fin pTf))
    (g : EuclideanSpace ℝ (Fin D)) :
    deepcObjective ur yr R Q lam h uf yf g =
      predictiveControlCost ur yr R Q uf yf + lam * h g := rfl

/-- Joint convexity of the DeePC objective when $R \succeq 0$, $Q \succeq 0$, $\lambda_g \ge 0$,
and $h$ is convex. -/
theorem convexOn_deepcObjective {mTf pTf D : ℕ}
    (ur : EuclideanSpace ℝ (Fin mTf)) (yr : EuclideanSpace ℝ (Fin pTf))
    (R : Matrix (Fin mTf) (Fin mTf) ℝ) (hR : R.PosSemidef)
    (Q : Matrix (Fin pTf) (Fin pTf) ℝ) (hQ : Q.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {h : EuclideanSpace ℝ (Fin D) → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin mTf) × EuclideanSpace ℝ (Fin pTf) ×
        EuclideanSpace ℝ (Fin D) ↦ deepcObjective ur yr R Q lam h z.1 z.2.1 z.2.2) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  change predictiveControlCost ur yr R Q (a • z₁.1 + b • z₂.1) (a • z₁.2.1 + b • z₂.2.1) +
      lam * h (a • z₁.2.2 + b • z₂.2.2) ≤
    a * (predictiveControlCost ur yr R Q z₁.1 z₁.2.1 + lam * h z₁.2.2) +
      b * (predictiveControlCost ur yr R Q z₂.1 z₂.2.1 + lam * h z₂.2.2)
  have hJ := (convexOn_predictiveControlCost ur yr R hR Q hQ).2
    (Set.mem_univ (z₁.1, z₁.2.1)) (Set.mem_univ (z₂.1, z₂.2.1)) ha hb hab
  have hh' := hh.2 (Set.mem_univ z₁.2.2) (Set.mem_univ z₂.2.2) ha hb hab
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hJ hh'
  have hlam' : lam * h (a • z₁.2.2 + b • z₂.2.2) ≤
      a * (lam * h z₁.2.2) + b * (lam * h z₂.2.2) :=
    (mul_le_mul_of_nonneg_left hh' hlam).trans_eq (by ring)
  linarith

/-- Joint convexity of the projection-regularized DeePC objective when $R \succeq 0$,
$Q \succeq 0$, and $\lambda_g \ge 0$. -/
theorem convexOn_deepcObjective_projReg {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (hR : R.PosSemidef)
    (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ) (hQ : Q.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun z : EuclideanSpace ℝ (Fin (m * Tf)) × EuclideanSpace ℝ (Fin (p * Tf)) ×
        EuclideanSpace ℝ (Fin D) ↦
        deepcObjective ur yr R Q lam (deepcProjReg W) z.1 z.2.1 z.2.2) :=
  convexOn_deepcObjective ur yr R hR Q hQ hlam (convexOn_deepcProjReg W)

/-- Global optimality predicate for Data-Enabled Predictive Control (DeePC). -/
def IsDeePCMinimizer {m p Tini Tf D : ℕ} (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (lam : ℝ) (h : EuclideanSpace ℝ (Fin D) → ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) : Prop :=
  IsDeePCFeasible W wi Uset Yset uf yf g ∧
    ∀ uf' yf' g', IsDeePCFeasible W wi Uset Yset uf' yf' g' →
      deepcObjective ur yr R Q lam h uf yf g ≤ deepcObjective ur yr R Q lam h uf' yf' g'

/-- Definitional unfolding of `IsDeePCMinimizer`. -/
theorem isDeePCMinimizer_def {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (ur : EuclideanSpace ℝ (Fin (m * Tf))) (yr : EuclideanSpace ℝ (Fin (p * Tf)))
    (R : Matrix (Fin (m * Tf)) (Fin (m * Tf)) ℝ) (Q : Matrix (Fin (p * Tf)) (Fin (p * Tf)) ℝ)
    (lam : ℝ) (h : EuclideanSpace ℝ (Fin D) → ℝ)
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (g : EuclideanSpace ℝ (Fin D)) :
    IsDeePCMinimizer W wi ur yr R Q lam h Uset Yset uf yf g ↔
      IsDeePCFeasible W wi Uset Yset uf yf g ∧
        ∀ uf' yf' g', IsDeePCFeasible W wi Uset Yset uf' yf' g' →
          deepcObjective ur yr R Q lam h uf yf g ≤ deepcObjective ur yr R Q lam h uf' yf' g' :=
  Iff.rfl

/-- When $\begin{bmatrix} W_{\mathrm{p}} \\ U_{\mathrm{f}} \end{bmatrix}$ has full column rank
and $\begin{bmatrix} w_{\mathrm{ini}} \\ u_{\mathrm{f}} \end{bmatrix}$ lies in its column space,
SPC feasibility coincides with existence of a DeePC generator $g$. -/
theorem isSPCFeasible_iff_exists_isDeePCFeasible_of_mulVec_injective {m p Tini Tf D : ℕ}
    (W : Matrix (Fin ((m + p) * (Tini + Tf))) (Fin D) ℝ)
    (wi : EuclideanSpace ℝ (Fin ((m + p) * Tini)))
    (Uset : Set (EuclideanSpace ℝ (Fin (m * Tf)))) (Yset : Set (EuclideanSpace ℝ (Fin (p * Tf))))
    (uf : EuclideanSpace ℝ (Fin (m * Tf))) (yf : EuclideanSpace ℝ (Fin (p * Tf)))
    (hinj : Function.Injective (stackRows (pastDataBlock W) (futureInputDataBlock W)).mulVec)
    (hrange : Sum.elim wi.ofLp uf.ofLp ∈
      LinearMap.range (stackRows (pastDataBlock W) (futureInputDataBlock W)).mulVecLin) :
    IsSPCFeasible W wi Uset Yset uf yf ↔
      ∃ g : EuclideanSpace ℝ (Fin D), IsDeePCFeasible W wi Uset Yset uf yf g := by
  let Wpu := stackRows (pastDataBlock W) (futureInputDataBlock W)
  have hpinv : Wpu.pinv * Wpu = 1 := pinv_mul_self_eq_one_of_mulVec_injective Wpu hinj
  obtain ⟨g₀, hg₀⟩ := hrange
  have hg₀' : Wpu *ᵥ g₀ = Sum.elim wi.ofLp uf.ofLp := hg₀
  have hsol : Wpu *ᵥ (Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp) = Sum.elim wi.ofLp uf.ofLp := by
    calc Wpu *ᵥ (Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp)
        = Wpu *ᵥ (Wpu.pinv *ᵥ (Wpu *ᵥ g₀)) := by rw [hg₀']
      _ = (Wpu * (Wpu.pinv * Wpu)) *ᵥ g₀ := by simp only [mulVec_mulVec]
      _ = Wpu *ᵥ g₀ := by rw [hpinv, Matrix.mul_one]
      _ = Sum.elim wi.ofLp uf.ofLp := hg₀'
  constructor
  · rintro ⟨hu, hy, rfl⟩
    refine ⟨WithLp.toLp 2 (Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp), hu, hy, ?_, ?_, ?_⟩
    · funext i; have hp := congrFun hsol (Sum.inl i)
      rw [stackRows_mulVec, Sum.elim_inl] at hp; exact hp
    · funext j; have huf := congrFun hsol (Sum.inr j)
      rw [stackRows_mulVec, Sum.elim_inr] at huf; exact huf
    · simp [subspacePredictor_def, Wpu, mulVec_mulVec]
  · rintro ⟨g, hu, hy, hp, huf, hyf⟩; refine ⟨hu, hy, ?_⟩
    have hg : g.ofLp = Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp := by
      have h1 : Wpu *ᵥ g.ofLp = Sum.elim wi.ofLp uf.ofLp := by
        rw [stackRows_mulVec]; ext (i | j)
        · exact congrFun hp i
        · exact congrFun huf j
      calc g.ofLp = (1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ g.ofLp := (one_mulVec g.ofLp).symm
        _ = (Wpu.pinv * Wpu) *ᵥ g.ofLp := by rw [hpinv]
        _ = Wpu.pinv *ᵥ (Wpu *ᵥ g.ofLp) := (mulVec_mulVec _ _ _).symm
        _ = Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp := by rw [h1]
    ext k; symm
    rw [subspacePredictor_def, WithLp.ofLp_toLp, ← mulVec_mulVec]
    change (futureOutputDataBlock W *ᵥ (Wpu.pinv *ᵥ Sum.elim wi.ofLp uf.ofLp)) k = yf.ofLp k
    rw [← hg]; exact congrFun hyf k

end PredictiveControl

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-degenerate $2$-state, $1$-input, $1$-output stochastic LTI state-space system
witnessing joint satisfiability of `StochasticStateSpace`. -/
noncomputable def benchmarkStochasticSystem : StochasticStateSpace 2 1 1 where
  A := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 2]]
  B := Matrix.of ![![0], ![1]]
  C := Matrix.of ![![1, 0]]
  D := 0
  SigmaXi := (1 / 10 : ℝ) • 1
  SigmaEta := (1 / 20 : ℝ) • 1
  sigmaXi_posSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  sigmaEta_posSemidef := Matrix.PosSemidef.one.smul (by norm_num)

/-- The benchmark stochastic system induces a shift-invariant deterministic behavior. -/
theorem isShiftInvariantBehavior_benchmark :
    IsShiftInvariantBehavior
      (stateSpaceDeterministicBehavior benchmarkStochasticSystem.A
        benchmarkStochasticSystem.B benchmarkStochasticSystem.C benchmarkStochasticSystem.D) :=
  isShiftInvariantBehavior_stateSpaceDeterministicBehavior _ _ _ _

/-- Non-degeneracy of the benchmark process noise covariance under `weightedSqNorm`. -/
theorem benchmark_sigmaXi_weightedSqNorm_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < weightedSqNorm benchmarkStochasticSystem.SigmaXi x :=
  weightedSqNorm_pos _ (Matrix.PosDef.one.smul (by norm_num)) hx

end Witnesses

end Papers.arxiv_2607_15949
