module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Eli Goldin, "A Note on
   Boosting Uncloneable Encryption in Microcrypt", arXiv:2605.27647,
   https://arxiv.org/abs/2605.27647. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27647.ExpandedScheme
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Pirate-Evaluation Compiler and Conditional-State Oracle Decomposition

Provides shared quantum-program compilation infrastructure reused across the plaintext-expansion
security proofs (Step A, Step B, and Corollary 3.8): CPTP tensor functoriality, entangled-state
advice interleaving, the concrete pirate-evaluation program `piratesEvalProg`, the exact
conditional-state mixture decomposition of `classicalOracleStep`, and slot-insertion wire
bijections.

## Main definitions

* `pirateWithDkProg`, `piratesEvalProg`: concrete `QProg` executing all `t'(λ)` pirates and
  checking unanimous agreement with `b` in 1 decision qubit.
* `insertSlotEquiv`: wire bijection inserting a single `w`-qubit slot at position `j < k`.

## Main results

* `CPTPChannel.tensor_comp`, `eval_interleave_foldTensor_appendAncilla`.
* `cost_piratesEvalProg_le`, `eval_piratesEvalProg_measureFirstBit`.
* `classicalOracleStep_eq_mixState`, `eval_reindex_insertSlotEquiv`.
-/

namespace Papers.arxiv_2605_27647

open scoped Matrix ComplexOrder BigOperators NNReal ENNReal Kronecker
open Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability QuantumEncScheme

public section

/-- Tensor functoriality of CPTP channels:
`(Φ₁ ∘ Ψ₁) ⊗ (Φ₂ ∘ Ψ₂) = (Φ₁ ⊗ Φ₂) ∘ (Ψ₁ ⊗ Ψ₂)`. -/
theorem CPTPChannel.tensor_comp {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    (Φ₁ : CPTPChannel β₁ γ₁) (Ψ₁ : CPTPChannel α₁ β₁)
    (Φ₂ : CPTPChannel β₂ γ₂) (Ψ₂ : CPTPChannel α₂ β₂) :
    (Φ₁.comp Ψ₁).tensor (Φ₂.comp Ψ₂) = (Φ₁.tensor Φ₂).comp (Ψ₁.tensor Ψ₂) := by
  have honLeft_comp :
      (Φ₁.comp Ψ₁).onLeft α₂ = (Φ₁.onLeft α₂).comp (Ψ₁.onLeft α₂) := by
    apply CPTPChannel.ext; ext M u v
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.onLeft_toLinearMap_apply]
    rfl
  have honRight_comp :
      CPTPChannel.onRight γ₁ (Φ₂.comp Ψ₂) =
        (CPTPChannel.onRight γ₁ Φ₂).comp (CPTPChannel.onRight γ₁ Ψ₂) := by
    apply CPTPChannel.ext; ext M u v
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.onRight_toLinearMap_apply]
    rfl
  have hcomm : (Φ₁.onLeft β₂).comp (CPTPChannel.onRight β₁ Ψ₂) =
      (CPTPChannel.onRight γ₁ Ψ₂).comp (Φ₁.onLeft α₂) := by
    rcases Φ₁.hasKraus with ⟨k₁, K₁, _, hK₁⟩
    rcases Ψ₂.hasKraus with ⟨k₂, K₂, _, hK₂⟩
    apply CPTPChannel.ext; ext M u v
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
      hK₁, hK₂, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    have hL : ∀ (f : Fin k₁ → β₁ → β₁ → Fin k₂ → α₂ → α₂ → ℂ),
        (∑ i, ∑ y₁, ∑ x₁, ∑ j, ∑ y₂, ∑ x₂, f i y₁ x₁ j y₂ x₂) =
        (∑ j, ∑ y₂, ∑ x₂, ∑ i, ∑ y₁, ∑ x₁, f i y₁ x₁ j y₂ x₂) := by
      intro f
      have h1 : ∀ i y₁, (∑ x₁, ∑ j, ∑ y₂, ∑ x₂, f i y₁ x₁ j y₂ x₂) =
          ∑ j, ∑ y₂, ∑ x₂, ∑ x₁, f i y₁ x₁ j y₂ x₂ := fun i y₁ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
      have h2 : ∀ i, (∑ y₁, ∑ j, ∑ y₂, ∑ x₂, ∑ x₁, f i y₁ x₁ j y₂ x₂) =
          ∑ j, ∑ y₂, ∑ x₂, ∑ y₁, ∑ x₁, f i y₁ x₁ j y₂ x₂ := fun i => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y₂ _ =>
      Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun x₁ _ => by ring
  rw [CPTPChannel.tensor_eq, CPTPChannel.tensor_eq, CPTPChannel.tensor_eq,
    honLeft_comp, honRight_comp, CPTPChannel.comp_assoc,
    ← CPTPChannel.comp_assoc (CPTPChannel.onRight γ₁ Ψ₂), ← hcomm,
    CPTPChannel.comp_assoc, ← CPTPChannel.comp_assoc]

/-- Interleaving `k` registers with `foldTensorStates k τ` and running `QProg.foldTensor k P`
implements `foldTensorChannel k` of the advice-appended individual channels on arbitrary (possibly
entangled) joint states. -/
theorem eval_interleave_foldTensor_appendAncilla {wR wA wO : ℕ} (k : ℕ)
    (P : Fin k → QProg (wR + wA) wO) (τ : Fin k → QubitState wA) :
    ((QProg.reindex (interleaveBlocksEquiv k wR wA)).comp (QProg.foldTensor k P)).eval.comp
        ((CPTPChannel.reindex (splitBitsEquiv (k * wR) (k * wA)).symm).comp
          (CPTPChannel.appendAncilla (foldTensorStates k τ))) =
      foldTensorChannel k (fun i =>
        (P i).eval.comp ((CPTPChannel.reindex (splitBitsEquiv wR wA).symm).comp
          (CPTPChannel.appendAncilla (τ i)))) := by
  induction k with
  | zero =>
    apply CPTPChannel.ext; ext M a b
    have ha : a = fun _ => false := funext fun i => absurd i.isLt (by simp)
    have hb : b = fun _ => false := funext fun i => absurd i.isLt (by simp)
    subst ha; subst hb
    rw [QProg.eval_comp, eval_foldTensor_eq, foldTensorChannel_zero, foldTensorChannel_zero,
      QProg.eval_reindex]
    simp only [CPTPChannel.comp_toLinearMap, LinearMap.comp_apply,
      CPTPChannel.reindex_toLinearMap_apply, CPTPChannel.appendAncilla_toLinearMap,
      Equiv.symm_symm, kroneckerMap_apply, foldTensorStates_mat, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    have h2 : ∀ z : Fin (0 * wR) → Bool, z = fun _ => false :=
      fun z => funext fun i => absurd i.isLt (by simp)
    simp [h2]
  | succ k ih =>
    let tailCh : CPTPChannel (Fin (k * wR) → Bool) (Fin (k * wO) → Bool) :=
      foldTensorChannel k (fun i =>
        (P i.castSucc).eval.comp ((CPTPChannel.reindex (splitBitsEquiv wR wA).symm).comp
          (CPTPChannel.appendAncilla (τ i.castSucc))))
    let lastCh : CPTPChannel (Fin wR → Bool) (Fin wO → Bool) :=
      (P (Fin.last k)).eval.comp ((CPTPChannel.reindex (splitBitsEquiv wR wA).symm).comp
        (CPTPChannel.appendAncilla (τ (Fin.last k))))
    have hih := ih (fun i => P i.castSucc) (fun i => τ i.castSucc)
    -- Factor the `(k + 1)`-block wiring before applying `(foldTensor k) ⊗ P_last`.
    let preL : CPTPChannel (Fin ((k + 1) * wR) → Bool)
        ((Fin (k * (wR + wA)) → Bool) × (Fin (wR + wA) → Bool)) :=
      ((CPTPChannel.reindex (splitBitsEquiv (k * (wR + wA)) (wR + wA))).comp
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k (wR + wA)))))).comp
        ((QProg.reindex (interleaveBlocksEquiv (k + 1) wR wA)).eval.comp
          ((CPTPChannel.reindex (splitBitsEquiv ((k + 1) * wR) ((k + 1) * wA)).symm).comp
            (CPTPChannel.appendAncilla (foldTensorStates (k + 1) τ))))
    let preR : CPTPChannel (Fin ((k + 1) * wR) → Bool)
        ((Fin (k * (wR + wA)) → Bool) × (Fin (wR + wA) → Bool)) :=
      (((QProg.reindex (interleaveBlocksEquiv k wR wA)).eval.comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * wR) (k * wA)).symm).comp
            (CPTPChannel.appendAncilla (foldTensorStates k fun i => τ i.castSucc)))).tensor
        ((CPTPChannel.reindex (splitBitsEquiv wR wA).symm).comp
          (CPTPChannel.appendAncilla (τ (Fin.last k))))).comp
        ((CPTPChannel.reindex (splitBitsEquiv (k * wR) wR)).comp
          (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k wR)))))
    have hpre : preL = preR := by
      apply CPTPChannel.ext; ext M u v
      -- Helper extracting the 4 components `(rHead, rLast, aHead, aLast)` from `(u1, u2)`.
      have hcoord : ∀ (p : (Fin (k * (wR + wA)) → Bool) × (Fin (wR + wA) → Bool)),
          let w := (bitEquiv (interleaveBlocksEquiv (k + 1) wR wA)).symm
            ((bitEquiv (finCongr (Nat.succ_mul k (wR + wA)))).symm
              ((splitBitsEquiv (k * (wR + wA)) (wR + wA)).symm p))
          let rw0 := (bitEquiv (finCongr (Nat.succ_mul k wR))).symm
            ((splitBitsEquiv (k * wR) wR).symm
              ((splitBitsEquiv (k * wR) (k * wA)
                ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm p.1)).1,
               (splitBitsEquiv wR wA p.2).1))
          let aw0 := (bitEquiv (finCongr (Nat.succ_mul k wA))).symm
            ((splitBitsEquiv (k * wA) wA).symm
              ((splitBitsEquiv (k * wR) (k * wA)
                ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm p.1)).2,
               (splitBitsEquiv wR wA p.2).2))
          (splitBitsEquiv ((k + 1) * wR) ((k + 1) * wA) w).1 = rw0 ∧
          (splitBitsEquiv ((k + 1) * wR) ((k + 1) * wA) w).2 = aw0 := by
        intro p
        rcases p with ⟨p1, p2⟩
        have hblk : ∀ (m a b : ℕ) (z : Fin (m * (a + b)) → Bool),
            (∀ (i : Fin m) (j : Fin a),
              (splitBitsEquiv (m * a) (m * b)
                ((bitEquiv (interleaveBlocksEquiv m a b)).symm z)).1
                ⟨i.val * a + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ =
              z ⟨i.val * (a + b) + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) ∧
            (∀ (i : Fin m) (j : Fin b),
              (splitBitsEquiv (m * a) (m * b)
                ((bitEquiv (interleaveBlocksEquiv m a b)).symm z)).2
                ⟨i.val * b + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ =
              z ⟨i.val * (a + b) + a + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) := by
          intro m a b z
          constructor
          · intro i j
            simp only [splitBitsEquiv_fst, bitEquiv_symm_apply,
              Fin.castAdd_mk]
            rw [interleaveBlocksEquiv_left i j]
          · intro i j
            simp only [splitBitsEquiv_snd, bitEquiv_symm_apply,
              Fin.natAdd_mk]
            rw [interleaveBlocksEquiv_right i j]
            exact congrArg z (Fin.ext (by dsimp; omega))
        rcases hblk (k + 1) wR wA
          ((bitEquiv (finCongr (Nat.succ_mul k (wR + wA)))).symm
            ((splitBitsEquiv (k * (wR + wA)) (wR + wA)).symm (p1, p2))) with ⟨hL1, hL2⟩
        rcases hblk k wR wA p1 with ⟨hK1, hK2⟩
        constructor <;> ext idx
        · have hwR : 0 < wR := by
            by_contra h0; have := idx.isLt; nlinarith
          let i : Fin (k + 1) :=
            ⟨idx.val / wR, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
          let j : Fin wR := ⟨idx.val % wR, Nat.mod_lt _ hwR⟩
          have hidx : idx = ⟨i.val * wR + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ := by
            apply Fin.ext; dsimp only [i, j]
            rw [Nat.mul_comm (idx.val / wR) wR, Nat.div_add_mod]
          rw [hidx, hL1 i j]
          simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply,
            finCongr_apply, Fin.val_cast]
          by_cases hi : i.val < k
          · have hlt1 : i.val * (wR + wA) + j.val < k * (wR + wA) := by
              have := j.isLt; nlinarith
            have hlt2 : i.val * wR + j.val < k * wR := by
              have := j.isLt; nlinarith
            simp only [hlt1, hlt2, ↓reduceDIte]
            exact (hK1 ⟨i.val, hi⟩ j).symm
          · have hik : i.val = k := by have := i.isLt; omega
            have hge1 : ¬(i.val * (wR + wA) + j.val < k * (wR + wA)) := by
              rw [hik]; omega
            have hge2 : ¬(i.val * wR + j.val < k * wR) := by
              rw [hik]; omega
            simp only [hge1, hge2, ↓reduceDIte, splitBitsEquiv_fst]
            exact congrArg p2 (Fin.ext (by simp [hik]))
        · have hwA : 0 < wA := by
            by_contra h0; have := idx.isLt; nlinarith
          let i : Fin (k + 1) :=
            ⟨idx.val / wA, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
          let j : Fin wA := ⟨idx.val % wA, Nat.mod_lt _ hwA⟩
          have hidx : idx = ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ := by
            apply Fin.ext; dsimp only [i, j]
            rw [Nat.mul_comm (idx.val / wA) wA, Nat.div_add_mod]
          rw [hidx, hL2 i j]
          simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply,
            finCongr_apply, Fin.val_cast]
          by_cases hi : i.val < k
          · have hlt1 : i.val * (wR + wA) + wR + j.val < k * (wR + wA) := by
              have := j.isLt; nlinarith
            have hlt2 : i.val * wA + j.val < k * wA := by
              have := j.isLt; nlinarith
            simp only [hlt1, hlt2, ↓reduceDIte]
            exact (hK2 ⟨i.val, hi⟩ j).symm
          · have hik : i.val = k := by have := i.isLt; omega
            have hge1 : ¬(i.val * (wR + wA) + wR + j.val < k * (wR + wA)) := by
              rw [hik]; omega
            have hge2 : ¬(i.val * wA + j.val < k * wA) := by
              rw [hik]; omega
            simp only [hge1, hge2, ↓reduceDIte, splitBitsEquiv_snd]
            exact congrArg p2 (Fin.ext (by simp [hik]; omega))
      simp only [preL, preR, QProg.eval_reindex, CPTPChannel.tensor_eq,
        CPTPChannel.comp_toLinearMap, LinearMap.comp_apply, CPTPChannel.reindex_toLinearMap_apply,
        CPTPChannel.onLeft_toLinearMap_apply, CPTPChannel.onRight_toLinearMap_apply,
        CPTPChannel.appendAncilla_toLinearMap, Equiv.symm_symm, kroneckerMap_apply,
        Matrix.of_apply]
      rcases hcoord u with ⟨hu1, hu2⟩
      rcases hcoord v with ⟨hv1, hv2⟩
      rw [hu1, hu2, hv1, hv2, foldTensorStates_mat, foldTensorStates_mat, Fin.prod_univ_castSucc]
      have hfactor : ∀ (z1 : Fin (k * wA) → Bool) (z2 : Fin wA → Bool),
          let az := (bitEquiv (finCongr (Nat.succ_mul k wA))).symm
            ((splitBitsEquiv (k * wA) wA).symm (z1, z2))
          (∀ (i : Fin k) (j : Fin wA),
            az ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩ =
              z1 ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) ∧
          (∀ (j : Fin wA),
            az ⟨k * wA + j.val, by have := j.isLt; nlinarith⟩ = z2 j) := by
        intro z1 z2
        constructor
        · intro i j
          simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply,
            finCongr_apply, Fin.val_cast]
          have hlt : i.val * wA + j.val < k * wA := by have := i.isLt; have := j.isLt; nlinarith
          simp [hlt]
        · intro j
          simp only [bitEquiv_symm_apply, splitBitsEquiv_symm_apply, appendBits_apply,
            finCongr_apply, Fin.val_cast]
          have hge : ¬(k * wA + j.val < k * wA) := by omega
          simp [hge]
      rcases hfactor _ _ with ⟨huF1, huF2⟩
      rcases hfactor _ _ with ⟨hvF1, hvF2⟩
      have hprod_eq : (∏ i : Fin k, (τ i.castSucc).mat
            (fun j : Fin wA => ((bitEquiv (finCongr (Nat.succ_mul k wA))).symm
              ((splitBitsEquiv (k * wA) wA).symm
                ((splitBitsEquiv (k * wR) (k * wA)
                  ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm u.1)).2,
                 (splitBitsEquiv wR wA u.2).2)))
              ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
            (fun j : Fin wA => ((bitEquiv (finCongr (Nat.succ_mul k wA))).symm
              ((splitBitsEquiv (k * wA) wA).symm
                ((splitBitsEquiv (k * wR) (k * wA)
                  ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm v.1)).2,
                 (splitBitsEquiv wR wA v.2).2)))
              ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)) =
          ∏ i : Fin k, (τ i.castSucc).mat
            (fun j : Fin wA => (splitBitsEquiv (k * wR) (k * wA)
              ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm u.1)).2
              ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩)
            (fun j : Fin wA => (splitBitsEquiv (k * wR) (k * wA)
              ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm v.1)).2
              ⟨i.val * wA + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1 <;> ext j <;> [exact huF1 i j; exact hvF1 i j]
      have hlast_eq : (τ (Fin.last k)).mat
            (fun j : Fin wA => ((bitEquiv (finCongr (Nat.succ_mul k wA))).symm
              ((splitBitsEquiv (k * wA) wA).symm
                ((splitBitsEquiv (k * wR) (k * wA)
                  ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm u.1)).2,
                 (splitBitsEquiv wR wA u.2).2)))
              ⟨(Fin.last k).val * wA + j.val, by have := j.isLt; nlinarith⟩)
            (fun j : Fin wA => ((bitEquiv (finCongr (Nat.succ_mul k wA))).symm
              ((splitBitsEquiv (k * wA) wA).symm
                ((splitBitsEquiv (k * wR) (k * wA)
                  ((bitEquiv (interleaveBlocksEquiv k wR wA)).symm v.1)).2,
                 (splitBitsEquiv wR wA v.2).2)))
              ⟨(Fin.last k).val * wA + j.val, by have := j.isLt; nlinarith⟩) =
          (τ (Fin.last k)).mat (splitBitsEquiv wR wA u.2).2 (splitBitsEquiv wR wA v.2).2 := by
        congr 1 <;> ext j <;> [exact huF2 j; exact hvF2 j]
      simp only [Fin.val_castSucc]
      rw [hprod_eq, hlast_eq]; ring
    rw [QProg.eval_comp, eval_foldTensor_eq, foldTensorChannel_succ, foldTensorChannel_succ]
    change (((CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k wO).symm))).comp
        ((CPTPChannel.reindex (splitBitsEquiv (k * wO) wO).symm).comp
          (((foldTensorChannel k (fun i => (P i.castSucc).eval)).tensor (P (Fin.last k)).eval).comp
            ((CPTPChannel.reindex (splitBitsEquiv (k * (wR + wA)) (wR + wA))).comp
              (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k (wR + wA))))))))).comp
        (QProg.reindex (interleaveBlocksEquiv (k + 1) wR wA)).eval).comp
        ((CPTPChannel.reindex (splitBitsEquiv ((k + 1) * wR) ((k + 1) * wA)).symm).comp
          (CPTPChannel.appendAncilla (foldTensorStates (k + 1) τ))) = _
    have hL :
        (((CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k wO).symm))).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * wO) wO).symm).comp
            (((foldTensorChannel k (fun i => (P i.castSucc).eval)).tensor
              (P (Fin.last k)).eval).comp
              ((CPTPChannel.reindex (splitBitsEquiv (k * (wR + wA)) (wR + wA))).comp
                (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k (wR + wA))))))))).comp
          (QProg.reindex (interleaveBlocksEquiv (k + 1) wR wA)).eval).comp
          ((CPTPChannel.reindex (splitBitsEquiv ((k + 1) * wR) ((k + 1) * wA)).symm).comp
            (CPTPChannel.appendAncilla (foldTensorStates (k + 1) τ))) =
        (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k wO).symm))).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * wO) wO).symm).comp
            (((foldTensorChannel k (fun i => (P i.castSucc).eval)).tensor
              (P (Fin.last k)).eval).comp preL)) := by
      simp only [preL, CPTPChannel.comp_assoc]
    rw [hL, hpre]
    have hR :
        ((foldTensorChannel k (fun i => (P i.castSucc).eval)).tensor
          (P (Fin.last k)).eval).comp preR =
        (tailCh.tensor lastCh).comp
          ((CPTPChannel.reindex (splitBitsEquiv (k * wR) wR)).comp
            (CPTPChannel.reindex (bitEquiv (finCongr (Nat.succ_mul k wR))))) := by
      dsimp only [preR]
      rw [← CPTPChannel.comp_assoc, ← CPTPChannel.tensor_comp]
      congr 1
      have hhead : (foldTensorChannel k (fun i => (P i.castSucc).eval)).comp
            ((QProg.reindex (interleaveBlocksEquiv k wR wA)).eval.comp
              ((CPTPChannel.reindex (splitBitsEquiv (k * wR) (k * wA)).symm).comp
                (CPTPChannel.appendAncilla (foldTensorStates k fun i => τ i.castSucc)))) =
          tailCh := by
        rw [← eval_foldTensor_eq, ← CPTPChannel.comp_assoc, ← QProg.eval_comp]
        exact hih
      rw [hhead]
    rw [hR]

/-- Concrete `QProg` executing pirate `i` with decryption key `dk` hardwired via `QProg.fixParam`,
mapping `(reg_i, advice_i)` to 1 decision qubit. -/
noncomputable def pirateWithDkProg {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (i : Fin (t' n)) :
    QProg (adv.regQ n + adv.pirateAdviceQ n) 1 :=
  ((QProg.reindex (finCongr
      (Nat.add_assoc (S.ℓ_dk n) (adv.regQ n) (adv.pirateAdviceQ n)).symm)).comp
    (adv.pirateProg n i)).fixParam dk

/-- Concrete `QProg` running all `t' n` pirates on
`(σ_{A_1...A_{t'}}, advice_1 ⊗ ... ⊗ advice_{t'})` and outputting `|1⟩` iff every pirate outputs
`b`. -/
noncomputable def piratesEvalProg {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool) :
    QProg (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) 1 :=
  let runPirates : QProg (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) (t' n) :=
    ((QProg.reindex (interleaveBlocksEquiv (t' n) (adv.regQ n) (adv.pirateAdviceQ n))).comp
      (QProg.foldTensor (t' n) fun i => pirateWithDkProg adv n dk i)).comp
      (QProg.reindex (finCongr (Nat.mul_one (t' n))))
  (runPirates.comp (QProg.dephase (t' n))).comp
    ((DQRE.prependConstBit b (t' n)).comp (QProg.checkAllEq (t' n)))

/-- Uniform polynomial cost bound on `piratesEvalProg adv n dk b` independent of `(dk, b)`. -/
theorem cost_piratesEvalProg_le {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool) :
    (piratesEvalProg adv n dk b).cost ≤
      (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
      t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) +
      t' n * (t' n * (adv.regQ n + adv.pirateAdviceQ n) + t' n) +
      (t' n * adv.regQ n + t' n * adv.pirateAdviceQ n) +
      3 * (t' n + 1) ^ 2 + 25 * t' n + 25 := by
  dsimp only [piratesEvalProg]
  simp only [QProg.cost_comp, QProg.cost_reindex, QProg.cost_dephase, DQRE.cost_prependConstBit]
  have hchk := QProg.cost_checkAllEq_le (t' n)
  have hfold := QProg.cost_foldTensor (t' n) (fun i => pirateWithDkProg adv n dk i)
  have hpir : ∀ i : Fin (t' n),
      (pirateWithDkProg adv n dk i).cost ≤
        (adv.pirateProg n i).cost + (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) := by
    intro i
    dsimp only [pirateWithDkProg]
    rw [QProg.cost_fixParam, QProg.fixParamCost_eq]
    simp only [QProg.cost_comp, QProg.cost_reindex]
    omega
  have hsum : (∑ i : Fin (t' n), (pirateWithDkProg adv n dk i).cost) ≤
      (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
      t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) := by
    calc ∑ i : Fin (t' n), (pirateWithDkProg adv n dk i).cost
        ≤ ∑ i : Fin (t' n), ((adv.pirateProg n i).cost +
            (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n)) :=
          Finset.sum_le_sum fun i _ => hpir i
      _ = (∑ i : Fin (t' n), (adv.pirateProg n i).cost) +
          t' n * (6 * S.ℓ_dk n + 2 * adv.regQ n + 2 * adv.pirateAdviceQ n) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  simp only [mul_one] at hfold
  omega

/-- Two CPTP channels that agree on every `DensityState` are equal. -/
theorem CPTPChannel.ext_of_applyState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Φ Ψ : CPTPChannel α β}
    (h : ∀ ρ : DensityState α, Φ.applyState ρ = Ψ.applyState ρ) : Φ = Ψ := by
  let L : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ := Φ.toLinearMap - Ψ.toLinearMap
  have hL_dens : ∀ ρ : DensityState α, L ρ.mat = 0 := fun ρ => by
    have hmat := congrArg DensityState.mat (h ρ)
    simpa [L, LinearMap.sub_apply, CPTPChannel.applyState_mat, sub_eq_zero] using hmat
  let E : α → α → Matrix α α ℂ := fun i j => Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
  have hL_diag : ∀ i : α, L (E i i) = 0 := fun i => by
    have hE : E i i = (basisState i).mat := by ext a b; simp [E, basisState_mat_apply]
    rw [hE]; exact hL_dens (basisState i)
  have hpair : ∀ (i j : α) (_hij : i ≠ j) (c : ℂ) (_hc : star c * c = 1),
      L (c • E i j + star c • E j i) = 0 := by
    intro i j hij c hc
    let M : Matrix α α ℂ := (2⁻¹ : ℂ) • (E i i + E j j + c • E i j + star c • E j i)
    have hMherm : M.IsHermitian := by
      ext a b
      simp only [conjTranspose_apply, M, E, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
        smul_eq_mul, star_mul', star_add, star_inv₀, star_ofNat, star_star]
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        by_cases ha' : a = j <;> by_cases hb' : b = j <;>
        simp [ha, hb, ha', hb', hij, Ne.symm hij]
    have hMpsd : M.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hMherm, fun v => ?_⟩
      let w : ℂ := v i + c * v j
      have hquad : star v ⬝ᵥ M *ᵥ v = (2⁻¹ : ℂ) * (star w * w) := by
        simp only [dotProduct, Matrix.mulVec, M, E, Matrix.smul_apply, Matrix.add_apply,
          Matrix.of_apply, smul_eq_mul, Pi.star_apply]
        rw [Finset.sum_eq_add i j hij]
        · rw [Finset.sum_eq_add i j hij, Finset.sum_eq_add i j hij]
          · simp only [hij, Ne.symm hij, and_self, and_false, false_and, ↓reduceIte,
              mul_one, mul_zero, add_zero, zero_add, w, star_add, star_mul']
            calc star (v i) * (2⁻¹ * v i + 2⁻¹ * c * v j) +
                    star (v j) * (2⁻¹ * star c * v i + 2⁻¹ * v j)
                = 2⁻¹ * (star (v i) * v i + star (v i) * (c * v j) +
                    star c * star (v j) * v i + (star c * c) * (star (v j) * v j)) := by
                  rw [hc]; ring
              _ = 2⁻¹ * ((star (v i) + star c * star (v j)) * (v i + c * v j)) := by ring
          · intro k _ hk; simp [hk.1, hk.2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro k _ hk; simp [hk.1, hk.2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k _ hk
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
          simp [hk.1, hk.2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hquad, Complex.le_def]
      constructor
      · simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat]
        nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      · simp only [Complex.zero_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.inv_im, Complex.im_ofNat]
        ring
    have hMtr : M.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, M, E, Matrix.smul_apply, Matrix.add_apply,
        Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_add i j hij]
      · simp [hij, Ne.symm hij]; ring
      · intro k _ hk; simp [hk.1, hk.2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hLM := hL_dens ⟨M, ⟨hMpsd, hMtr⟩⟩
    have hrew : L M = (2⁻¹ : ℂ) • (L (E i i) + L (E j j) + L (c • E i j + star c • E j i)) := by
      dsimp only [M]
      rw [map_smul, add_assoc (E i i + E j j), map_add, map_add]
    rw [hrew, hL_diag i, hL_diag j, zero_add, zero_add] at hLM
    have h2 : (2 : ℂ) • ((2⁻¹ : ℂ) • L (c • E i j + star c • E j i)) = 0 := by rw [hLM, smul_zero]
    rwa [smul_smul, show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul] at h2
  have hL_E : ∀ i j : α, L (E i j) = 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact hL_diag i
    · have h1 := hpair i j hij 1 (by simp)
      have hI := hpair i j hij Complex.I (by simp)
      simp only [one_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul, map_add,
        map_smul, map_neg] at h1 hI
      have hcomb : L (E i j) = (2⁻¹ : ℂ) • ((L (E i j) + L (E j i)) +
          (-Complex.I) • (Complex.I • L (E i j) + -(Complex.I • L (E j i)))) := by
        simp only [smul_add, smul_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        ext a b; simp; ring
      rw [hcomb, h1, hI, smul_zero, add_zero, smul_zero]
  apply CPTPChannel.ext; ext M a b
  have hM : M = ∑ i : α, ∑ j : α, M i j • E i j := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hLM : L M = 0 := by
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, hL_E, smul_zero, Finset.sum_const_zero]
  have hsub := congrFun (congrFun hLM a) b
  simpa [L, LinearMap.sub_apply, sub_eq_zero] using hsub

/-- Evaluating `piratesEvalProg` on `(σ, advice_1 ⊗ ... ⊗ advice_{t'})` and measuring the output
qubit equals `piratesWinProb adv n dk b σ` for ANY (possibly entangled) pirate state `σ`. -/
theorem eval_piratesEvalProg_measureFirstBit {S : QuantumEncScheme} {t t' : ℕ → ℕ}
    (adv : CloneAdversary S t t') (n : ℕ) (dk : Fin (S.ℓ_dk n) → Bool) (b : Bool)
    (σ : QubitState (t' n * adv.regQ n)) :
    (measureFirstBit (by omega)
        ((piratesEvalProg adv n dk b).eval.applyState
          (joinState σ (foldTensorStates (t' n) (adv.pirateAdvice n)))) true).toReal =
      piratesWinProb adv n dk b σ := by
  have hpir_ch : ∀ i : Fin (t' n),
      (pirateWithDkProg adv n dk i).eval.comp
        ((CPTPChannel.reindex (splitBitsEquiv (adv.regQ n) (adv.pirateAdviceQ n)).symm).comp
          (CPTPChannel.appendAncilla (adv.pirateAdvice n i))) =
      pirateChannel adv n dk i := by
    intro i
    apply CPTPChannel.ext_of_applyState
    intro ρ
    rw [CPTPChannel.comp_applyState, CPTPChannel.comp_applyState,
      CPTPChannel.appendAncilla_applyState, CPTPChannel.reindex_applyState,
      pirateChannel_applyState]
    dsimp only [pirateWithDkProg]
    have hjoin : reindexState (splitBitsEquiv (adv.regQ n) (adv.pirateAdviceQ n)).symm
        (tensorState ρ (adv.pirateAdvice n i)) = joinState ρ (adv.pirateAdvice n i) := by
      apply DensityState.ext; ext x y
      simp [joinState_mat, reindexState_mat, tensorState_mat]
    rw [hjoin, QProg.eval_fixParam_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
      QProg.eval_reindex, CPTPChannel.reindex_applyState]
    congr 1; apply DensityState.ext; ext u v
    simp only [reindexState_mat, submatrix_apply, joinState_mat, kroneckerMap_apply]
    have hsp : ∀ z : Fin ((S.ℓ_dk n + adv.regQ n) + adv.pirateAdviceQ n) → Bool,
        let w := (bitEquiv (finCongr (Nat.add_assoc (S.ℓ_dk n) (adv.regQ n)
          (adv.pirateAdviceQ n)).symm)).symm z
        (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n + adv.pirateAdviceQ n) w).1 =
          (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n)
            (splitBitsEquiv (S.ℓ_dk n + adv.regQ n) (adv.pirateAdviceQ n) z).1).1 ∧
        (splitBitsEquiv (adv.regQ n) (adv.pirateAdviceQ n)
          (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n + adv.pirateAdviceQ n) w).2).1 =
          (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n)
            (splitBitsEquiv (S.ℓ_dk n + adv.regQ n) (adv.pirateAdviceQ n) z).1).2 ∧
        (splitBitsEquiv (adv.regQ n) (adv.pirateAdviceQ n)
          (splitBitsEquiv (S.ℓ_dk n) (adv.regQ n + adv.pirateAdviceQ n) w).2).2 =
          (splitBitsEquiv (S.ℓ_dk n + adv.regQ n) (adv.pirateAdviceQ n) z).2 := by
      intro z; refine ⟨?_, ?_, ?_⟩ <;> ext j
      · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst]
        exact congrArg z (Fin.ext rfl)
      · simp only [bitEquiv_symm_apply, splitBitsEquiv_fst,
          splitBitsEquiv_snd]
        exact congrArg z (Fin.ext rfl)
      · simp only [bitEquiv_symm_apply, splitBitsEquiv_snd]
        exact congrArg z (Fin.ext (by simp [Nat.add_assoc]))
    rcases hsp u with ⟨hu1, hu2, hu3⟩
    rcases hsp v with ⟨hv1, hv2, hv3⟩
    rw [hu1, hu2, hu3, hv1, hv2, hv3]; ring
  have hrun : (((QProg.reindex (interleaveBlocksEquiv (t' n) (adv.regQ n)
          (adv.pirateAdviceQ n))).comp
        (QProg.foldTensor (t' n) fun i => pirateWithDkProg adv n dk i)).comp
        (QProg.reindex (finCongr (Nat.mul_one (t' n))))).eval.applyState
        (joinState σ (foldTensorStates (t' n) (adv.pirateAdvice n))) =
      (piratesChannel adv n dk).applyState σ := by
    have happ : joinState σ (foldTensorStates (t' n) (adv.pirateAdvice n)) =
        ((CPTPChannel.reindex (splitBitsEquiv (t' n * adv.regQ n)
            (t' n * adv.pirateAdviceQ n)).symm).comp
          (CPTPChannel.appendAncilla (foldTensorStates (t' n) (adv.pirateAdvice n)))).applyState
          σ := by
      apply DensityState.ext; ext a b
      simp [CPTPChannel.comp_applyState, CPTPChannel.reindex_applyState,
        CPTPChannel.appendAncilla_applyState, joinState_mat, reindexState_mat, tensorState_mat]
    rw [happ, ← CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_assoc,
      eval_interleave_foldTensor_appendAncilla, QProg.eval_reindex, piratesChannel_eq]
    simp_rw [hpir_ch]
  dsimp only [piratesEvalProg]
  rw [QProg.eval_comp, CPTPChannel.comp_applyState, QProg.eval_comp, CPTPChannel.comp_applyState,
    QProg.eval_comp, CPTPChannel.comp_applyState, hrun, DQRE.eval_prependConstBit_applyState,
    eval_dephase_checkAllEq_measureFirstBit, piratesWinProb_eq]

/-! ### Conditional-State Mixture Decomposition of `classicalOracleStep` -/

/-- A positive semidefinite matrix with zero trace is identically zero. -/
private theorem eq_zero_of_posSemidef_trace_eq_zero {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hpsd : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  have hdiag_nn : ∀ i : α, 0 ≤ (M i i).re := fun i => by
    have h := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (Pi.single i 1))).1
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hdiag_im : ∀ i : α, (M i i).im = 0 := fun i => by
    have h := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (Pi.single i 1))).2
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.symm
  have hsum_re : ∑ i : α, (M i i).re = 0 := by
    have := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag_apply] using this
  have hdiag0 : ∀ i : α, M i i = 0 := fun i => by
    have hre := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hdiag_nn j)).mp hsum_re i
      (Finset.mem_univ i)
    exact Complex.ext hre (hdiag_im i)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag0 i
  · have hherm : M j i = star (M i j) := by
      have h := congrFun (congrFun hpsd.isHermitian.eq j) i
      simpa [conjTranspose_apply] using h.symm
    let t : ℂ := -star (M i j)
    let v : α → ℂ := Pi.single i 1 + Pi.single j t
    have hv := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)).1
    have hquad : (star v ⬝ᵥ M *ᵥ v) = t * M i j + star t * M j i := by
      simp only [dotProduct, Matrix.mulVec, v, Pi.add_apply, Pi.star_apply, star_add,
        Pi.single_apply]
      rw [Finset.sum_eq_add i j hij]
      · simp only [↓reduceIte, hij, Ne.symm hij, star_one]
        rw [Finset.sum_eq_add i j hij, Finset.sum_eq_add i j hij]
        · simp [hij, Ne.symm hij, hdiag0 i, hdiag0 j]; ring
        · intro k _ hk; simp [hk.1, hk.2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro k _ hk; simp [hk.1, hk.2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro k _ hk; simp [hk.1, hk.2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hquad, hherm] at hv
    have hnorm : (t * M i j + star t * star (M i j)).re =
        -2 * ((M i j).re ^ 2 + (M i j).im ^ 2) := by
      simp [t, Complex.mul_re, Complex.add_re]; ring
    rw [hnorm, Complex.zero_re] at hv
    have hre_sq : 0 ≤ (M i j).re ^ 2 := sq_nonneg _
    have him_sq : 0 ≤ (M i j).im ^ 2 := sq_nonneg _
    have hre0 : (M i j).re = 0 := by nlinarith
    have him0 : (M i j).im = 0 := by nlinarith
    exact Complex.ext hre0 him0

/-- Exact conditional-state mixture decomposition of `classicalOracleStep`: for any input state
`σ : QubitState (qIn + stateQ)`, there exist a query distribution `p` and conditional residual
states `ρ_st` (independent of the oracle `O`) such that
`(classicalOracleStep O).applyState σ = mixState p (fun x => joinState (O x) (ρ_st x))`. -/
theorem classicalOracleStep_eq_mixState {qIn stateQ : ℕ}
    (σ : QubitState (qIn + stateQ)) :
    ∃ (p : PMF (Fin qIn → Bool)) (ρ_st : (Fin qIn → Bool) → QubitState stateQ),
      ∀ {qOut : ℕ} (O : (Fin qIn → Bool) → QubitState qOut),
        (classicalOracleStep (stateQ := stateQ) O).applyState σ =
          mixState p (fun x => joinState (O x) (ρ_st x)) := by
  classical
  let p : PMF (Fin qIn → Bool) := measureMap (fun z => (splitBitsEquiv qIn stateQ z).1) σ
  let B (x : Fin qIn → Bool) : Matrix (Fin stateQ → Bool) (Fin stateQ → Bool) ℂ :=
    σ.mat.submatrix (appendBits x) (appendBits x)
  have hBpsd : ∀ x, (B x).PosSemidef := fun x => σ.posSemidef.submatrix (appendBits x)
  have hdiag_nn : ∀ z : Fin (qIn + stateQ) → Bool, 0 ≤ (σ.mat z z).re := fun z => by
    have h := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ.posSemidef).2
      (Pi.single z 1))).1
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hdiag_im : ∀ z : Fin (qIn + stateQ) → Bool, (σ.mat z z).im = 0 := fun z => by
    have h := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ.posSemidef).2
      (Pi.single z 1))).2
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.symm
  have hp_eq : ∀ x : Fin qIn → Bool,
      (p x).toReal = ∑ s : Fin stateQ → Bool, (σ.mat (appendBits x s) (appendBits x s)).re := by
    intro x
    have hp1 : p x = ∑ s : Fin stateQ → Bool,
        ENNReal.ofReal (σ.mat (appendBits x s) (appendBits x s)).re := by
      simp only [p, measureMap_apply]
      rw [← (splitBitsEquiv qIn stateQ).symm.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun s _ => by
          simp [splitBitsEquiv_symm_apply]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun s _ => by
          simp [splitBitsEquiv_symm_apply, Ne.symm hx']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hp1, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun s _ => ENNReal.toReal_ofReal (hdiag_nn _)
  have hBtr : ∀ x : Fin qIn → Bool, (B x).trace = ((p x).toReal : ℂ) := fun x => by
    apply Complex.ext
    · simp only [B, Matrix.trace, Matrix.diag_apply, submatrix_apply, Complex.re_sum,
        Complex.ofReal_re, hp_eq]
    · simp only [B, Matrix.trace, Matrix.diag_apply, submatrix_apply, Complex.im_sum,
        Complex.ofReal_im]
      exact Finset.sum_eq_zero fun s _ => hdiag_im _
  let ρ_st (x : Fin qIn → Bool) : QubitState stateQ :=
    if h : p x ≠ 0 then
      let c : ℝ := (p x).toReal
      have hc : 0 < c := ENNReal.toReal_pos h (PMF.apply_ne_top p x)
      { mat := (c⁻¹ : ℝ) • B x
        isDensity := ⟨(hBpsd x).smul (le_of_lt (inv_pos.mpr hc)), by
          rw [Matrix.trace_smul, hBtr x, Complex.real_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (ne_of_gt hc), Complex.ofReal_one]⟩ }
    else zeroState stateQ
  have hscale : ∀ x : Fin qIn → Bool, ((p x).toReal : ℂ) • (ρ_st x).mat = B x := by
    intro x
    by_cases h : p x ≠ 0
    · have hc : (p x).toReal ≠ 0 :=
        ne_of_gt (ENNReal.toReal_pos h (PMF.apply_ne_top p x))
      have hmat : (ρ_st x).mat = ((p x).toReal⁻¹ : ℝ) • B x := by
        dsimp only [ρ_st]; split_ifs; rfl
      rw [hmat]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one, one_mul]
    · push Not at h
      have htr0 : (B x).trace = 0 := by rw [hBtr x, h]; simp
      rw [eq_zero_of_posSemidef_trace_eq_zero (hBpsd x) htr0, h]
      simp
  refine ⟨p, ρ_st, fun {qOut} O => ?_⟩
  apply DensityState.ext; ext u v
  rw [CPTPChannel.applyState_mat, classicalOracleStep_toLinearMap_apply, mixState_mat,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hBx := congrFun (congrFun (hscale x) (splitBitsEquiv qOut stateQ u).2)
    (splitBitsEquiv qOut stateQ v).2
  simp only [Matrix.smul_apply, smul_eq_mul, B, submatrix_apply] at hBx
  simp only [Matrix.smul_apply, Complex.real_smul, joinState_mat, submatrix_apply,
    kroneckerMap_apply]
  rw [← hBx]; ring

/-! ### Slot Insertion Permutation and Intermediate Hybrid `Hyb` (`main.tex` L593–599) -/

/-- Wire bijection inserting a `w`-qubit slot at position `j < k` among `k - 1` other `w`-qubit
slots, mapping `Fin (w + (k - 1) * w)` to `Fin (k * w)`. -/
def insertSlotEquiv (k : ℕ) (j : Fin k) (w : ℕ) :
    Fin (w + (k - 1) * w) ≃ Fin (k * w) :=
  let blockPerm : Fin (1 + (k - 1)) ≃ Fin k :=
    { toFun := fun i =>
        if hi : i.val = 0 then j
        else if hlt : i.val - 1 < j.val then ⟨i.val - 1, by have := j.isLt; omega⟩
        else ⟨i.val, by have := i.isLt; omega⟩
      invFun := fun idx =>
        if h : idx.val = j.val then ⟨0, by omega⟩
        else if hlt : idx.val < j.val then ⟨idx.val + 1, by have := j.isLt; omega⟩
        else ⟨idx.val, by have := idx.isLt; omega⟩
      left_inv := fun i => by
        ext; dsimp only
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val - 1 < j.val
          · have hne : ¬(i.val - 1 = j.val) := by omega
            simp only [h0, h1, hne, ↓reduceDIte]
            omega
          · have hne : ¬(i.val = j.val) := by omega
            have hnlt : ¬(i.val < j.val) := by omega
            simp [h0, h1, hne, hnlt]
      right_inv := fun idx => by
        ext; dsimp only
        by_cases h0 : idx.val = j.val
        · simp [h0]
        · by_cases h1 : idx.val < j.val
          · simp [h0, h1]
          · have hne0 : ¬(idx.val = 0) := by omega
            have hnlt : ¬(idx.val - 1 < j.val) := by omega
            simp [h0, h1, hne0, hnlt] }
  let e1 : Fin (w + (k - 1) * w) ≃ Fin ((1 + (k - 1)) * w) :=
    finCongr (by rw [Nat.add_mul, Nat.one_mul])
  let e2 : Fin ((1 + (k - 1)) * w) ≃ Fin (k * w) :=
    { toFun := fun idx =>
        if hw : 0 < w then
          let b : Fin (1 + (k - 1)) :=
            ⟨idx.val / w, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
          let r : Fin w := ⟨idx.val % w, Nat.mod_lt _ hw⟩
          ⟨(blockPerm b).val * w + r.val, by have := (blockPerm b).isLt; have := r.isLt; nlinarith⟩
        else False.elim (by have := idx.isLt; nlinarith)
      invFun := fun idx =>
        if hw : 0 < w then
          let b : Fin k :=
            ⟨idx.val / w, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩
          let r : Fin w := ⟨idx.val % w, Nat.mod_lt _ hw⟩
          ⟨(blockPerm.symm b).val * w + r.val, by
            have := (blockPerm.symm b).isLt; have := r.isLt; nlinarith⟩
        else False.elim (by have := idx.isLt; nlinarith)
      left_inv := fun idx => by
        have hw : 0 < w := by by_contra h; have := idx.isLt; nlinarith
        simp only [hw, ↓reduceDIte]
        have hdiv : ((blockPerm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) / w =
            (blockPerm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val := by
          rw [Nat.mul_comm _ w, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), add_zero]
        have hmod : ((blockPerm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) % w =
            idx.val % w := by
          rw [Nat.mul_comm _ w, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hw)]
        ext; dsimp only
        have hfb : (⟨((blockPerm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) / w,
            Nat.div_lt_of_lt_mul (by
              have := (blockPerm ⟨idx.val / w,
                Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).isLt
              have := Nat.mod_lt idx.val hw; nlinarith)⟩ : Fin k) =
            blockPerm ⟨idx.val / w, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩ :=
          Fin.ext hdiv
        rw [hfb, blockPerm.symm_apply_apply, hmod]
        dsimp only; rw [Nat.mul_comm, Nat.div_add_mod]
      right_inv := fun idx => by
        have hw : 0 < w := by by_contra h; have := idx.isLt; nlinarith
        simp only [hw, ↓reduceDIte]
        have hdiv : ((blockPerm.symm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) / w =
            (blockPerm.symm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val := by
          rw [Nat.mul_comm _ w, Nat.mul_add_div hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw), add_zero]
        have hmod : ((blockPerm.symm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) % w =
            idx.val % w := by
          rw [Nat.mul_comm _ w, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hw)]
        ext; dsimp only
        have hfb : (⟨((blockPerm.symm ⟨idx.val / w,
              Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).val * w + idx.val % w) / w,
            Nat.div_lt_of_lt_mul (by
              have := (blockPerm.symm ⟨idx.val / w,
                Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩).isLt
              have := Nat.mod_lt idx.val hw; nlinarith)⟩ : Fin (1 + (k - 1))) =
            blockPerm.symm ⟨idx.val / w, Nat.div_lt_of_lt_mul (by have := idx.isLt; nlinarith)⟩ :=
          Fin.ext hdiv
        rw [hfb, blockPerm.apply_symm_apply, hmod]
        dsimp only; rw [Nat.mul_comm, Nat.div_add_mod] }
  e1.trans e2

/-- Reindexing `(τ_j, foldTensorStates (k - 1) (otherSlots))` via `insertSlotEquiv k j w` produces
`foldTensorStates k τ`. -/
theorem eval_reindex_insertSlotEquiv {w : ℕ} (k : ℕ) (j : Fin k) (τ : Fin k → QubitState w) :
    (QProg.reindex (insertSlotEquiv k j w)).eval.applyState
        (joinState (τ j) (foldTensorStates (k - 1) fun i : Fin (k - 1) =>
          if h : i.val < j.val then τ ⟨i.val, lt_trans h j.isLt⟩
          else τ ⟨i.val + 1, by have := i.isLt; omega⟩)) =
      foldTensorStates k τ := by
  apply DensityState.ext; ext u v
  rw [QProg.eval_reindex, CPTPChannel.reindex_applyState, reindexState_mat, submatrix_apply,
    joinState_mat, submatrix_apply, kroneckerMap_apply, foldTensorStates_mat, foldTensorStates_mat]
  have hslot : ∀ (z : Fin (k * w) → Bool),
      let z' := (bitEquiv (insertSlotEquiv k j w)).symm z
      (splitBitsEquiv w ((k - 1) * w) z').1 =
        (fun r : Fin w => z ⟨j.val * w + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩) ∧
      ∀ (i : Fin (k - 1)) (r : Fin w),
        (splitBitsEquiv w ((k - 1) * w) z').2
          ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩ =
        if h : i.val < j.val then
          z ⟨i.val * w + r.val, by have := lt_trans h j.isLt; have := r.isLt; nlinarith⟩
        else
          z ⟨(i.val + 1) * w + r.val, by
            have := i.isLt; have := j.isLt; have := r.isLt; have hk : i.val + 1 < k := by omega
            nlinarith⟩ := by
    intro z
    constructor
    · ext r
      have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      simp only [splitBitsEquiv_fst, bitEquiv_symm_apply,
        insertSlotEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, hw, ↓reduceDIte]
      have hdiv : r.val / w = 0 := Nat.div_eq_of_lt r.isLt
      have hmod : r.val % w = r.val := Nat.mod_eq_of_lt r.isLt
      simp [hdiv, hmod]
    · intro i r
      have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
      simp only [splitBitsEquiv_snd, bitEquiv_symm_apply,
        insertSlotEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, hw, ↓reduceDIte]
      have hdiv : (w + (i.val * w + r.val)) / w = i.val + 1 := by
        have : w + (i.val * w + r.val) = w * (i.val + 1) + r.val := by ring
        rw [this, Nat.mul_add_div hw, Nat.div_eq_of_lt r.isLt, add_zero]
      have hmod : (w + (i.val * w + r.val)) % w = r.val := by
        have : w + (i.val * w + r.val) = w * (i.val + 1) + r.val := by ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hne0 : ¬(i.val + 1 = 0) := by omega
      simp only [hdiv, hmod, hne0, ↓reduceDIte, Nat.add_sub_cancel]
      split_ifs <;> rfl
  rcases hslot u with ⟨hu0, hu1⟩
  rcases hslot v with ⟨hv0, hv1⟩
  rw [hu0, hv0]
  have hprod : (∏ i : Fin (k - 1),
        (if h : i.val < j.val then τ ⟨i.val, lt_trans h j.isLt⟩
          else τ ⟨i.val + 1, by have := i.isLt; omega⟩).mat
          (fun r : Fin w => (splitBitsEquiv w ((k - 1) * w)
            ((bitEquiv (insertSlotEquiv k j w)).symm u)).2
            ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
          (fun r : Fin w => (splitBitsEquiv w ((k - 1) * w)
            ((bitEquiv (insertSlotEquiv k j w)).symm v)).2
            ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)) =
      ∏ i ∈ (Finset.univ.erase j),
        (τ i).mat
          (fun r : Fin w =>
            u ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
          (fun r : Fin w =>
            v ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩) := by
    let emb : Fin (k - 1) → Fin k := fun i =>
      if h : i.val < j.val then ⟨i.val, lt_trans h j.isLt⟩
      else ⟨i.val + 1, by have := i.isLt; omega⟩
    refine Finset.prod_bij (fun i _ => emb i) ?_ ?_ ?_ ?_
    · intro i _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      dsimp only [emb]
      split_ifs <;> intro heq <;>
        (have := congrArg Fin.val heq; dsimp at this; omega)
    · intro i₁ _ i₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only [emb] at hv
      ext; split_ifs at hv <;> (dsimp at hv; omega)
    · intro x hx
      have hne : x ≠ j := (Finset.mem_erase.mp hx).1
      by_cases hlt : x.val < j.val
      · refine ⟨⟨x.val, by have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only [emb]; simp [hlt]
      · refine ⟨⟨x.val - 1, by have := x.isLt; have := j.isLt; omega⟩, Finset.mem_univ _, ?_⟩
        have hgt : j.val < x.val := by
          have : x.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        have hnlt : ¬(x.val - 1 < j.val) := by omega
        ext; dsimp only [emb]; simp only [hnlt, ↓reduceDIte]; omega
    · intro i _
      dsimp only [emb]
      split_ifs with hlt
      · congr 1 <;> ext r <;> simp [hu1 i r, hv1 i r, hlt]
      · congr 1 <;> ext r <;> simp [hu1 i r, hv1 i r, hlt]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ
    (fun i : Fin k => (τ i).mat
      (fun r : Fin w => u ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩)
      (fun r : Fin w => v ⟨i.val * w + r.val, by have := i.isLt; have := r.isLt; nlinarith⟩))
    (Finset.mem_univ j)

/-- `tensorPowQubits k ρ` equals `foldTensorStates k (fun _ => ρ)`. -/
theorem tensorPowQubits_eq_foldTensorStates {w : ℕ} (k : ℕ) (ρ : QubitState w) :
    tensorPowQubits k ρ = foldTensorStates k (fun _ => ρ) := by
  induction k with
  | zero =>
    apply DensityState.ext; ext u v
    rw [tensorPowQubits_zero, reindexState_mat, submatrix_apply, foldTensorStates_mat,
      Finset.univ_eq_empty, Finset.prod_empty, zeroState_eq, basisState_mat_apply]
    have h1 : (bitEquiv (finCongr (Nat.zero_mul w).symm)).symm u = fun _ => false :=
      Subsingleton.elim _ _
    have h2 : (bitEquiv (finCongr (Nat.zero_mul w).symm)).symm v = fun _ => false :=
      Subsingleton.elim _ _
    simp [h1, h2]
  | succ k ih =>
    apply DensityState.ext; ext u v
    rw [tensorPowQubits_succ, ih, reindexState_mat, submatrix_apply, joinState_mat, submatrix_apply,
      kroneckerMap_apply, foldTensorStates_mat, foldTensorStates_mat, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1 <;> ext j <;>
        simp [bitEquiv_symm_apply]
    · congr 1 <;> ext j <;>
        simp only [bitEquiv_symm_apply, splitBitsEquiv_snd,
          finCongr_apply, Fin.natAdd, Fin.last] <;>
        exact congrArg _ (Fin.ext (by simp))

end

end Papers.arxiv_2605_27647
