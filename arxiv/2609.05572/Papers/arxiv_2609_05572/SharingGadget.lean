module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Deep belief networks are
   exact", arXiv:2609.05572 (v1), https://arxiv.org/abs/2609.05572. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05572.BasicLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Four-Layer Sigmoid Belief Network Gadget for Single Probability Sharing

Formalizes the 4-layer sigmoid belief network gadget of Sutskever–Hinton and Smirnov
(`arXiv:2609.05572v1`, Section 2, lines 298–413) approximating a single probability sharing from
$x_0$ to $x_i$ with parameter $p \in (0, 1)$ and inverse temperature $w > 0$:
- `sharingGadgetDims`, `sharingGadgetWeights`, `sharingGadgetBiases`, `sharingGadget`;
- Section 2 pre-activation logit formulas `sharingGadget_preActivation_*`;
- 3-step downward Markov kernel `gadgetStep2`, `gadgetStep1`, `gadgetStep0`, `gadgetKernel` and
  step-kernel agreement `sharingGadget_stepKernel_*`, `sharingGadget_visibleDist`;
- continuity in $p \in (0, 1)$ (`continuous_gadgetKernel_apply`, `continuousOn_gadgetKernel_apply`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_05572

/-! ### Four-layer sharing gadget architecture and pre-activation formulas -/

section GadgetNetwork

/-- Layer dimensions `(n, n + 1, n + 1, n)` of the 4-layer probability-sharing gadget. -/
@[expose] def sharingGadgetDims (n : ℕ) : Fin 4 → ℕ := ![n, n + 1, n + 1, n]

/-- Unfolding formula for `sharingGadgetDims`. -/
lemma sharingGadgetDims_def (n : ℕ) : sharingGadgetDims n = ![n, n + 1, n + 1, n] := rfl

/-- Visible layer dimension `sharingGadgetDims n 0 = n`. -/
@[simp] lemma sharingGadgetDims_zero (n : ℕ) : sharingGadgetDims n 0 = n := rfl

/-- Second hidden layer dimension `sharingGadgetDims n 1 = n + 1`. -/
@[simp] lemma sharingGadgetDims_one (n : ℕ) : sharingGadgetDims n 1 = n + 1 := rfl

/-- First hidden layer dimension `sharingGadgetDims n 2 = n + 1`. -/
@[simp] lemma sharingGadgetDims_two (n : ℕ) : sharingGadgetDims n 2 = n + 1 := rfl

/-- Input layer dimension `sharingGadgetDims n 3 = n`. -/
@[simp] lemma sharingGadgetDims_three (n : ℕ) : sharingGadgetDims n 3 = n := rfl

/-- Downward weight matrices $W_0, W_1, W_2$ of the 4-layer probability-sharing gadget. -/
noncomputable def sharingGadgetWeights (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (k : Fin 3) :
    Matrix (Fin (sharingGadgetDims n k.castSucc)) (Fin (sharingGadgetDims n k.succ)) ℝ :=
  match k with
  | ⟨0, _⟩ => fun r c ↦
      Fin.lastCases (w * spinVec xᵢ r) (fun j ↦ if (r : ℕ) = (j : ℕ) then w else 0) c
  | ⟨1, _⟩ => fun r c ↦
      Fin.lastCases
        (Fin.lastCases ((w + Real.log (p / (1 - p))) / 2) (fun _ ↦ 0) c)
        (fun j ↦ Fin.lastCases 0 (fun l ↦ if j = l then w else 0) c)
        r
  | ⟨2, _⟩ => fun r c ↦
      Fin.lastCases (w * spinVec x₀ c) (fun j ↦ if (j : ℕ) = (c : ℕ) then w else 0) r

/-- Downward bias vectors $b_0, b_1, b_2$ of the 4-layer probability-sharing gadget. -/
noncomputable def sharingGadgetBiases (n : ℕ) (xᵢ : Fin n → Bool) (p w : ℝ)
    (k : Fin 3) : Fin (sharingGadgetDims n k.castSucc) → ℝ :=
  match k with
  | ⟨0, _⟩ => fun r ↦ w * spinVec xᵢ r
  | ⟨1, _⟩ => Fin.lastCases ((Real.log (p / (1 - p)) - w) / 2) (fun _ ↦ 0)
  | ⟨2, _⟩ => Fin.lastCases (w * (1 - (n : ℝ))) (fun _ ↦ 0)

/-- The 4-layer sigmoid belief network gadget approximating a single probability sharing from
`x₀` to `xᵢ` with parameter `p` and inverse temperature `w`. -/
@[expose] noncomputable def sharingGadget (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    SigmoidBeliefNetwork n where
  numSteps := 3
  dims := sharingGadgetDims n
  dims_zero := rfl
  topBias := fun j ↦ w * spinVec x₀ j
  weights := sharingGadgetWeights n x₀ xᵢ p w
  biases := sharingGadgetBiases n xᵢ p w

/-- The sharing gadget has `3` downward transitions. -/
@[simp] lemma sharingGadget_numSteps (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).numSteps = 3 := rfl

/-- Layer dimensions of `sharingGadget`. -/
@[simp] lemma sharingGadget_dims (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).dims = sharingGadgetDims n := rfl

/-- Top-layer bias of `sharingGadget`. -/
@[simp] lemma sharingGadget_topBias (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).topBias = fun j ↦ w * spinVec x₀ j := rfl

/-- Weight matrices of `sharingGadget`. -/
@[simp] lemma sharingGadget_weights (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).weights = sharingGadgetWeights n x₀ xᵢ p w := rfl

/-- Bias vectors of `sharingGadget`. -/
@[simp] lemma sharingGadget_biases (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).biases = sharingGadgetBiases n xᵢ p w := rfl

/-- The sharing gadget has depth `4`. -/
@[simp] lemma sharingGadget_depth (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).depth = 4 := rfl

/-- Maximal layer width of the sharing gadget is at most `n + 1`. -/
lemma sharingGadget_maxWidth_le (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).maxWidth ≤ n + 1 := by
  rw [SigmoidBeliefNetwork.maxWidth_le_iff]
  intro k
  fin_cases k <;> simp [sharingGadget]

/-- Maximal layer width of the sharing gadget equals `n + 1`. -/
@[simp] lemma sharingGadget_maxWidth (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).maxWidth = n + 1 := by
  refine le_antisymm (sharingGadget_maxWidth_le n x₀ xᵢ p w) ?_
  have hle : (sharingGadget n x₀ xᵢ p w).dims 1 ≤ (sharingGadget n x₀ xᵢ p w).maxWidth :=
    Finset.le_sup (f := (sharingGadget n x₀ xᵢ p w).dims) (Finset.mem_univ (1 : Fin 4))
  exact le_trans (by rfl) hle

private lemma mulVec_eq_of_matrix_eq {m k m' k' : ℕ} (hm : m = m') (hk : k = k')
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin m') (Fin k') ℝ)
    (hAB : ∀ (i : Fin m') (j : Fin k'), A (Fin.cast hm.symm i) (Fin.cast hk.symm j) = B i j)
    (v : Fin k → ℝ) (v' : Fin k' → ℝ) (hv : ∀ j : Fin k', v (Fin.cast hk.symm j) = v' j)
    (i : Fin m) (i' : Fin m') (hi : (i : ℕ) = (i' : ℕ)) :
    A.mulVec v i = B.mulVec v' i' := by
  subst hm hk
  obtain rfl : i = i' := Fin.ext hi
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun j _ ↦ congrArg₂ (· * ·) (hAB i j) (hv j)

private lemma sharingGadget_preActivation_eq (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (k : Fin 3) (v : Fin (sharingGadgetDims n k.succ) → Bool)
    (r : Fin ((sharingGadget n x₀ xᵢ p w).dims
      (⟨k.1, k.2⟩ : Fin (sharingGadget n x₀ xᵢ p w).numSteps).castSucc)) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨k.1, k.2⟩
      (fun j ↦ v (Fin.cast (by simp) j)) r =
      (sharingGadgetWeights n x₀ xᵢ p w k).mulVec (spinVec v) (Fin.cast (by simp) r) +
        sharingGadgetBiases n xᵢ p w k (Fin.cast (by simp) r) := by
  rw [SigmoidBeliefNetwork.preActivation_apply]
  refine congrArg₂ (· + ·) (@mulVec_eq_of_matrix_eq _ _ _ _ (by simp) (by simp)
    (sharingGadgetWeights n x₀ xᵢ p w ⟨k.1, k.2⟩) (sharingGadgetWeights n x₀ xᵢ p w k)
    (fun i j ↦ by congr 1)
    (spinVec (fun j ↦ v (Fin.cast (by simp) j))) (spinVec v) (fun j ↦ by simp)
    r (Fin.cast (by simp) r) rfl) (by congr 1)

private lemma preActivation_two_eq (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (x : Fin n → Bool)
    (r : Fin ((sharingGadget n x₀ xᵢ p w).dims
      (⟨2, by simp⟩ : Fin (sharingGadget n x₀ xᵢ p w).numSteps).castSucc)) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨2, by simp⟩
      (fun j ↦ x (Fin.cast (by simp) j)) r =
      Fin.lastCases (w * (spinDot x₀ x - (n : ℝ) + 1)) (fun j ↦ w * spinVec x j)
        (Fin.cast (by simp) r) := by
  refine (sharingGadget_preActivation_eq n x₀ xᵢ p w 2 x r).trans ?_
  have hcore : ∀ r' : Fin (n + 1),
      (sharingGadgetWeights n x₀ xᵢ p w 2).mulVec (spinVec x) r' +
        sharingGadgetBiases n xᵢ p w 2 r' =
      Fin.lastCases (w * (spinDot x₀ x - (n : ℝ) + 1)) (fun j ↦ w * spinVec x j) r' := by
    intro r'
    change (∑ j : Fin n, sharingGadgetWeights n x₀ xᵢ p w 2 r' j * spinVec x j) +
        sharingGadgetBiases n xᵢ p w 2 r' = _
    refine Fin.lastCases ?_ ?_ r'
    · simp [sharingGadgetWeights, sharingGadgetBiases, spinDot_def, mul_assoc, ← Finset.mul_sum]
      ring
    · intro j
      simp [sharingGadgetWeights, sharingGadgetBiases, Fin.val_inj]
  exact hcore (Fin.cast (by simp) r)

private lemma preActivation_one_eq (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (h1 : Fin (n + 1) → Bool)
    (r : Fin ((sharingGadget n x₀ xᵢ p w).dims
      (⟨1, by simp⟩ : Fin (sharingGadget n x₀ xᵢ p w).numSteps).castSucc)) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨1, by simp⟩
      (fun j ↦ h1 (Fin.cast (by simp) j)) r =
      Fin.lastCases
        (((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
          (Real.log (p / (1 - p)) - w) / 2)
        (fun j ↦ w * spinVec h1 j.castSucc) (Fin.cast (by simp) r) := by
  refine (sharingGadget_preActivation_eq n x₀ xᵢ p w 1 h1 r).trans ?_
  have hcore : ∀ r' : Fin (n + 1),
      (sharingGadgetWeights n x₀ xᵢ p w 1).mulVec (spinVec h1) r' +
        sharingGadgetBiases n xᵢ p w 1 r' =
      Fin.lastCases
        (((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
          (Real.log (p / (1 - p)) - w) / 2)
        (fun j ↦ w * spinVec h1 j.castSucc) r' := by
    intro r'
    change (∑ j : Fin (n + 1), sharingGadgetWeights n x₀ xᵢ p w 1 r' j * spinVec h1 j) +
        sharingGadgetBiases n xᵢ p w 1 r' = _
    refine Fin.lastCases ?_ ?_ r'
    · simp only [sharingGadgetWeights, sharingGadgetBiases, Fin.lastCases_last]
      rw [Fin.sum_univ_castSucc]
      simp
    · intro j
      simp only [sharingGadgetWeights, sharingGadgetBiases, Fin.lastCases_castSucc]
      rw [Fin.sum_univ_castSucc]
      simp
  exact hcore (Fin.cast (by simp) r)

private lemma preActivation_zero_eq (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (h2 : Fin (n + 1) → Bool)
    (r : Fin ((sharingGadget n x₀ xᵢ p w).dims
      (⟨0, by simp⟩ : Fin (sharingGadget n x₀ xᵢ p w).numSteps).castSucc)) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨0, by simp⟩
      (fun j ↦ h2 (Fin.cast (by simp) j)) r =
      (fun j ↦ w * spinVec h2 j.castSucc + w * spinVec xᵢ j * (spinVec h2 (Fin.last n) + 1))
        (Fin.cast (by simp) r) := by
  refine (sharingGadget_preActivation_eq n x₀ xᵢ p w 0 h2 r).trans ?_
  have hcore : ∀ r' : Fin n,
      (sharingGadgetWeights n x₀ xᵢ p w 0).mulVec (spinVec h2) r' +
        sharingGadgetBiases n xᵢ p w 0 r' =
      w * spinVec h2 r'.castSucc + w * spinVec xᵢ r' * (spinVec h2 (Fin.last n) + 1) := by
    intro r'
    change (∑ j : Fin (n + 1), sharingGadgetWeights n x₀ xᵢ p w 0 r' j * spinVec h2 j) +
        sharingGadgetBiases n xᵢ p w 0 r' = _
    rw [Fin.sum_univ_castSucc]
    simp [sharingGadgetWeights, sharingGadgetBiases, Fin.val_inj]
    ring
  exact hcore (Fin.cast (by simp) r)

/-- Pre-activation logit of `sharingGadget` at step `2` on copy coordinate `j.castSucc`. -/
lemma sharingGadget_preActivation_two_castSucc (n : ℕ) (x₀ xᵢ : Fin n → Bool)
    (p w : ℝ) (x : Fin n → Bool) (j : Fin n) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨2, by simp⟩
      (fun r ↦ x (Fin.cast (by simp) r)) (Fin.cast (by simp) j.castSucc) =
      w * spinVec x j := by
  exact (preActivation_two_eq n x₀ xᵢ p w x _).trans (by simp)

/-- Pre-activation logit of `sharingGadget` at step `2` on detector coordinate `Fin.last n`. -/
lemma sharingGadget_preActivation_two_last (n : ℕ) (x₀ xᵢ : Fin n → Bool)
    (p w : ℝ) (x : Fin n → Bool) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨2, by simp⟩
      (fun r ↦ x (Fin.cast (by simp) r)) (Fin.cast (by simp) (Fin.last n)) =
      w * (spinDot x₀ x - (n : ℝ) + 1) := by
  exact (preActivation_two_eq n x₀ xᵢ p w x _).trans (by simp)

/-- Pre-activation logit of `sharingGadget` at step `1` on forwarded coordinate `j.castSucc`. -/
lemma sharingGadget_preActivation_one_castSucc (n : ℕ) (x₀ xᵢ : Fin n → Bool)
    (p w : ℝ) (h1 : Fin (n + 1) → Bool) (j : Fin n) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨1, by simp⟩
      (fun r ↦ h1 (Fin.cast (by simp) r)) (Fin.cast (by simp) j.castSucc) =
      w * spinVec h1 j.castSucc := by
  exact (preActivation_one_eq n x₀ xᵢ p w h1 _).trans (by simp)

/-- Pre-activation logit of `sharingGadget` at step `1` on sharing bit `Fin.last n`. -/
lemma sharingGadget_preActivation_one_last (n : ℕ) (x₀ xᵢ : Fin n → Bool)
    (p w : ℝ) (h1 : Fin (n + 1) → Bool) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨1, by simp⟩
      (fun r ↦ h1 (Fin.cast (by simp) r)) (Fin.cast (by simp) (Fin.last n)) =
      ((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
        (Real.log (p / (1 - p)) - w) / 2 := by
  exact (preActivation_one_eq n x₀ xᵢ p w h1 _).trans (by simp)

/-- Pre-activation logit of `sharingGadget` at step `0` on visible coordinate `j`. -/
lemma sharingGadget_preActivation_zero (n : ℕ) (x₀ xᵢ : Fin n → Bool)
    (p w : ℝ) (h2 : Fin (n + 1) → Bool) (j : Fin n) :
    (sharingGadget n x₀ xᵢ p w).preActivation ⟨0, by simp⟩
      (fun r ↦ h2 (Fin.cast (by simp) r)) (Fin.cast (by simp) j) =
      w * spinVec h2 j.castSucc + w * spinVec xᵢ j * (spinVec h2 (Fin.last n) + 1) := by
  exact (preActivation_zero_eq n x₀ xᵢ p w h2 _).trans (by simp)

end GadgetNetwork

/-! ### Explicit 3-step downward kernels and agreement with `sharingGadget` -/

section StepKernels

/-- First downward transition kernel (layer $3 \to 2$), copying $X$ into $Z_1$ and detecting
whether $X = x_0$ in $A$. -/
noncomputable def gadgetStep2 (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) (x : Fin n → Bool) :
    PMF (Fin (n + 1) → Bool) :=
  bernoulliVec (Fin.lastCases (w * (spinDot x₀ x - (n : ℝ) + 1)) (fun j ↦ w * spinVec x j))

/-- Unfolding formula for `gadgetStep2`. -/
lemma gadgetStep2_def (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) (x : Fin n → Bool) :
    gadgetStep2 n x₀ w x =
      bernoulliVec
        (Fin.lastCases (w * (spinDot x₀ x - (n : ℝ) + 1)) (fun j ↦ w * spinVec x j)) := by
  rw [gadgetStep2]

/-- Second downward transition kernel (layer $2 \to 1$), forwarding $Z_1$ into $Z_2$ and sampling
the sharing decision bit $B$ conditional on $A$. -/
noncomputable def gadgetStep1 (n : ℕ) (p w : ℝ) (h1 : Fin (n + 1) → Bool) :
    PMF (Fin (n + 1) → Bool) :=
  bernoulliVec
    (Fin.lastCases
      (((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
        (Real.log (p / (1 - p)) - w) / 2)
      (fun j ↦ w * spinVec h1 j.castSucc))

/-- Unfolding formula for `gadgetStep1`. -/
lemma gadgetStep1_def (n : ℕ) (p w : ℝ) (h1 : Fin (n + 1) → Bool) :
    gadgetStep1 n p w h1 =
      bernoulliVec
        (Fin.lastCases
          (((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
            (Real.log (p / (1 - p)) - w) / 2)
          (fun j ↦ w * spinVec h1 j.castSucc)) := by
  rw [gadgetStep1]

/-- Third downward transition kernel (layer $1 \to 0$), outputting $Z_2$ when $B = -1$ and $x_i$
when $B = +1$. -/
noncomputable def gadgetStep0 (n : ℕ) (xᵢ : Fin n → Bool) (w : ℝ) (h2 : Fin (n + 1) → Bool) :
    PMF (Fin n → Bool) :=
  bernoulliVec
    (fun j ↦ w * spinVec h2 j.castSucc + w * spinVec xᵢ j * (spinVec h2 (Fin.last n) + 1))

/-- Unfolding formula for `gadgetStep0`. -/
lemma gadgetStep0_def (n : ℕ) (xᵢ : Fin n → Bool) (w : ℝ) (h2 : Fin (n + 1) → Bool) :
    gadgetStep0 n xᵢ w h2 =
      bernoulliVec
        (fun j ↦ w * spinVec h2 j.castSucc + w * spinVec xᵢ j * (spinVec h2 (Fin.last n) + 1)) := by
  rw [gadgetStep0]

/-- Composite 3-step downward Markov kernel of the 4-layer sharing gadget from input `x` to
output `y`. -/
noncomputable def gadgetKernel (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (x : Fin n → Bool) :
    PMF (Fin n → Bool) :=
  (gadgetStep2 n x₀ w x).bind fun h1 ↦
    (gadgetStep1 n p w h1).bind (gadgetStep0 n xᵢ w)

/-- Definitional unfolding of `gadgetKernel`. -/
lemma gadgetKernel_def (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (x : Fin n → Bool) :
    gadgetKernel n x₀ xᵢ p w x =
      (gadgetStep2 n x₀ w x).bind fun h1 ↦
        (gadgetStep1 n p w h1).bind (gadgetStep0 n xᵢ w) := by
  rw [gadgetKernel]

private lemma bernoulliVec_map_eval {m : ℕ} (u : Fin m → ℝ) (k : Fin m) :
    (bernoulliVec u).map (fun v ↦ v k) =
      bernoulliBool (Real.sigmoid (u k)) (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) := by
  ext b
  rw [PMF.map_apply, tsum_eq_sum fun v hv ↦ absurd (Finset.mem_univ v) hv]
  have hdec :
      (∑ v : Fin m → Bool,
        @ite ℝ≥0∞ (b = v k) (Classical.propDecidable _) (bernoulliVec u v) 0) =
      ENNReal.ofReal (∑ v : Fin m → Bool, if b = v k then bernoulliVecWeight u v else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun v _ ↦ by
      split_ifs <;> [exact bernoulliVecWeight_nonneg u v; exact le_rfl]]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [bernoulliVec_apply]
  have hcoord :
      (∑ v : Fin m → Bool, if b = v k then bernoulliVecWeight u v else 0) =
        bernoulliFactor (u k) b := by
    have hfactor : ∀ v : Fin m → Bool,
        (if b = v k then bernoulliVecWeight u v else 0) =
          ∏ j : Fin m, if j = k then (if b = v j then bernoulliFactor (u k) b else 0)
            else bernoulliFactor (u j) (v j) := by
      intro v
      by_cases hbv : b = v k
      · simp only [hbv, ite_true, bernoulliVecWeight_def]
        exact Finset.prod_congr rfl fun j _ ↦ by by_cases hjk : j = k <;> simp [hjk]
      · simp only [hbv, ite_false]
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hbv])).symm
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (j : Fin m) (x : Bool) ↦
      if j = k then (if b = x then bernoulliFactor (u k) b else 0)
      else bernoulliFactor (u j) x)]
    have hterm : ∀ j : Fin m,
        (∑ x : Bool, if j = k then (if b = x then bernoulliFactor (u k) b else 0)
          else bernoulliFactor (u j) x) =
          if j = k then bernoulliFactor (u k) b else 1 := by
      intro j
      split_ifs with hjk
      · cases b <;> simp
      · rw [Fintype.sum_bool, bernoulliFactor_true, bernoulliFactor_false, add_sub_cancel]
    simp_rw [hterm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hdec, hcoord]
  cases b <;>
    simp [bernoulliBool_true, bernoulliBool_false, bernoulliFactor_true, bernoulliFactor_false]

private lemma bernoulliVec_map_castSucc {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (bernoulliVec u).map (fun v (r : Fin n) ↦ v r.castSucc) =
      bernoulliVec (fun r : Fin n ↦ u r.castSucc) := by
  ext z
  rw [PMF.map_apply, tsum_eq_sum fun h2 hh2 ↦ absurd (Finset.mem_univ h2) hh2]
  let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun h2 ↦ (h2 (Fin.last n), fun r : Fin n ↦ h2 r.castSucc)
      invFun := fun p2 ↦ Fin.lastCases p2.1 p2.2
      left_inv := fun h2 ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
      right_inv := fun p2 ↦ by ext <;> simp }
  have hlhs :
      (∑ h2 : Fin (n + 1) → Bool,
        if z = (fun r : Fin n ↦ h2 r.castSucc) then bernoulliVec u h2 else 0) =
      ∑ p2 : Bool × (Fin n → Bool),
        if z = p2.2 then bernoulliVec u (Fin.lastCases p2.1 p2.2) else 0 := by
    refine Fintype.sum_equiv e _ _ fun h2 ↦ ?_
    have hinv : Fin.lastCases (e h2).1 (e h2).2 = h2 := e.left_inv h2
    simp only [e, Equiv.coe_fn_mk] at hinv ⊢
    rw [hinv]
  have hdec :
      (∑ b : Fin (n + 1) → Bool,
        @ite ℝ≥0∞ (z = (fun r : Fin n ↦ b r.castSucc)) (Classical.propDecidable _)
          (bernoulliVec u b) 0) =
      ∑ h2 : Fin (n + 1) → Bool,
        if z = (fun r : Fin n ↦ h2 r.castSucc) then bernoulliVec u h2 else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hdec, hlhs, Fintype.sum_prod_type]
  have hinner : ∀ b : Bool,
      (∑ z' : Fin n → Bool, if z = z' then bernoulliVec u (Fin.lastCases b z') else 0) =
      bernoulliVec u (Fin.lastCases b z) := fun b ↦ by simp
  simp_rw [hinner, Fintype.sum_bool, bernoulliVec_apply, bernoulliVecWeight_def,
    Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
  set P := ∏ r : Fin n, bernoulliFactor (u r.castSucc) (z r)
  have hP : 0 ≤ P := Finset.prod_nonneg fun r _ ↦ bernoulliFactor_nonneg _ _
  rw [← ENNReal.ofReal_add (mul_nonneg hP (bernoulliFactor_nonneg _ true))
    (mul_nonneg hP (bernoulliFactor_nonneg _ false)), ← mul_add,
    bernoulliFactor_true, bernoulliFactor_false, add_sub_cancel, mul_one]

/-- Marginal distribution of the copied coordinates $Z_1$ under `gadgetStep2`. -/
lemma gadgetStep2_map_castSucc (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) (x : Fin n → Bool) :
    (gadgetStep2 n x₀ w x).map (fun h1 (j : Fin n) ↦ h1 j.castSucc) =
      bernoulliVec (fun j : Fin n ↦ w * spinVec x j) := by
  rw [gadgetStep2_def, bernoulliVec_map_castSucc]; simp

/-- Marginal distribution of the detector bit $A$ under `gadgetStep2`. -/
lemma gadgetStep2_map_last (n : ℕ) (x₀ : Fin n → Bool) (w : ℝ) (x : Fin n → Bool) :
    (gadgetStep2 n x₀ w x).map (fun h1 ↦ h1 (Fin.last n)) =
      bernoulliBool (Real.sigmoid (w * (spinDot x₀ x - (n : ℝ) + 1)))
        (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) := by
  rw [gadgetStep2_def, bernoulliVec_map_eval]; simp

/-- Marginal distribution of the forwarded coordinates $Z_2$ under `gadgetStep1`. -/
lemma gadgetStep1_map_castSucc (n : ℕ) (p w : ℝ) (h1 : Fin (n + 1) → Bool) :
    (gadgetStep1 n p w h1).map (fun h2 (j : Fin n) ↦ h2 j.castSucc) =
      bernoulliVec (fun j : Fin n ↦ w * spinVec h1 j.castSucc) := by
  rw [gadgetStep1_def, bernoulliVec_map_castSucc]; simp

/-- When $A = 1$, the sharing bit $B$ under `gadgetStep1` has law `bernoulliBool p`. -/
lemma gadgetStep1_map_last_of_true {n : ℕ} {p w : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {h1 : Fin (n + 1) → Bool} (hh1 : h1 (Fin.last n) = true) :
    (gadgetStep1 n p w h1).map (fun h2 ↦ h2 (Fin.last n)) =
      bernoulliBool p hp0.le hp1.le := by
  rw [gadgetStep1_def, bernoulliVec_map_eval, Fin.lastCases_last]
  have hval :
      ((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
        (Real.log (p / (1 - p)) - w) / 2 = Real.log (p / (1 - p)) := by
    simp [hh1]; ring
  simp only [hval, Real.sigmoid_log_div_one_sub hp0 hp1]

/-- When $A = -1$, the sharing bit $B$ under `gadgetStep1` has logit $-w$. -/
lemma gadgetStep1_map_last_of_false {n : ℕ} (p w : ℝ)
    {h1 : Fin (n + 1) → Bool} (hh1 : h1 (Fin.last n) = false) :
    (gadgetStep1 n p w h1).map (fun h2 ↦ h2 (Fin.last n)) =
      bernoulliBool (Real.sigmoid (-w)) (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) := by
  rw [gadgetStep1_def, bernoulliVec_map_eval, Fin.lastCases_last]
  have hval :
      ((w + Real.log (p / (1 - p))) / 2) * spinVec h1 (Fin.last n) +
        (Real.log (p / (1 - p)) - w) / 2 = -w := by
    simp [hh1]; ring
  simp only [hval]

/-- When $B = -1$, `gadgetStep0` reduces to `bernoulliVec (fun j ↦ w * spinVec h2 j.castSucc)`. -/
lemma gadgetStep0_of_last_false {n : ℕ} (xᵢ : Fin n → Bool) (w : ℝ)
    {h2 : Fin (n + 1) → Bool} (hh2 : h2 (Fin.last n) = false) :
    gadgetStep0 n xᵢ w h2 = bernoulliVec (fun j ↦ w * spinVec h2 j.castSucc) := by
  rw [gadgetStep0_def]; congr 1; ext j; simp [hh2]

/-- When $B = 1$, `gadgetStep0` has logits `w * spinVec h2 j.castSucc + 2 * w * spinVec xᵢ j`. -/
lemma gadgetStep0_of_last_true {n : ℕ} (xᵢ : Fin n → Bool) (w : ℝ)
    {h2 : Fin (n + 1) → Bool} (hh2 : h2 (Fin.last n) = true) :
    gadgetStep0 n xᵢ w h2 =
      bernoulliVec (fun j ↦ w * spinVec h2 j.castSucc + 2 * w * spinVec xᵢ j) := by
  rw [gadgetStep0_def]; congr 1; ext j; simp [hh2]; ring

private lemma bernoulliVec_eq_map_of_logits_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (u₁ : Fin d₁ → ℝ) (u₂ : Fin d₂ → ℝ)
    (hu : ∀ r : Fin d₁, u₁ r = u₂ (Fin.cast hd r)) :
    bernoulliVec u₁ = (bernoulliVec u₂).map (fun u j ↦ u (Fin.cast hd j)) := by
  ext u
  rw [PMF.map_apply, tsum_eq_sum fun z hz ↦ absurd (Finset.mem_univ z) hz]
  let u' : Fin d₂ → Bool := fun j ↦ u (Fin.cast hd.symm j)
  have hu_eq : u = fun j ↦ u' (Fin.cast hd j) := by ext j; simp [u']
  have hdec :
      (∑ b : Fin d₂ → Bool,
        @ite ℝ≥0∞ (u = fun j ↦ b (Fin.cast hd j)) (Classical.propDecidable _)
          (bernoulliVec u₂ b) 0) =
      ∑ z : Fin d₂ → Bool,
        if u = fun j ↦ z (Fin.cast hd j) then bernoulliVec u₂ z else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  have hsum :
      (∑ z : Fin d₂ → Bool,
        if u = fun j ↦ z (Fin.cast hd j) then bernoulliVec u₂ z else 0) =
      bernoulliVec u₂ u' := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u')]
    have hrest :
        ∑ z ∈ Finset.univ.erase u',
          (if u = fun j ↦ z (Fin.cast hd j) then bernoulliVec u₂ z else 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hne : u ≠ fun j ↦ z (Fin.cast hd j) := fun heq ↦
        (Finset.mem_erase.mp hz).1 (funext fun j ↦ by
          simpa [u'] using (congrFun heq (Fin.cast hd.symm j)).symm)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu_eq h), hrest, add_zero]
  rw [hdec, hsum, bernoulliVec_apply, bernoulliVec_apply]
  congr 1
  rw [bernoulliVecWeight_def, bernoulliVecWeight_def]
  exact Fintype.prod_equiv (Fin.castOrderIso hd).toEquiv _ _ fun r ↦ by simp [hu r, u']

/-- Step `2` of `sharingGadget` agrees with `gadgetStep2`. -/
lemma sharingGadget_stepKernel_two (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) (x : Fin n → Bool) :
    (sharingGadget n x₀ xᵢ p w).stepKernel ⟨2, by simp⟩
      (fun j ↦ x (Fin.cast (by simp) j)) =
    (gadgetStep2 n x₀ w x).map (fun u j ↦ u (Fin.cast (by simp) j)) := by
  rw [SigmoidBeliefNetwork.stepKernel_def, gadgetStep2_def]
  exact bernoulliVec_eq_map_of_logits_eq (by simp) _ _ (preActivation_two_eq n x₀ xᵢ p w x)

/-- Step `1` of `sharingGadget` agrees with `gadgetStep1`. -/
lemma sharingGadget_stepKernel_one (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (h1 : Fin (n + 1) → Bool) :
    (sharingGadget n x₀ xᵢ p w).stepKernel ⟨1, by simp⟩
      (fun j ↦ h1 (Fin.cast (by simp) j)) =
    (gadgetStep1 n p w h1).map (fun u j ↦ u (Fin.cast (by simp) j)) := by
  rw [SigmoidBeliefNetwork.stepKernel_def, gadgetStep1_def]
  exact bernoulliVec_eq_map_of_logits_eq (by simp) _ _ (preActivation_one_eq n x₀ xᵢ p w h1)

/-- Step `0` of `sharingGadget` agrees with `gadgetStep0`. -/
lemma sharingGadget_stepKernel_zero (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ)
    (h2 : Fin (n + 1) → Bool) :
    (sharingGadget n x₀ xᵢ p w).stepKernel ⟨0, by simp⟩
      (fun j ↦ h2 (Fin.cast (by simp) j)) =
    (gadgetStep0 n xᵢ w h2).map (fun u j ↦ u (Fin.cast (by simp) j)) := by
  rw [SigmoidBeliefNetwork.stepKernel_def, gadgetStep0_def]
  exact bernoulliVec_eq_map_of_logits_eq (by simp) _ _ (preActivation_zero_eq n x₀ xᵢ p w h2)

/-- The visible distribution of `sharingGadget` is the composition of the top-layer initialization
at `x₀` with `gadgetKernel`. -/
lemma sharingGadget_visibleDist (n : ℕ) (x₀ xᵢ : Fin n → Bool) (p w : ℝ) :
    (sharingGadget n x₀ xᵢ p w).visibleDist =
      (bernoulliVec (fun j ↦ w * spinVec x₀ j)).bind (gadgetKernel n x₀ xᵢ p w) := by
  have h1le : 1 ≤ (sharingGadget n x₀ xᵢ p w).numSteps := by simp
  have h2le : 2 ≤ (sharingGadget n x₀ xᵢ p w).numSteps := by simp
  have h3le : 3 ≤ (sharingGadget n x₀ xᵢ p w).numSteps := by simp
  have hdim0 : (sharingGadget n x₀ xᵢ p w).dims
      ((sharingGadget n x₀ xᵢ p w).layerIdxFromTop 0 (Nat.zero_le _)) = n := rfl
  have hdim1 : (sharingGadget n x₀ xᵢ p w).dims
      ((sharingGadget n x₀ xᵢ p w).layerIdxFromTop 1 h1le) = n + 1 := rfl
  have hdim2 : (sharingGadget n x₀ xᵢ p w).dims
      ((sharingGadget n x₀ xᵢ p w).layerIdxFromTop 2 h2le) = n + 1 := rfl
  have hdim3 : (sharingGadget n x₀ xᵢ p w).dims
      ((sharingGadget n x₀ xᵢ p w).layerIdxFromTop 3 h3le) = n := rfl
  have hd0 : (sharingGadget n x₀ xᵢ p w).layerDistFromTop 0 (Nat.zero_le _) =
      (bernoulliVec (fun j ↦ w * spinVec x₀ j)).map (fun v j ↦ v (Fin.cast hdim0 j)) := by
    rw [SigmoidBeliefNetwork.layerDistFromTop_zero]; rfl
  have hd1 : (sharingGadget n x₀ xᵢ p w).layerDistFromTop 1 h1le =
      ((bernoulliVec (fun j ↦ w * spinVec x₀ j)).bind (gadgetStep2 n x₀ w)).map
        (fun v j ↦ v (Fin.cast hdim1 j)) := by
    rw [SigmoidBeliefNetwork.layerDistFromTop_succ, hd0]; dsimp only; rw [PMF.bind_map]
    exact congrArg _ (bind_congr (m := PMF) fun x ↦
      (sharingGadget_stepKernel_two n x₀ xᵢ p w x).trans (PMF.map_id _))
  have hd2 : (sharingGadget n x₀ xᵢ p w).layerDistFromTop 2 h2le =
      ((bernoulliVec (fun j ↦ w * spinVec x₀ j)).bind
        (fun x ↦ (gadgetStep2 n x₀ w x).bind (gadgetStep1 n p w))).map
        (fun v j ↦ v (Fin.cast hdim2 j)) := by
    rw [SigmoidBeliefNetwork.layerDistFromTop_succ, hd1]
    dsimp only; rw [PMF.bind_map, PMF.bind_bind]
    exact congrArg _ (bind_congr (m := PMF) fun x ↦ bind_congr (m := PMF) fun h1 ↦
      (sharingGadget_stepKernel_one n x₀ xᵢ p w h1).trans (PMF.map_id _))
  have hd3 : (sharingGadget n x₀ xᵢ p w).layerDistFromTop
      (sharingGadget n x₀ xᵢ p w).numSteps (le_refl _) =
      ((bernoulliVec (fun j ↦ w * spinVec x₀ j)).bind (gadgetKernel n x₀ xᵢ p w)).map
        (fun v j ↦ v (Fin.cast hdim3 j)) := by
    change (sharingGadget n x₀ xᵢ p w).layerDistFromTop 3 h3le = _
    rw [SigmoidBeliefNetwork.layerDistFromTop_succ, hd2]
    dsimp only; rw [PMF.bind_map, PMF.bind_bind]
    congr 1; refine bind_congr (m := PMF) fun x ↦ ?_
    rw [gadgetKernel_def, PMF.bind_bind]
    exact bind_congr (m := PMF) fun h1 ↦ bind_congr (m := PMF) fun h2 ↦
      (sharingGadget_stepKernel_zero n x₀ xᵢ p w h2).trans (PMF.map_id _)
  rw [SigmoidBeliefNetwork.visibleDist_def, hd3]
  dsimp only
  exact (PMF.map_id _).trans (PMF.map_id _)

end StepKernels

/-! ### Continuity of the gadget kernel in `p ∈ (0, 1)` -/

section Continuity

private lemma continuousAt_finset_prod_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {p₀ : ℝ}
    (hf : ∀ j ∈ s, ContinuousAt (f j) p₀) :
    ContinuousAt (fun p ↦ ∏ j ∈ s, f j p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) p₀)
  | @insert a s ha ih =>
    rw [show (fun p ↦ ∏ j ∈ insert a s, f j p) = fun p ↦ f a p * ∏ j ∈ s, f j p from
      funext fun p ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {p₀ : ℝ}
    (hf : ∀ j ∈ s, ContinuousAt (f j) p₀) :
    ContinuousAt (fun p ↦ ∑ j ∈ s, f j p) p₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) p₀)
  | @insert a s ha ih =>
    rw [show (fun p ↦ ∑ j ∈ insert a s, f j p) = fun p ↦ f a p + ∑ j ∈ s, f j p from
      funext fun p ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_bernoulliVec_toReal {m : ℕ} {u : ℝ → Fin m → ℝ} {p₀ : ℝ}
    (hu : ∀ j : Fin m, ContinuousAt (fun p ↦ u p j) p₀) (v : Fin m → Bool) :
    ContinuousAt (fun p ↦ (bernoulliVec (u p) v).toReal) p₀ := by
  simp_rw [toReal_bernoulliVec_apply, bernoulliVecWeight_def]
  refine continuousAt_finset_prod_fun Finset.univ fun j _ ↦ ?_
  cases hv : v j
  · simp only [bernoulliFactor_false]
    exact continuousAt_const.sub ((Continuous.continuousAt continuous_sigmoid).comp (hu j))
  · simp only [bernoulliFactor_true]
    exact (Continuous.continuousAt continuous_sigmoid).comp (hu j)

private lemma continuousAt_gadgetStep1_toReal (n : ℕ) (w : ℝ)
    (h1 h2 : Fin (n + 1) → Bool) {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1) :
    ContinuousAt (fun p ↦ (gadgetStep1 n p w h1 h2).toReal) p₀ := by
  simp_rw [gadgetStep1_def]
  refine continuousAt_bernoulliVec_toReal (fun j ↦ ?_) h2
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.lastCases_last]
    have hdiv : ContinuousAt (fun p : ℝ ↦ p / (1 - p)) p₀ :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith)
    have hlog : ContinuousAt (fun p : ℝ ↦ Real.log (p / (1 - p))) p₀ :=
      (Real.continuousAt_log (ne_of_gt (div_pos hp0 (sub_pos.mpr hp1)))).comp
        (f := fun p : ℝ ↦ p / (1 - p)) hdiv
    exact ((continuousAt_const.add hlog).div_const 2 |>.mul continuousAt_const).add
      ((hlog.sub continuousAt_const).div_const 2)
  · intro r
    simp only [Fin.lastCases_castSucc]
    exact continuousAt_const

/-- For fixed `n, x₀, xᵢ, w, x, y`, the transition probability
`p ↦ (gadgetKernel n x₀ xᵢ p w x y).toReal` is continuous at every `p ∈ (0, 1)`. -/
theorem continuous_gadgetKernel_apply (n : ℕ) (x₀ xᵢ : Fin n → Bool) (w : ℝ)
    (x y : Fin n → Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousAt (fun p ↦ (gadgetKernel n x₀ xᵢ p w x y).toReal) p := by
  have hexpand : ∀ q : ℝ,
      (gadgetKernel n x₀ xᵢ q w x y).toReal =
        ∑ h1 : Fin (n + 1) → Bool,
          (gadgetStep2 n x₀ w x h1).toReal *
            ∑ h2 : Fin (n + 1) → Bool,
              (gadgetStep1 n q w h1 h2).toReal * (gadgetStep0 n xᵢ w h2 y).toReal := by
    intro q
    simp only [gadgetKernel_def, PMF.bind_apply,
      tsum_eq_sum fun h1 hh1 ↦ absurd (Finset.mem_univ h1) hh1]
    rw [ENNReal.toReal_sum (s := (Finset.univ : Finset (Fin (n + 1) → Bool)))]
    · refine Finset.sum_congr rfl fun (h1 : Fin (n + 1) → Bool) _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum (s := (Finset.univ : Finset (Fin (n + 1) → Bool)))]
      · simp_rw [ENNReal.toReal_mul]
      · intro h2 _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · intro h1 _
      refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_
      exact (ENNReal.sum_lt_top.2 fun h2 _ ↦
        ENNReal.mul_lt_top (PMF.apply_lt_top _ _) (PMF.apply_lt_top _ _)).ne
  simp_rw [hexpand]
  refine continuousAt_finset_sum_fun Finset.univ fun h1 _ ↦ ?_
  refine continuousAt_const.mul ?_
  refine continuousAt_finset_sum_fun Finset.univ fun h2 _ ↦ ?_
  exact (continuousAt_gadgetStep1_toReal n w h1 h2 hp0 hp1).mul continuousAt_const

/-- Continuity of `p ↦ (gadgetKernel n x₀ xᵢ p w x y).toReal` on the open interval `(0, 1)`. -/
theorem continuousOn_gadgetKernel_apply (n : ℕ) (x₀ xᵢ : Fin n → Bool) (w : ℝ)
    (x y : Fin n → Bool) :
    ContinuousOn (fun p ↦ (gadgetKernel n x₀ xᵢ p w x y).toReal) (Set.Ioo 0 1) :=
  fun _ hp ↦ (continuous_gadgetKernel_apply n x₀ xᵢ w x y hp.1 hp.2).continuousWithinAt

end Continuity

end Papers.arxiv_2609_05572
