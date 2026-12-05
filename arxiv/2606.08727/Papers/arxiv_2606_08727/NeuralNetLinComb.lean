module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.HatConstruction
public import Papers.arxiv_2606_08727.NeuralNets
public import Papers.arxiv_2606_08727.NeuralNetOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Parallel Addition and ReLU Linear Combinations (`NN_lincomb`)

Formalizes parallel same-depth network addition and the corrected ReLU linear-combination
construction (`NN_lincomb`, Section 6 / Appendix B of Elbrächter and Petersen,
arXiv:2606.08727).

## Main declarations

- `Papers.arxiv_2606_08727.zeroNetOfDepth`: depth-`L` zero network (`1 ≤ L`).
- `Papers.arxiv_2606_08727.parallelAddSameDepth`: parallel sum of two networks of equal depth.
- `Papers.arxiv_2606_08727.exists_reluLinComb`: corrected ReLU linear combination at target
  depth `L ≥ 1` with sharp connectivity and weight bounds.

## Source correspondence

- `arxiv_version.tex`:
  - Section 6 `\label{NN_lincomb}`: `zeroNetOfDepth`, `parallelAddSameDepth`,
    `exists_reluLinComb`.

## Formalization Notes

In `arxiv_version.tex`, Lemma `\label{NN_lincomb}` states the connectivity bound
`2 ∑ (M(Φ_i) + L(Φ_i))` and weight bound `max_i (|a_i| max{1, B(Φ_i)})`; padding a depth-1
network to depth `L` contributes `O(d' L)` rather than `L(Φ_i)` parameters, and summing at the
output layer can yield biases bounded by `∑ |a_i| max{1, B(Φ_i)}` (while inner layers of active
or zero-scaled branches have weights up to `max 1 |a_i| * max 1 B(Φ_i)`). `exists_reluLinComb`
formalizes the sharp corrected bounds.
-/

@[expose] public section

noncomputable section

open TauCeti.Neuromanifold
open scoped Finset

namespace Papers.arxiv_2606_08727

section LinComb

private lemma filter_card_le_sum_image {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {P : α → Prop} [DecidablePred P] {Q₁ : β → Prop} [DecidablePred Q₁]
    {Q₂ : γ → Prop} [DecidablePred Q₂]
    (g₁ : β → α) (g₂ : γ → α)
    (hcov : ∀ a, P a → (∃ b, Q₁ b ∧ g₁ b = a) ∨ (∃ c, Q₂ c ∧ g₂ c = a)) :
    (Finset.univ.filter P).card ≤
      (Finset.univ.filter Q₁).card + (Finset.univ.filter Q₂).card := by
  classical
  refine (Finset.card_le_card (Finset.subset_iff.mpr fun a ha ↦ ?_)).trans
    ((Finset.card_union_le ((Finset.univ.filter Q₁).image g₁)
      ((Finset.univ.filter Q₂).image g₂)).trans
      (add_le_add (Finset.card_image_le (f := g₁)) (Finset.card_image_le (f := g₂))))
  rcases hcov a (Finset.mem_filter.mp ha).2 with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

/-- Depth-`L` zero network realizing `0` with `0` connectivity and `0` weight bound for `1 ≤ L`. -/
def zeroNetOfDepth (d d' L : ℕ) (_hL : 1 ≤ L) : NeuralNet d d' where
  depthMinusOne := L - 1
  widths ℓ := if ℓ.1 = 0 then d else if ℓ.1 = L then d' else 0
  h0 := rfl
  hlast := by
    have hval : (Fin.last (L - 1 + 1)).1 = L := by dsimp [Fin.last]; omega
    change (if (Fin.last (L - 1 + 1)).1 = 0 then d
      else if (Fin.last (L - 1 + 1)).1 = L then d' else 0) = d'
    rw [hval, ite_eq_right (by omega), ite_eq_left rfl]
  weights _ := 0
  biases _ := 0

@[simp] theorem zeroNetOfDepth_depth (d d' L : ℕ) (hL : 1 ≤ L) :
    (zeroNetOfDepth d d' L hL).depth = L := by
  rw [NeuralNet.depth_def]; dsimp [zeroNetOfDepth]; omega

@[simp] theorem zeroNetOfDepth_connectivity (d d' L : ℕ) (hL : 1 ≤ L) :
    (zeroNetOfDepth d d' L hL).connectivity = 0 := by
  rw [NeuralNet.connectivity_def]
  change (∑ _i : Fin (zeroNetOfDepth d d' L hL).depth,
    ((Finset.univ.filter fun _p : Fin _ × Fin _ ↦ (0 : ℝ) ≠ 0).card +
      (Finset.univ.filter fun _r : Fin _ ↦ (0 : ℝ) ≠ 0).card)) = 0
  simp

@[simp] theorem zeroNetOfDepth_weightBound (d d' L : ℕ) (hL : 1 ≤ L) :
    (zeroNetOfDepth d d' L hL).weightBound = 0 := by
  have hle : (zeroNetOfDepth d d' L hL).weightBound ≤ 0 :=
    ((zeroNetOfDepth d d' L hL).weightBound_le_iff le_rfl).mpr
      ⟨fun i j k ↦ by change |(0 : ℝ)| ≤ 0; simp,
       fun i j ↦ by change |(0 : ℝ)| ≤ 0; simp⟩
  exact le_antisymm hle (zeroNetOfDepth d d' L hL).weightBound_nonneg

@[simp] theorem zeroNetOfDepth_realize (d d' L : ℕ) (hL : 1 ≤ L) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (zeroNetOfDepth d d' L hL).realize ρ x = 0 := by
  let Z := zeroNetOfDepth d d' L hL
  ext j
  let rlast : Fin (Z.widths (Fin.last (Z.depthMinusOne + 1))) := j.cast Z.hlast.symm
  rw [NeuralNet.realize_at Z ρ x j Z.depth rfl rlast rfl,
    NeuralNet.evalPrefix_succ_at Z ρ (x ∘ Fin.cast Z.h0) Z.depthMinusOne
      (Nat.lt_succ_self _) rlast (by omega),
    MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
  dsimp only [id_eq]
  change Matrix.mulVec (0 : Matrix (Fin _) (Fin _) ℝ) _ rlast + (0 : Fin _ → ℝ) rlast = 0
  simp only [Matrix.mulVec, dotProduct, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    Pi.zero_apply, add_zero]

/-- Layer widths of the parallel sum network `parallelNet Φ₁ Φ₂ hdm`. -/
def parallelWidths {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (ℓ : Fin (Φ₁.depthMinusOne + 2)) : ℕ :=
  if ℓ.1 = 0 then d else if ℓ.1 = Φ₁.depthMinusOne + 1 then d'
  else Φ₁.widths ℓ + Φ₂.widths (ℓ.cast (by rw [hdm]))

lemma parallelWidths_zero {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) : parallelWidths Φ₁ Φ₂ hdm 0 = d := rfl

lemma parallelWidths_last {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) :
    parallelWidths Φ₁ Φ₂ hdm (Fin.last (Φ₁.depthMinusOne + 1)) = d' := by
  simp [parallelWidths]

lemma parallelWidths_castSucc_zero {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)} (h0 : i.1 = 0) :
    parallelWidths Φ₁ Φ₂ hdm i.castSucc = d := by
  simp [parallelWidths, h0]

lemma parallelWidths_castSucc_pos {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)} (h0 : i.1 ≠ 0) :
    parallelWidths Φ₁ Φ₂ hdm i.castSucc =
      Φ₁.widths i.castSucc + Φ₂.widths (i.cast (by rw [hdm])).castSucc := by
  dsimp [parallelWidths]; split_ifs with h1 h2
  · exact absurd h1 h0
  · change i.1 = Φ₁.depthMinusOne + 1 at h2; omega
  · rfl

lemma parallelWidths_succ_last {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)}
    (hlast : i.1 = Φ₁.depthMinusOne) :
    parallelWidths Φ₁ Φ₂ hdm i.succ = d' := by
  simp [parallelWidths, hlast]

lemma parallelWidths_succ_lt {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)}
    (hlast : i.1 ≠ Φ₁.depthMinusOne) :
    parallelWidths Φ₁ Φ₂ hdm i.succ =
      Φ₁.widths i.succ + Φ₂.widths (i.cast (by rw [hdm])).succ := by
  dsimp [parallelWidths]
  split_ifs with h1
  · exact absurd (by simpa using h1) hlast
  · rfl

lemma pw_succ_1 {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)}
    (hlast : i.1 = Φ₁.depthMinusOne) : parallelWidths Φ₁ Φ₂ hdm i.succ = Φ₁.widths i.succ :=
  (parallelWidths_succ_last Φ₁ Φ₂ hdm hlast).trans
    ((congrArg Φ₁.widths (Fin.ext (by dsimp [Fin.last]; omega))).trans Φ₁.hlast).symm

lemma pw_succ_2 {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)}
    (hlast : i.1 = Φ₁.depthMinusOne) :
    parallelWidths Φ₁ Φ₂ hdm i.succ = Φ₂.widths (i.cast (by rw [hdm])).succ :=
  (parallelWidths_succ_last Φ₁ Φ₂ hdm hlast).trans
    ((congrArg Φ₂.widths (Fin.ext (by dsimp [Fin.last]; omega))).trans Φ₂.hlast).symm

lemma pw_castSucc_1 {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)} (h0 : i.1 = 0) :
    parallelWidths Φ₁ Φ₂ hdm i.castSucc = Φ₁.widths i.castSucc :=
  (parallelWidths_castSucc_zero Φ₁ Φ₂ hdm h0).trans
    ((congrArg Φ₁.widths (Fin.ext (by dsimp; omega))).trans Φ₁.h0).symm

lemma pw_castSucc_2 {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) {i : Fin (Φ₁.depthMinusOne + 1)} (h0 : i.1 = 0) :
    parallelWidths Φ₁ Φ₂ hdm i.castSucc = Φ₂.widths (i.cast (by rw [hdm])).castSucc :=
  (parallelWidths_castSucc_zero Φ₁ Φ₂ hdm h0).trans
    ((congrArg Φ₂.widths (Fin.ext (by dsimp; omega))).trans Φ₂.h0).symm

/-- Layer weight matrices of the parallel sum network `parallelNet Φ₁ Φ₂ hdm`. -/
def parallelWeight {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (i : Fin (Φ₁.depthMinusOne + 1)) :
    Matrix (Fin (parallelWidths Φ₁ Φ₂ hdm i.succ))
      (Fin (parallelWidths Φ₁ Φ₂ hdm i.castSucc)) ℝ :=
  let i₂ : Fin (Φ₂.depthMinusOne + 1) := i.cast (by rw [hdm])
  if hdm0 : Φ₁.depthMinusOne = 0 then
    Matrix.of fun r c ↦
      Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm (by omega)))
          (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm (by omega))) +
        Φ₂.weights i₂ (r.cast (pw_succ_2 Φ₁ Φ₂ hdm (by omega)))
          (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm (by omega)))
  else if h0 : i.1 = 0 then
    Matrix.of fun r c ↦
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm (by omega))) with
      | Sum.inl r1 => Φ₁.weights i r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm h0))
      | Sum.inr r2 => Φ₂.weights i₂ r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm h0))
  else if hlast : i.1 = Φ₁.depthMinusOne then
    Matrix.of fun r c ↦
      match finSumFinEquiv.symm (c.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0)) with
      | Sum.inl c1 => Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) c1
      | Sum.inr c2 => Φ₂.weights i₂ (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast)) c2
  else
    Matrix.of fun r c ↦
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast)),
          finSumFinEquiv.symm (c.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0)) with
      | Sum.inl r1, Sum.inl c1 => Φ₁.weights i r1 c1
      | Sum.inr r2, Sum.inr c2 => Φ₂.weights i₂ r2 c2
      | _, _ => 0

/-- Layer bias vectors of the parallel sum network `parallelNet Φ₁ Φ₂ hdm`. -/
def parallelBias {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (i : Fin (Φ₁.depthMinusOne + 1)) :
    Fin (parallelWidths Φ₁ Φ₂ hdm i.succ) → ℝ :=
  let i₂ : Fin (Φ₂.depthMinusOne + 1) := i.cast (by rw [hdm])
  if hlast : i.1 = Φ₁.depthMinusOne then
    fun r ↦ Φ₁.biases i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) +
      Φ₂.biases i₂ (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast))
  else fun r ↦
    match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast)) with
    | Sum.inl r1 => Φ₁.biases i r1
    | Sum.inr r2 => Φ₂.biases i₂ r2

/-- Parallel sum network combining `Φ₁` and `Φ₂` of equal `depthMinusOne`. -/
def parallelNet {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) : NeuralNet d d' where
  depthMinusOne := Φ₁.depthMinusOne
  widths := parallelWidths Φ₁ Φ₂ hdm
  h0 := parallelWidths_zero Φ₁ Φ₂ hdm
  hlast := parallelWidths_last Φ₁ Φ₂ hdm
  weights := parallelWeight Φ₁ Φ₂ hdm
  biases := parallelBias Φ₁ Φ₂ hdm

/-- Parallel sum of two neural networks `Φ₁ Φ₂ : NeuralNet d d'` having the same depth,
realizing `x ↦ Φ₁.realize ρ x + Φ₂.realize ρ x` for any activation `ρ`. -/
def parallelAddSameDepth {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d') (hdepth : Φ₁.depth = Φ₂.depth) :
    NeuralNet d d' :=
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega
  parallelNet Φ₁ Φ₂ hdm

private lemma parallelAddSameDepth_weights {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth)
    (i : Fin ((parallelAddSameDepth Φ₁ Φ₂ hdepth).depthMinusOne + 1))
    (r : Fin ((parallelAddSameDepth Φ₁ Φ₂ hdepth).widths i.succ))
    (c : Fin ((parallelAddSameDepth Φ₁ Φ₂ hdepth).widths i.castSucc)) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).weights i r c =
      parallelWeight Φ₁ Φ₂ (by rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega)
        (i.cast rfl) (r.cast rfl) (c.cast rfl) := rfl

private lemma parallelAddSameDepth_biases {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth)
    (i : Fin ((parallelAddSameDepth Φ₁ Φ₂ hdepth).depthMinusOne + 1))
    (r : Fin ((parallelAddSameDepth Φ₁ Φ₂ hdepth).widths i.succ)) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).biases i r =
      parallelBias Φ₁ Φ₂ (by rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega)
        (i.cast rfl) (r.cast rfl) := rfl

@[simp] theorem parallelAddSameDepth_depth {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).depth = Φ₁.depth := rfl

private lemma parallelWeight_single {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne = 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (r c) :
    parallelWeight Φ₁ Φ₂ hdm i r c =
      Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm (by omega)))
          (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm (by omega))) +
        Φ₂.weights (i.cast (by rw [hdm])) (r.cast (pw_succ_2 Φ₁ Φ₂ hdm (by omega)))
          (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm (by omega))) := by
  dsimp [parallelWeight]; rw [dite_eq_left hdm0]; rfl

private lemma parallelWeight_zero {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne ≠ 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (h0 : i.1 = 0) (r c) :
    parallelWeight Φ₁ Φ₂ hdm i r c =
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm (by omega))) with
      | Sum.inl r1 => Φ₁.weights i r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm h0))
      | Sum.inr r2 =>
          Φ₂.weights (i.cast (by rw [hdm])) r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm h0)) := by
  dsimp [parallelWeight]; rw [dite_eq_right hdm0, dite_eq_left h0]; rfl

private lemma parallelWeight_last {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne ≠ 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (h0 : i.1 ≠ 0) (hlast : i.1 = Φ₁.depthMinusOne) (r c) :
    parallelWeight Φ₁ Φ₂ hdm i r c =
      match finSumFinEquiv.symm (c.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0)) with
      | Sum.inl c1 => Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) c1
      | Sum.inr c2 =>
          Φ₂.weights (i.cast (by rw [hdm])) (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast)) c2 := by
  dsimp [parallelWeight]; rw [dite_eq_right hdm0, dite_eq_right h0, dite_eq_left hlast]; rfl

private lemma parallelWeight_mid {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne ≠ 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (h0 : i.1 ≠ 0) (hlast : i.1 ≠ Φ₁.depthMinusOne) (r c) :
    parallelWeight Φ₁ Φ₂ hdm i r c =
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast)),
          finSumFinEquiv.symm (c.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0)) with
      | Sum.inl r1, Sum.inl c1 => Φ₁.weights i r1 c1
      | Sum.inr r2, Sum.inr c2 => Φ₂.weights (i.cast (by rw [hdm])) r2 c2
      | _, _ => 0 := by
  dsimp [parallelWeight]; rw [dite_eq_right hdm0, dite_eq_right h0, dite_eq_right hlast]; rfl

private lemma parallelBias_last {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (i : Fin (Φ₁.depthMinusOne + 1))
    (hlast : i.1 = Φ₁.depthMinusOne) (r) :
    parallelBias Φ₁ Φ₂ hdm i r =
      Φ₁.biases i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) +
        Φ₂.biases (i.cast (by rw [hdm])) (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast)) := by
  dsimp [parallelBias]; rw [dite_eq_left hlast]

private lemma parallelBias_lt {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (i : Fin (Φ₁.depthMinusOne + 1))
    (hlast : i.1 ≠ Φ₁.depthMinusOne) (r) :
    parallelBias Φ₁ Φ₂ hdm i r =
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast)) with
      | Sum.inl r1 => Φ₁.biases i r1
      | Sum.inr r2 => Φ₂.biases (i.cast (by rw [hdm])) r2 := by
  dsimp [parallelBias]; rw [dite_eq_right hlast]

theorem parallelAddSameDepth_connectivity_le {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).connectivity ≤ Φ₁.connectivity + Φ₂.connectivity := by
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega
  rw [NeuralNet.connectivity_def, NeuralNet.connectivity_def, NeuralNet.connectivity_def]
  change (∑ i : Fin (Φ₁.depthMinusOne + 1),
      ((Finset.univ.filter fun p : Fin _ × Fin _ ↦
          parallelWeight Φ₁ Φ₂ hdm i p.1 p.2 ≠ 0).card +
        (Finset.univ.filter fun r : Fin _ ↦ parallelBias Φ₁ Φ₂ hdm i r ≠ 0).card)) ≤
    (∑ i : Fin (Φ₁.depthMinusOne + 1),
      ((Finset.univ.filter fun p : Fin _ × Fin _ ↦ Φ₁.weights i p.1 p.2 ≠ 0).card +
        (Finset.univ.filter fun r : Fin _ ↦ Φ₁.biases i r ≠ 0).card)) +
    ∑ i : Fin (Φ₂.depthMinusOne + 1),
      ((Finset.univ.filter fun p : Fin _ × Fin _ ↦ Φ₂.weights i p.1 p.2 ≠ 0).card +
        (Finset.univ.filter fun r : Fin _ ↦ Φ₂.biases i r ≠ 0).card)
  have hsum2 : (∑ i : Fin (Φ₂.depthMinusOne + 1),
      ((Finset.univ.filter fun p : Fin _ × Fin _ ↦ Φ₂.weights i p.1 p.2 ≠ 0).card +
        (Finset.univ.filter fun r : Fin _ ↦ Φ₂.biases i r ≠ 0).card)) =
      ∑ i : Fin (Φ₁.depthMinusOne + 1),
        ((Finset.univ.filter fun p : Fin _ × Fin _ ↦
            Φ₂.weights (i.cast (by rw [hdm])) p.1 p.2 ≠ 0).card +
          (Finset.univ.filter fun r : Fin _ ↦ Φ₂.biases (i.cast (by rw [hdm])) r ≠ 0).card) :=
    Fintype.sum_equiv (Fin.castOrderIso (by rw [hdm])).toEquiv.symm _ _ fun _ ↦ rfl
  rw [hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [add_add_add_comm]
  refine add_le_add ?_ ?_
  · let i₂ : Fin (Φ₂.depthMinusOne + 1) := i.cast (by rw [hdm])
    by_cases hdm0 : Φ₁.depthMinusOne = 0
    · refine @filter_card_le_sum_image _ _ _ _ _ _
        (fun p : Fin _ × Fin _ ↦ parallelWeight Φ₁ Φ₂ hdm i p.1 p.2 ≠ 0) _
        (fun p : Fin (Φ₁.widths i.succ) × Fin (Φ₁.widths i.castSucc) ↦
          Φ₁.weights i p.1 p.2 ≠ 0) _
        (fun p : Fin (Φ₂.widths i₂.succ) × Fin (Φ₂.widths i₂.castSucc) ↦
          Φ₂.weights i₂ p.1 p.2 ≠ 0) _
        (fun p ↦ (p.1.cast (pw_succ_1 Φ₁ Φ₂ hdm (by omega)).symm,
          p.2.cast (pw_castSucc_1 Φ₁ Φ₂ hdm (by omega)).symm))
        (fun p ↦ (p.1.cast (pw_succ_2 Φ₁ Φ₂ hdm (by omega)).symm,
          p.2.cast (pw_castSucc_2 Φ₁ Φ₂ hdm (by omega)).symm)) fun ⟨r, c⟩ hp ↦ ?_
      rw [parallelWeight_single Φ₁ Φ₂ hdm hdm0] at hp
      by_cases h1 : Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm (by omega)))
          (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm (by omega))) ≠ 0
      · exact Or.inl ⟨(_, _), h1, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      · exact Or.inr ⟨(_, _), fun h2 ↦
          hp (by rw [not_not.mp h1, h2, add_zero]), Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
    · by_cases h0 : i.1 = 0
      · have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm (i := i) (by omega)
        refine @filter_card_le_sum_image _ _ _ _ _ _
          (fun p : Fin _ × Fin _ ↦ parallelWeight Φ₁ Φ₂ hdm i p.1 p.2 ≠ 0) _
          (fun p : Fin (Φ₁.widths i.succ) × Fin (Φ₁.widths i.castSucc) ↦
            Φ₁.weights i p.1 p.2 ≠ 0) _
          (fun p : Fin (Φ₂.widths i₂.succ) × Fin (Φ₂.widths i₂.castSucc) ↦
            Φ₂.weights i₂ p.1 p.2 ≠ 0) _
          (fun p ↦ ((finSumFinEquiv (Sum.inl p.1)).cast hr.symm,
            p.2.cast (pw_castSucc_1 Φ₁ Φ₂ hdm h0).symm))
          (fun p ↦ ((finSumFinEquiv (Sum.inr p.1)).cast hr.symm,
            p.2.cast (pw_castSucc_2 Φ₁ Φ₂ hdm h0).symm)) fun ⟨r, c⟩ hp ↦ ?_
        rw [parallelWeight_zero Φ₁ Φ₂ hdm hdm0 i h0] at hp
        rcases hs : finSumFinEquiv.symm (r.cast hr) with r1 | r2 <;> rw [hs] at hp
        · exact Or.inl ⟨(r1, c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm h0)), hp,
            Prod.ext (Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl)) (Fin.ext rfl)⟩
        · exact Or.inr ⟨(r2, c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm h0)), hp,
            Prod.ext (Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl)) (Fin.ext rfl)⟩
      · by_cases hlast : i.1 = Φ₁.depthMinusOne
        · have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0
          refine @filter_card_le_sum_image _ _ _ _ _ _
            (fun p : Fin _ × Fin _ ↦ parallelWeight Φ₁ Φ₂ hdm i p.1 p.2 ≠ 0) _
            (fun p : Fin (Φ₁.widths i.succ) × Fin (Φ₁.widths i.castSucc) ↦
              Φ₁.weights i p.1 p.2 ≠ 0) _
            (fun p : Fin (Φ₂.widths i₂.succ) × Fin (Φ₂.widths i₂.castSucc) ↦
              Φ₂.weights i₂ p.1 p.2 ≠ 0) _
            (fun p ↦ (p.1.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast).symm,
              (finSumFinEquiv (Sum.inl p.2)).cast hc.symm))
            (fun p ↦ (p.1.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast).symm,
              (finSumFinEquiv (Sum.inr p.2)).cast hc.symm)) fun ⟨r, c⟩ hp ↦ ?_
          rw [parallelWeight_last Φ₁ Φ₂ hdm hdm0 i h0 hlast] at hp
          rcases hs : finSumFinEquiv.symm (c.cast hc) with c1 | c2 <;> rw [hs] at hp
          · exact Or.inl ⟨(r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast), c1), hp,
              Prod.ext (Fin.ext rfl) (Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl))⟩
          · exact Or.inr ⟨(r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast), c2), hp,
              Prod.ext (Fin.ext rfl) (Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl))⟩
        · have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast
          have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0
          refine @filter_card_le_sum_image _ _ _ _ _ _
            (fun p : Fin _ × Fin _ ↦ parallelWeight Φ₁ Φ₂ hdm i p.1 p.2 ≠ 0) _
            (fun p : Fin (Φ₁.widths i.succ) × Fin (Φ₁.widths i.castSucc) ↦
              Φ₁.weights i p.1 p.2 ≠ 0) _
            (fun p : Fin (Φ₂.widths i₂.succ) × Fin (Φ₂.widths i₂.castSucc) ↦
              Φ₂.weights i₂ p.1 p.2 ≠ 0) _
            (fun p ↦ ((finSumFinEquiv (Sum.inl p.1)).cast hr.symm,
              (finSumFinEquiv (Sum.inl p.2)).cast hc.symm))
            (fun p ↦ ((finSumFinEquiv (Sum.inr p.1)).cast hr.symm,
              (finSumFinEquiv (Sum.inr p.2)).cast hc.symm)) fun ⟨r, c⟩ hp ↦ ?_
          rw [parallelWeight_mid Φ₁ Φ₂ hdm hdm0 i h0 hlast] at hp
          rcases hsr : finSumFinEquiv.symm (r.cast hr) with r1 | r2 <;>
            rcases hsc : finSumFinEquiv.symm (c.cast hc) with c1 | c2 <;> rw [hsr, hsc] at hp
          · exact Or.inl ⟨(r1, c1), hp, Prod.ext
              (Fin.ext (by rw [← hsr, Equiv.apply_symm_apply]; rfl))
              (Fin.ext (by rw [← hsc, Equiv.apply_symm_apply]; rfl))⟩
          · exact absurd rfl hp
          · exact absurd rfl hp
          · exact Or.inr ⟨(r2, c2), hp, Prod.ext
              (Fin.ext (by rw [← hsr, Equiv.apply_symm_apply]; rfl))
              (Fin.ext (by rw [← hsc, Equiv.apply_symm_apply]; rfl))⟩
  · let i₂ : Fin (Φ₂.depthMinusOne + 1) := i.cast (by rw [hdm])
    by_cases hlast : i.1 = Φ₁.depthMinusOne
    · refine @filter_card_le_sum_image _ _ _ _ _ _
        (fun r : Fin _ ↦ parallelBias Φ₁ Φ₂ hdm i r ≠ 0) _
        (fun r1 : Fin (Φ₁.widths i.succ) ↦ Φ₁.biases i r1 ≠ 0) _
        (fun r2 : Fin (Φ₂.widths i₂.succ) ↦ Φ₂.biases i₂ r2 ≠ 0) _
        (fun r1 ↦ r1.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast).symm)
        (fun r2 ↦ r2.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast).symm)
        fun r hr ↦ ?_
      rw [parallelBias_last Φ₁ Φ₂ hdm i hlast] at hr
      by_cases h1 : Φ₁.biases i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) ≠ 0
      · exact Or.inl ⟨r.cast _, h1, Fin.ext rfl⟩
      · exact Or.inr ⟨r.cast _, fun h2 ↦ hr (by rw [not_not.mp h1, h2, add_zero]), Fin.ext rfl⟩
    · have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast
      refine @filter_card_le_sum_image _ _ _ _ _ _
        (fun r : Fin _ ↦ parallelBias Φ₁ Φ₂ hdm i r ≠ 0) _
        (fun r1 : Fin (Φ₁.widths i.succ) ↦ Φ₁.biases i r1 ≠ 0) _
        (fun r2 : Fin (Φ₂.widths i₂.succ) ↦ Φ₂.biases i₂ r2 ≠ 0) _
        (fun r1 ↦ (finSumFinEquiv (Sum.inl r1)).cast hr.symm)
        (fun r2 ↦ (finSumFinEquiv (Sum.inr r2)).cast hr.symm)
        fun r hr_nz ↦ ?_
      rw [parallelBias_lt Φ₁ Φ₂ hdm i hlast] at hr_nz
      rcases hs : finSumFinEquiv.symm (r.cast hr) with r1 | r2 <;> rw [hs] at hr_nz
      · exact Or.inl ⟨r1, hr_nz, Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl)⟩
      · exact Or.inr ⟨r2, hr_nz, Fin.ext (by rw [← hs, Equiv.apply_symm_apply]; rfl)⟩

private lemma parallelAddSameDepth_weightBound_depthOne {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) (h1 : Φ₁.depth = 1) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).weightBound ≤ Φ₁.weightBound + Φ₂.weightBound := by
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    change Φ₁.depthMinusOne + 1 = Φ₂.depthMinusOne + 1 at hdepth; omega
  have hdm0 : Φ₁.depthMinusOne = 0 := by change Φ₁.depthMinusOne + 1 = 1 at h1; omega
  have hidm : (parallelAddSameDepth Φ₁ Φ₂ hdepth).depthMinusOne = Φ₁.depthMinusOne := rfl
  refine ((parallelAddSameDepth Φ₁ Φ₂ hdepth).weightBound_le_iff
    (add_nonneg Φ₁.weightBound_nonneg Φ₂.weightBound_nonneg)).mpr ⟨?_, ?_⟩
  · intro i r c
    rw [parallelAddSameDepth_weights, parallelWeight_single Φ₁ Φ₂ _ hdm0]
    exact (abs_add_le _ _).trans (add_le_add (Φ₁.abs_weight_le_weightBound (i.cast rfl) _ _)
      (Φ₂.abs_weight_le_weightBound ((i.cast rfl).cast (by rw [hidm, hdm])) _ _))
  · intro i r
    rw [parallelAddSameDepth_biases,
      parallelBias_last Φ₁ Φ₂ _ (i.cast rfl) (by change i.1 = Φ₁.depthMinusOne; omega)]
    exact (abs_add_le _ _).trans (add_le_add (Φ₁.abs_bias_le_weightBound (i.cast rfl) _)
      (Φ₂.abs_bias_le_weightBound ((i.cast rfl).cast (by rw [hidm, hdm])) _))

private lemma parallelAddSameDepth_inner_le {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) (h2 : 2 ≤ Φ₁.depth) {B : ℝ} (hB : 0 ≤ B)
    (h1w : ∀ i r c, |Φ₁.weights i r c| ≤ B)
    (h1b : ∀ i : Fin Φ₁.depth, i.1 ≠ Φ₁.depthMinusOne → ∀ r, |Φ₁.biases i r| ≤ B)
    (h2w : Φ₂.weightBound ≤ B) :
    (∀ i r c, |(parallelAddSameDepth Φ₁ Φ₂ hdepth).weights i r c| ≤ B) ∧
      (∀ i : Fin (parallelAddSameDepth Φ₁ Φ₂ hdepth).depth,
        i.1 ≠ (parallelAddSameDepth Φ₁ Φ₂ hdepth).depthMinusOne →
          ∀ r, |(parallelAddSameDepth Φ₁ Φ₂ hdepth).biases i r| ≤ B) := by
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    change Φ₁.depthMinusOne + 1 = Φ₂.depthMinusOne + 1 at hdepth; omega
  have hdm0 : Φ₁.depthMinusOne ≠ 0 := by change 2 ≤ Φ₁.depthMinusOne + 1 at h2; omega
  have hidm : (parallelAddSameDepth Φ₁ Φ₂ hdepth).depthMinusOne = Φ₁.depthMinusOne := rfl
  refine ⟨fun i r c ↦ ?_, fun i hi r ↦ ?_⟩
  · let i₁ : Fin (Φ₁.depthMinusOne + 1) := i.cast rfl
    let i₂ : Fin (Φ₂.depthMinusOne + 1) := i₁.cast (congrArg (· + 1) hdm)
    let r₁ : Fin (parallelWidths Φ₁ Φ₂ hdm i₁.succ) := r.cast rfl
    let c₁ : Fin (parallelWidths Φ₁ Φ₂ hdm i₁.castSucc) := c.cast rfl
    rw [parallelAddSameDepth_weights]
    by_cases h0 : i₁.1 = 0
    · rw [parallelWeight_zero Φ₁ Φ₂ _ hdm0 i₁ h0]
      cases finSumFinEquiv.symm (r₁.cast (parallelWidths_succ_lt Φ₁ Φ₂ _ (by dsimp [i₁]; omega)))
      · exact h1w i₁ _ _
      · exact (Φ₂.abs_weight_le_weightBound i₂ _ _).trans h2w
    · by_cases hlast : i₁.1 = Φ₁.depthMinusOne
      · rw [parallelWeight_last Φ₁ Φ₂ _ hdm0 i₁ h0 hlast]
        cases finSumFinEquiv.symm (c₁.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ _ h0))
        · exact h1w i₁ _ _
        · exact (Φ₂.abs_weight_le_weightBound i₂ _ _).trans h2w
      · rw [parallelWeight_mid Φ₁ Φ₂ _ hdm0 i₁ h0 hlast]
        cases finSumFinEquiv.symm (r₁.cast (parallelWidths_succ_lt Φ₁ Φ₂ _ hlast)) <;>
          cases finSumFinEquiv.symm (c₁.cast (parallelWidths_castSucc_pos Φ₁ Φ₂ _ h0))
        · exact h1w i₁ _ _
        · rw [abs_zero]; exact hB
        · rw [abs_zero]; exact hB
        · exact (Φ₂.abs_weight_le_weightBound i₂ _ _).trans h2w
  · let i₁ : Fin (Φ₁.depthMinusOne + 1) := i.cast rfl
    let i₂ : Fin (Φ₂.depthMinusOne + 1) := i₁.cast (congrArg (· + 1) hdm)
    let r₁ : Fin (parallelWidths Φ₁ Φ₂ hdm i₁.succ) := r.cast rfl
    rw [parallelAddSameDepth_biases, parallelBias_lt Φ₁ Φ₂ _ i₁ hi]
    cases finSumFinEquiv.symm (r₁.cast (parallelWidths_succ_lt Φ₁ Φ₂ _ hi))
    · exact h1b i₁ hi _
    · exact (Φ₂.abs_bias_le_weightBound i₂ _).trans h2w

private lemma parallelAddSameDepth_bias_last_le {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) (r : Fin d') :
    |(parallelAddSameDepth Φ₁ Φ₂ hdepth).biases (Fin.last _)
        (r.cast (parallelAddSameDepth Φ₁ Φ₂ hdepth).hlast.symm)| ≤
      |Φ₁.biases (Fin.last _) (r.cast Φ₁.hlast.symm)| +
        |Φ₂.biases (Fin.last _) (r.cast Φ₂.hlast.symm)| := by
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega
  have hlast : (Fin.last Φ₁.depthMinusOne).1 = Φ₁.depthMinusOne := Fin.val_last _
  let r0 : Fin (parallelWidths Φ₁ Φ₂ hdm (Fin.last Φ₁.depthMinusOne).succ) :=
    r.cast (parallelWidths_succ_last Φ₁ Φ₂ hdm hlast).symm
  have hreq : (r.cast (parallelAddSameDepth Φ₁ Φ₂ hdepth).hlast.symm) = r0 := Fin.ext rfl
  change |parallelBias Φ₁ Φ₂ hdm (Fin.last _) _| ≤ _
  rw [hreq, parallelBias_last Φ₁ Φ₂ hdm (Fin.last _) hlast]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact le_of_eq (congrArg (fun z ↦ |Φ₁.biases (Fin.last _) z|) (Fin.ext rfl))
  · have h2 : ∀ (a : Fin (Φ₂.depthMinusOne + 1)), a = Fin.last _ →
        ∀ (x : Fin (Φ₂.widths a.succ)), x.1 = r.1 →
          Φ₂.biases a x = Φ₂.biases (Fin.last _) (r.cast Φ₂.hlast.symm) := by
      rintro a rfl x hx; congr 1; exact Fin.ext hx
    exact le_of_eq (congrArg abs (h2 _ (Fin.ext (by dsimp [Fin.last]; omega)) _ rfl))

private lemma mulVec_parallelWeight_mid {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne ≠ 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (h0 : i.1 ≠ 0) (hlast : i.1 ≠ Φ₁.depthMinusOne)
    (v₁ : Fin (Φ₁.widths i.castSucc) → ℝ)
    (v₂ : Fin (Φ₂.widths (i.cast (by rw [hdm])).castSucc) → ℝ)
    (vP : Fin (parallelWidths Φ₁ Φ₂ hdm i.castSucc) → ℝ)
    (hv : ∀ s, vP ((finSumFinEquiv s).cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0).symm) =
      Sum.elim v₁ v₂ s)
    (r : Fin (parallelWidths Φ₁ Φ₂ hdm i.succ)) :
    Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i) vP r =
      match finSumFinEquiv.symm (r.cast (parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast)) with
      | Sum.inl r1 => Matrix.mulVec (Φ₁.weights i) v₁ r1
      | Sum.inr r2 => Matrix.mulVec (Φ₂.weights (i.cast (by rw [hdm]))) v₂ r2 := by
  have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0
  have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm hlast
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (Fin.castOrderIso hc).toEquiv.symm, ← Equiv.sum_comp finSumFinEquiv,
    Fintype.sum_sum_type]
  have hcast : ∀ z, (Fin.castOrderIso hc).toEquiv.symm z = z.cast hc.symm := fun _ ↦ rfl
  simp_rw [hcast]
  have hterm : ∀ s,
      (match s with
      | Sum.inl c1 => parallelWeight Φ₁ Φ₂ hdm i r ((finSumFinEquiv (Sum.inl c1)).cast hc.symm) *
          vP ((finSumFinEquiv (Sum.inl c1)).cast hc.symm)
      | Sum.inr c2 => parallelWeight Φ₁ Φ₂ hdm i r ((finSumFinEquiv (Sum.inr c2)).cast hc.symm) *
          vP ((finSumFinEquiv (Sum.inr c2)).cast hc.symm)) =
      match s, finSumFinEquiv.symm (r.cast hr) with
      | Sum.inl c1, Sum.inl r1 => Φ₁.weights i r1 c1 * v₁ c1
      | Sum.inr c2, Sum.inr r2 => Φ₂.weights (i.cast (by rw [hdm])) r2 c2 * v₂ c2
      | _, _ => 0 := fun s ↦ by
    have hsc : finSumFinEquiv.symm (((finSumFinEquiv s).cast hc.symm).cast hc) = s := by
      rw [show (((finSumFinEquiv s).cast hc.symm).cast hc) = finSumFinEquiv s from Fin.ext rfl,
        Equiv.symm_apply_apply]
    cases s <;>
      (dsimp only; rw [parallelWeight_mid Φ₁ Φ₂ hdm hdm0 i h0 hlast, hv, hsc]
       cases finSumFinEquiv.symm (r.cast hr) <;> simp)
  rw [Finset.sum_congr rfl fun c1 _ ↦ hterm (Sum.inl c1),
    Finset.sum_congr rfl fun c2 _ ↦ hterm (Sum.inr c2)]
  cases finSumFinEquiv.symm (r.cast hr) <;> simp

private lemma mulVec_parallelWeight_last {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne) (hdm0 : Φ₁.depthMinusOne ≠ 0)
    (i : Fin (Φ₁.depthMinusOne + 1)) (h0 : i.1 ≠ 0) (hlast : i.1 = Φ₁.depthMinusOne)
    (v₁ : Fin (Φ₁.widths i.castSucc) → ℝ)
    (v₂ : Fin (Φ₂.widths (i.cast (by rw [hdm])).castSucc) → ℝ)
    (vP : Fin (parallelWidths Φ₁ Φ₂ hdm i.castSucc) → ℝ)
    (hv : ∀ s, vP ((finSumFinEquiv s).cast (parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0).symm) =
      Sum.elim v₁ v₂ s)
    (r : Fin (parallelWidths Φ₁ Φ₂ hdm i.succ)) :
    Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i) vP r =
      Matrix.mulVec (Φ₁.weights i) v₁ (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) +
        Matrix.mulVec (Φ₂.weights (i.cast (by rw [hdm]))) v₂
          (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast)) := by
  have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm h0
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (Fin.castOrderIso hc).toEquiv.symm, ← Equiv.sum_comp finSumFinEquiv,
    Fintype.sum_sum_type]
  have hcast : ∀ z, (Fin.castOrderIso hc).toEquiv.symm z = z.cast hc.symm := fun _ ↦ rfl
  simp_rw [hcast]
  have hterm : ∀ s,
      (match s with
      | Sum.inl c1 => parallelWeight Φ₁ Φ₂ hdm i r ((finSumFinEquiv (Sum.inl c1)).cast hc.symm) *
          vP ((finSumFinEquiv (Sum.inl c1)).cast hc.symm)
      | Sum.inr c2 => parallelWeight Φ₁ Φ₂ hdm i r ((finSumFinEquiv (Sum.inr c2)).cast hc.symm) *
          vP ((finSumFinEquiv (Sum.inr c2)).cast hc.symm)) =
      match s with
      | Sum.inl c1 => Φ₁.weights i (r.cast (pw_succ_1 Φ₁ Φ₂ hdm hlast)) c1 * v₁ c1
      | Sum.inr c2 =>
          Φ₂.weights (i.cast (by rw [hdm])) (r.cast (pw_succ_2 Φ₁ Φ₂ hdm hlast)) c2 * v₂ c2 :=
    fun s ↦ by
      have hsc : finSumFinEquiv.symm (((finSumFinEquiv s).cast hc.symm).cast hc) = s := by
        rw [show (((finSumFinEquiv s).cast hc.symm).cast hc) = finSumFinEquiv s from Fin.ext rfl,
          Equiv.symm_apply_apply]
      cases s <;> (dsimp only; rw [parallelWeight_last Φ₁ Φ₂ hdm hdm0 i h0 hlast, hv, hsc]; rfl)
  rw [Finset.sum_congr rfl fun c1 _ ↦ hterm (Sum.inl c1),
    Finset.sum_congr rfl fun c2 _ ↦ hterm (Sum.inr c2)]

private lemma evalPrefix_fin_cast {d d' : ℕ} (N : NeuralNet d d') (ρ : ℝ → ℝ)
    (u : Fin ((N.toMLPSpec ρ).width 0) → ℝ)
    {k₁ k₂ : Fin (N.depth + 1)} (hk : k₁ = k₂)
    (c : Fin ((N.toMLPSpec ρ).width k₁)) :
    (N.toMLPSpec ρ).evalPrefix (N.toParameters ρ) u k₁ c =
      (N.toMLPSpec ρ).evalPrefix (N.toParameters ρ) u k₂
        (c.cast (congrArg ((N.toMLPSpec ρ).width) hk)) := by
  subst hk; rfl

private lemma weights_fin_cast {d d' : ℕ} (N : NeuralNet d d')
    {k₁ k₂ : Fin (N.depthMinusOne + 1)} (hk : k₁ = k₂)
    (r : Fin (N.widths k₁.succ)) (c : Fin (N.widths k₁.castSucc)) :
    N.weights k₁ r c =
      N.weights k₂ (r.cast (congrArg (fun k ↦ N.widths k.succ) hk))
        (c.cast (congrArg (fun k ↦ N.widths k.castSucc) hk)) := by
  subst hk; rfl

private lemma biases_fin_cast {d d' : ℕ} (N : NeuralNet d d')
    {k₁ k₂ : Fin (N.depthMinusOne + 1)} (hk : k₁ = k₂)
    (r : Fin (N.widths k₁.succ)) :
    N.biases k₁ r =
      N.biases k₂ (r.cast (congrArg (fun k ↦ N.widths k.succ) hk)) := by
  subst hk; rfl

theorem parallelAddSameDepth_realize {d d' : ℕ} (Φ₁ Φ₂ : NeuralNet d d')
    (hdepth : Φ₁.depth = Φ₂.depth) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    (parallelAddSameDepth Φ₁ Φ₂ hdepth).realize ρ x = Φ₁.realize ρ x + Φ₂.realize ρ x := by
  have hdm : Φ₁.depthMinusOne = Φ₂.depthMinusOne := by
    rw [NeuralNet.depth_def, NeuralNet.depth_def] at hdepth; omega
  change (parallelNet Φ₁ Φ₂ hdm).realize ρ x = Φ₁.realize ρ x + Φ₂.realize ρ x
  have h1d : Φ₁.depth = Φ₁.depthMinusOne + 1 := rfl
  have h2d : Φ₂.depth = Φ₂.depthMinusOne + 1 := rfl
  let x1 : Fin ((Φ₁.toMLPSpec ρ).width 0) → ℝ := x ∘ Fin.cast Φ₁.h0
  let x2 : Fin ((Φ₂.toMLPSpec ρ).width 0) → ℝ := x ∘ Fin.cast Φ₂.h0
  let xP : Fin (((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).width 0) → ℝ :=
    x ∘ Fin.cast (parallelNet Φ₁ Φ₂ hdm).h0
  by_cases hdm0 : Φ₁.depthMinusOne = 0
  · have hP1 : (parallelNet Φ₁ Φ₂ hdm).depth = 1 := by change Φ₁.depthMinusOne + 1 = 1; omega
    have h11 : Φ₁.depth = 1 := by rw [h1d, hdm0]
    have h21 : Φ₂.depth = 1 := by omega
    ext j; dsimp only [Pi.add_apply]
    let i0 : Fin (Φ₁.depthMinusOne + 1) := ⟨0, Nat.succ_pos _⟩
    let i0₂ : Fin (Φ₂.depthMinusOne + 1) := i0.cast (by rw [hdm])
    have hlast1 : (⟨1, by omega⟩ : Fin (Φ₁.depthMinusOne + 2)) = Fin.last (Φ₁.depthMinusOne + 1) :=
      Fin.ext (show 1 = (Fin.last (Φ₁.depthMinusOne + 1)).1 by rw [Fin.val_last]; omega)
    have hlast2 : (⟨1, by omega⟩ : Fin (Φ₂.depthMinusOne + 2)) = Fin.last (Φ₂.depthMinusOne + 1) :=
      Fin.ext (show 1 = (Fin.last (Φ₂.depthMinusOne + 1)).1 by rw [Fin.val_last]; omega)
    have hPw1 : (parallelNet Φ₁ Φ₂ hdm).widths ⟨1, by omega⟩ = d' := by
      change parallelWidths Φ₁ Φ₂ hdm ⟨1, by omega⟩ = d'
      rw [hlast1]; exact parallelWidths_last Φ₁ Φ₂ hdm
    have h1w1 : Φ₁.widths ⟨1, by omega⟩ = d' := by rw [hlast1]; exact Φ₁.hlast
    have h2w1 : Φ₂.widths ⟨1, by omega⟩ = d' := by rw [hlast2]; exact Φ₂.hlast
    rw [NeuralNet.realize_at (parallelNet Φ₁ Φ₂ hdm) ρ x j 1 hP1.symm (j.cast hPw1.symm) rfl,
      NeuralNet.realize_at Φ₁ ρ x j 1 h11.symm (j.cast h1w1.symm) rfl,
      NeuralNet.realize_at Φ₂ ρ x j 1 h21.symm (j.cast h2w1.symm) rfl,
      NeuralNet.evalPrefix_succ_at (parallelNet Φ₁ Φ₂ hdm) ρ _ 0 (Nat.succ_pos _) _ (by omega),
      NeuralNet.evalPrefix_succ_at Φ₁ ρ _ 0 (Nat.succ_pos _) _ (by omega),
      NeuralNet.evalPrefix_succ_at Φ₂ ρ _ 0 (by omega) _ (by omega),
      MLPSpec.layerActivation_of_val_add_one_eq _ _ hP1.symm,
      MLPSpec.layerActivation_of_val_add_one_eq _ _ h11.symm,
      MLPSpec.layerActivation_of_val_add_one_eq _ _ h21.symm]
    dsimp only [id_eq]
    have hz0 : ∀ (N : NeuralNet d d') (u : Fin ((N.toMLPSpec ρ).width 0) → ℝ)
        (h0 : 0 < N.depth + 1), (N.toMLPSpec ρ).evalPrefix (N.toParameters ρ) u ⟨0, h0⟩ = u :=
      fun _ _ _ ↦ MLPSpec.evalPrefix_zero _ _ _
    rw [hz0, hz0, hz0]
    let rP : Fin (parallelWidths Φ₁ Φ₂ hdm i0.succ) := j.cast hPw1.symm
    let r1 : Fin (Φ₁.widths i0.succ) := j.cast h1w1.symm
    let r2 : Fin (Φ₂.widths i0₂.succ) := j.cast h2w1.symm
    change Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i0) xP rP + parallelBias Φ₁ Φ₂ hdm i0 rP =
      (Matrix.mulVec (Φ₁.weights i0) x1 r1 + Φ₁.biases i0 r1) +
        (Matrix.mulVec (Φ₂.weights i0₂) x2 r2 + Φ₂.biases i0₂ r2)
    rw [parallelBias_last Φ₁ Φ₂ hdm i0 (by omega)]
    simp only [Matrix.mulVec, dotProduct]
    have hs1 := Fintype.sum_equiv (Fin.castOrderIso (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)).toEquiv
      (fun c ↦ Φ₁.weights i0 r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)) * xP c)
      (fun c ↦ Φ₁.weights i0 r1 c * x1 c) fun c ↦
      congrArg (Φ₁.weights i0 r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)) * ·)
        (congrArg x (Fin.ext rfl))
    have hs2 := Fintype.sum_equiv (Fin.castOrderIso (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)).toEquiv
      (fun c ↦ Φ₂.weights i0₂ r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)) * xP c)
      (fun c ↦ Φ₂.weights i0₂ r2 c * x2 c) fun c ↦
      congrArg (Φ₂.weights i0₂ r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)) * ·)
        (congrArg x (Fin.ext rfl))
    have hterm : ∀ c, parallelWeight Φ₁ Φ₂ hdm i0 rP c * xP c =
        Φ₁.weights i0 r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)) * xP c +
          Φ₂.weights i0₂ r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)) * xP c := fun c ↦ by
      rw [parallelWeight_single Φ₁ Φ₂ hdm hdm0, add_mul]; rfl
    have hb1 : Φ₁.biases i0 (rP.cast (pw_succ_1 Φ₁ Φ₂ hdm (by omega))) = Φ₁.biases i0 r1 :=
      congrArg (Φ₁.biases i0) (Fin.ext rfl)
    have hb2 : Φ₂.biases (i0.cast (by rw [hdm])) (rP.cast (pw_succ_2 Φ₁ Φ₂ hdm (by omega))) =
        Φ₂.biases i0₂ r2 := congrArg (Φ₂.biases i0₂) (Fin.ext rfl)
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib, hs1, hs2, hb1, hb2]; ring
  · have hp_dm : (parallelNet Φ₁ Φ₂ hdm).depthMinusOne = Φ₁.depthMinusOne := rfl
    have hp_d : (parallelNet Φ₁ Φ₂ hdm).depth = Φ₁.depthMinusOne + 1 := rfl
    have hwm : ∀ (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ Φ₁.depthMinusOne)
        (h3 : ℓ < Φ₁.depthMinusOne + 2),
        parallelWidths Φ₁ Φ₂ hdm ⟨ℓ, h3⟩ =
          Φ₁.widths ⟨ℓ, by omega⟩ + Φ₂.widths ⟨ℓ, by omega⟩ := fun ℓ h1 h2 h3 ↦ by
      dsimp [parallelWidths]; split_ifs with h0 hl
      · omega
      · omega
      · rfl
    have hz0 : ∀ (N : NeuralNet d d') (u : Fin ((N.toMLPSpec ρ).width 0) → ℝ)
        (h0 : 0 < N.depth + 1), (N.toMLPSpec ρ).evalPrefix (N.toParameters ρ) u ⟨0, h0⟩ = u :=
      fun _ _ _ ↦ MLPSpec.evalPrefix_zero _ _ _
    have hprefix : ∀ (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ Φ₁.depthMinusOne)
        (hℓ3 : ℓ < Φ₁.depthMinusOne + 2) (r : Fin (parallelWidths Φ₁ Φ₂ hdm ⟨ℓ, hℓ3⟩)),
        ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).evalPrefix
            ((parallelNet Φ₁ Φ₂ hdm).toParameters ρ) xP ⟨ℓ, hℓ3⟩ r =
          match finSumFinEquiv.symm (r.cast (hwm ℓ hℓ1 hℓ2 hℓ3)) with
          | Sum.inl r1 => (Φ₁.toMLPSpec ρ).evalPrefix (Φ₁.toParameters ρ) x1 ⟨ℓ, by omega⟩ r1
          | Sum.inr r2 =>
              (Φ₂.toMLPSpec ρ).evalPrefix (Φ₂.toParameters ρ) x2 ⟨ℓ, by omega⟩ r2 := by
      intro ℓ; induction ℓ with
      | zero => intro h; exact absurd h (by decide)
      | succ ℓ ih =>
        intro hℓ1 hℓ2 hℓ3 r; cases ℓ with
        | zero =>
          let i0 : Fin (Φ₁.depthMinusOne + 1) := ⟨0, Nat.succ_pos _⟩
          let i0₂ : Fin (Φ₂.depthMinusOne + 1) := i0.cast (by rw [hdm])
          rw [NeuralNet.evalPrefix_succ_at (parallelNet Φ₁ Φ₂ hdm) ρ xP 0
              (Nat.succ_pos _) r (Nat.lt_of_succ_lt hℓ3),
            ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).layerActivation_of_lt _
              (by dsimp; omega),
            hz0]
          have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm (i := i0) (by dsimp [i0]; exact Ne.symm hdm0)
          have hsym : finSumFinEquiv.symm (r.cast hr) =
              finSumFinEquiv.symm (r.cast (hwm 1 hℓ1 hℓ2 hℓ3)) := by congr 1
          change ρ (Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i0) xP r +
              parallelBias Φ₁ Φ₂ hdm i0 r) = _
          rw [parallelBias_lt Φ₁ Φ₂ hdm i0 (by dsimp [i0]; exact Ne.symm hdm0), hsym]
          cases hs : finSumFinEquiv.symm (r.cast (hwm 1 hℓ1 hℓ2 hℓ3)) with
          | inl r1 =>
            have hmul : Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i0) xP r =
                Matrix.mulVec (Φ₁.weights i0) x1 r1 := by
              simp only [Matrix.mulVec, dotProduct]
              refine Fintype.sum_equiv (Fin.castOrderIso (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)).toEquiv
                _ _ fun c ↦ ?_
              rw [parallelWeight_zero Φ₁ Φ₂ hdm hdm0 i0 rfl, hsym, hs]
              exact congrArg (Φ₁.weights i0 r1 (c.cast (pw_castSucc_1 Φ₁ Φ₂ hdm rfl)) * ·)
                (congrArg x (Fin.ext rfl))
            dsimp only
            rw [NeuralNet.evalPrefix_succ_at Φ₁ ρ x1 0 (Nat.succ_pos _) r1 (by omega),
              (Φ₁.toMLPSpec ρ).layerActivation_of_lt _ (by dsimp; omega), hz0, hmul]
          | inr r2 =>
            have hmul : Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm i0) xP r =
                Matrix.mulVec (Φ₂.weights i0₂) x2 r2 := by
              simp only [Matrix.mulVec, dotProduct]
              refine Fintype.sum_equiv (Fin.castOrderIso (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)).toEquiv
                _ _ fun c ↦ ?_
              rw [parallelWeight_zero Φ₁ Φ₂ hdm hdm0 i0 rfl, hsym, hs]
              exact congrArg (Φ₂.weights i0₂ r2 (c.cast (pw_castSucc_2 Φ₁ Φ₂ hdm rfl)) * ·)
                (congrArg x (Fin.ext rfl))
            dsimp only
            rw [NeuralNet.evalPrefix_succ_at Φ₂ ρ x2 0 (by omega) r2 (by omega),
              (Φ₂.toMLPSpec ρ).layerActivation_of_lt _ (by dsimp; omega), hz0, hmul]; rfl
        | succ ℓ =>
          have hℓ_ge1 : 1 ≤ ℓ + 1 := Nat.succ_pos _
          have hℓ_le : ℓ + 1 ≤ Φ₁.depthMinusOne := Nat.le_of_succ_le hℓ2
          let idx : Fin (Φ₁.depthMinusOne + 1) := ⟨ℓ + 1, by omega⟩
          have hr := parallelWidths_succ_lt Φ₁ Φ₂ hdm (i := idx) (by simp [idx]; omega)
          have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm (i := idx) (by simp [idx])
          rw [NeuralNet.evalPrefix_succ_at (parallelNet Φ₁ Φ₂ hdm) ρ xP (ℓ + 1)
              (by omega) r (Nat.lt_of_succ_lt hℓ3),
            ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).layerActivation_of_lt _
              (by dsimp; omega)]
          let vP : Fin (parallelWidths Φ₁ Φ₂ hdm idx.castSucc) → ℝ := fun c ↦
            ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).evalPrefix
              ((parallelNet Φ₁ Φ₂ hdm).toParameters ρ) xP
              ⟨ℓ + 1, by omega⟩ (c.cast rfl)
          have hsym : finSumFinEquiv.symm (r.cast hr) =
              finSumFinEquiv.symm (r.cast (hwm (ℓ + 2) hℓ1 hℓ2 hℓ3)) := by congr 1
          change ρ (Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm idx) vP r +
              parallelBias Φ₁ Φ₂ hdm idx r) = _
          rw [mulVec_parallelWeight_mid Φ₁ Φ₂ hdm hdm0 idx (by simp [idx])
              (by simp [idx]; omega) _ _ vP (fun s ↦ by
                have hp := ih hℓ_ge1 hℓ_le (by omega) ((finSumFinEquiv s).cast hc.symm)
                have hsc : finSumFinEquiv.symm
                    (((finSumFinEquiv s).cast hc.symm).cast
                      (hwm (ℓ + 1) hℓ_ge1 hℓ_le (by omega))) = s := by
                  rw [show (((finSumFinEquiv s).cast hc.symm).cast
                        (hwm (ℓ + 1) hℓ_ge1 hℓ_le (by omega))) =
                      finSumFinEquiv s from Fin.ext rfl, Equiv.symm_apply_apply]
                refine hp.trans ?_; rw [hsc]; cases s <;> rfl),
            parallelBias_lt Φ₁ Φ₂ hdm idx (by simp [idx]; omega), hsym]
          cases finSumFinEquiv.symm (r.cast (hwm (ℓ + 2) hℓ1 hℓ2 hℓ3)) with
          | inl r1 =>
            dsimp only
            rw [NeuralNet.evalPrefix_succ_at Φ₁ ρ x1 (ℓ + 1) (by omega) r1 (by omega),
              (Φ₁.toMLPSpec ρ).layerActivation_of_lt _ (by dsimp; omega)]
          | inr r2 =>
            dsimp only
            rw [NeuralNet.evalPrefix_succ_at Φ₂ ρ x2 (ℓ + 1) (by omega) r2 (by omega),
              (Φ₂.toMLPSpec ρ).layerActivation_of_lt _ (by dsimp; omega)]; rfl
    ext j; dsimp only [Pi.add_apply]
    let iL : Fin (Φ₁.depthMinusOne + 1) := ⟨Φ₁.depthMinusOne, Nat.lt_succ_self _⟩
    let iL₂ : Fin (Φ₂.depthMinusOne + 1) := iL.cast (by rw [hdm])
    have hc := parallelWidths_castSucc_pos Φ₁ Φ₂ hdm (i := iL) hdm0
    rw [NeuralNet.realize_at (parallelNet Φ₁ Φ₂ hdm) ρ x j (parallelNet Φ₁ Φ₂ hdm).depth rfl
        (j.cast (parallelNet Φ₁ Φ₂ hdm).hlast.symm) rfl,
      NeuralNet.realize_at Φ₁ ρ x j Φ₁.depth rfl (j.cast Φ₁.hlast.symm) rfl,
      NeuralNet.realize_at Φ₂ ρ x j Φ₂.depth rfl (j.cast Φ₂.hlast.symm) rfl,
      NeuralNet.evalPrefix_succ_at (parallelNet Φ₁ Φ₂ hdm) ρ _
        (parallelNet Φ₁ Φ₂ hdm).depthMinusOne (Nat.lt_succ_self _) _ (by omega),
      NeuralNet.evalPrefix_succ_at Φ₁ ρ _ Φ₁.depthMinusOne (Nat.lt_succ_self _) _ (by omega),
      NeuralNet.evalPrefix_succ_at Φ₂ ρ _ Φ₂.depthMinusOne (Nat.lt_succ_self _) _ (by omega),
      MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl,
      MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl,
      MLPSpec.layerActivation_of_val_add_one_eq _ _ rfl]
    dsimp only [id_eq]
    simp only [Matrix.mulVec, dotProduct]
    let rP : Fin (parallelWidths Φ₁ Φ₂ hdm iL.succ) :=
      j.cast (parallelWidths_last Φ₁ Φ₂ hdm).symm
    let r1 : Fin (Φ₁.widths iL.succ) := j.cast Φ₁.hlast.symm
    let r2 : Fin (Φ₂.widths iL₂.succ) :=
      (j.cast (parallelWidths_last Φ₁ Φ₂ hdm).symm).cast (pw_succ_2 Φ₁ Φ₂ hdm rfl)
    let vP : Fin (parallelWidths Φ₁ Φ₂ hdm iL.castSucc) → ℝ := fun c ↦
      ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).evalPrefix
        ((parallelNet Φ₁ Φ₂ hdm).toParameters ρ) xP
        ⟨Φ₁.depthMinusOne, by omega⟩ (c.cast rfl)
    let iLP : Fin ((parallelNet Φ₁ Φ₂ hdm).depthMinusOne + 1) :=
      ⟨(parallelNet Φ₁ Φ₂ hdm).depthMinusOne, Nat.lt_succ_self _⟩
    let rPP : Fin ((parallelNet Φ₁ Φ₂ hdm).widths iLP.succ) :=
      j.cast (parallelNet Φ₁ Φ₂ hdm).hlast.symm
    have hsumP : ∑ c : Fin ((parallelNet Φ₁ Φ₂ hdm).widths iLP.castSucc),
        (parallelNet Φ₁ Φ₂ hdm).weights iLP rPP c *
          ((parallelNet Φ₁ Φ₂ hdm).toMLPSpec ρ).evalPrefix
            ((parallelNet Φ₁ Φ₂ hdm).toParameters ρ) (x ∘ Fin.cast (parallelNet Φ₁ Φ₂ hdm).h0)
            ⟨(parallelNet Φ₁ Φ₂ hdm).depthMinusOne, by omega⟩ c =
        Matrix.mulVec (parallelWeight Φ₁ Φ₂ hdm iL) vP rP := by
      refine Fintype.sum_equiv (Fin.castOrderIso rfl).toEquiv _ _ fun c ↦ ?_
      congr 1
    let v1 : Fin (Φ₁.widths iL.castSucc) → ℝ := fun c ↦
      (Φ₁.toMLPSpec ρ).evalPrefix (Φ₁.toParameters ρ) x1 ⟨Φ₁.depthMinusOne, by omega⟩ c
    let v2 : Fin (Φ₂.widths (iL.cast (by rw [hdm])).castSucc) → ℝ := fun c ↦
      (Φ₂.toMLPSpec ρ).evalPrefix (Φ₂.toParameters ρ) x2
        ⟨Φ₂.depthMinusOne, by omega⟩ (c.cast (congrArg Φ₂.widths (Fin.ext hdm)))
    rw [hsumP, show (parallelNet Φ₁ Φ₂ hdm).biases iLP rPP = parallelBias Φ₁ Φ₂ hdm iL rP from
          by congr 1,
      mulVec_parallelWeight_last Φ₁ Φ₂ hdm hdm0 iL hdm0 rfl v1 v2 vP (fun s ↦ by
        have hp := hprefix Φ₁.depthMinusOne (Nat.pos_of_ne_zero hdm0) le_rfl (by omega)
          ((finSumFinEquiv s).cast hc.symm)
        have hsc : finSumFinEquiv.symm (((finSumFinEquiv s).cast hc.symm).cast
            (hwm Φ₁.depthMinusOne (Nat.pos_of_ne_zero hdm0) le_rfl (by omega))) = s := by
          rw [show (((finSumFinEquiv s).cast hc.symm).cast
                (hwm Φ₁.depthMinusOne (Nat.pos_of_ne_zero hdm0) le_rfl (by omega))) =
              finSumFinEquiv s from Fin.ext rfl, Equiv.symm_apply_apply]
        refine hp.trans ?_; rw [hsc]
        cases s with
        | inl c1 => rfl
        | inr c2 =>
          exact evalPrefix_fin_cast Φ₂ ρ x2 (Fin.ext hdm) c2),
      parallelBias_last Φ₁ Φ₂ hdm iL rfl]
    simp only [Matrix.mulVec, dotProduct]
    have hsum2 : ∑ c : Fin (Φ₂.widths (iL.cast (by rw [hdm])).castSucc),
        Φ₂.weights (iL.cast (by rw [hdm])) (rP.cast (pw_succ_2 Φ₁ Φ₂ hdm rfl)) c * v2 c =
        ∑ c : Fin (Φ₂.widths (⟨Φ₂.depthMinusOne, Nat.lt_succ_self _⟩ :
              Fin (Φ₂.depthMinusOne + 1)).castSucc),
          Φ₂.weights ⟨Φ₂.depthMinusOne, Nat.lt_succ_self _⟩ (j.cast Φ₂.hlast.symm) c *
            (Φ₂.toMLPSpec ρ).evalPrefix (Φ₂.toParameters ρ) x2
              ⟨Φ₂.depthMinusOne, by omega⟩ c := by
      refine Fintype.sum_equiv
        (Fin.castOrderIso (congrArg Φ₂.widths (Fin.ext hdm))).toEquiv _ _ fun c ↦ ?_
      dsimp only [v2]
      rw [weights_fin_cast Φ₂ (k₂ := ⟨Φ₂.depthMinusOne, Nat.lt_succ_self _⟩)
        (Fin.ext (show (iL.cast (by rw [hdm])).1 = Φ₂.depthMinusOne from hdm))]
      congr 1
    rw [hsum2, biases_fin_cast Φ₂ (k₂ := ⟨Φ₂.depthMinusOne, Nat.lt_succ_self _⟩)
        (Fin.ext (show (iL.cast (by rw [hdm])).1 = Φ₂.depthMinusOne from hdm)),
      show (rP.cast (pw_succ_2 Φ₁ Φ₂ hdm rfl)).cast
          (congrArg (fun k ↦ Φ₂.widths k.succ)
            (Fin.ext (show (iL.cast (by rw [hdm])).1 =
              (⟨Φ₂.depthMinusOne, Nat.lt_succ_self _⟩ : Fin (Φ₂.depthMinusOne + 1)).1 from hdm))) =
        j.cast Φ₂.hlast.symm from Fin.ext rfl,
      show (j.cast (parallelWidths_last Φ₁ Φ₂ hdm).symm).cast (pw_succ_1 Φ₁ Φ₂ hdm (i := iL) rfl) =
        j.cast Φ₁.hlast.symm from Fin.ext rfl]
    dsimp only [v1, x1, x2, iL, rP]; ring

private lemma reluScale_weightBound_depthOne {d d' : ℕ} (a : ℝ) (Θ : NeuralNet d d')
    (h1 : Θ.depth = 1) : (reluScale a Θ).weightBound ≤ |a| * Θ.weightBound := by
  have hdm : Θ.depthMinusOne = 0 := by rw [NeuralNet.depth_def] at h1; omega
  refine ((reluScale a Θ).weightBound_le_iff (mul_nonneg (abs_nonneg _) Θ.weightBound_nonneg)).mpr
    ⟨?_, ?_⟩
  · intro (i : Fin (Θ.depthMinusOne + 1)) r c
    have hw : (if i = Fin.last Θ.depthMinusOne then a • Θ.weights i else Θ.weights i) r c =
        a * Θ.weights i r c := by rw [ite_eq_left (Fin.ext (by omega))]; rfl
    change |(if i = Fin.last Θ.depthMinusOne then a • Θ.weights i else Θ.weights i) r c| ≤ _
    rw [hw, abs_mul]
    exact mul_le_mul_of_nonneg_left (Θ.abs_weight_le_weightBound i r c) (abs_nonneg _)
  · intro (i : Fin (Θ.depthMinusOne + 1)) r
    have hb : (if i = Fin.last Θ.depthMinusOne then a • Θ.biases i else Θ.biases i) r =
        a * Θ.biases i r := by rw [ite_eq_left (Fin.ext (by omega))]; rfl
    change |(if i = Fin.last Θ.depthMinusOne then a • Θ.biases i else Θ.biases i) r| ≤ _
    rw [hb, abs_mul]
    exact mul_le_mul_of_nonneg_left (Θ.abs_bias_le_weightBound i r) (abs_nonneg _)

private lemma reluScale_bias_last_le {d d' : ℕ} (a : ℝ) (Θ : NeuralNet d d') (r : Fin d') :
    |(reluScale a Θ).biases (Fin.last _) (r.cast (reluScale a Θ).hlast.symm)| ≤
      |a| * Θ.weightBound := by
  change |(if Fin.last Θ.depthMinusOne = Fin.last Θ.depthMinusOne then
      a • Θ.biases (Fin.last _) else Θ.biases (Fin.last _)) (r.cast Θ.hlast.symm)| ≤ _
  rw [ite_eq_left rfl, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (Θ.abs_bias_le_weightBound (Fin.last _) _) (abs_nonneg _)

private def parallelSumPair {d d' : ℕ} (L : ℕ) :
    (k : ℕ) → (f : Fin (k + 1) → NeuralNet d d') → (∀ i, (f i).depth = L) →
      {P : NeuralNet d d' // P.depth = L}
  | 0, f, hf => ⟨f 0, hf 0⟩
  | k + 1, f, hf =>
      let prev := parallelSumPair L k (Fin.init f) fun i ↦ hf i.castSucc
      ⟨parallelAddSameDepth prev.1 (f (Fin.last (k + 1))) (prev.2.trans (hf _).symm),
        (parallelAddSameDepth_depth _ _ _).trans prev.2⟩

private lemma parallelSumPair_connectivity_le {d d' : ℕ} (L : ℕ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → NeuralNet d d') (hf : ∀ i, (f i).depth = L),
      (parallelSumPair L k f hf).1.connectivity ≤ ∑ i : Fin (k + 1), (f i).connectivity
  | 0, f, _ => by simp [parallelSumPair]
  | k + 1, f, hf => by
      dsimp [parallelSumPair]
      refine (parallelAddSameDepth_connectivity_le _ _ _).trans ?_
      rw [Fin.sum_univ_castSucc]
      exact add_le_add (parallelSumPair_connectivity_le L k (Fin.init f) _) le_rfl

private lemma parallelSumPair_weightBound_depthOne {d d' : ℕ} :
    ∀ (k : ℕ) (f : Fin (k + 1) → NeuralNet d d') (hf : ∀ i, (f i).depth = 1),
      (parallelSumPair 1 k f hf).1.weightBound ≤ ∑ i : Fin (k + 1), (f i).weightBound
  | 0, f, _ => by simp [parallelSumPair]
  | k + 1, f, hf => by
      dsimp [parallelSumPair]
      have hp := (parallelSumPair 1 k (Fin.init f) fun i ↦ hf i.castSucc).2
      refine (parallelAddSameDepth_weightBound_depthOne _ _ _ hp).trans ?_
      rw [Fin.sum_univ_castSucc]
      exact add_le_add (parallelSumPair_weightBound_depthOne k (Fin.init f) _) le_rfl

private lemma parallelSumPair_inner_le {d d' : ℕ} (L : ℕ) (h2 : 2 ≤ L) {B : ℝ} (hB : 0 ≤ B) :
    ∀ (k : ℕ) (f : Fin (k + 1) → NeuralNet d d') (hf : ∀ i, (f i).depth = L),
      (∀ i, (f i).weightBound ≤ B) →
      (∀ i r c, |(parallelSumPair L k f hf).1.weights i r c| ≤ B) ∧
        (∀ i : Fin (parallelSumPair L k f hf).1.depth,
          i.1 ≠ (parallelSumPair L k f hf).1.depthMinusOne →
            ∀ r, |(parallelSumPair L k f hf).1.biases i r| ≤ B)
  | 0, f, _, hfB => ⟨fun i r c ↦ ((f 0).abs_weight_le_weightBound i r c).trans (hfB 0),
      fun i _ r ↦ ((f 0).abs_bias_le_weightBound i r).trans (hfB 0)⟩
  | k + 1, f, hf, hfB => by
      dsimp [parallelSumPair]
      have hp := (parallelSumPair L k (Fin.init f) fun j ↦ hf j.castSucc).2
      have ih := parallelSumPair_inner_le L h2 hB k (Fin.init f) (fun j ↦ hf j.castSucc)
        fun j ↦ hfB j.castSucc
      exact parallelAddSameDepth_inner_le _ _ _ (hp.symm ▸ h2) hB ih.1 ih.2 (hfB _)

private lemma parallelSumPair_bias_last_le {d d' : ℕ} (L : ℕ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → NeuralNet d d') (hf : ∀ i, (f i).depth = L)
      (b : Fin (k + 1) → ℝ)
      (_hb : ∀ i (r : Fin d'), |(f i).biases (Fin.last _) (r.cast (f i).hlast.symm)| ≤ b i)
      (r : Fin d'),
      |(parallelSumPair L k f hf).1.biases (Fin.last _)
          (r.cast (parallelSumPair L k f hf).1.hlast.symm)| ≤ ∑ i : Fin (k + 1), b i
  | 0, f, _, b, hb, r => by dsimp [parallelSumPair]; rw [Fin.sum_univ_one]; exact hb 0 r
  | k + 1, f, hf, b, hb, r => by
      dsimp [parallelSumPair]
      refine (parallelAddSameDepth_bias_last_le _ _ _ r).trans ?_
      rw [Fin.sum_univ_castSucc]
      exact add_le_add (parallelSumPair_bias_last_le L k (Fin.init f) _ (Fin.init b)
        (fun i r' ↦ hb i.castSucc r') r) (hb (Fin.last (k + 1)) r)

private lemma parallelSumPair_realize {d d' : ℕ} (L : ℕ) (ρ : ℝ → ℝ) (x : Fin d → ℝ) :
    ∀ (k : ℕ) (f : Fin (k + 1) → NeuralNet d d') (hf : ∀ i, (f i).depth = L),
      (parallelSumPair L k f hf).1.realize ρ x = ∑ i : Fin (k + 1), (f i).realize ρ x
  | 0, f, _ => by simp [parallelSumPair]
  | k + 1, f, hf => by
      dsimp [parallelSumPair]
      rw [parallelAddSameDepth_realize, Fin.sum_univ_castSucc,
        parallelSumPair_realize L ρ x k (Fin.init f) (fun i ↦ hf i.castSucc)]
      rfl

/-- Corrected ReLU linear-combination lemma (`NN_lincomb`): any linear combination
`∑ i, a_i • R_ρ(Φ_i)` of networks of depth at most `L ≥ 1` is realized by a depth-`L` network
`Ψ` with `M(Ψ) ≤ ∑ i, (2 * M(Φ_i) + 8 * d' * (L - L(Φ_i)))` and
`B(Ψ) ≤ max (max 1 (max_i (max 1 |a_i| * max 1 B(Φ_i)))) (∑ i, |a_i| * max 1 B(Φ_i))`. -/
theorem exists_reluLinComb {n d d' : ℕ} (L : ℕ) (hL1 : 1 ≤ L)
    (a : Fin n → ℝ) (Φ : Fin n → NeuralNet d d') (hL : ∀ i : Fin n, (Φ i).depth ≤ L) :
    ∃ Ψ : NeuralNet d d',
      Ψ.depth = L ∧
      Ψ.connectivity ≤ ∑ i : Fin n, (2 * (Φ i).connectivity + 8 * d' * (L - (Φ i).depth)) ∧
      Ψ.weightBound ≤
        max ((insert (1 : ℝ) (Finset.univ.image fun i : Fin n ↦
            max 1 |a i| * max 1 (Φ i).weightBound)).max' (Finset.insert_nonempty _ _))
          (∑ i : Fin n, |a i| * max 1 (Φ i).weightBound) ∧
      ∀ x : Fin d → ℝ, Ψ.realize Real.relu x = ∑ i : Fin n, a i • (Φ i).realize Real.relu x := by
  cases n with
  | zero =>
    refine ⟨zeroNetOfDepth d d' L hL1, zeroNetOfDepth_depth _ _ _ _, by simp, ?_, fun x ↦ ?_⟩
    · rw [zeroNetOfDepth_weightBound]
      exact le_max_of_le_right (Finset.sum_nonneg fun i _ ↦ by positivity)
    · rw [zeroNetOfDepth_realize, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k =>
    let branch : Fin (k + 1) → NeuralNet d d' := fun i ↦
      reluScale (a i) (padToDepth L (Φ i) (hL i))
    have hbd : ∀ i, (branch i).depth = L := fun i ↦
      (reluScale_depth _ _).trans (padToDepth_depth _ _ _)
    let P := parallelSumPair L k branch hbd
    refine ⟨P.1, P.2, ?_, ?_, fun x ↦ ?_⟩
    · refine (parallelSumPair_connectivity_le L k branch hbd).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (reluScale_connectivity_le _ _).trans (padToDepth_connectivity_le L (Φ i) (hL i))
    · by_cases h1 : L = 1
      · subst h1
        have hsum : P.1.weightBound ≤ ∑ i : Fin (k + 1), |a i| * max 1 (Φ i).weightBound := by
          refine (parallelSumPair_weightBound_depthOne k branch hbd).trans
            (Finset.sum_le_sum fun i _ ↦ ?_)
          exact (reluScale_weightBound_depthOne (a i) _ (padToDepth_depth 1 (Φ i) (hL i))).trans
            (mul_le_mul_of_nonneg_left (padToDepth_weightBound_le 1 (Φ i) (hL i)) (abs_nonneg _))
        exact hsum.trans (le_max_right _ _)
      · have h2 : 2 ≤ L := by omega
        let B_in := (insert (1 : ℝ) (Finset.univ.image fun i : Fin (k + 1) ↦
          max 1 |a i| * max 1 (Φ i).weightBound)).max' (Finset.insert_nonempty _ _)
        let B_out := ∑ i : Fin (k + 1), |a i| * max 1 (Φ i).weightBound
        have hB_in : 0 ≤ B_in :=
          zero_le_one.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
        have hB : 0 ≤ max B_in B_out := le_max_of_le_left hB_in
        have hbr : ∀ j, (branch j).weightBound ≤ B_in := fun j ↦ by
          have hmem : max 1 |a j| * max 1 (Φ j).weightBound ∈
              insert (1 : ℝ) (Finset.univ.image fun i : Fin (k + 1) ↦
                max 1 |a i| * max 1 (Φ i).weightBound) :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          exact ((reluScale_weightBound_le (a j) _).trans (mul_le_mul_of_nonneg_left
            (padToDepth_weightBound_le L (Φ j) (hL j)) (by positivity))).trans
            (Finset.le_max' _ _ hmem)
        refine (P.1.weightBound_le_iff hB).mpr ⟨fun i r c ↦ ?_, fun i r ↦ ?_⟩
        · exact ((parallelSumPair_inner_le L h2 hB_in k branch hbd hbr).1 i r c).trans
            (le_max_left _ _)
        · by_cases hlast : i.1 = P.1.depthMinusOne
          · have hi : i = Fin.last P.1.depthMinusOne := Fin.ext hlast
            subst hi
            have hb : ∀ j (r' : Fin d'),
                |(branch j).biases (Fin.last _) (r'.cast (branch j).hlast.symm)| ≤
                  |a j| * max 1 (Φ j).weightBound := fun j r' ↦
              (reluScale_bias_last_le (a j) _ r').trans (mul_le_mul_of_nonneg_left
                (padToDepth_weightBound_le L (Φ j) (hL j)) (abs_nonneg _))
            have hcast : r = (r.cast P.1.hlast).cast P.1.hlast.symm := Fin.ext rfl
            rw [hcast]
            exact (parallelSumPair_bias_last_le L k branch hbd _ hb (r.cast P.1.hlast)).trans
              (le_max_right _ _)
          · exact ((parallelSumPair_inner_le L h2 hB_in k branch hbd hbr).2 i hlast r).trans
              (le_max_left _ _)
    · refine (parallelSumPair_realize L Real.relu x k branch hbd).trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [reluScale_realize, padToDepth_realize]

end LinComb

end Papers.arxiv_2606_08727
