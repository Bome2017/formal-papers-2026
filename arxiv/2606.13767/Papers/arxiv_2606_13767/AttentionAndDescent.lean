module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13767.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Circulant Chaining, Sparse Forward Gather, and Loss Descent

Formalizes the algorithmic and optimization results of `arXiv:2606.13767v1` ("Beyond LoRA:
Is Sparsity-Induced Adaptation Better?"):

* Circulant chain column and parameter coverage (`c3laChainOfEpoch`,
  `c3la_covers_all_columns`, `c3la_covers_all_weights` — Proposition `prop:c3la`).
* Deterministic update steps for Algorithms 1–4 (`claStep`, `rclaStep`, `c3laStep`,
  `c3laChainMerge`, `rc3laStep`, `rc3laChainMerge`) and sparse forward-pass gather
  equivalence (`colSelectMatrix_mulVec_eq_gatherVec`, `sparse_forward_equiv`,
  `cla_forward_eq_gather`).
* PaCA and cLA smooth loss-descent bounds (`paca_loss_descent`, `cla_weight_update_eq`,
  `cla_loss_descent`, `cla_stepsize_equiv`, plus chain-rule gradient formula and quadratic
  non-vacuity witness — Theorems `thm:paca_thm` and `thm:cla_paca_thm`, using
  `Matrix.rowBlockProj` from `PaperLib.NumericalAnalysis.LinearAlgebra.BlockSketching`).

## Source correspondence

* `Sections/2-Background.tex` (`\label{prop:c3la}`).
* `Sections/6-Appendix.tex` (`\label{thm:paca_thm}`, `\label{thm:cla_paca_thm}`,
  `\label{alg:cLA}`–`\label{alg:rc^3LA}`, `\label{subsec:efficiency}`).
-/

public section

open Real Set
open scoped BigOperators Matrix NNReal InnerProductSpace

namespace Papers.arxiv_2606_13767

open scoped Matrix.Norms.Frobenius

/-! ### 1. Circulant Chain Coverage (`prop:c3la`) -/

section CirculantCoverage

/-- Epoch-to-chain index assignment in $c^3$LA: creates a new chain every `\lfloor E / k \rfloor`
epochs, clamping any final remainder epochs to chain `k - 1` (`\label{prop:c3la}`). -/
def c3laChainOfEpoch (E k e : ℕ) : ℕ :=
  min (e / (E / k)) (k - 1)

/-- Definitional unfolding of `c3laChainOfEpoch`. -/
theorem c3laChainOfEpoch_def (E k e : ℕ) :
    c3laChainOfEpoch E k e = min (e / (E / k)) (k - 1) := (rfl)

/-- Every epoch maps to a valid chain index strictly below `k` whenever `1 ≤ k`. -/
theorem c3laChainOfEpoch_lt {E k e : ℕ} (hk : 1 ≤ k) : c3laChainOfEpoch E k e < k := by
  rw [c3laChainOfEpoch_def]
  exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hk zero_lt_one)

/-- On the `s`-th epoch block `[s * (E / k), (s + 1) * (E / k))`, every epoch satisfies
`e < E` and assigns to chain `s.1` (`\label{prop:c3la}`). -/
theorem c3laChainOfEpoch_block {E k e : ℕ} (hk : 1 ≤ k) (hE : k ≤ E) (s : Fin k)
    (he₁ : s.1 * (E / k) ≤ e) (he₂ : e < (s.1 + 1) * (E / k)) :
    e < E ∧ e / (E / k) = s.1 ∧ c3laChainOfEpoch E k e = s.1 := by
  have hq : 0 < E / k := Nat.div_pos hE hk
  have hprod : (s.1 + 1) * (E / k) ≤ E :=
    (Nat.mul_le_mul_right _ s.2).trans ((Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self E k))
  have heE : e < E := lt_of_lt_of_le he₂ hprod
  have hadd : (s.1 + 1) * (E / k) = s.1 * (E / k) + E / k := Nat.add_one_mul s.1 (E / k)
  have hrem : e - s.1 * (E / k) < E / k := by omega
  have hdiv : e / (E / k) = s.1 := by
    have hsplit : e = (e - s.1 * (E / k)) + (E / k) * s.1 := by
      have := Nat.mul_comm s.1 (E / k); omega
    rw [hsplit, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hrem, zero_add]
  refine ⟨heE, hdiv, ?_⟩
  rw [c3laChainOfEpoch_def, hdiv]
  exact min_eq_left (Nat.le_pred_of_lt s.2)

/-- Every column `col : Fin (k * r)` is selected by the $c^3$LA mask in some epoch `e < E` and
active chain `s : Fin k` (`\label{prop:c3la}`). -/
theorem c3la_covers_all_columns {k r E : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hE : k ≤ E)
    (col : Fin (k * r)) :
    ∃ e < E, ∃ s : Fin k, ∃ i : Fin r,
      e / (E / k) = s.1 ∧ c3laChainOfEpoch E k e = s.1 ∧
        c3laMaskMatrix r (k * r) s.1 i col = 1 := by
  have hdiv_lt : col.1 / r < k := Nat.div_lt_of_lt_mul (by linarith [col.2])
  let s : Fin k := ⟨col.1 / r, hdiv_lt⟩
  let i : Fin r := ⟨col.1 % r, Nat.mod_lt col.1 hr⟩
  let e : ℕ := s.1 * (E / k)
  have hq : 0 < E / k := Nat.div_pos hE hk
  have hblk := c3laChainOfEpoch_block hk hE s le_rfl (by nlinarith)
  refine ⟨e, hblk.1, s, i, hblk.2.1, hblk.2.2, ?_⟩
  rw [c3laMaskMatrix_apply]
  have hdecomp : col.1 = s.1 * r + i.1 := by
    have hdm := Nat.div_add_mod col.1 r
    have hcomm : r * (col.1 / r) = (col.1 / r) * r := Nat.mul_comm _ _
    dsimp [s, i]
    omega
  simp [hdecomp]

/-- Multiplying `B` on the right by `c3laMaskMatrix r (k * r) s.1` writes column `col.1 % r`
of `B` into column `col` when `col.1 / r = s.1` and `0` otherwise. -/
theorem mul_c3laMaskMatrix_apply {n k r : ℕ} (hr : 1 ≤ r) (B : Matrix (Fin n) (Fin r) ℝ)
    (s : Fin k) (row : Fin n) (col : Fin (k * r)) :
    (B * c3laMaskMatrix r (k * r) s.1) row col =
      if col.1 / r = s.1 then B row ⟨col.1 % r, Nat.mod_lt col.1 hr⟩ else 0 := by
  rw [Matrix.mul_apply]
  simp only [c3laMaskMatrix_apply]
  split_ifs with hs
  · let i₀ : Fin r := ⟨col.1 % r, Nat.mod_lt col.1 hr⟩
    rw [Finset.sum_eq_single i₀]
    · have hdm := Nat.div_add_mod col.1 r
      have hcomm : r * (col.1 / r) = s.1 * r := by rw [hs, Nat.mul_comm]
      have heq : col.1 = s.1 * r + i₀.1 := by dsimp [i₀]; omega
      rw [← heq]
      simp [i₀]
    · intro i _ hne
      have hne' : col.1 ≠ s.1 * r + i.1 := by
        intro heq
        apply hne
        ext
        have hmod : (s.1 * r + i.1) % r = i.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
          exact Nat.mod_eq_of_lt i.2
        simpa [i₀, heq] using hmod.symm
      simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · rw [Finset.sum_eq_zero]
    intro i _
    have hne : col.1 ≠ s.1 * r + i.1 := by
      intro heq
      apply hs
      have hdiv : (s.1 * r + i.1) / r = s.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]
      rw [heq, hdiv]
    simp [hne]

/-- Entrywise evaluation of `c3laLayerUpdate` on `Fin n × Fin (k * r)`. -/
theorem c3laLayerUpdate_apply_eq {n k r : ℕ} (hr : 1 ≤ r) (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (row : Fin n) (col : Fin (k * r)) :
    c3laLayerUpdate (m := k * r) α B row col =
      (α / (r : ℝ)) *
        B ⟨col.1 / r, Nat.div_lt_of_lt_mul (by linarith [col.2])⟩ row
          ⟨col.1 % r, Nat.mod_lt col.1 hr⟩ := by
  simp only [c3laLayerUpdate_def, Matrix.sum_apply]
  let s₀ : Fin k := ⟨col.1 / r, Nat.div_lt_of_lt_mul (by linarith [col.2])⟩
  rw [Finset.sum_eq_single s₀]
  · rw [loraLayerUpdate_apply, mul_c3laMaskMatrix_apply hr]
    simp [s₀]
  · intro s _ hne
    rw [loraLayerUpdate_apply, mul_c3laMaskMatrix_apply hr]
    have hs : col.1 / r ≠ s.1 := fun h ↦ hne (Fin.ext h.symm)
    simp [hs]
  · intro hs₀; exact absurd (Finset.mem_univ s₀) hs₀

/-- `c3laLayerUpdate` can represent any target weight matrix `W : Matrix (Fin n) (Fin (k * r)) ℝ`
when `1 ≤ r` and `α ≠ 0`. -/
theorem c3laLayerUpdate_surjective {n k r : ℕ} (hr : 1 ≤ r) {α : ℝ} (hα : α ≠ 0)
    (W : Matrix (Fin n) (Fin (k * r)) ℝ) :
    ∃ B : Fin k → Matrix (Fin n) (Fin r) ℝ, c3laLayerUpdate (m := k * r) α B = W := by
  let B : Fin k → Matrix (Fin n) (Fin r) ℝ := fun s ↦
    Matrix.of fun row i ↦ ((r : ℝ) / α) * W row ⟨s.1 * r + i.1, by nlinarith [s.2, i.2]⟩
  refine ⟨B, ?_⟩
  ext row col
  rw [c3laLayerUpdate_apply_eq hr]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcol : (col.1 / r) * r + col.1 % r = col.1 := by
    have hdm := Nat.div_add_mod col.1 r
    have hcomm : r * (col.1 / r) = (col.1 / r) * r := Nat.mul_comm _ _
    omega
  have hdiv_lt : col.1 / r < k := Nat.div_lt_of_lt_mul (by linarith [col.2])
  have hfin : (⟨(col.1 / r) * r + col.1 % r,
      by nlinarith [hdiv_lt, Nat.mod_lt col.1 hr]⟩ : Fin (k * r)) = col := Fin.ext hcol
  simp only [B, Matrix.of_apply, hfin]
  field_simp [hα, hr0]

/-- Proposition `prop:c3la`: when `1 ≤ k`, `1 ≤ r`, `k ≤ E`, and `α ≠ 0`, $c^3$LA updates and
can represent every entry `(row, col)` of `W` across active chains visited during the `E`
epochs. -/
theorem c3la_covers_all_weights {n k r E : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hE : k ≤ E)
    {α : ℝ} (hα : α ≠ 0) (W : Matrix (Fin n) (Fin (k * r)) ℝ) :
    ∃ B : Fin k → Matrix (Fin n) (Fin r) ℝ,
      c3laLayerUpdate (m := k * r) α B = W ∧
      ∀ (row : Fin n) (col : Fin (k * r)),
        ∃ e < E, ∃ s : Fin k, ∃ i : Fin r,
          c3laChainOfEpoch E k e = s.1 ∧
          c3laMaskMatrix r (k * r) s.1 i col = 1 ∧
          c3laLayerUpdate (m := k * r) α B row col = (α / (r : ℝ)) * B s row i := by
  obtain ⟨B, hBW⟩ := c3laLayerUpdate_surjective hr hα W
  refine ⟨B, hBW, fun row col ↦ ?_⟩
  obtain ⟨e, he, s, i, _, hchain, hmask⟩ := c3la_covers_all_columns hk hr hE col
  have hs : s = ⟨col.1 / r, Nat.div_lt_of_lt_mul (by linarith [col.2])⟩ := by
    rw [c3laMaskMatrix_apply] at hmask
    split_ifs at hmask with hcol
    · ext
      have hdiv : (s.1 * r + i.1) / r = s.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]
      dsimp only
      rw [hcol, hdiv]
    · norm_num at hmask
  have hi : i = ⟨col.1 % r, Nat.mod_lt col.1 hr⟩ := by
    rw [c3laMaskMatrix_apply] at hmask
    split_ifs at hmask with hcol
    · ext
      have hmod : (s.1 * r + i.1) % r = i.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt i.2
      dsimp only
      rw [hcol, hmod]
    · norm_num at hmask
  refine ⟨e, he, s, i, hchain, hmask, ?_⟩
  rw [c3laLayerUpdate_apply_eq hr, hs, hi]

end CirculantCoverage

/-! ### 2. Algorithms 1–4 and Sparse Forward-Pass Gather Equivalence -/

section AlgorithmsAndGather

/-- Shifted contiguous block column selector `i ↦ ξ + i` for Algorithm 2 (`r-cLA`). -/
def blockColSelect (m r ξ : ℕ) (hξ : ξ + r ≤ m) : Fin r → Fin m :=
  fun i ↦ ⟨ξ + i.1, by omega⟩

/-- Entrywise evaluation of `blockColSelect`. -/
@[simp] theorem blockColSelect_apply (m r ξ : ℕ) (hξ : ξ + r ≤ m) (i : Fin r) :
    (blockColSelect m r ξ hξ i : ℕ) = ξ + i.1 := (rfl)

/-- Single-layer gradient step for Algorithm 1 (`\label{alg:cLA}`). -/
noncomputable def claStep {n m r : ℕ} (α γ : ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  B - γ • ((α / (r : ℝ)) • (G * (claMaskMatrix r m)ᵀ))

/-- Definitional unfolding of `claStep`. -/
theorem claStep_def {n m r : ℕ} (α γ : ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    claStep α γ G B = B - γ • ((α / (r : ℝ)) • (G * (claMaskMatrix r m)ᵀ)) := (rfl)

/-- Single-layer gradient step for Algorithm 2 (`\label{alg:random-cLA}`). -/
noncomputable def rclaStep {n m r : ℕ} (α γ : ℝ) (c : Fin r → Fin m)
    (G : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  B - γ • ((α / (r : ℝ)) • (G * (colSelectMatrix c)ᵀ))

/-- Definitional unfolding of `rclaStep`. -/
theorem rclaStep_def {n m r : ℕ} (α γ : ℝ) (c : Fin r → Fin m)
    (G : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    rclaStep α γ c G B = B - γ • ((α / (r : ℝ)) • (G * (colSelectMatrix c)ᵀ)) := (rfl)

/-- Single-layer gradient step within chain `s` for Algorithm 3 (`\label{alg:c^3LA}`). -/
noncomputable def c3laStep {n m r : ℕ} (α γ : ℝ) (s : ℕ) (G : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  B - γ • ((α / (r : ℝ)) • (G * (c3laMaskMatrix r m s)ᵀ))

/-- Definitional unfolding of `c3laStep`. -/
theorem c3laStep_def {n m r : ℕ} (α γ : ℝ) (s : ℕ) (G : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) :
    c3laStep α γ s G B = B - γ • ((α / (r : ℝ)) • (G * (c3laMaskMatrix r m s)ᵀ)) := (rfl)

/-- Chain-boundary merge transition for Algorithm 3 (`\label{alg:c^3LA}`): merges the active
$c^3$LA adapter into `W₀`, resets `B` to `0`, and increments the chain index `s`. -/
noncomputable def c3laChainMerge {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (s : ℕ) :
    Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin r) ℝ × ℕ :=
  (W₀ + loraLayerUpdate α B (c3laMaskMatrix r m s), 0, s + 1)

/-- Definitional unfolding of `c3laChainMerge`. -/
theorem c3laChainMerge_def {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (s : ℕ) :
    c3laChainMerge α W₀ B s = (W₀ + loraLayerUpdate α B (c3laMaskMatrix r m s), 0, s + 1) :=
  (rfl)

/-- Merging at a chain boundary in `c3laChainMerge` preserves the effective weight matrix. -/
theorem c3laChainMerge_preserves_weights {n m r : ℕ} (α : ℝ)
    (W₀ : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (s : ℕ) :
    let st := c3laChainMerge α W₀ B s
    st.1 + loraLayerUpdate α st.2.1 (c3laMaskMatrix r m st.2.2) =
      W₀ + loraLayerUpdate α B (c3laMaskMatrix r m s) := by
  simp [c3laChainMerge_def, loraLayerUpdate_def]

/-- Single-layer gradient step within a randomized chain for Algorithm 4
(`\label{alg:rc^3LA}`). -/
noncomputable def rc3laStep {n m r : ℕ} (α γ : ℝ) (c : Fin r → Fin m)
    (G : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  rclaStep α γ c G B

/-- Definitional unfolding of `rc3laStep`. -/
theorem rc3laStep_def {n m r : ℕ} (α γ : ℝ) (c : Fin r → Fin m)
    (G : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    rc3laStep α γ c G B = B - γ • ((α / (r : ℝ)) • (G * (colSelectMatrix c)ᵀ)) := (rfl)

/-- Chain-boundary merge transition for Algorithm 4 (`\label{alg:rc^3LA}`): merges the active
randomized adapter into `W₀` and resets `B` to `0`. -/
noncomputable def rc3laChainMerge {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → Fin m) :
    Matrix (Fin n) (Fin m) ℝ × Matrix (Fin n) (Fin r) ℝ :=
  (W₀ + loraLayerUpdate α B (colSelectMatrix c), 0)

/-- Definitional unfolding of `rc3laChainMerge`. -/
theorem rc3laChainMerge_def {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → Fin m) :
    rc3laChainMerge α W₀ B c = (W₀ + loraLayerUpdate α B (colSelectMatrix c), 0) := (rfl)

/-- Merging at a chain boundary in `rc3laChainMerge` preserves the effective weight matrix. -/
theorem rc3laChainMerge_preserves_weights {n m r : ℕ} (α : ℝ)
    (W₀ : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (c c' : Fin r → Fin m) :
    let st := rc3laChainMerge α W₀ B c
    st.1 + loraLayerUpdate α st.2 (colSelectMatrix c') =
      W₀ + loraLayerUpdate α B (colSelectMatrix c) := by
  simp [rc3laChainMerge_def, loraLayerUpdate_def]

/-- Multiplying the sparse column-selection matrix `colSelectMatrix c` on a vector `x` equals
the direct `gatherVec c x` indexing operation (`\label{subsec:efficiency}`,
Fig. `naive-sparse-design`). -/
theorem colSelectMatrix_mulVec_eq_gatherVec {r m : ℕ} (c : Fin r → Fin m) (x : Fin m → ℝ) :
    colSelectMatrix c *ᵥ x = gatherVec c x := by
  ext i
  simp [Matrix.mulVec, dotProduct, colSelectMatrix_apply, gatherVec_apply]

/-- Sparse forward-pass equivalence for `s-cLA` and `s-r-c^3LA`: computing the adapted
forward pass via `colSelectMatrix c` equals using the gathered vector `gatherVec c x`
(`\label{subsec:efficiency}`). -/
theorem sparse_forward_equiv {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → Fin m) (x : Fin m → ℝ) :
    (W₀ + (α / (r : ℝ)) • (B * colSelectMatrix c)) *ᵥ x =
      W₀ *ᵥ x + (α / (r : ℝ)) • (B *ᵥ gatherVec c x) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    colSelectMatrix_mulVec_eq_gatherVec]

/-- Sparse forward-pass equivalence expressed directly with `loraLayerUpdate`. -/
theorem sparse_forward_lora_equiv {n m r : ℕ} (α : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin r) ℝ) (c : Fin r → Fin m) (x : Fin m → ℝ) :
    (W₀ + loraLayerUpdate α B (colSelectMatrix c)) *ᵥ x =
      W₀ *ᵥ x + (α / (r : ℝ)) • (B *ᵥ gatherVec c x) := by
  rw [loraLayerUpdate_def]
  exact sparse_forward_equiv α W₀ B c x

/-- Specialization of `sparse_forward_equiv` to deterministic cLA (`s-cLA`) when `r ≤ m`. -/
theorem cla_forward_eq_gather {n m r : ℕ} (hr : r ≤ m) (α : ℝ)
    (W₀ : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (x : Fin m → ℝ) :
    (W₀ + claLayerUpdate α B) *ᵥ x =
      W₀ *ᵥ x + (α / (r : ℝ)) • (B *ᵥ gatherVec (Fin.castLE hr) x) := by
  rw [claLayerUpdate_def, claMaskMatrix_eq_colSelectMatrix hr]
  exact sparse_forward_lora_equiv α W₀ B (Fin.castLE hr) x

end AlgorithmsAndGather

/-! ### 3. Loss Convergence of PaCA (`thm:paca_thm`) and cLA (`thm:cla_paca_thm`) -/

section DescentBounds

/-- $\ell^2$-Frobenius product space over all $L$ weight matrices of an $L$-layer network. -/
abbrev LayerWeightsL2 (L : ℕ) (d : Fin (L + 1) → ℕ) : Type :=
  PiLp 2 (fun i : Fin L ↦ Matrix (Fin (d i.succ)) (Fin (d i.castSucc)) ℝ)

/-- Entrywise evaluation of right multiplication by `Matrix.rowBlockProj (Fin m) S`. -/
theorem mul_rowBlockProj_apply {n m : ℕ} (S : Finset (Fin m))
    (G : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    (G * Matrix.rowBlockProj (Fin m) S) i j = if j ∈ S then G i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.rowBlockProj_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · rw [Finset.sum_eq_zero]
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [hkj]

/-- Projection orthogonality of column masking in the Frobenius inner product:
`⟪G, G * Matrix.rowBlockProj (Fin m) S⟫_ℝ = ‖G * Matrix.rowBlockProj (Fin m) S‖ ^ 2`. -/
theorem inner_mul_rowBlockProj {n m : ℕ} (S : Finset (Fin m))
    (G : Matrix (Fin n) (Fin m) ℝ) :
    ⟪G, G * Matrix.rowBlockProj (Fin m) S⟫_ℝ = ‖G * Matrix.rowBlockProj (Fin m) S‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_rowBlockProj_apply]
  split_ifs <;> ring

/-- Column masking contracts the Frobenius norm:
`‖G * Matrix.rowBlockProj (Fin m) S‖ ^ 2 ≤ ‖G‖ ^ 2`. -/
theorem norm_sq_mul_rowBlockProj_le {n m : ℕ} (S : Finset (Fin m))
    (G : Matrix (Fin n) (Fin m) ℝ) :
    ‖G * Matrix.rowBlockProj (Fin m) S‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_rowBlockProj_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_mul]; exact mul_self_nonneg (G i j)

/-- Helper: right scalar linearity of the Frobenius real inner product independent of `SMul`. -/
private theorem frobenius_real_inner_smul_right {n m : ℕ} (c : ℝ)
    (A B : Matrix (Fin n) (Fin m) ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper: left scalar linearity of the Frobenius real inner product independent of `SMul`. -/
private theorem frobenius_real_inner_smul_left {n m : ℕ} (c : ℝ)
    (A B : Matrix (Fin n) (Fin m) ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Theorem `thm:paca_thm` (Loss Convergence of Partial Connections): under `L_L`-Lipschitz
gradient `g` of `f` on `LayerWeightsL2 L d`, updating only the column subsets `S l` yields
`f W_next ≤ f W - η * (1 - η * L_L / 2) * ∑ l, ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2`. -/
theorem paca_loss_descent {L : ℕ} {d : Fin (L + 1) → ℕ} {L_L η : ℝ}
    {f : LayerWeightsL2 L d → ℝ} {g : LayerWeightsL2 L d → LayerWeightsL2 L d}
    (hf : TauCeti.HasLipschitzGrad L_L f g)
    (S : ∀ l : Fin L, Finset (Fin (d l.castSucc)))
    (W W_next : LayerWeightsL2 L d)
    (hW : ∀ l : Fin L, W_next l = W l - η • (g W l * Matrix.rowBlockProj _ (S l))) :
    f W_next ≤
      f W - η * (1 - η * L_L / 2) * ∑ l : Fin L, ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2 := by
  let G_mask : LayerWeightsL2 L d := WithLp.toLp 2 fun l ↦ g W l * Matrix.rowBlockProj _ (S l)
  have hdiff : W_next - W = -(η • G_mask) := by
    refine PiLp.ext fun l ↦ ?_
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, hW l, G_mask]
    abel
  have hquad := hf.apply_le_add_inner_add_div_norm_sq W W_next
  have hinner : ⟪g W, W_next - W⟫_ℝ =
      -η * ∑ l : Fin L, ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2 := by
    rw [hdiff, inner_neg_right, PiLp.inner_apply]
    have hsum : (∑ l : Fin L, ⟪g W l, (η • G_mask) l⟫_ℝ) =
        ∑ l : Fin L, η * ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change ⟪g W l, η • G_mask l⟫_ℝ = η * ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2
      rw [frobenius_real_inner_smul_right, inner_mul_rowBlockProj (S l) (g W l)]
    rw [hsum, ← Finset.mul_sum]
    ring
  have hnorm : ‖W_next - W‖ ^ 2 =
      η ^ 2 * ∑ l : Fin L, ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_sq_eq_of_L2]
  rw [hinner, hnorm] at hquad
  linarith

/-- Monotonic loss decrease corollary for PaCA when `0 < L_L` and `0 ≤ η ≤ 2 / L_L`. -/
theorem paca_loss_monotone_of_stepsize {L : ℕ} {d : Fin (L + 1) → ℕ} {L_L η : ℝ}
    (hL : 0 < L_L) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 2 / L_L)
    {f : LayerWeightsL2 L d → ℝ} {g : LayerWeightsL2 L d → LayerWeightsL2 L d}
    (hf : TauCeti.HasLipschitzGrad L_L f g)
    (S : ∀ l : Fin L, Finset (Fin (d l.castSucc)))
    (W W_next : LayerWeightsL2 L d)
    (hW : ∀ l : Fin L, W_next l = W l - η • (g W l * Matrix.rowBlockProj _ (S l))) :
    f W_next ≤ f W := by
  have hdesc := paca_loss_descent hf S W W_next hW
  have hcoef : 0 ≤ η * (1 - η * L_L / 2) := by
    refine mul_nonneg hη₀ ?_
    have hmul : η * L_L ≤ 2 := (le_div_iff₀ hL).mp hη₁
    linarith
  have hsum : 0 ≤ ∑ l : Fin L, ‖g W l * Matrix.rowBlockProj _ (S l)‖ ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  nlinarith

/-- Single-layer corollary of `paca_loss_descent` on `Matrix (Fin n) (Fin m) ℝ`. -/
theorem paca_loss_descent_singleLayer {n m : ℕ} {L_L η : ℝ}
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ}
    {g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hf : TauCeti.HasLipschitzGrad L_L f g) (S : Finset (Fin m))
    (W : Matrix (Fin n) (Fin m) ℝ) :
    f (W - η • (g W * Matrix.rowBlockProj (Fin m) S)) ≤
      f W - η * (1 - η * L_L / 2) * ‖g W * Matrix.rowBlockProj (Fin m) S‖ ^ 2 := by
  have hquad :=
    hf.apply_le_add_inner_add_div_norm_sq W (W - η • (g W * Matrix.rowBlockProj (Fin m) S))
  have hdiff : (W - η • (g W * Matrix.rowBlockProj (Fin m) S)) - W =
      -(η • (g W * Matrix.rowBlockProj (Fin m) S)) := by
    abel
  rw [hdiff, inner_neg_right, frobenius_real_inner_smul_right, inner_mul_rowBlockProj,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  linarith

/-- `claMaskMatrix r m` satisfies `A₀ᵀ * A₀ = prefixColumnMask r m`. -/
theorem claMaskMatrix_transpose_mul_self (r m : ℕ) :
    (claMaskMatrix r m)ᵀ * claMaskMatrix r m = prefixColumnMask r m := by
  ext a b
  rw [Matrix.mul_apply, prefixColumnMask_apply]
  simp only [Matrix.transpose_apply, claMaskMatrix_apply]
  split_ifs with hab ha
  · subst hab
    let i₀ : Fin r := ⟨a.1, ha⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hne
      have hne' : (a : ℕ) ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  · subst hab
    rw [Finset.sum_eq_zero]
    intro i _
    have hne : (a : ℕ) ≠ i.1 := fun h ↦ ha (h ▸ i.2)
    simp [hne]
  · rw [Finset.sum_eq_zero]
    intro i _
    have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
    by_cases ha' : (a : ℕ) = i.1
    · have hb : (b : ℕ) ≠ i.1 := fun h ↦ hne (ha'.trans h.symm)
      simp [ha', hb]
    · simp [ha']

/-- `prefixColumnMask r m` equals `Matrix.rowBlockProj` on the first `r` column indices. -/
theorem prefixColumnMask_eq_rowBlockProj (r m : ℕ) :
    prefixColumnMask r m =
      Matrix.rowBlockProj (Fin m) (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r) :=
  prefixColumnMask_def r m

/-- Matrix Frobenius inner product adjoint identity `⟪G, H * A⟫_ℝ = ⟪G * Aᵀ, H⟫_ℝ`. -/
private theorem inner_mul_right_eq_inner_mul_transpose {n m r : ℕ}
    (G : Matrix (Fin n) (Fin m) ℝ) (H : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin m) ℝ) :
    ⟪G, H * A⟫_ℝ = ⟪G * Aᵀ, H⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ i : Fin n, ∑ j : Fin m, G i j * ∑ k : Fin r, H i k * A k j
      = ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin r, G i j * A k j * H i k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : Fin n, ∑ k : Fin r, (∑ j : Fin m, G i j * A k j) * H i k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

/-- Chain-rule gradient identity for cLA (`6-Appendix.tex:516-517`): if `f` has Fréchet
derivative `D` represented by `g` at `W = W₀ + cla(B)`, then `B' ↦ f (W₀ + cla(B'))` is
differentiable at `B` with gradient `l ↦ (α / r) • (g W l * (claMaskMatrix r _)ᵀ)`. -/
theorem cla_grad_chain_rule {L r : ℕ} {d : Fin (L + 1) → ℕ} (α : ℝ)
    {f : LayerWeightsL2 L d → ℝ} {g : LayerWeightsL2 L d → LayerWeightsL2 L d}
    (W₀ : LayerWeightsL2 L d)
    (B : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ))
    (D : LayerWeightsL2 L d →L[ℝ] ℝ)
    (hf : HasFDerivAt f D
      (W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B l)))
    (hD : ∀ H, D H =
      ⟪g (W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B l)), H⟫_ℝ) :
    DifferentiableAt ℝ
      (fun B' : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) ↦
        f (W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B' l))) B ∧
    ∀ H : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ),
      fderiv ℝ
        (fun B' : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) ↦
          f (W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B' l))) B H =
        ⟪WithLp.toLp 2 fun l ↦
          (α / (r : ℝ)) • (g (W₀ + WithLp.toLp 2 fun l ↦
            claLayerUpdate (m := d l.castSucc) α (B l)) l *
              (claMaskMatrix r (d l.castSucc))ᵀ), H⟫_ℝ := by
  let lin : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) →L[ℝ]
      LayerWeightsL2 L d :=
    { toFun := fun H ↦ WithLp.toLp 2 fun l ↦ (α / (r : ℝ)) • (H l * claMaskMatrix r (d l.castSucc))
      map_add' := fun H₁ H₂ ↦ by
        ext l i j
        change ((α / (r : ℝ)) • ((H₁ l + H₂ l) * claMaskMatrix r (d l.castSucc))) i j =
          ((α / (r : ℝ)) • (H₁ l * claMaskMatrix r (d l.castSucc))) i j +
            ((α / (r : ℝ)) • (H₂ l * claMaskMatrix r (d l.castSucc))) i j
        rw [Matrix.add_mul, smul_add, Matrix.add_apply]
      map_smul' := fun c H ↦ by
        ext l i j
        change ((α / (r : ℝ)) • ((c • H l) * claMaskMatrix r (d l.castSucc))) i j =
          c * ((α / (r : ℝ)) • (H l * claMaskMatrix r (d l.castSucc))) i j
        rw [Matrix.smul_mul, smul_comm, Matrix.smul_apply, smul_eq_mul]
      cont := by fun_prop }
  have hlin_eq : ∀ B' : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ),
      lin B' = WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B' l) := by
    intro B'
    ext l i j
    change ((α / (r : ℝ)) • (B' l * claMaskMatrix r (d l.castSucc))) i j =
      claLayerUpdate (m := d l.castSucc) α (B' l) i j
    rw [claLayerUpdate_def, loraLayerUpdate_def]
  have hB_eq : W₀ + lin B =
      W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B l) := by
    rw [hlin_eq B]
  have haff : HasFDerivAt
      (fun B' : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) ↦ W₀ + lin B')
      lin B := by
    refine hasFDerivAt_iff_isLittleOTVS.mpr
      ((Asymptotics.IsLittleOTVS.zero _ _).congr_left fun B' ↦ ?_)
    rw [Pi.zero_apply, lin.map_sub]
    abel
  have hcomp : HasFDerivAt
      (fun B' : PiLp 2 (fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) ↦
        f (W₀ + WithLp.toLp 2 fun l ↦ claLayerUpdate (m := d l.castSucc) α (B' l)))
      (D.comp lin) B :=
    ((hB_eq ▸ hf).comp B haff).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun B' ↦ by simp [hlin_eq B'])
  refine ⟨hcomp.differentiableAt, fun H ↦ ?_⟩
  have : ContinuousAdd (PiLp 2 fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) :=
    ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
      ((PiLp.continuous_apply 2 _ l).comp continuous_fst).add
        ((PiLp.continuous_apply 2 _ l).comp continuous_snd))⟩
  have : ContinuousSMul ℝ (PiLp 2 fun l : Fin L ↦ Matrix (Fin (d l.succ)) (Fin r) ℝ) :=
    ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
      continuous_fst.smul ((PiLp.continuous_apply 2 _ l).comp continuous_snd))⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hD, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ⟪g _ l, (α / (r : ℝ)) • (H l * claMaskMatrix r (d l.castSucc))⟫_ℝ =
    ⟪(α / (r : ℝ)) • (g _ l * (claMaskMatrix r (d l.castSucc))ᵀ), H l⟫_ℝ
  rw [frobenius_real_inner_smul_right, frobenius_real_inner_smul_left,
    inner_mul_right_eq_inner_mul_transpose]

/-- Algebraic equivalence between the cLA gradient step on `B` and the masked gradient step on
effective weights `W` (`6-Appendix.tex:520-521`). -/
theorem cla_weight_update_eq {n m r : ℕ} (α γ : ℝ) (W₀ : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    let W := W₀ + claLayerUpdate α B
    let B_next := claStep α γ G B
    W₀ + claLayerUpdate α B_next =
      W - (γ * (α / (r : ℝ)) ^ 2) • (G * prefixColumnMask r m) := by
  intro W B_next
  dsimp only [W, B_next]
  rw [claStep_def, claLayerUpdate_def, claLayerUpdate_def, loraLayerUpdate_def,
    loraLayerUpdate_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, smul_sub,
    smul_smul, smul_smul, Matrix.mul_assoc, claMaskMatrix_transpose_mul_self]
  have hsq : (α / (r : ℝ)) * γ * (α / (r : ℝ)) = γ * (α / (r : ℝ)) ^ 2 := by ring
  rw [hsq, add_sub_assoc]

/-- Theorem `thm:cla_paca_thm` (Loss Convergence of cLA): applying gradient descent with step
size `γ` to the cLA factor `B` reduces to a PaCA masked update with effective step size
`η = γ * (α / r) ^ 2` and satisfies the exact same descent bound (`\label{thm:cla_paca_thm}`). -/
theorem cla_loss_descent {L r : ℕ} {d : Fin (L + 1) → ℕ} {L_L α γ : ℝ}
    {f : LayerWeightsL2 L d → ℝ} {g : LayerWeightsL2 L d → LayerWeightsL2 L d}
    (hf : TauCeti.HasLipschitzGrad L_L f g)
    (W₀ W W_next : LayerWeightsL2 L d)
    (B B_next : ∀ l : Fin L, Matrix (Fin (d l.succ)) (Fin r) ℝ)
    (hW : ∀ l : Fin L, W l = W₀ l + claLayerUpdate α (B l))
    (hB : ∀ l : Fin L, B_next l = claStep α γ (g W l) (B l))
    (hWnext : ∀ l : Fin L, W_next l = W₀ l + claLayerUpdate α (B_next l)) :
    let η := γ * (α / (r : ℝ)) ^ 2
    f W_next ≤
      f W - η * (1 - η * L_L / 2) *
        ∑ l : Fin L,
          ‖g W l * ((claMaskMatrix r (d l.castSucc))ᵀ * claMaskMatrix r (d l.castSucc))‖ ^ 2 := by
  intro η
  let S : ∀ l : Fin L, Finset (Fin (d l.castSucc)) :=
    fun l ↦ Finset.univ.filter fun j : Fin (d l.castSucc) ↦ (j : ℕ) < r
  have hstep : ∀ l : Fin L,
      W_next l = W l - η • (g W l * Matrix.rowBlockProj (Fin (d l.castSucc)) (S l)) := by
    intro l
    rw [hWnext l, hB l, cla_weight_update_eq, ← hW l, prefixColumnMask_eq_rowBlockProj]
  have hdesc := paca_loss_descent (η := η) hf S W W_next hstep
  refine hdesc.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [claMaskMatrix_transpose_mul_self, prefixColumnMask_eq_rowBlockProj]

/-- Single-layer corollary of `cla_loss_descent` on `Matrix (Fin n) (Fin m) ℝ`. -/
theorem cla_loss_descent_singleLayer {n m r : ℕ} {L_L α γ : ℝ}
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ}
    {g : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hf : TauCeti.HasLipschitzGrad L_L f g)
    (W₀ : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    let W := W₀ + claLayerUpdate α B
    let W_next := W₀ + claLayerUpdate α (claStep α γ (g W) B)
    let η := γ * (α / (r : ℝ)) ^ 2
    f W_next ≤
      f W - η * (1 - η * L_L / 2) * ‖g W * ((claMaskMatrix r m)ᵀ * claMaskMatrix r m)‖ ^ 2 := by
  intro W W_next η
  have hstep : W_next = W - η • (g W * Matrix.rowBlockProj (Fin m)
      (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r)) := by
    dsimp only [W_next, W]
    rw [cla_weight_update_eq, prefixColumnMask_eq_rowBlockProj]
  have hdesc := paca_loss_descent_singleLayer (η := η) hf
    (Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r) W
  rw [← hstep, ← prefixColumnMask_eq_rowBlockProj, ← claMaskMatrix_transpose_mul_self] at hdesc
  exact hdesc

/-- Equivalence between the PaCA step-size condition `0 < η < 2 / L_L` and the cLA factor
step-size condition `0 < γ < 2 * r ^ 2 / (L_L * α ^ 2)` (`6-Appendix.tex:532-535`). -/
theorem cla_stepsize_equiv {L_L α γ : ℝ} {r : ℕ} (hL : 0 < L_L) (hα : 0 < α) (hr : 0 < r) :
    let η := γ * (α / (r : ℝ)) ^ 2
    (0 < η ∧ η < 2 / L_L) ↔ 0 < γ ∧ γ < 2 * (r : ℝ) ^ 2 / (L_L * α ^ 2) := by
  intro η
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr2 : 0 < (r : ℝ) ^ 2 := sq_pos_of_pos hr'
  have hmul : η = γ * (α ^ 2 / (r : ℝ) ^ 2) := by dsimp [η]; ring
  rw [hmul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨pos_of_mul_pos_left h1 (by positivity), ?_⟩
    rw [lt_div_iff₀ (mul_pos hL (sq_pos_of_pos hα))]
    rw [lt_div_iff₀ hL] at h2
    have hlt : γ * (α ^ 2 / (r : ℝ) ^ 2) * L_L * (r : ℝ) ^ 2 < 2 * (r : ℝ) ^ 2 := by nlinarith
    field_simp [hr2.ne'] at hlt ⊢
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨mul_pos h1 (by positivity), ?_⟩
    rw [lt_div_iff₀ hL]
    rw [lt_div_iff₀ (mul_pos hL (sq_pos_of_pos hα))] at h2
    have hmul' : γ * α ^ 2 / (r : ℝ) ^ 2 * L_L < 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hr2]; linarith
    linarith [show γ * (α ^ 2 / (r : ℝ) ^ 2) * L_L = γ * α ^ 2 / (r : ℝ) ^ 2 * L_L by ring]

/-- Non-vacuity witness for `paca_loss_descent` and `cla_loss_descent` using the quadratic
objective `W ↦ ‖W‖ ^ 2 / 2` (`TauCeti.hasLipschitzGrad_half_norm_sq`). -/
theorem paca_cla_nonvacuous_quadratic :
    let d : Fin 2 → ℕ := ![1, 2]
    let W₀ : LayerWeightsL2 1 d := 0
    let B : ∀ l : Fin 1, Matrix (Fin (d l.succ)) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
    let W : LayerWeightsL2 1 d := WithLp.toLp 2 fun l ↦ W₀ l + claLayerUpdate 1 (B l)
    let B_next : ∀ l : Fin 1, Matrix (Fin (d l.succ)) (Fin 1) ℝ :=
      fun l ↦ claStep 1 1 (id W l) (B l)
    let W_next : LayerWeightsL2 1 d := WithLp.toLp 2 fun l ↦ W₀ l + claLayerUpdate 1 (B_next l)
    TauCeti.HasLipschitzGrad 1 (fun U : LayerWeightsL2 1 d ↦ ‖U‖ ^ 2 / 2) id ∧
      ‖W_next‖ ^ 2 / 2 < ‖W‖ ^ 2 / 2 := by
  intro d W₀ B W B_next W_next
  refine ⟨TauCeti.hasLipschitzGrad_half_norm_sq, ?_⟩
  have hdesc := cla_loss_descent (r := 1) (α := 1) (γ := 1)
    (TauCeti.hasLipschitzGrad_half_norm_sq :
      TauCeti.HasLipschitzGrad 1 (fun U : LayerWeightsL2 1 d ↦ ‖U‖ ^ 2 / 2) id)
    W₀ W W_next B B_next (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hpos : (0 : ℝ) < ∑ l : Fin 1,
      ‖id W l * ((claMaskMatrix 1 (d l.castSucc))ᵀ * claMaskMatrix 1 (d l.castSucc))‖ ^ 2 := by
    let l₀ : Fin 1 := 0
    let G0 : Matrix (Fin (d l₀.succ)) (Fin (d l₀.castSucc)) ℝ :=
      id W l₀ * ((claMaskMatrix 1 (d l₀.castSucc))ᵀ * claMaskMatrix 1 (d l₀.castSucc))
    have h00 : G0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
      dsimp [G0]
      rw [claMaskMatrix_transpose_mul_self, prefixColumnMask_eq_rowBlockProj,
        mul_rowBlockProj_apply]
      have hmem : (⟨0, by decide⟩ : Fin (d l₀.castSucc)) ∈
          Finset.univ.filter (fun j : Fin (d l₀.castSucc) ↦ (j : ℕ) < 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_one⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      simp only [W, W₀, PiLp.zero_apply, zero_add, claLayerUpdate_def, loraLayerUpdate_def,
        Nat.cast_one, div_one, one_smul, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, claMaskMatrix_apply, Fin.val_zero,
        ↓reduceIte, mul_one, B, Matrix.of_apply]
    have hnorm_pos : 0 < ‖G0‖ := by
      have h1 : |G0 ⟨0, by decide⟩ ⟨0, by decide⟩| ≤ ‖G0‖ := by
        simpa [Real.norm_eq_abs] using
          Matrix.norm_apply_le_frobenius_norm G0 ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [h00, abs_one] at h1
      linarith
    exact lt_of_lt_of_le (sq_pos_of_pos hnorm_pos)
      (Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ l₀))
  have hη : (1 : ℝ) * ((1 : ℝ) / ((1 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
  simp only [hη] at hdesc
  linarith

end DescentBounds

end Papers.arxiv_2606_13767

end
