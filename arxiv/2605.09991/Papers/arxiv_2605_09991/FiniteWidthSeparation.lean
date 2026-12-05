module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs
public import Papers.arxiv_2605_09991.FiniteWidth
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Width AdamW–Muon Separation (`arXiv:2605.09991v1`)

Componentwise norm formulas for `y = 1_{2d}`, explicit invertible data matrix `A_mat` and inverse
`B_mat`, exact component minimizers and runner-up values `R_max^(1), R_max^(2), R_op^(1), R_op^(2)`,
and the width-2 separation between AdamW (`maxRegNorm`) and Muon (`opRegNorm`) with loss barrier
`≥ 1 / 2` along every continuous path for Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi Jiang,
and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to Muon* (`arXiv:2605.09991v1`),
formalized under standard Lean axioms.

## Main declarations

- `onesVec`, `signedVec`, `prop4_formula_Rinf`, `prop4_formula_Rop`: closed-form component infima
  for `y = 1_{2d}`.
- `h1`, `h2`, `B_mat`, `A_mat`, `B_mat_mul_A_mat`, `isUnit_det_A_mat`, `inv_A_mat_eq_B_mat`:
  explicit data construction and inverse identity.
- `compMaxVal`, `compOpVal`, `R_op_1`, `R_op_2`, `R_max_1`, `R_max_2`,
  `prop5_computation_minimizers`, `prop5_computation_runners`, `prop5_computation_asymptotic`:
  component norm minimizers, runner-up formulas, and specialization at `L = √d / 2` (`16 ≤ d`).
- `appxt1_finiteWidth_construction`, `t1_finiteWidth_construction`: width-2 separation between
  AdamW and Muon modulo neuron permutation and loss barrier `≥ 1 / 2` along every continuous path.

## Source correspondence

- `neurips_2026.tex`, `\label{prop4:formula_Rop_Rinf}`
  (lines 2071–2127), `\label{prop5:computation}` (lines 2131–2621),
  `\label{appxt1:Finitewidth_construction}` (lines 2623–2706), and
  `\label{t1:Finitewidth_construction}` (lines 611–614).

## Formalization Notes

- In `\label{prop5:computation}` (line 2228), at `L = √d / 2`, `R_op(C_{h_2 | -h_2}) = √(2 L)`
  evaluates to `d ^ (1 / 4)` (matching proof line 2592) rather than `d ^ (1 / 4) / √2`; see
  `README.md#formalization-notes` and `erratum_prop5_computation_Rop_min`.
- In `\label{appxt1:Finitewidth_construction}` (lines 2658, 2663), strict upper bounds
  `1 / λ_Muon < R_op^(2)` and `1 / λ_AdamW < R_max^(2)` are required (matching proof lines 2681
  and 2691); see `README.md#formalization-notes` and `erratum_appxt1_nonstrict_upper_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09991

open Set
open scoped Matrix

/-! ### 1. Component Norm Formulas -/

/-- Constant all-ones vector `1_ι : ι → ℝ`. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1
theorem onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := rfl
@[simp, grind =] theorem onesVec_apply (ι : Type*) (i : ι) : onesVec ι i = 1 := rfl
/-- Sign-pattern embedding `σ ∈ {false, true}^d ↦ {-1, +1}^d ⊂ ℝ^d`. -/
def signedVec {d : ℕ} (σ : Fin d → Bool) : Fin d → ℝ := fun i ↦ if σ i then (1 : ℝ) else -1
theorem signedVec_def {d : ℕ} (σ : Fin d → Bool) :
    signedVec σ = fun i ↦ if σ i then (1 : ℝ) else -1 := rfl
@[simp, grind =] theorem signedVec_apply {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    signedVec σ i = if σ i then (1 : ℝ) else -1 := rfl
theorem signedVec_not {d : ℕ} (σ : Fin d → Bool) : signedVec (fun i ↦ !σ i) = -signedVec σ := by
  ext i; rcases h : σ i with _ | _ <;> simp [signedVec_def, h]
theorem signedTarget_onesVec {d : ℕ} (σ : Fin d → Bool) :
    signedTarget (onesVec (Fin d ⊕ Fin d)) σ = signedVec σ := by
  ext i; rcases h : σ i with _ | _ <;> simp [h]
/-- Componentwise `maxRegNorm` infimum `√‖A⁻¹ y_σ‖_∞` on `compSet A 1_{2d} σ`. -/
theorem prop4_formula_Rinf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → Bool) :
    sInf (maxRegNorm '' compSet A (onesVec (Fin d ⊕ Fin d)) σ) =
      Real.sqrt (vecInfNorm (A⁻¹ *ᵥ signedVec σ)) := by
  rw [compSet_eq_compPairSet, signedTarget_onesVec, signedTarget_onesVec, signedVec_not,
    Matrix.mulVec_neg, regInf_compPair, vecInfNorm_neg, max_self]
/-- Componentwise `opRegNorm` infimum `√(2 ‖A⁻¹ y_σ‖_2)` on `compSet A 1_{2d} σ`. -/
theorem prop4_formula_Rop {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → Bool) :
    sInf (opRegNorm '' compSet A (onesVec (Fin d ⊕ Fin d)) σ) =
      Real.sqrt (2 * vecTwoNorm (A⁻¹ *ᵥ signedVec σ)) := by
  rw [compSet_eq_compPairSet, signedTarget_onesVec, signedTarget_onesVec, signedVec_not,
    Matrix.mulVec_neg, regOp_compPair_eq_max_norm]
  set p := A⁻¹ *ᵥ signedVec σ
  rw [add_neg_cancel, vecTwoNorm_zero, sub_neg_eq_add, ← two_smul ℝ p, vecTwoNorm_smul]
  norm_num [max_eq_right (mul_nonneg zero_le_two (vecTwoNorm_nonneg p))]

/-! ### 2. Explicit Data Matrix `A_mat` and Inverse `B_mat` -/

/-- All-true pattern `h₁ = (1, ..., 1)ᵀ`. -/
def h1 (d : ℕ) : Fin d → Bool := fun _ ↦ true
/-- First-coordinate positive pattern `h₂ = (1, -1, ..., -1)ᵀ`. -/
def h2 (d : ℕ) : Fin d → Bool := fun i ↦ decide (i.1 = 0)
theorem h1_def (d : ℕ) : h1 d = fun _ ↦ true := rfl
@[simp, grind =] theorem h1_apply (d : ℕ) (i : Fin d) : h1 d i = true := rfl
theorem h2_def (d : ℕ) : h2 d = fun i ↦ decide (i.1 = 0) := rfl
@[simp, grind =] theorem h2_apply (d : ℕ) (i : Fin d) : h2 d i = decide (i.1 = 0) := rfl
/-- Explicit inverse matrix `B = A⁻¹` parametrized by dimension `d` and scale `L`. -/
noncomputable def B_mat (d : ℕ) (L : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then
    if j.1 = 0 then (1 + L) / 2 else (1 - L) / (2 * ((d : ℝ) - 1))
  else if j.1 = 0 then (1 : ℝ) / 2 else (if i = j then 1 else 0) - 1 / (2 * ((d : ℝ) - 1))
/-- Explicit `d × d` data matrix `A = B⁻¹` parametrized by dimension `d` and scale `L`. -/
noncomputable def A_mat (d : ℕ) (L : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then
    if j.1 = 0 then 1 / L else (1 - 1 / L) / ((d : ℝ) - 1)
  else if j.1 = 0 then -(1 / L) else (if i = j then 1 else 0) + 1 / (L * ((d : ℝ) - 1))
theorem B_mat_apply (d : ℕ) (L : ℝ) (i j : Fin d) : B_mat d L i j =
    if i.1 = 0 then if j.1 = 0 then (1 + L) / 2 else (1 - L) / (2 * ((d : ℝ) - 1))
    else if j.1 = 0 then (1 : ℝ) / 2 else (if i = j then 1 else 0) - 1 / (2 * ((d : ℝ) - 1)) :=
  rfl
theorem A_mat_apply (d : ℕ) (L : ℝ) (i j : Fin d) : A_mat d L i j =
    if i.1 = 0 then if j.1 = 0 then 1 / L else (1 - 1 / L) / ((d : ℝ) - 1)
    else if j.1 = 0 then -(1 / L) else (if i = j then 1 else 0) + 1 / (L * ((d : ℝ) - 1)) :=
  rfl
/-- `B_mat d L * A_mat d L = 1` whenever `2 ≤ d` and `L ≠ 0`. -/
theorem B_mat_mul_A_mat (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) :
    B_mat d L * A_mat d L = 1 := by
  let z : Fin d := ⟨0, by omega⟩; let S : Finset (Fin d) := Finset.univ.erase z
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hsum_c : ∀ c : ℝ, ∑ _k ∈ S, c = ((d : ℝ) - 1) * c := fun c ↦ by
    simp [S, Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ d)]
  have hk0 : ∀ {k : Fin d}, k ∈ S → k.1 ≠ 0 := fun hk h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
  by_cases hi : i = z <;> by_cases hj : j = z
  · subst hi; subst hj
    rw [(Finset.sum_congr rfl fun k hk ↦ by simp [B_mat_apply, A_mat_apply, z, hk0 hk]).trans
      (hsum_c ((1 - L) / (2 * ((d : ℝ) - 1)) * -(1 / L)))]
    simp only [B_mat_apply, A_mat_apply, z, ↓reduceIte]; field_simp [hL, hn0]; ring
  · subst hi; have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [show ∑ k ∈ S, B_mat d L z k * A_mat d L k j = ∑ k ∈ S,
        ((if k = j then (1 - L) / (2 * ((d : ℝ) - 1)) else 0) +
          (1 - L) / (2 * ((d : ℝ) - 1)) * (1 / (L * ((d : ℝ) - 1)))) from
      Finset.sum_congr rfl fun k hk ↦ by
        by_cases hkj : k = j <;> simp [B_mat_apply, A_mat_apply, z, hj0, hk0 hk, hkj]; ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq' S j, hsum_c]
    simp only [B_mat_apply, A_mat_apply, z, hj0, Ne.symm hj, hjS, ↓reduceIte]
    field_simp [hL, hn0]; ring
  · subst hj; have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rw [show ∑ k ∈ S, B_mat d L i k * A_mat d L k z = ∑ k ∈ S,
        ((if i = k then -(1 / L) else 0) + 1 / (2 * ((d : ℝ) - 1)) * (1 / L)) from
      Finset.sum_congr rfl fun k hk ↦ by
        by_cases hik : i = k <;> simp [B_mat_apply, A_mat_apply, z, hi0, hk0 hk, hik]; ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq S i, hsum_c]
    simp only [B_mat_apply, A_mat_apply, z, hi0, hi, hiS, ↓reduceIte]; field_simp [hL, hn0]; ring
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [show ∑ k ∈ S, B_mat d L i k * A_mat d L k j = ∑ k ∈ S,
        ((if i = k then (if i = j then (1 : ℝ) else 0) + 1 / (L * ((d : ℝ) - 1)) else 0) -
          (if k = j then 1 / (2 * ((d : ℝ) - 1)) else 0) -
          1 / (2 * ((d : ℝ) - 1)) * (1 / (L * ((d : ℝ) - 1)))) from
      Finset.sum_congr rfl fun k hk ↦ by
        by_cases hik : i = k
        · subst hik; by_cases hij : i = j <;>
            simp [B_mat_apply, A_mat_apply, hi0, hj0, hij] <;> ring
        · by_cases hkj : k = j
          · have hij : i ≠ j := fun h ↦ hik (h.trans hkj.symm)
            simp [B_mat_apply, A_mat_apply, hi0, hj0, hkj, hij]; ring
          · by_cases hij : i = j <;> simp [B_mat_apply, A_mat_apply, hi0, hj0, hk0 hk, hik,
              hkj, Ne.symm hkj, hij],
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq S i,
      Finset.sum_ite_eq' S j, hsum_c]
    simp only [B_mat_apply, A_mat_apply, z, hi0, hj0, hiS, hjS, ↓reduceIte]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> field_simp [hL, hn0] <;> ring
/-- `A_mat d L` has unit determinant for `2 ≤ d` and `L ≠ 0`. -/
theorem isUnit_det_A_mat (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) : IsUnit (A_mat d L).det :=
  isUnit_iff_exists_inv'.mpr ⟨(B_mat d L).det, by
    rw [← Matrix.det_mul, B_mat_mul_A_mat d L hd hL, Matrix.det_one]⟩
/-- Explicit inverse identity `(A_mat d L)⁻¹ = B_mat d L` for `2 ≤ d` and `L ≠ 0`. -/
theorem inv_A_mat_eq_B_mat (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) :
    (A_mat d L)⁻¹ = B_mat d L := by
  have hA := isUnit_det_A_mat d L hd hL
  rw [← Matrix.mul_one (B_mat d L), ← Matrix.mul_nonsing_inv (A_mat d L) hA, ← Matrix.mul_assoc,
    B_mat_mul_A_mat d L hd hL, Matrix.one_mul]

/-! ### 3. Component Norm Minimizers & Runner-Ups (`prop5:computation`) -/

/-- Componentwise `maxRegNorm` infimum `R_∞(C_{σ | -σ})` for `(A_mat d L, 1_{2d})`. -/
noncomputable def compMaxVal (d : ℕ) (L : ℝ) (σ : Fin d → Bool) : ℝ :=
  sInf (maxRegNorm '' compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) σ)
theorem compMaxVal_def (d : ℕ) (L : ℝ) (σ : Fin d → Bool) : compMaxVal d L σ =
    sInf (maxRegNorm '' compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) σ) := rfl
/-- Componentwise `opRegNorm` infimum `R_op(C_{σ | -σ})` for `(A_mat d L, 1_{2d})`. -/
noncomputable def compOpVal (d : ℕ) (L : ℝ) (σ : Fin d → Bool) : ℝ :=
  sInf (opRegNorm '' compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) σ)
theorem compOpVal_def (d : ℕ) (L : ℝ) (σ : Fin d → Bool) : compOpVal d L σ =
    sInf (opRegNorm '' compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) σ) := rfl
/-- Minimum componentwise operator-norm regularizer `R_op^(1)`. -/
noncomputable def R_op_1 (d : ℕ) (L : ℝ) : ℝ :=
  (Finset.univ.image (compOpVal d L)).min' (Finset.univ_nonempty.image _)
theorem R_op_1_def (d : ℕ) (L : ℝ) : R_op_1 d L =
    (Finset.univ.image (compOpVal d L)).min' (Finset.univ_nonempty.image _) := rfl
/-- Runner-up componentwise operator-norm regularizer `R_op^(2)`. -/
noncomputable def R_op_2 (d : ℕ) (L : ℝ) : ℝ := by
  classical
  let S := (Finset.univ.filter fun σ ↦ R_op_1 d L < compOpVal d L σ).image (compOpVal d L)
  exact if h : S.Nonempty then S.min' h else 0
/-- Minimum componentwise max-norm regularizer `R_max^(1)`. -/
noncomputable def R_max_1 (d : ℕ) (L : ℝ) : ℝ :=
  (Finset.univ.image (compMaxVal d L)).min' (Finset.univ_nonempty.image _)
theorem R_max_1_def (d : ℕ) (L : ℝ) : R_max_1 d L =
    (Finset.univ.image (compMaxVal d L)).min' (Finset.univ_nonempty.image _) := rfl
/-- Runner-up componentwise max-norm regularizer `R_max^(2)`. -/
noncomputable def R_max_2 (d : ℕ) (L : ℝ) : ℝ := by
  classical
  let S := (Finset.univ.filter fun σ ↦ R_max_1 d L < compMaxVal d L σ).image (compMaxVal d L)
  exact if h : S.Nonempty then S.min' h else 0
theorem compMaxVal_eq_B (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) (σ : Fin d → Bool) :
    compMaxVal d L σ = Real.sqrt (vecInfNorm (B_mat d L *ᵥ signedVec σ)) := by
  rw [compMaxVal_def, prop4_formula_Rinf, inv_A_mat_eq_B_mat d L hd hL]
theorem compOpVal_eq_B (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) (σ : Fin d → Bool) :
    compOpVal d L σ = Real.sqrt (2 * vecTwoNorm (B_mat d L *ᵥ signedVec σ)) := by
  rw [compOpVal_def, prop4_formula_Rop, inv_A_mat_eq_B_mat d L hd hL]
theorem compMaxVal_not (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) (σ : Fin d → Bool) :
    compMaxVal d L (fun i ↦ !σ i) = compMaxVal d L σ := by
  rw [compMaxVal_eq_B d L hd hL, compMaxVal_eq_B d L hd hL, signedVec_not, Matrix.mulVec_neg,
    vecInfNorm_neg]
theorem compOpVal_not (d : ℕ) (L : ℝ) (hd : 2 ≤ d) (hL : L ≠ 0) (σ : Fin d → Bool) :
    compOpVal d L (fun i ↦ !σ i) = compOpVal d L σ := by
  rw [compOpVal_eq_B d L hd hL, compOpVal_eq_B d L hd hL, signedVec_not, Matrix.mulVec_neg,
    vecTwoNorm_neg]
private lemma runner_le_of_lt {d : ℕ} (f : (Fin d → Bool) → ℝ) (m : ℝ) {σ : Fin d → Bool}
    (hlt : m < f σ) : (let S := (Finset.univ.filter fun τ ↦ m < f τ).image f
      if h : S.Nonempty then S.min' h else 0) ≤ f σ := by
  classical
  have hm : f σ ∈ (Finset.univ.filter fun τ ↦ m < f τ).image f :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  dsimp only; split_ifs with h <;> [exact Finset.min'_le _ _ hm; exact absurd ⟨_, hm⟩ h]
private lemma runner_eq_of_bounds {d : ℕ} (f : (Fin d → Bool) → ℝ) (m r : ℝ)
    (hlb : ∀ σ, m < f σ → r ≤ f σ) (hub : ∃ σ, m < f σ ∧ f σ ≤ r) :
    (let S := (Finset.univ.filter fun τ ↦ m < f τ).image f
     if h : S.Nonempty then S.min' h else 0) = r := by
  classical
  obtain ⟨σ₁, hσ₁, hle₁⟩ := hub
  have hSne : ((Finset.univ.filter fun τ ↦ m < f τ).image f).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁⟩)⟩
  refine le_antisymm ((runner_le_of_lt f m hσ₁).trans hle₁) ?_
  dsimp only; split_ifs; exact Finset.le_min' _ _ _ fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨σ, hσ, rfl⟩; exact hlb σ (Finset.mem_filter.mp hσ).2
private lemma eval_of_zero_true {d : ℕ} (hd : 2 ≤ d) (f : (Fin d → Bool) → ℝ)
    (hnot : ∀ σ, f (fun i ↦ !σ i) = f σ) (τ₀ : Fin d → Bool) {P : ℝ → Prop}
    (h : ∀ τ, τ ⟨0, by omega⟩ = true → τ ≠ τ₀ → P (f τ))
    {σ : Fin d → Bool} (hs1 : σ ≠ τ₀) (hs2 : σ ≠ fun i ↦ !τ₀ i) : P (f σ) := by
  rcases h0 : σ ⟨0, by omega⟩ with _ | _
  · rw [← hnot σ]; exact h _ (by simp [h0]) fun e ↦ hs2 <| funext fun i ↦ by
      have := congrFun e i; simpa [Bool.not_eq_true] using this
  · exact h σ h0 hs1
private def negCount {d : ℕ} (hd : 2 ≤ d) (σ : Fin d → Bool) : ℕ :=
  ((Finset.univ.erase ⟨0, by omega⟩).filter fun j ↦ σ j = false).card
private lemma negCount_le {d : ℕ} (hd : 2 ≤ d) (σ : Fin d → Bool) : negCount hd σ ≤ d - 1 :=
  (Finset.card_filter_le _ _).trans_eq <| by simp [Finset.card_erase_of_mem]
private lemma negCount_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) : negCount hd σ = 0 ↔ σ = h1 d := by
  rw [negCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j _ ↦ by simp [h, h1_apply]⟩
  by_cases hj : j = ⟨0, by omega⟩
  · subst hj; simpa [h1_apply] using h0
  · simpa [h1_apply] using h (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
private lemma negCount_eq_sub_iff {d : ℕ} (hd : 2 ≤ d) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) : negCount hd σ = d - 1 ↔ σ = h2 d := by
  let S := Finset.univ.erase (⟨0, by omega⟩ : Fin d)
  have hS : S.card = d - 1 := by simp [S, Finset.card_erase_of_mem]
  refine ⟨fun hk ↦ ?_, fun h ↦ by
    subst h; rw [negCount, Finset.filter_eq_self.mpr fun j hj ↦ by
      simp [h2_apply, show j.1 ≠ 0 from fun e ↦ Finset.ne_of_mem_erase hj (Fin.ext e)], hS]⟩
  have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by rw [hS]; exact hk.ge)
  ext j; by_cases hj : j.1 = 0
  · simpa [show j = ⟨0, by omega⟩ from Fin.ext hj, h2_apply] using h0
  · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨fun e ↦ hj (congrArg Fin.val e), Finset.mem_univ j⟩
    simp [h2_apply, hj, (Finset.mem_filter.mp (hEq.symm.subset hjS)).2]
private lemma sum_signedVec_erase {d : ℕ} (hd : 2 ≤ d) (σ : Fin d → Bool) :
    ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, signedVec σ j =
      ((d : ℝ) - 1) - 2 * (negCount hd σ : ℝ) := by
  simp_rw [show ∀ j, signedVec σ j = 1 - 2 * (if σ j = false then (1 : ℝ) else 0) from fun j ↦ by
    rcases h : σ j with _ | _ <;> simp [signedVec_apply, h]; norm_num, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; rfl
private lemma B_mat_mulVec_signedVec_zero {d : ℕ} (hd : 2 ≤ d) (L : ℝ) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) : (B_mat d L *ᵥ signedVec σ) ⟨0, by omega⟩ =
      1 + (L - 1) * ((negCount hd σ : ℝ) / ((d : ℝ) - 1)) := by
  let z : Fin d := ⟨0, by omega⟩; have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),
    show ∑ j ∈ Finset.univ.erase z, B_mat d L z j * signedVec σ j =
        ((1 - L) / (2 * ((d : ℝ) - 1))) * (((d : ℝ) - 1) - 2 * (negCount hd σ : ℝ)) by
      rw [← sum_signedVec_erase hd σ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [B_mat_apply, z, show j.1 ≠ 0 from fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h),
          ↓reduceIte]]
  simp only [B_mat_apply, signedVec_apply, z, h0, ↓reduceIte]; field_simp [hn0]; ring
private lemma B_mat_mulVec_signedVec_pos {d : ℕ} (hd : 2 ≤ d) (L : ℝ) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) {i : Fin d} (hi : i.1 ≠ 0) :
    (B_mat d L *ᵥ signedVec σ) i = signedVec σ i + (negCount hd σ : ℝ) / ((d : ℝ) - 1) := by
  let z : Fin d := ⟨0, by omega⟩; have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hiS : i ∈ Finset.univ.erase z :=
    Finset.mem_erase.mpr ⟨fun h ↦ hi (congrArg Fin.val h), Finset.mem_univ i⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z),
    show ∑ j ∈ Finset.univ.erase z, B_mat d L i j * signedVec σ j = ∑ j ∈ Finset.univ.erase z,
        ((if i = j then signedVec σ i else 0) - 1 / (2 * ((d : ℝ) - 1)) * signedVec σ j) from
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 : j.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
        by_cases hij : i = j <;> rcases hσj : σ j with _ | _ <;>
          simp [B_mat_apply, hi, hj0, hij, hσj]; ring,
    Finset.sum_sub_distrib, Finset.sum_ite_eq _ i, ← Finset.mul_sum, sum_signedVec_erase hd σ]
  simp only [hiS, ↓reduceIte, B_mat_apply, hi, z, signedVec_apply, h0]
  rcases σ i with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hn0] <;> ring
private lemma B_mat_h1 {d : ℕ} (hd : 2 ≤ d) (L : ℝ) (i : Fin d) :
    (B_mat d L *ᵥ signedVec (h1 d)) i = 1 := by
  have hk : negCount hd (h1 d) = 0 := (negCount_eq_zero_iff hd (h1_apply d _)).mpr rfl
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi,
      B_mat_mulVec_signedVec_zero hd L (h1_apply d _), hk]; simp
  · rw [B_mat_mulVec_signedVec_pos hd L (h1_apply d _) hi, hk, signedVec_apply, h1_apply]; simp
private lemma B_mat_h2 {d : ℕ} (hd : 2 ≤ d) (L : ℝ) (i : Fin d) :
    (B_mat d L *ᵥ signedVec (h2 d)) i = if i.1 = 0 then L else 0 := by
  have hk : negCount hd (h2 d) = d - 1 := (negCount_eq_sub_iff hd (by simp)).mpr rfl
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, B_mat_mulVec_signedVec_zero hd L (by simp), hk,
      Nat.cast_sub (by omega), Nat.cast_one, div_self hn0]; simp
  · rw [B_mat_mulVec_signedVec_pos hd L (by simp) hi, hk, Nat.cast_sub (by omega), Nat.cast_one,
      div_self hn0, signedVec_apply, h2_apply]; simp [hi]
private lemma vecInfNorm_B_h2 {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL1 : 1 < L) :
    vecInfNorm (B_mat d L *ᵥ signedVec (h2 d)) = L :=
  le_antisymm ((vecInfNorm_le_iff (by linarith)).mpr fun i ↦ by
    rw [B_mat_h2 hd L i]; split_ifs
    · exact (abs_of_pos (by linarith)).le
    · rw [abs_zero]; linarith)
    (by simpa [B_mat_h2 hd L ⟨0, by omega⟩, abs_of_pos (by linarith : 0 < L)] using
      abs_apply_le_vecInfNorm (B_mat d L *ᵥ signedVec (h2 d)) ⟨0, by omega⟩)
private lemma vecInfNorm_B_mid {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL1 : 1 < L) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) (hne2 : σ ≠ h2 d) :
    vecInfNorm (B_mat d L *ᵥ signedVec σ) =
      1 + max (L - 1) 1 * ((negCount hd σ : ℝ) / ((d : ℝ) - 1)) := by
  have hex : ∃ i₁ ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), σ i₁ = true := by
    by_contra h; push Not at h; apply hne2; ext j
    by_cases hj : j.1 = 0
    · simpa [show j = ⟨0, by omega⟩ from Fin.ext hj, h2_apply] using h0
    · simpa [h2_apply, hj] using Bool.eq_false_iff.mpr
        (h j (Finset.mem_erase.mpr ⟨fun e ↦ hj (congrArg Fin.val e), Finset.mem_univ j⟩))
  obtain ⟨i₁, hi₁_mem, hi₁_t⟩ := hex
  let r : ℝ := (negCount hd σ : ℝ) / ((d : ℝ) - 1)
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hr_nn : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hr_le : r ≤ 1 := (div_le_one hn_pos).mpr <| by
    have hle : (negCount hd σ : ℝ) ≤ (d - 1 : ℕ) := by exact_mod_cast negCount_le hd σ
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hle
  have hv0 : |(B_mat d L *ᵥ signedVec σ) ⟨0, by omega⟩| = 1 + (L - 1) * r := by
    rw [B_mat_mulVec_signedVec_zero hd L h0]
    exact abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) hr_nn))
  have hvi₁ : |(B_mat d L *ᵥ signedVec σ) i₁| = 1 + r := by
    rw [B_mat_mulVec_signedVec_pos hd L h0 (fun h ↦ Finset.ne_of_mem_erase hi₁_mem (Fin.ext h)),
      signedVec_apply, hi₁_t]; simp only [↓reduceIte]; exact abs_of_nonneg (by linarith)
  have hm_eq : max (1 + (L - 1) * r) (1 + r) = 1 + max (L - 1) 1 * r := by
    rcases le_total (L - 1) 1 with h | h
    · rw [max_eq_right (by nlinarith), max_eq_right h]; ring
    · rw [max_eq_left (by nlinarith), max_eq_left h]
  refine le_antisymm ((vecInfNorm_le_iff (add_nonneg zero_le_one
      (mul_nonneg (le_max_of_le_right zero_le_one) hr_nn))).mpr fun j ↦ ?_)
    (hm_eq ▸ max_le (hv0 ▸ abs_apply_le_vecInfNorm _ _) (hvi₁ ▸ abs_apply_le_vecInfNorm _ _))
  rw [← hm_eq]; by_cases hj : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, hv0]; exact le_max_left _ _
  · rw [B_mat_mulVec_signedVec_pos hd L h0 hj, signedVec_apply]
    rcases σ j with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [abs_of_nonpos (by linarith)]; exact le_trans (by linarith) (le_max_right _ _)
    · rw [abs_of_nonneg (by linarith)]; exact le_max_right _ _
private def quadF (d : ℕ) (L r : ℝ) : ℝ :=
  (1 + (L - 1) * r) ^ 2 + ((d : ℝ) - 1) * (1 + 2 * r - 3 * r ^ 2)
private lemma vecTwoNorm_B_mulVec_sq {d : ℕ} (hd : 2 ≤ d) (L : ℝ) {σ : Fin d → Bool}
    (h0 : σ ⟨0, by omega⟩ = true) : vecTwoNorm (B_mat d L *ᵥ signedVec σ) ^ 2 =
      quadF d L ((negCount hd σ : ℝ) / ((d : ℝ) - 1)) := by
  let S := Finset.univ.erase (⟨0, by omega⟩ : Fin d)
  let r : ℝ := (negCount hd σ : ℝ) / ((d : ℝ) - 1)
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hpt : ∀ j ∈ S, (B_mat d L *ᵥ signedVec σ) j ^ 2 =
      (1 + r ^ 2) + 2 * r * signedVec σ j := fun j hj ↦ by
    rw [B_mat_mulVec_signedVec_pos hd L h0 (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h))]
    have hs2 : signedVec σ j ^ 2 = 1 := by rcases h : σ j with _ | _ <;> simp [signedVec_apply, h]
    nlinarith
  have hsum : ∑ j ∈ S, (B_mat d L *ᵥ signedVec σ) j ^ 2 =
      ((d : ℝ) - 1) * (1 + 2 * r - 3 * r ^ 2) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sum_signedVec_erase hd σ]
    dsimp [r]; field_simp [hn0]; ring
  rw [vecTwoNorm_sq_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, by omega⟩),
    B_mat_mulVec_signedVec_zero hd L h0, hsum, quadF]
private lemma quadF_gt_L_sq {d : ℕ} {L δ : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L) (hL2 : L < Real.sqrt d)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : L ^ 2 < quadF d L (1 - δ) := by
  have hLsq : L ^ 2 < d := by
    simpa [Real.sq_sqrt (Nat.cast_nonneg d)] using pow_lt_pow_left₀ hL2 (by linarith) two_ne_zero
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmul := mul_le_mul_of_nonpos_right hδ1
    (show (L - 1) ^ 2 - 3 * ((d : ℝ) - 1) ≤ 0 by nlinarith)
  have hid : quadF d L (1 - δ) - L ^ 2 =
      δ * (4 * ((d : ℝ) - 1) - 2 * L * (L - 1) + δ * ((L - 1) ^ 2 - 3 * ((d : ℝ) - 1))) := by
    simp [quadF]; ring
  linarith [mul_pos hδ0 (by linarith : 0 < 4 * ((d : ℝ) - 1) - 2 * L * (L - 1) +
    δ * ((L - 1) ^ 2 - 3 * ((d : ℝ) - 1)))]
private lemma quadF_runner_lb {d : ℕ} {L δ : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L) (hL2 : L < Real.sqrt d)
    (hδ0 : 1 / ((d : ℝ) - 1) ≤ δ) (hδ1 : δ ≤ 1) :
    min (d : ℝ) ((L - (L - 1) / ((d : ℝ) - 1)) ^ 2 + 4 - 3 / ((d : ℝ) - 1)) ≤
      quadF d L (1 - δ) := by
  let n : ℝ := (d : ℝ) - 1; have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : n ≠ 0 := by dsimp [n]; linarith
  have hF0 : quadF d L (1 - 1) = d := by simp [quadF]
  have hFu : quadF d L (1 - 1 / n) = (L - (L - 1) / n) ^ 2 + 4 - 3 / n := by
    simp [quadF]; field_simp [hn0]; ring
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [le_antisymm hδ1 (by dsimp [n] at hδ0; norm_num at hδ0; exact hδ0), hF0]
    exact min_le_left _ _
  · have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hLsq : L ^ 2 < d := by
      simpa [Real.sq_sqrt (Nat.cast_nonneg d)] using pow_lt_pow_left₀ hL2 (by linarith) two_ne_zero
    let g : ℝ → ℝ := fun x ↦ quadF d L (1 - x)
    have hpos_n : 0 < 1 - 1 / n :=
      sub_pos.mpr ((div_lt_one (by dsimp [n]; linarith)).mpr (by dsimp [n]; linarith))
    have hconc : 0 ≤ (3 * n - (L - 1) ^ 2) * (1 - 1 / n) * (δ - 1 / n) * (1 - δ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [n]; nlinarith) hpos_n.le)
        (sub_nonneg.mpr hδ0)) (sub_nonneg.mpr hδ1)
    have hid : (1 - 1 / n) * g δ = (1 - δ) * g (1 / n) + (δ - 1 / n) * g 1 +
        (3 * n - (L - 1) ^ 2) * (1 - 1 / n) * (δ - 1 / n) * (1 - δ) := by simp only [g, quadF]; ring
    have hmin_le : (1 - 1 / n) * min (g 1) (g (1 / n)) ≤
        (1 - δ) * g (1 / n) + (δ - 1 / n) * g 1 := by
      have hm1 := min_le_right (g 1) (g (1 / n)); have hm2 := min_le_left (g 1) (g (1 / n))
      nlinarith [sub_nonneg.mpr hδ1, sub_nonneg.mpr hδ0]
    have hle : min (g 1) (g (1 / n)) ≤ g δ := by nlinarith
    dsimp only [g] at hle; rwa [hF0, hFu] at hle
private lemma compOpVal_eq_rpow {d : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : L ≠ 0) (σ : Fin d → Bool) :
    compOpVal d L σ = Real.sqrt 2 * (vecTwoNorm (B_mat d L *ᵥ signedVec σ) ^ 2) ^ (1 / 4 : ℝ) := by
  rw [compOpVal_eq_B d L hd hL, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (vecTwoNorm _),
    ← Real.rpow_natCast (vecTwoNorm _) 2, ← Real.rpow_mul (vecTwoNorm_nonneg _)]; norm_num

/-- For `2 ≤ d` and `1 < L < √d`, `h1 d` and `!h1 d` uniquely minimize `compMaxVal d L` with value
`R_max_1 d L = 1`, while `h2 d` and `!h2 d` uniquely minimize `compOpVal d L` with value
`R_op_1 d L = √(2 * L)`. -/
theorem prop5_computation_minimizers {d : ℕ} {L : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L)
    (hL2 : L < Real.sqrt d) :
    compMaxVal d L (h1 d) = 1 ∧ compMaxVal d L (fun i ↦ !(h1 d i)) = 1 ∧
    (∀ σ : Fin d → Bool, σ ≠ h1 d → σ ≠ (fun i ↦ !(h1 d i)) → 1 < compMaxVal d L σ) ∧
    R_max_1 d L = 1 ∧ compOpVal d L (h2 d) = Real.sqrt (2 * L) ∧
    compOpVal d L (fun i ↦ !(h2 d i)) = Real.sqrt (2 * L) ∧
    (∀ σ : Fin d → Bool, σ ≠ h2 d → σ ≠ (fun i ↦ !(h2 d i)) →
      Real.sqrt (2 * L) < compOpVal d L σ) ∧
    R_op_1 d L = Real.sqrt (2 * L) := by
  have hL0 : L ≠ 0 := by linarith
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmax_h1 : compMaxVal d L (h1 d) = 1 := by
    have hinf : vecInfNorm (B_mat d L *ᵥ signedVec (h1 d)) = 1 := le_antisymm
      ((vecInfNorm_le_iff zero_le_one).mpr fun i ↦ by rw [B_mat_h1 hd L i, abs_one])
      (by simpa [B_mat_h1 hd L ⟨0, by omega⟩] using
        abs_apply_le_vecInfNorm (B_mat d L *ᵥ signedVec (h1 d)) ⟨0, by omega⟩)
    rw [compMaxVal_eq_B d L hd hL0, hinf, Real.sqrt_one]
  have hmax_gt : ∀ σ, σ ≠ h1 d → σ ≠ (fun i ↦ !(h1 d i)) → 1 < compMaxVal d L σ :=
    fun σ hs1 hs2 ↦ eval_of_zero_true hd (compMaxVal d L) (compMaxVal_not d L hd hL0) (h1 d)
      (fun τ h0 hτ1 ↦ by
        rw [compMaxVal_eq_B d L hd hL0, ← Real.sqrt_one]; refine Real.sqrt_lt_sqrt zero_le_one ?_
        by_cases hτ2 : τ = h2 d
        · subst hτ2; rwa [vecInfNorm_B_h2 hd hL1]
        · rw [vecInfNorm_B_mid hd hL1 h0 hτ2]
          have hk0 := Nat.pos_of_ne_zero fun h ↦ hτ1 ((negCount_eq_zero_iff hd h0).mp h)
          linarith [mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right (L - 1) 1))
            (div_pos (Nat.cast_pos.mpr hk0) hn_pos)]) hs1 hs2
  have hop_h2 : compOpVal d L (h2 d) = Real.sqrt (2 * L) := by
    have hsq : vecTwoNorm (B_mat d L *ᵥ signedVec (h2 d)) ^ 2 = L ^ 2 := by
      rw [vecTwoNorm_B_mulVec_sq hd L (by simp), (negCount_eq_sub_iff hd (by simp)).mpr rfl,
        Nat.cast_sub (by omega), Nat.cast_one, div_self hn_pos.ne']; simp only [quadF]; ring
    rw [compOpVal_eq_B d L hd hL0, (sq_eq_sq₀ (vecTwoNorm_nonneg _) (by linarith)).mp hsq]
  have hop_gt : ∀ σ, σ ≠ h2 d → σ ≠ (fun i ↦ !(h2 d i)) →
      Real.sqrt (2 * L) < compOpVal d L σ :=
    fun σ hs1 hs2 ↦ eval_of_zero_true hd (compOpVal d L) (compOpVal_not d L hd hL0) (h2 d)
      (fun τ h0 hτ2 ↦ by
        rw [compOpVal_eq_B d L hd hL0]
        refine Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left ?_ zero_lt_two)
        have hlt := lt_of_le_of_ne (negCount_le hd τ) fun h ↦ hτ2 ((negCount_eq_sub_iff hd h0).mp h)
        let δ : ℝ := 1 - (negCount hd τ : ℝ) / ((d : ℝ) - 1)
        have hδ0 : 0 < δ := by
          have : (negCount hd τ : ℝ) < (d - 1 : ℕ) := by exact_mod_cast hlt
          rw [Nat.cast_sub (by omega), Nat.cast_one] at this
          dsimp [δ]; rw [sub_pos, div_lt_one hn_pos]; exact this
        have hsq : L ^ 2 < vecTwoNorm (B_mat d L *ᵥ signedVec τ) ^ 2 := by
          rw [vecTwoNorm_B_mulVec_sq hd L h0]
          simpa [δ] using quadF_gt_L_sq hd hL1 hL2 hδ0
            (by dsimp [δ]; linarith [div_nonneg (Nat.cast_nonneg (negCount hd τ)) hn_pos.le])
        nlinarith [vecTwoNorm_nonneg (B_mat d L *ᵥ signedVec τ)]) hs1 hs2
  have hmin_fin : ∀ (f : (Fin d → Bool) → ℝ) (τ : Fin d → Bool) (v : ℝ), f τ = v →
      (∀ σ, f (fun i ↦ !σ i) = f σ) → (∀ σ, σ ≠ τ → σ ≠ (fun i ↦ !τ i) → v < f σ) →
      (Finset.univ.image f).min' (Finset.univ_nonempty.image _) = v := fun f τ v hv hnot hgt ↦
    le_antisymm (hv ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      (Finset.le_min' _ _ _ fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩
        by_cases e1 : σ = τ
        · rw [e1, hv]
        · by_cases e2 : σ = fun i ↦ !τ i
          · rw [e2, hnot, hv]
          · exact (hgt σ e1 e2).le)
  exact ⟨hmax_h1, (compMaxVal_not d L hd hL0 _).trans hmax_h1, hmax_gt,
    hmin_fin _ _ 1 hmax_h1 (compMaxVal_not d L hd hL0) hmax_gt, hop_h2,
    (compOpVal_not d L hd hL0 _).trans hop_h2, hop_gt,
    hmin_fin _ _ (Real.sqrt (2 * L)) hop_h2 (compOpVal_not d L hd hL0) hop_gt⟩

/-- Closed-form second-smallest component norm values `R_max_2 d L` and `R_op_2 d L` for `2 ≤ d`
and `1 < L < √d`. -/
theorem prop5_computation_runners {d : ℕ} {L : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L)
    (hL2 : L < Real.sqrt d) :
    R_max_2 d L = (if d = 2 then Real.sqrt L
      else Real.sqrt (min L (1 + max (L - 1) 1 / ((d : ℝ) - 1)))) ∧
    R_op_2 d L = Real.sqrt 2 *
      (min (d : ℝ) ((L - (L - 1) / ((d : ℝ) - 1)) ^ 2 + 4 - 3 / ((d : ℝ) - 1))) ^
        (1 / 4 : ℝ) := by
  have hL0 : L ≠ 0 := by linarith
  have hmins := prop5_computation_minimizers hd hL1 hL2
  have hmax1 : R_max_1 d L = 1 := hmins.2.2.2.1
  have hop1 : R_op_1 d L = Real.sqrt (2 * L) := hmins.2.2.2.2.2.2.2
  have h2r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hlt_h2 : R_max_1 d L < compMaxVal d L (h2 d) := hmax1 ▸ hmins.2.2.1 (h2 d)
      (fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [h2_apply, h1_apply] at this)
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [h2_apply, h1_apply] at this)
    have hval_h2 : compMaxVal d L (h2 d) = Real.sqrt L := by
      rw [compMaxVal_eq_B d L hd hL0, vecInfNorm_B_h2 hd hL1]
    rcases eq_or_lt_of_le hd with rfl | hd3
    · simp only [↓reduceIte]
      refine runner_eq_of_bounds (compMaxVal 2 L) (R_max_1 2 L) (Real.sqrt L) (fun σ hlt ↦
        eval_of_zero_true (by omega) (compMaxVal 2 L) (compMaxVal_not 2 L (by omega) hL0) (h1 2)
          (fun τ h0 hτ1 ↦ by
            rw [show τ = h2 2 from funext fun i ↦ by
              by_contra hne; apply hτ1; ext j; fin_cases j <;> fin_cases i <;> simp_all, hval_h2])
          (fun h ↦ by linarith [h ▸ hmins.1, hmax1 ▸ hlt])
          (fun h ↦ by linarith [h ▸ hmins.2.1, hmax1 ▸ hlt])) ⟨h2 2, hlt_h2, hval_h2.le⟩
    · simp only [show d ≠ 2 by omega, ↓reduceIte]
      let σm : Fin d → Bool := fun j ↦ decide (j.1 ≠ 1)
      have hk_σm : negCount hd σm = 1 := by
        rw [negCount, show ((Finset.univ.erase (⟨0, by omega⟩ : Fin d)).filter
          fun j ↦ σm j = false) = {⟨1, by omega⟩} from Finset.ext fun j ↦ by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton,
              σm, decide_eq_false_iff_not, not_not, ne_eq, and_true, Fin.ext_iff]; omega,
          Finset.card_singleton]
      have hval_σm : compMaxVal d L σm = Real.sqrt (1 + max (L - 1) 1 / ((d : ℝ) - 1)) := by
        rw [compMaxVal_eq_B d L hd hL0, vecInfNorm_B_mid hd hL1 (by simp [σm]) (fun h ↦ by
          have := congrFun h ⟨2, by omega⟩; simp [σm, h2_apply] at this), hk_σm]
        simp [div_eq_mul_inv]
      have hlt_σm := hmax1 ▸ hmins.2.2.1 σm
        (fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [σm, h1_apply] at this)
        (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [σm, h1_apply] at this)
      refine runner_eq_of_bounds (compMaxVal d L) (R_max_1 d L) _ (fun σ hlt ↦
        eval_of_zero_true hd (compMaxVal d L) (compMaxVal_not d L hd hL0) (h1 d) (fun τ h0 hτ1 ↦ by
          by_cases hτ2 : τ = h2 d
          · subst hτ2; rw [hval_h2]; exact Real.sqrt_le_sqrt (min_le_left _ _)
          · rw [compMaxVal_eq_B d L hd hL0, vecInfNorm_B_mid hd hL1 h0 hτ2]
            refine Real.sqrt_le_sqrt (le_trans (min_le_right _ _) ?_)
            have hk0 := Nat.pos_of_ne_zero fun h ↦ hτ1 ((negCount_eq_zero_iff hd h0).mp h)
            have hk1 : (1 : ℝ) ≤ (negCount hd τ : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ negCount hd τ)
            have hmul := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk1 hn_pos.le)
              (le_max_of_le_right zero_le_one : 0 ≤ max (L - 1) 1)
            rw [div_eq_mul_inv] at hmul ⊢; linarith)
          (fun h ↦ by linarith [h ▸ hmins.1, hmax1 ▸ hlt])
          (fun h ↦ by linarith [h ▸ hmins.2.1, hmax1 ▸ hlt])) ?_
      rcases le_total L (1 + max (L - 1) 1 / ((d : ℝ) - 1)) with hle | hle
      · exact ⟨h2 d, hlt_h2, by rw [min_eq_left hle, hval_h2]⟩
      · exact ⟨σm, hlt_σm, by rw [min_eq_right hle, hval_σm]⟩
  · have hlt_h1 : R_op_1 d L < compOpVal d L (h1 d) := hop1 ▸ hmins.2.2.2.2.2.2.1 (h1 d)
      (fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [h1_apply, h2_apply] at this)
      (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [h1_apply, h2_apply] at this)
    have hval_h1 : compOpVal d L (h1 d) = Real.sqrt 2 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      rw [compOpVal_eq_rpow hd hL0, vecTwoNorm_B_mulVec_sq hd L (h1_apply d _),
        (negCount_eq_zero_iff hd (h1_apply d _)).mpr rfl]; simp [quadF]
    let Mval := (L - (L - 1) / ((d : ℝ) - 1)) ^ 2 + 4 - 3 / ((d : ℝ) - 1)
    have hMval_nn : 0 ≤ Mval := by
      have h3le : 3 / ((d : ℝ) - 1) ≤ 3 := div_le_self (by norm_num) (by linarith)
      dsimp [Mval]; linarith [sq_nonneg (L - (L - 1) / ((d : ℝ) - 1))]
    refine runner_eq_of_bounds (compOpVal d L) (R_op_1 d L) _ (fun σ hlt ↦
      eval_of_zero_true hd (compOpVal d L) (compOpVal_not d L hd hL0) (h2 d) (fun τ h0 hτ2 ↦ by
        rw [compOpVal_eq_rpow hd hL0, vecTwoNorm_B_mulVec_sq hd L h0]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (le_min (Nat.cast_nonneg d) hMval_nn) ?_ (by norm_num)) (Real.sqrt_nonneg 2)
        have hlt_k := lt_of_le_of_ne (negCount_le hd τ)
          fun h ↦ hτ2 ((negCount_eq_sub_iff hd h0).mp h)
        let δ : ℝ := 1 - (negCount hd τ : ℝ) / ((d : ℝ) - 1)
        have hδ0 : 1 / ((d : ℝ) - 1) ≤ δ := by
          have hnat : ((negCount hd τ + 1 : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : negCount hd τ + 1 ≤ d - 1)
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at hnat
          dsimp [δ]; rw [le_sub_iff_add_le, ← add_div, div_le_one hn_pos]; linarith
        simpa [δ, Mval] using quadF_runner_lb hd hL1 hL2 hδ0
          (by dsimp [δ]; linarith [div_nonneg (Nat.cast_nonneg (negCount hd τ)) hn_pos.le]))
        (fun h ↦ by linarith [h ▸ hmins.2.2.2.2.1, hop1 ▸ hlt])
        (fun h ↦ by linarith [h ▸ hmins.2.2.2.2.2.1, hop1 ▸ hlt])) ?_
    rcases eq_or_lt_of_le hd with rfl | hd3
    · refine ⟨h1 2, hlt_h1, ?_⟩; have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [show (L - (L - 1) / (((2 : ℕ) : ℝ) - 1)) ^ 2 + 4 - 3 / (((2 : ℕ) : ℝ) - 1) =
        ((2 : ℕ) : ℝ) by rw [h2c]; ring, min_self, ← hval_h1]
    · let σ₂ : Fin d → Bool := fun j ↦ decide (j.1 = 0 ∨ j.1 = 1)
      have hk_σ₂ : negCount hd σ₂ = d - 2 := by
        rw [negCount, show ((Finset.univ.erase (⟨0, by omega⟩ : Fin d)).filter fun j ↦
            σ₂ j = false) = (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨1, by omega⟩ from
            Finset.ext fun j ↦ by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              σ₂, decide_eq_false_iff_not, not_or, ne_eq, and_true, Fin.ext_iff]; omega,
          Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
      have hval_σ₂ : compOpVal d L σ₂ = Real.sqrt 2 * Mval ^ (1 / 4 : ℝ) := by
        have hk_real : (negCount hd σ₂ : ℝ) = (d : ℝ) - 2 := by
          rw [hk_σ₂, Nat.cast_sub (by omega)]; norm_num
        have hF : quadF d L ((negCount hd σ₂ : ℝ) / ((d : ℝ) - 1)) = Mval := by
          rw [hk_real, show ((d : ℝ) - 2) / ((d : ℝ) - 1) = 1 - 1 / ((d : ℝ) - 1) by
            field_simp [hn_pos.ne']; ring]
          simp only [quadF, Mval]; field_simp [hn_pos.ne']; ring
        rw [compOpVal_eq_rpow hd hL0, vecTwoNorm_B_mulVec_sq hd L (by simp [σ₂]), hF]
      rcases le_total (d : ℝ) Mval with hle | hle
      · exact ⟨h1 d, hlt_h1, by rw [min_eq_left hle, hval_h1]⟩
      · exact ⟨σ₂, hop1 ▸ hmins.2.2.2.2.2.2.1 σ₂
          (fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [σ₂, h2_apply] at this)
          (fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [σ₂, h2_apply] at this),
          by rw [min_eq_right hle, hval_σ₂]⟩

/-- Specialization of `R_max_1`, `R_max_2`, `R_op_1`, and `R_op_2` at `L = √d / 2` for `16 ≤ d`. -/
theorem prop5_computation_asymptotic {d : ℕ} (hd : 16 ≤ d) :
    let L : ℝ := Real.sqrt d / 2
    R_max_1 d L = 1 ∧ R_max_2 d L = Real.sqrt (1 + (L - 1) / ((d : ℝ) - 1)) ∧
    R_op_1 d L = (d : ℝ) ^ (1 / 4 : ℝ) ∧ R_op_2 d L = Real.sqrt 2 *
      ((L - (L - 1) / ((d : ℝ) - 1)) ^ 2 + 4 - 3 / ((d : ℝ) - 1)) ^ (1 / 4 : ℝ) := by
  intro L
  have hd2 : 2 ≤ d := by omega
  have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt4 : 4 ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hL2ge : 2 ≤ L := by dsimp [L]; linarith
  have hL1 : 1 < L := by linarith
  have hL2 : L < Real.sqrt d := by dsimp [L]; linarith
  have hmins := prop5_computation_minimizers hd2 hL1 hL2
  have hrun := prop5_computation_runners hd2 hL1 hL2
  have hdiv := div_le_self (by linarith : 0 ≤ L - 1) (by linarith : 1 ≤ (d : ℝ) - 1)
  have hLsq : L ^ 2 = (d : ℝ) / 4 := by
    dsimp [L]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
  have hsq : (L - (L - 1) / ((d : ℝ) - 1)) ^ 2 ≤ (d : ℝ) / 4 := by
    nlinarith [div_pos (by linarith : 0 < L - 1) (by linarith : 0 < (d : ℝ) - 1)]
  have h3p : 0 < 3 / ((d : ℝ) - 1) := div_pos (by norm_num) (by linarith)
  refine ⟨hmins.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hrun.1]; simp only [show d ≠ 2 by omega, ↓reduceIte, max_eq_left (by linarith : 1 ≤ L - 1)]
    rw [min_eq_right (by linarith)]
  · rw [hmins.2.2.2.2.2.2.2, show 2 * L = Real.sqrt d from by dsimp [L]; ring,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
  · rw [hrun.2, min_eq_right (by linarith)]

/-! ### 4. Finite-Width Separation -/

private lemma swapNeurons_mem_compSet {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {y : Fin d ⊕ Fin d → ℝ} {σ : Fin d → Bool} {p : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)}
    (hp : p ∈ compSet A y σ) : swapNeurons p ∈ compSet A y (fun i ↦ !σ i) := by
  rw [mem_compSet_iff] at hp ⊢
  refine ⟨hp.2.1, hp.1,
    by ext i; simpa [swapNeurons_def, weightCol_apply] using congrFun hp.2.2.2 i, ?_⟩
  ext i; have hnot : (fun k ↦ !(!(σ k))) = σ := funext fun k ↦ Bool.not_not _
  simpa [swapNeurons_def, weightCol_apply, hnot] using congrFun hp.2.2.1 i
private lemma comp_subset_of_regSol {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) {y : Fin d ⊕ Fin d → ℝ} (hy : ∀ i, 0 < y i)
    {R : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ) → ℝ} (hR : ∀ p, 0 ≤ R p)
    {τ : Fin d → Bool} {lam : ℝ}
    (hgt : ∀ σ, σ ≠ τ → σ ≠ (fun i ↦ !τ i) → 1 / lam < sInf (R '' compSet A y σ)) :
    twoLayerRegSolSet (stackNeg A) y R lam ⊆ compSet A y τ ∪ compSet A y (fun i ↦ !τ i) := by
  intro p hp
  rcases mem_iUnion.mp ((zeroLossSet_stackNeg_eq_iUnion A hA y hy).subset
    (twoLayerRegSolSet_subset_zeroLossSet _ _ _ _ hp)) with ⟨σ, hσ⟩
  by_cases h1e : σ = τ
  · exact Or.inl (h1e ▸ hσ)
  · by_cases h2e : σ = fun i ↦ !τ i
    · exact Or.inr (h2e ▸ hσ)
    · have hle : sInf (R '' compSet A y σ) ≤ R p :=
        csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact hR q⟩ ⟨p, hσ, rfl⟩
      linarith [hgt σ h1e h2e, (mem_twoLayerRegSolSet_iff.mp hp).2]
private lemma nonempty_opRegSol {d : ℕ} {L lam : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L)
    (hlo : R_op_1 d L ≤ 1 / lam) (hmin : R_op_1 d L = Real.sqrt (2 * L)) :
    ∃ p ∈ compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) (h2 d),
      p ∈ twoLayerRegSolSet (stackNeg (A_mat d L)) (onesVec (Fin d ⊕ Fin d)) opRegNorm lam := by
  have : NeZero d := ⟨by omega⟩; have hL0 : L ≠ 0 := by linarith
  have hA := isUnit_det_A_mat d L hd hL0
  let v := B_mat d L *ᵥ signedVec (h2 d); let c := Real.sqrt L
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  let W : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then c⁻¹ * v i else c⁻¹ * (-v i)
  let α : Fin 2 → ℝ := fun _ ↦ c
  have hcomp : (W, α) ∈ compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) (h2 d) := by
    rw [mem_compSet_iff, inv_A_mat_eq_B_mat d L hd hL0, signedTarget_onesVec,
      signedTarget_onesVec, signedVec_not, Matrix.mulVec_neg]
    exact ⟨hc, hc, by ext i; simp [W, α, v], by ext i; simp [W, α, v]⟩
  have hzl := (zeroLossSet_stackNeg_eq_iUnion (A_mat d L) hA (onesVec (Fin d ⊕ Fin d))
    fun _ ↦ one_pos).symm.subset (mem_iUnion.mpr ⟨h2 d, hcomp⟩)
  have hαn : vecTwoNorm α ≤ Real.sqrt (2 * L) := by
    rw [vecTwoNorm_eq_sqrt_sum, Fin.sum_univ_two]
    simp only [α, c, Real.sq_sqrt (by linarith : 0 ≤ L), show L + L = 2 * L by ring]; exact le_rfl
  have hWn : matOpNorm W ≤ Real.sqrt (2 * L) := by
    refine matOpNorm_le_of_mulVec_bound (Real.sqrt_nonneg _) fun x ↦
      le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (vecTwoNorm_nonneg x)) ?_
    rw [vecTwoNorm_sq_eq_sum, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * L),
      vecTwoNorm_sq_eq_sum, Fin.sum_univ_two]
    have hmul : ∀ i : Fin d, (W *ᵥ x) i ^ 2 = if i = 0 then L * (x 0 - x 1) ^ 2 else 0 :=
      fun i ↦ by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      by_cases hi : i = 0
      · subst hi; have hv0 : v 0 = L := by simpa [v] using B_mat_h2 hd L 0
        have hcv : c⁻¹ * L = c := (inv_mul_eq_iff_eq_mul₀ hc.ne').mpr
          (Real.mul_self_sqrt (by linarith)).symm
        simp only [W, Matrix.of_apply, ↓reduceIte, Fin.isValue, one_ne_zero, mul_neg, hv0]
        rw [show c⁻¹ * L * x 0 + -(c⁻¹ * L) * x 1 = c * (x 0 - x 1) by rw [hcv]; ring,
          mul_pow, Real.sq_sqrt (by linarith : 0 ≤ L)]
      · have hv0 : v i = 0 := by simp [v, B_mat_h2 hd L i, show i.1 ≠ 0 from fun h ↦ hi (Fin.ext h)]
        simp [W, hv0, hi]
    simp_rw [hmul]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
    nlinarith [sq_nonneg (x 0 + x 1)]
  refine ⟨(W, α), hcomp, mem_twoLayerRegSolSet_iff.mpr ⟨mem_zeroLossSet_iff.mp hzl, ?_⟩⟩
  rw [opRegNorm_apply]; exact (max_le hWn hαn).trans (hmin ▸ hlo)
private lemma nonempty_maxRegSol {d : ℕ} {L lam : ℝ} (hd : 2 ≤ d) (hL1 : 1 < L)
    (hlo : R_max_1 d L ≤ 1 / lam) (hmin : R_max_1 d L = 1) :
    ∃ p ∈ compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) (h1 d),
      p ∈ twoLayerRegSolSet (stackNeg (A_mat d L)) (onesVec (Fin d ⊕ Fin d)) maxRegNorm lam := by
  have : NeZero d := ⟨by omega⟩; have hL0 : L ≠ 0 := by linarith
  have hA := isUnit_det_A_mat d L hd hL0
  let W : Matrix (Fin d) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let α : Fin 2 → ℝ := fun _ ↦ 1
  have hcomp : (W, α) ∈ compSet (A_mat d L) (onesVec (Fin d ⊕ Fin d)) (h1 d) := by
    rw [mem_compSet_iff, inv_A_mat_eq_B_mat d L hd hL0, signedTarget_onesVec,
      signedTarget_onesVec, signedVec_not, Matrix.mulVec_neg,
      show B_mat d L *ᵥ signedVec (h1 d) = onesVec (Fin d) from funext (B_mat_h1 hd L)]
    exact ⟨one_pos, one_pos, by ext i; simp [W, α], by ext i; simp [W, α]⟩
  have hzl := (zeroLossSet_stackNeg_eq_iUnion (A_mat d L) hA (onesVec (Fin d ⊕ Fin d))
    fun _ ↦ one_pos).symm.subset (mem_iUnion.mpr ⟨h1 d, hcomp⟩)
  refine ⟨(W, α), hcomp, mem_twoLayerRegSolSet_iff.mpr ⟨mem_zeroLossSet_iff.mp hzl, ?_⟩⟩
  rw [maxRegNorm_apply]
  exact (max_le ((matMaxNorm_le_iff zero_le_one).mpr fun _ j ↦ by dsimp [W]; split_ifs <;> norm_num)
    ((vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by norm_num [α])).trans (hmin ▸ hlo)

/-- For `2 ≤ d`, `1 < L < √d`, `R_op_1 d L ≤ 1 / lam_Muon < R_op_2 d L`, and
`R_max_1 d L ≤ 1 / lam_AdamW < R_max_2 d L`, the width-2 `opRegNorm` and `maxRegNorm` regularized
sets for `(stackNeg (A_mat d L), 1_{2d})` are nonempty, lie in distinct swapped component pairs,
are intra-connected in `zeroLossSet` up to `swapNeurons`, and suffer squared-loss barrier `≥ 1 / 2`
along every continuous cross-optimizer path. -/
theorem appxt1_finiteWidth_construction {d : ℕ} {L lam_Muon lam_AdamW : ℝ}
    (hd : 2 ≤ d) (hL1 : 1 < L) (hL2 : L < Real.sqrt d)
    (hμ_lo : R_op_1 d L ≤ 1 / lam_Muon) (hμ_hi : 1 / lam_Muon < R_op_2 d L)
    (hα_lo : R_max_1 d L ≤ 1 / lam_AdamW) (hα_hi : 1 / lam_AdamW < R_max_2 d L) :
    let A := A_mat d L
    let X := stackNeg A
    let y := onesVec (Fin d ⊕ Fin d)
    twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon ⊆
      compSet A y (h2 d) ∪ compSet A y (fun i ↦ !(h2 d i)) ∧
    (twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon).Nonempty ∧
    twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW ⊆
      compSet A y (h1 d) ∪ compSet A y (fun i ↦ !(h1 d i)) ∧
    (twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW).Nonempty ∧
    (∀ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
      ∀ b ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
        JoinedIn (zeroLossSet X y 2) a b ∨ JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
    (∀ a ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
      ∀ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
        JoinedIn (zeroLossSet X y 2) a b ∨ JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
    (∀ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
      ∀ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
        ¬ JoinedIn (zeroLossSet X y 2) a b ∧
          ¬ JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
    (∀ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
      ∀ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
        ∀ γ : Path a b, ∃ τ : unitInterval,
          1 / 2 ≤ twoLayerSqLoss (twoLayerReLU X (γ τ).1 (γ τ).2) y) := by
  intro A X y
  have : NeZero d := ⟨by omega⟩; have hA := isUnit_det_A_mat d L hd (by linarith)
  have hmins := prop5_computation_minimizers hd hL1 hL2
  have hcc := appxp2_connectedComponentChar A hA y fun _ ↦ one_pos
  have hμ_sub : twoLayerRegSolSet X y opRegNorm lam_Muon ⊆
      compSet A y (h2 d) ∪ compSet A y (fun i ↦ !(h2 d i)) :=
    comp_subset_of_regSol hA (fun _ ↦ one_pos) opRegNorm_nonneg fun σ h1 h2 ↦
      hμ_hi.trans_le (runner_le_of_lt _ _ (hmins.2.2.2.2.2.2.2 ▸ hmins.2.2.2.2.2.2.1 σ h1 h2))
  have hα_sub : twoLayerRegSolSet X y maxRegNorm lam_AdamW ⊆
      compSet A y (h1 d) ∪ compSet A y (fun i ↦ !(h1 d i)) :=
    comp_subset_of_regSol hA (fun _ ↦ one_pos) maxRegNorm_nonneg fun σ h1 h2 ↦
      hα_hi.trans_le (runner_le_of_lt _ _ (hmins.2.2.2.1 ▸ hmins.2.2.1 σ h1 h2))
  obtain ⟨pμ, _, hpμ⟩ := nonempty_opRegSol hd hL1 hμ_lo hmins.2.2.2.2.2.2.2
  obtain ⟨pα, _, hpα⟩ := nonempty_maxRegSol hd hL1 hα_lo hmins.2.2.2.1
  have h_intra : ∀ (σ : Fin d → Bool) (a b : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)),
      a ∈ compSet A y σ ∪ compSet A y (fun i ↦ !σ i) →
      b ∈ compSet A y σ ∪ compSet A y (fun i ↦ !σ i) →
      JoinedIn (zeroLossSet X y 2) a b ∨ JoinedIn (zeroLossSet X y 2) a (swapNeurons b) := by
    intro σ a b ha hb
    have hj : ∀ τ {x z : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)}, x ∈ compSet A y τ →
        z ∈ compSet A y τ → JoinedIn (zeroLossSet X y 2) x z := fun τ x z hx hz ↦
      ((hcc.2.2.1 τ).1.joinedIn x hx z hz).mono
        (fun _ hp ↦ hcc.1.symm.subset (mem_iUnion.mpr ⟨τ, hp⟩))
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (hj σ ha hb)
    · have hsb := swapNeurons_mem_compSet hb
      rw [show (fun i ↦ !(!(σ i))) = σ from funext fun i ↦ Bool.not_not _] at hsb
      exact Or.inr (hj σ ha hsb)
    · exact Or.inr (hj (fun i ↦ !σ i) ha (swapNeurons_mem_compSet hb))
    · exact Or.inl (hj (fun i ↦ !σ i) ha hb)
  refine ⟨hμ_sub, ⟨pμ, hpμ⟩, hα_sub, ⟨pα, hpα⟩,
    fun a ha b hb ↦ h_intra (h2 d) a b (hμ_sub ha) (hμ_sub hb),
    fun a ha b hb ↦ h_intra (h1 d) a b (hα_sub ha) (hα_sub hb), ?_, ?_⟩
  · intro a ha b hb
    have hne21 : ∀ σ₁ σ₂ : Fin d → Bool, (σ₁ = h2 d ∨ σ₁ = fun i ↦ !(h2 d i)) →
        (σ₂ = h1 d ∨ σ₂ = fun i ↦ !(h1 d i)) → σ₁ ≠ σ₂ := fun σ₁ σ₂ h1c h2c heq ↦ by
      subst heq; rcases h1c with rfl | rfl <;> rcases h2c with h | h <;>
        [have := congrFun h ⟨1, by omega⟩; have := congrFun h ⟨0, by omega⟩;
          have := congrFun h ⟨0, by omega⟩; have := congrFun h ⟨1, by omega⟩] <;>
        simp [h2_apply, h1_apply] at this
    have hnot : ∀ c ∈ compSet A y (h1 d) ∪ compSet A y (fun i ↦ !(h1 d i)),
        ¬ JoinedIn (zeroLossSet X y 2) a c := fun c hc hj ↦ by
      have hc_cc : c ∈ connectedComponentIn (zeroLossSet X y 2) a := by
        rwa [connectedComponentIn_zeroLossSet_eq_pathComponentIn]
      rcases hμ_sub ha with ha1 | ha1 <;> rcases hc with hc1 | hc1 <;>
        rw [← (hcc.2.2.1 _).2 a ha1] at hc_cc <;>
        exact Set.disjoint_left.mp (hcc.2.1 (hne21 _ _ (by tauto) (by tauto))) hc_cc hc1
    have hbs : swapNeurons b ∈ compSet A y (h1 d) ∪ compSet A y (fun i ↦ !(h1 d i)) := by
      rcases hα_sub hb with hb1 | hb2
      · exact Or.inr (swapNeurons_mem_compSet hb1)
      · have hsw := swapNeurons_mem_compSet hb2
        rw [show (fun i ↦ !(!(h1 d i))) = h1 d from funext fun i ↦ Bool.not_not _] at hsw
        exact Or.inl hsw
    exact ⟨hnot b (hα_sub hb), hnot (swapNeurons b) hbs⟩
  · intro a ha b hb γ; let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
    let phi : ℝ → ℝ := fun t ↦
      (A *ᵥ weightCol (γ.extend t).1 0) i₀ * (A *ᵥ weightCol (γ.extend t).1 0) i₁
    have hsign : ∀ {p : Matrix (Fin d) (Fin 2) ℝ × (Fin 2 → ℝ)} {σ : Fin d → Bool},
        p ∈ compSet A y σ → (A *ᵥ weightCol p.1 0) i₀ * (A *ᵥ weightCol p.1 0) i₁ =
          (p.2 0)⁻¹ ^ 2 * (signedVec σ i₀ * signedVec σ i₁) := fun {p σ} hp ↦ by
      have hc : ∀ i, (A *ᵥ weightCol p.1 0) i = (p.2 0)⁻¹ * signedVec σ i := fun i ↦ by
        rw [(mem_compSet_iff.mp hp).2.2.1, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec, signedTarget_onesVec]; rfl
      rw [hc i₀, hc i₁]; ring
    have hphi0 : phi 0 < 0 := by
      rw [show phi 0 = (A *ᵥ weightCol a.1 0) i₀ * (A *ᵥ weightCol a.1 0) i₁ by simp [phi]]
      rcases hμ_sub ha with h | h <;> rw [hsign h] <;> exact mul_neg_of_pos_of_neg
        (sq_pos_of_pos (inv_pos.mpr (mem_compSet_iff.mp h).1)) (by simp [i₀, i₁])
    have hphi1 : 0 < phi 1 := by
      rw [show phi 1 = (A *ᵥ weightCol b.1 0) i₀ * (A *ᵥ weightCol b.1 0) i₁ by simp [phi]]
      rcases hα_sub hb with h | h <;> rw [hsign h] <;> exact mul_pos
        (sq_pos_of_pos (inv_pos.mpr (mem_compSet_iff.mp h).1)) (by simp [i₀, i₁])
    have hcont : Continuous phi := by
      have hγ := continuous_fst.comp γ.continuous_extend
      have hc : ∀ i, Continuous fun t ↦ (A *ᵥ weightCol (γ.extend t).1 0) i := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, weightCol_apply]; fun_prop
      exact (hc i₀).mul (hc i₁)
    obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨hphi0.le, hphi1.le⟩
    refine ⟨⟨t, ht⟩, ?_⟩; rw [(Path.extend_apply γ ht).symm]
    set W := (γ.extend t).1; set α := (γ.extend t).2
    have hkill : ∀ i : Fin d, (A *ᵥ weightCol W 0) i = 0 →
        1 / 2 ≤ twoLayerSqLoss (twoLayerReLU X W α) y := fun i hi0 ↦ by
      have hzero : ∃ k : Fin d ⊕ Fin d, twoLayerReLU X W α k = 0 := by
        rcases le_or_gt 0 ((A *ᵥ weightCol W 1) i) with hi1 | hi1
        · exact ⟨Sum.inr i, by
            rw [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, stackNeg_mulVec_inr,
              stackNeg_mulVec_inr, hi0, neg_zero, relu_zero, zero_mul, zero_add,
              relu_of_nonpos (neg_nonpos.mpr hi1), zero_mul]⟩
        · exact ⟨Sum.inl i, by
            rw [twoLayerReLU_eq_sum_col, Fin.sum_univ_two, stackNeg_mulVec_inl,
              stackNeg_mulVec_inl, hi0, relu_zero, zero_mul, zero_add, relu_of_nonpos hi1.le,
              zero_mul]⟩
      obtain ⟨k, hk⟩ := hzero; rw [twoLayerSqLoss_def]
      have hle := Finset.single_le_sum (f := fun x : Fin d ⊕ Fin d ↦
        (twoLayerReLU X W α x - y x) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      rw [hk] at hle; dsimp only [y] at hle; rw [onesVec_apply] at hle; linarith
    rcases mul_eq_zero.mp hpt with h00 | h01 <;> [exact hkill i₀ h00; exact hkill i₁ h01]

/-- Existence of a finite-width (`m = 2`) dataset `(X, y)` and regularization parameters
`0 < lam_Muon, lam_AdamW` whose `opRegNorm` and `maxRegNorm` regularized solution sets are nonempty,
intra-connected in `zeroLossSet` up to `swapNeurons`, and disconnected from each other with
squared-loss barrier `≥ 1 / 2` along every continuous path. -/
theorem t1_finiteWidth_construction :
    ∃ (d : ℕ) (X : Matrix (Fin d ⊕ Fin d) (Fin d) ℝ) (y : Fin d ⊕ Fin d → ℝ)
      (lam_Muon lam_AdamW : ℝ), 0 < lam_Muon ∧ 0 < lam_AdamW ∧
      (twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon).Nonempty ∧
      (twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW).Nonempty ∧
      (∀ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
        ∀ b ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
          JoinedIn (zeroLossSet X y 2) a b ∨
            JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
      (∀ a ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
        ∀ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
          JoinedIn (zeroLossSet X y 2) a b ∨
            JoinedIn (zeroLossSet X y 2) a (swapNeurons b)) ∧
      (∀ a ∈ twoLayerRegSolSet X y (opRegNorm (m := 2)) lam_Muon,
        ∀ b ∈ twoLayerRegSolSet X y (maxRegNorm (m := 2)) lam_AdamW,
          ¬ JoinedIn (zeroLossSet X y 2) a b ∧ ¬ JoinedIn (zeroLossSet X y 2) a (swapNeurons b) ∧
            ∀ γ : Path a b, ∃ τ : unitInterval,
              1 / 2 ≤ twoLayerSqLoss (twoLayerReLU X (γ τ).1 (γ τ).2) y) := by
  have hasymp := prop5_computation_asymptotic (d := 16) (by decide)
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only at hasymp; rw [h16, hsqrt16, show (4 : ℝ) / 2 = 2 by norm_num] at hasymp
  have hμ_lo : R_op_1 16 2 ≤ 1 / (1 / 2 : ℝ) := by
    rw [hasymp.2.2.1, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hμ_hi : 1 / (1 / 2 : ℝ) < R_op_2 16 2 := by
    rw [hasymp.2.2.2, show ((2 : ℝ) - (2 - 1) / ((16 : ℝ) - 1)) ^ 2 + 4 - 3 / ((16 : ℝ) - 1) =
      1696 / 225 by norm_num, show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [mul_pow, show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((1696 / 225 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hα_hi : 1 / (1 : ℝ) < R_max_2 16 2 := by
    rw [hasymp.2.1, show (1 : ℝ) / 1 = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmain := appxt1_finiteWidth_construction (d := 16) (L := 2) (lam_Muon := 1 / 2)
    (lam_AdamW := 1) (by decide) (by norm_num) (by rw [h16, hsqrt16]; norm_num) hμ_lo hμ_hi
    (by rw [hasymp.1]; norm_num) hα_hi
  exact ⟨16, stackNeg (A_mat 16 2), onesVec (Fin 16 ⊕ Fin 16), 1 / 2, 1, by norm_num, by norm_num,
    hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1, fun a ha b hb ↦
      ⟨(hmain.2.2.2.2.2.2.1 a ha b hb).1, (hmain.2.2.2.2.2.2.1 a ha b hb).2,
        hmain.2.2.2.2.2.2.2 a ha b hb⟩⟩

end Papers.arxiv_2605_09991
