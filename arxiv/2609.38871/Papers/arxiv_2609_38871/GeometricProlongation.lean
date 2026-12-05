module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu and Xiang Zhong,
   "A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity",
   arXiv:2609.38871 (nearly-2g-arxiv.tex), https://arxiv.org/abs/2609.38871.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_38871.VertexPatches

/-!
# Cell-Centered Piecewise-Linear Geometric Prolongation (`arXiv:2609.38871`)

Formalization of the one-dimensional and tensor-product `d`-dimensional cell-centered
piecewise-linear coarse prolongation `P_U`, its constant reproduction and full column rank, its
non-preservation of the discrete incompressible kernel `Z_h`, the grid-line decomposition of the
primary-subface jump norm, and the discrete jump-energy stability of `P_U` from Shubin Fu and
Xiang Zhong, *A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible
Elasticity* (`arXiv:2609.38871`, `nearly-2g-arxiv.tex`).

## Main declarations

* **1D piecewise-linear cell-centered prolongation**: `prolongWeight1D`, `prolongWeight1D_def`,
  `prolongWeight1D_nonneg`, `sum_prolongWeight1D_eq_one`, `prolongWeight1D_support_adj`,
  `prolongCell1D`, `prolongCell1D_apply`, `prolongCell1D_single`, `prolongCell1D_const`,
  `prolongCell1D_injective`, and `prolongCell1D_step_sq_sum_le`.
* **Tensor-product `d`-dimensional prolongation `P_U` & kernel counterexample**:
  `coarseScalarProlong`, `coarseScalarProlong_apply`, `coarseScalarProlong_const`,
  `coarseScalarProlong_injective`, `coarseDispProlong`, `coarseDispProlong_apply`,
  `coarseDispProlong_injective`, `finrank_range_coarseDispProlong`, `coarseDispProlongMat`,
  `coarseDispProlongMat_def`, `coarseDispProlongMat_apply`, `coarseDispProlongMat_mulVec_apply`,
  `coarseDispProlongMat_mulVec_injective`, `vortexCoarse2D`, and
  `coarseDispProlong_not_kernel_preserving`.
* **Grid-line jump-norm decomposition & prolongation jump stability**:
  `cellOnLine`, `cellOnLine_def`, `cellOnLine_same`, `cellOnLine_ne`, `lineSq`, `lineSq_def`,
  `lineSq_nonneg`, `jumpSqNorm_eq_sum_lineSq`, `coarseScalarProlong_lineSq_sum_le`, and
  `coarseDispProlong_jumpSqNorm_le`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 3.2 (`\label{eq:Pu}`, lines 724–747):
  `prolongWeight1D`, `prolongCell1D`, `prolongCell1D_injective`, `coarseScalarProlong`,
  `coarseScalarProlong_injective`, `coarseDispProlong`, `coarseDispProlong_injective`,
  `finrank_range_coarseDispProlong`, `coarseDispProlongMat`, `vortexCoarse2D`, and
  `coarseDispProlong_not_kernel_preserving`.
* Section 4.3 (`\label{lem:shear-decomposition}`,
  lines 1622–1655): `cellOnLine`, `lineSq`, `jumpSqNorm_eq_sum_lineSq`,
  `coarseScalarProlong_lineSq_sum_le`, and `coarseDispProlong_jumpSqNorm_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_38871

/-! ### 1. One-Dimensional Cell-Centered Piecewise-Linear Prolongation -/

section OneDimProlongation

/-- One-dimensional piecewise-linear cell-centered prolongation basis weight `w_{I,i}` on a
coarse grid of `nH` cells and nested fine grid of `nH * m` cells. -/
noncomputable def prolongWeight1D (nH m : ℕ) (I : Fin nH) (i : Fin (nH * m)) : ℝ :=
  let p := 2 * i.val + 1
  if p ≤ m then if I.val = 0 then 1 else 0
  else if (2 * nH - 1) * m ≤ p then if I.val = nH - 1 then 1 else 0
  else
    let I₀ := (p - m) / (2 * m)
    let θ := ((p - (2 * I₀ + 1) * m : ℕ) : ℝ) / (2 * (m : ℝ))
    if I.val = I₀ then 1 - θ else if I.val = I₀ + 1 then θ else 0

/-- Definitional expansion of `prolongWeight1D`. -/
theorem prolongWeight1D_def (nH m : ℕ) (I : Fin nH) (i : Fin (nH * m)) :
    prolongWeight1D nH m I i =
      let p := 2 * i.val + 1
      if p ≤ m then if I.val = 0 then 1 else 0
      else if (2 * nH - 1) * m ≤ p then if I.val = nH - 1 then 1 else 0
      else
        let I₀ := (p - m) / (2 * m)
        let θ := ((p - (2 * I₀ + 1) * m : ℕ) : ℝ) / (2 * (m : ℝ))
        if I.val = I₀ then 1 - θ else if I.val = I₀ + 1 then θ else 0 := rfl

private lemma interior_weight_bounds {nH m p : ℕ} (hm : 1 ≤ m)
    (h1 : ¬ p ≤ m) (h2 : ¬ (2 * nH - 1) * m ≤ p) :
    let I₀ := (p - m) / (2 * m)
    I₀ + 1 < nH ∧ (2 * I₀ + 1) * m ≤ p ∧ p - (2 * I₀ + 1) * m < 2 * m := by
  dsimp only; have hm0 : 0 < 2 * m := by omega
  have : (2 * nH - 1) * m = 2 * (nH * m) - m := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
  have : (nH - 1) * (2 * m) = 2 * (nH * m) - 2 * m := by rw [Nat.sub_mul, one_mul]; ring_nf
  set I₀ := (p - m) / (2 * m)
  have hI0_nn : 0 ≤ I₀ := Nat.zero_le _
  have hlt1 : I₀ < nH - 1 := (Nat.div_lt_iff_lt_mul hm0).mpr (by omega)
  have hdiv : I₀ * (2 * m) ≤ p - m := Nat.div_mul_le_self (p - m) (2 * m)
  have hlt2 : p - m < I₀ * (2 * m) + 2 * m := Nat.lt_div_mul_add hm0 (a := p - m)
  have : (2 * I₀ + 1) * m = I₀ * (2 * m) + m := by ring
  exact ⟨by omega, by omega, by omega⟩

/-- Nonnegativity of the 1D piecewise-linear prolongation basis weights. -/
theorem prolongWeight1D_nonneg (nH m : ℕ) (I : Fin nH) (i : Fin (nH * m)) :
    0 ≤ prolongWeight1D nH m I i := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (Fin.pos i)
  rw [prolongWeight1D_def]; dsimp only
  split_ifs with h1 _ h2 _
  · exact zero_le_one
  · exact le_rfl
  · exact zero_le_one
  · exact le_rfl
  · have hb := interior_weight_bounds hm h1 h2; dsimp only at hb
    rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast hb.2.2.le
  · positivity
  · exact le_rfl

/-- Partition-of-unity property `∑ I, prolongWeight1D nH m I i = 1` for `1 ≤ nH` and `1 ≤ m`. -/
theorem sum_prolongWeight1D_eq_one {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (i : Fin (nH * m)) :
    ∑ I : Fin nH, prolongWeight1D nH m I i = 1 := by
  simp only [prolongWeight1D_def]; split_ifs with h1 h2
  · rw [Finset.sum_eq_single ⟨0, hnH⟩]
    · simp
    · intro I _ hI; simp [show I.val ≠ 0 from fun h ↦ hI (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨nH - 1, by omega⟩]
    · simp
    · intro I _ hI; simp [show I.val ≠ nH - 1 from fun h ↦ hI (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hb := interior_weight_bounds hm h1 h2; dsimp only at hb
    set I₀ := (2 * i.val + 1 - m) / (2 * m)
    let j₀ : Fin nH := ⟨I₀, by omega⟩; let j₁ : Fin nH := ⟨I₀ + 1, hb.1⟩
    have hjne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩),
      Finset.sum_eq_zero fun I hI ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hI
        simp [show I.val ≠ I₀ from fun h ↦ hI.2.1 (Fin.ext h),
          show I.val ≠ I₀ + 1 from fun h ↦ hI.1 (Fin.ext h)], add_zero]
    simp only [j₀, j₁, show I₀ + 1 ≠ I₀ by omega, ↓reduceIte]; ring

/-- Local stencil support: `prolongWeight1D nH m I i ≠ 0` implies `I` is within `±1` of `i / m`. -/
theorem prolongWeight1D_support_adj {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    {I : Fin nH} {i : Fin (nH * m)} (hw : prolongWeight1D nH m I i ≠ 0) :
    ((i.val / m : ℕ) : ℤ) - 1 ≤ (I.val : ℤ) ∧ (I.val : ℤ) ≤ (i.val / m : ℕ) + 1 := by
  have hdiv_le := Nat.div_mul_le_self i.val m; have hlt_div := Nat.lt_div_mul_add hm (a := i.val)
  rw [prolongWeight1D_def] at hw; dsimp only at hw
  by_cases h1 : 2 * i.val + 1 ≤ m
  · simp only [h1, ↓reduceIte] at hw
    have : I.val = 0 := by by_contra h; simp [h] at hw
    have : i.val / m = 0 := Nat.div_eq_of_lt (by omega); omega
  · by_cases h2 : (2 * nH - 1) * m ≤ 2 * i.val + 1
    · simp only [h1, h2, ↓reduceIte] at hw
      have : I.val = nH - 1 := by by_contra h; simp [h] at hw
      have : (2 * nH - 1) * m = 2 * (nH * m) - m := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
      have : (nH - 1) * m = nH * m - m := by rw [Nat.sub_mul, one_mul]
      have : nH - 1 ≤ i.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
      have : i.val / m < nH := (Nat.div_lt_iff_lt_mul hm).mpr i.isLt; omega
    · simp only [h1, h2, ↓reduceIte] at hw
      have hb := interior_weight_bounds hm h1 h2; dsimp only at hb
      set I₀ := (2 * i.val + 1 - m) / (2 * m)
      have hIc : I.val = I₀ ∨ I.val = I₀ + 1 := by
        by_contra h; push Not at h; simp [h.1, h.2] at hw
      have : (2 * I₀ + 1) * m = 2 * (I₀ * m) + m := by ring
      have : 2 * i.val + 1 < 2 * (I₀ * m) + 3 * m := by omega
      have : I₀ ≤ i.val / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
      have : i.val / m ≤ I₀ + 1 := by nlinarith
      rcases hIc with hI | hI <;> omega

/-- One-dimensional cell-centered piecewise-linear prolongation linear map. -/
noncomputable def prolongCell1D (nH m : ℕ) : (Fin nH → ℝ) →ₗ[ℝ] (Fin (nH * m) → ℝ) where
  toFun u i := ∑ I : Fin nH, prolongWeight1D nH m I i * u I
  map_add' _ _ := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise evaluation formula for `prolongCell1D`. -/
@[simp, grind =]
theorem prolongCell1D_apply (nH m : ℕ) (u : Fin nH → ℝ) (i : Fin (nH * m)) :
    prolongCell1D nH m u i = ∑ I : Fin nH, prolongWeight1D nH m I i * u I := rfl

/-- Action of `prolongCell1D` on a canonical basis vector `Pi.single I 1`. -/
theorem prolongCell1D_single (nH m : ℕ) (I : Fin nH) (i : Fin (nH * m)) :
    prolongCell1D nH m (Pi.single I 1) i = prolongWeight1D nH m I i := by
  rw [prolongCell1D_apply, Finset.sum_eq_single I (fun I' _ hI' ↦ by simp [hI'.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

/-- Reproduction of constant vectors by `prolongCell1D` when `1 ≤ nH` and `1 ≤ m`. -/
theorem prolongCell1D_const {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (c : ℝ) :
    prolongCell1D nH m (fun _ ↦ c) = fun _ ↦ c := by
  ext i; rw [prolongCell1D_apply, ← Finset.sum_mul, sum_prolongWeight1D_eq_one hnH hm i, one_mul]

private lemma prolongCell1D_left_boundary {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (u : Fin nH → ℝ) : prolongCell1D nH m u ⟨0, by nlinarith⟩ = u ⟨0, hnH⟩ := by
  rw [prolongCell1D_apply, Finset.sum_eq_single ⟨0, hnH⟩
    (fun I _ hI ↦ by simp [prolongWeight1D_def, hm, show I.val ≠ 0 from fun h ↦ hI (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [prolongWeight1D_def, hm]

/-- Full column rank (injectivity) of `prolongCell1D` for `1 ≤ nH` and `1 ≤ m`. -/
theorem prolongCell1D_injective {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) :
    Function.Injective (prolongCell1D nH m) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
  by_cases hm1 : m = 1
  · subst hm1; ext ⟨k, hk⟩
    have h0 := congrFun hu ⟨k, by omega⟩; rw [Pi.zero_apply, prolongCell1D_apply] at h0
    rw [Finset.sum_eq_single ⟨k, hk⟩] at h0
    · rw [prolongWeight1D_def] at h0; dsimp only at h0
      have hq : (2 * k + 1 - 1) / (2 * 1) = k := by omega
      split_ifs at h0 <;> first | omega | simpa using h0
    · intro I _ hI; have hne : I.val ≠ k := fun h ↦ hI (Fin.ext h)
      have hq : (2 * k + 1 - 1) / (2 * 1) = k := by omega
      rw [prolongWeight1D_def]; dsimp only; split_ifs <;> first | omega | simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hval : ∀ k : ℕ, (hk : k < nH) → u ⟨k, hk⟩ = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro _; simpa [prolongCell1D_left_boundary hnH hm] using congrFun hu ⟨0, by nlinarith⟩
      | succ k ih =>
        intro hk1; let idx : ℕ := k * m + (m + 1) / 2
        have : (k + 2) * m ≤ nH * m := Nat.mul_le_mul_right m hk1
        have : (k + 2) * m = k * m + 2 * m := by ring
        have : (2 * nH - 1) * m = 2 * (nH * m) - m := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
        have hidx_lt : idx < nH * m := by dsimp [idx]; omega
        have hi := congrFun hu ⟨idx, hidx_lt⟩; simp only [Pi.zero_apply, prolongCell1D_apply] at hi
        have hnot1 : ¬ 2 * idx + 1 ≤ m := by dsimp [idx]; omega
        have hnot2 : ¬ (2 * nH - 1) * m ≤ 2 * idx + 1 := by dsimp [idx]; omega
        have : (k + 1) * (2 * m) = 2 * (k * m) + 2 * m := by ring
        have : k * (2 * m) = 2 * (k * m) := by ring
        have hI0 : (2 * idx + 1 - m) / (2 * m) = k := by
          apply Nat.div_eq_of_lt_le <;> (dsimp [idx]; omega)
        have hθ_pos : 0 < ((2 * idx + 1 - (2 * k + 1) * m : ℕ) : ℝ) / (2 * (m : ℝ)) := by
          have : (2 * k + 1) * m = 2 * (k * m) + m := by ring
          exact div_pos (by exact_mod_cast (show 0 < 2 * idx + 1 - (2 * k + 1) * m by
            dsimp [idx]; omega)) (by positivity)
        let j₀ : Fin nH := ⟨k, by omega⟩; let j₁ : Fin nH := ⟨k + 1, hk1⟩
        have hjne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ j₁⟩),
          Finset.sum_eq_zero fun I hI ↦ by
            rw [Finset.mem_erase, Finset.mem_erase] at hI
            simp [prolongWeight1D_def, hnot1, hnot2, hI0,
              show I.val ≠ k from fun h ↦ hI.2.1 (Fin.ext h),
              show I.val ≠ k + 1 from fun h ↦ hI.1 (Fin.ext h)], add_zero] at hi
        simp only [prolongWeight1D_def, hnot1, hnot2, ↓reduceIte, hI0, j₀, j₁,
          show k + 1 ≠ k by omega, ih (by omega), mul_zero, zero_add, mul_eq_zero] at hi
        exact hi.resolve_left hθ_pos.ne'
    ext ⟨k, hk⟩; exact hval k hk

private noncomputable def clampCoord1D (m I p : ℕ) : ℝ :=
  max 0 (min 1 (((p : ℝ) - ((2 * I + 1) * m : ℕ)) / (2 * (m : ℝ))))

private lemma clampCoord1D_eq_zero {m I p : ℕ} (hm : 1 ≤ m) (h : p ≤ (2 * I + 1) * m) :
    clampCoord1D m I p = 0 := by
  have hx : ((p : ℝ) - ((2 * I + 1) * m : ℕ)) / (2 * (m : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity)
  rw [clampCoord1D, min_eq_right (hx.trans zero_le_one), max_eq_left hx]

private lemma clampCoord1D_eq_one {m I p : ℕ} (hm : 1 ≤ m) (h : (2 * I + 1) * m + 2 * m ≤ p) :
    clampCoord1D m I p = 1 := by
  have hx : 1 ≤ ((p : ℝ) - ((2 * I + 1) * m : ℕ)) / (2 * (m : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcast : (((2 * I + 1) * m + 2 * m : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    push_cast at hcast ⊢; linarith
  rw [clampCoord1D, min_eq_left hx, max_eq_right zero_le_one]

private lemma clampCoord1D_unit_step {m I p : ℕ} (hm : 1 ≤ m) :
    0 ≤ clampCoord1D m I (p + 1) - clampCoord1D m I p ∧
      clampCoord1D m I (p + 1) - clampCoord1D m I p ≤ 1 / (2 * (m : ℝ)) := by
  let a := ((p : ℝ) - ((2 * I + 1) * m : ℕ)) / (2 * (m : ℝ))
  let b := (((p + 1 : ℕ) : ℝ) - ((2 * I + 1) * m : ℕ)) / (2 * (m : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hba : b - a = 1 / (2 * (m : ℝ)) := by dsimp [a, b]; push_cast; field_simp; ring
  have hab : a ≤ b := by linarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) by positivity]
  refine ⟨sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 hab)), ?_⟩
  change max 0 (min 1 b) - max 0 (min 1 a) ≤ 1 / (2 * (m : ℝ))
  have hmin : min 1 b - min 1 a ≤ b - a := by
    rcases le_total b 1 with hb | hb <;> rcases le_total a 1 with ha | ha <;>
      simp only [min_eq_right, min_eq_left, hb, ha] <;> linarith
  rcases le_total (min 1 b) 0 with hb | hb <;> rcases le_total (min 1 a) 0 with ha | ha <;>
    simp only [max_eq_left, max_eq_right, hb, ha] <;> linarith [min_le_right 1 a]

private lemma tailSum_prolongWeight1D_eq_clampCoord1D {nH m I : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (hI : I < nH - 1) (i : Fin (nH * m)) :
    ∑ J ∈ Finset.univ.filter (fun J : Fin nH ↦ I < J.val), prolongWeight1D nH m J i =
      clampCoord1D m I (2 * i.val + 1) := by
  have : m ≤ (2 * I + 1) * m := Nat.le_mul_of_pos_left m (by omega)
  have : (2 * I + 3) * m ≤ (2 * nH - 1) * m := Nat.mul_le_mul_right m (by omega)
  have : (2 * I + 3) * m = (2 * I + 1) * m + 2 * m := by ring
  by_cases h1 : 2 * i.val + 1 ≤ m
  · rw [clampCoord1D_eq_zero hm (by omega)]
    exact Finset.sum_eq_zero fun J hJ ↦ by
      have := (Finset.mem_filter.mp hJ).2; simp [prolongWeight1D_def, h1, show J.val ≠ 0 by omega]
  · by_cases h2 : (2 * nH - 1) * m ≤ 2 * i.val + 1
    · let jend : Fin nH := ⟨nH - 1, by omega⟩
      rw [clampCoord1D_eq_one hm (by omega)]
      exact (Finset.sum_eq_single jend (fun J _ hJne ↦ by
          simp [prolongWeight1D_def, h1, h2, show J.val ≠ nH - 1 from fun h ↦ hJne (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ jend, hI⟩) h)).trans
        (by simp [prolongWeight1D_def, h1, h2, jend])
    · have hb := interior_weight_bounds hm h1 h2; dsimp only at hb
      set I₀ := (2 * i.val + 1 - m) / (2 * m)
      have : (2 * I₀ + 3) * m = (2 * I₀ + 1) * m + 2 * m := by ring
      have hz_other : ∀ J : Fin nH, J.val ≠ I₀ → J.val ≠ I₀ + 1 → prolongWeight1D nH m J i = 0 :=
        fun J h0 h1' ↦ by
          rw [prolongWeight1D_def]; dsimp only
          change (if 2 * i.val + 1 ≤ m then _ else if (2 * nH - 1) * m ≤ 2 * i.val + 1 then _
            else if J.val = I₀ then _ else if J.val = I₀ + 1 then _ else 0) = 0
          simp [h1, h2, h0, h1']
      rcases lt_trichotomy I I₀ with hI_lt | hI_eq | hI_gt
      · have : (2 * I + 3) * m ≤ (2 * I₀ + 1) * m := Nat.mul_le_mul_right m (by omega)
        rw [clampCoord1D_eq_one hm (by omega)]
        have hall := sum_prolongWeight1D_eq_one hnH hm i
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Fin nH ↦ I < J.val)] at hall
        have hz0 : ∑ J ∈ Finset.univ.filter (fun J : Fin nH ↦ ¬ I < J.val),
            prolongWeight1D nH m J i = 0 := Finset.sum_eq_zero fun J hJ ↦
          hz_other J (by have := Nat.not_lt.mp (Finset.mem_filter.mp hJ).2; omega)
            (by have := Nat.not_lt.mp (Finset.mem_filter.mp hJ).2; omega)
        linarith
      · subst hI_eq
        have hcast : ((2 * i.val + 1 - (2 * I₀ + 1) * m : ℕ) : ℝ) =
            ((2 * i.val + 1 : ℕ) : ℝ) - ((2 * I₀ + 1) * m : ℕ) := Nat.cast_sub hb.2.1
        have h0 : 0 ≤ (((2 * i.val + 1 : ℕ) : ℝ) - ((2 * I₀ + 1) * m : ℕ)) / (2 * (m : ℝ)) := by
          rw [← hcast]; positivity
        have hle1 : (((2 * i.val + 1 : ℕ) : ℝ) - ((2 * I₀ + 1) * m : ℕ)) / (2 * (m : ℝ)) ≤ 1 := by
          rw [← hcast, div_le_one (by positivity)]; exact_mod_cast hb.2.2.le
        let j₁ : Fin nH := ⟨I₀ + 1, hb.1⟩
        rw [clampCoord1D, min_eq_right hle1, max_eq_right h0, ← hcast, Finset.sum_eq_single j₁]
        · rw [prolongWeight1D_def]; dsimp only
          change (if 2 * i.val + 1 ≤ m then _ else if (2 * nH - 1) * m ≤ 2 * i.val + 1 then _
            else if j₁.val = I₀ then _ else if j₁.val = I₀ + 1 then _ else 0) = _
          simp [h1, h2, j₁]; rfl
        · exact fun J hJ hJne ↦
            hz_other J (Nat.ne_of_gt (Finset.mem_filter.mp hJ).2) fun h ↦ hJne (Fin.ext h)
        · exact fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, Nat.lt_succ_self I₀⟩) h
      · have : (2 * I₀ + 3) * m ≤ (2 * I + 1) * m := Nat.mul_le_mul_right m (by omega)
        rw [clampCoord1D_eq_zero hm (by omega)]
        exact Finset.sum_eq_zero fun J hJ ↦ by
          have := (Finset.mem_filter.mp hJ).2; exact hz_other J (by omega) (by omega)

private lemma prolongCell1D_eq_add_sum_clampCoord1D {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (u : Fin nH → ℝ) (i : Fin (nH * m)) :
    prolongCell1D nH m u i = u ⟨0, hnH⟩ + ∑ I : Fin (nH - 1),
      clampCoord1D m I.val (2 * i.val + 1) * (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) := by
  have hterm : ∀ I : Fin (nH - 1),
      clampCoord1D m I.val (2 * i.val + 1) * (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) =
      ∑ J : Fin nH, (if I.val < J.val then
        prolongWeight1D nH m J i * (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) else 0) :=
    fun I ↦ by rw [← tailSum_prolongWeight1D_eq_clampCoord1D hnH hm I.isLt i, Finset.sum_mul,
      Finset.sum_filter]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner : ∀ J : Fin nH, ∑ I : Fin (nH - 1), (if I.val < J.val then
      prolongWeight1D nH m J i * (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) else 0) =
      prolongWeight1D nH m J i * (u J - u ⟨0, hnH⟩) := fun J ↦ by
    have h0nH : 0 < nH := hnH
    rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
    let g : ℕ → ℝ := fun k ↦ if hk : k < nH then u ⟨k, hk⟩ else 0
    have hbij : ∑ I ∈ (Finset.univ.filter (fun I : Fin (nH - 1) ↦ I.val < J.val)).attach,
        (u ⟨I.1.val + 1, by have := (Finset.mem_filter.mp I.2).2; omega⟩ -
          u ⟨I.1.val, by have := (Finset.mem_filter.mp I.2).2; omega⟩) =
        ∑ k ∈ Finset.range J.val, (g (k + 1) - g k) :=
      Finset.sum_bij (fun I _ ↦ I.1.val)
        (fun I _ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp I.2).2)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
        (fun k hk ↦ ⟨⟨⟨k, by have := Finset.mem_range.mp hk; have := J.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩⟩,
          Finset.mem_univ _, rfl⟩)
        fun I _ ↦ by
          have := (Finset.mem_filter.mp I.2).2; have := J.isLt
          simp [g, show I.1.val + 1 < nH by omega, show I.1.val < nH by omega]
    rw [← Finset.sum_attach (Finset.univ.filter _), hbij, Finset.sum_range_sub g J.val]
    simp [g, J.isLt, h0nH]
  simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_prolongWeight1D_eq_one hnH hm i, one_mul, prolongCell1D_apply]; ring

/-- Discrete `H^1` seminorm stability of 1D piecewise-linear cell-centered prolongation: the sum
of squared adjacent fine-cell differences is bounded by `(1 / m)` times the sum of squared
adjacent coarse-cell differences. -/
theorem prolongCell1D_step_sq_sum_le {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (u : Fin nH → ℝ) :
    ∑ i : Fin (nH * m - 1),
        (prolongCell1D nH m u ⟨i.val + 1, by omega⟩ - prolongCell1D nH m u ⟨i.val, by omega⟩) ^ 2 ≤
      (1 / (m : ℝ)) * ∑ I : Fin (nH - 1),
        (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) ^ 2 := by
  let S : Fin (nH * m - 1) → Fin (nH - 1) → ℝ := fun i I ↦
    clampCoord1D m I.val (2 * (i.val + 1) + 1) - clampCoord1D m I.val (2 * i.val + 1)
  let du : Fin (nH - 1) → ℝ := fun I ↦ u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩
  have hunit : ∀ p : ℕ, ∑ I : Fin (nH - 1),
      (clampCoord1D m I.val (p + 1) - clampCoord1D m I.val p) ≤ 1 / (2 * (m : ℝ)) := fun p ↦ by
    by_cases hex : ∃ I₀ : Fin (nH - 1), clampCoord1D m I₀.val (p + 1) - clampCoord1D m I₀.val p ≠ 0
    · rcases hex with ⟨I₀, hI₀⟩
      have hact : ∀ I : Fin (nH - 1),
          clampCoord1D m I.val (p + 1) - clampCoord1D m I.val p ≠ 0 →
          (2 * I.val + 1) * m ≤ p ∧ p < (2 * I.val + 3) * m := fun I hne ↦ by
        have : (2 * I.val + 3) * m = (2 * I.val + 1) * m + 2 * m := by ring
        refine ⟨by by_contra hlt; push Not at hlt; rw [clampCoord1D_eq_zero hm hlt,
          clampCoord1D_eq_zero hm (by omega), sub_self] at hne; exact hne rfl,
          by by_contra hge; push Not at hge; rw [clampCoord1D_eq_one hm (by omega),
          clampCoord1D_eq_one hm (by omega), sub_self] at hne; exact hne rfl⟩
      have h₀ := hact I₀ hI₀; rw [Finset.sum_eq_single I₀]
      · exact (clampCoord1D_unit_step hm).2
      · intro I _ hIne; by_contra hne0; have hI := hact I hne0
        rcases Nat.lt_or_gt_of_ne (show I.val ≠ I₀.val from fun h ↦ hIne (Fin.ext h)) with h | h
        · have : (2 * I.val + 3) * m ≤ (2 * I₀.val + 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
        · have : (2 * I₀.val + 3) * m ≤ (2 * I.val + 1) * m := Nat.mul_le_mul_right m (by omega)
          omega
      · exact fun h ↦ absurd (Finset.mem_univ I₀) h
    · push Not at hex; rw [Finset.sum_eq_zero fun I _ ↦ hex I]; positivity
  have hS_split : ∀ i I, S i I =
      (clampCoord1D m I.val (2 * i.val + 3) - clampCoord1D m I.val (2 * i.val + 2)) +
      (clampCoord1D m I.val (2 * i.val + 2) - clampCoord1D m I.val (2 * i.val + 1)) := fun i I ↦ by
    dsimp [S]; rw [show 2 * (i.val + 1) + 1 = 2 * i.val + 3 by omega]; ring
  have hS_nn : ∀ i I, 0 ≤ S i I := fun i I ↦ by
    rw [hS_split]; exact add_nonneg (clampCoord1D_unit_step hm).1 (clampCoord1D_unit_step hm).1
  have hS_row : ∀ i : Fin (nH * m - 1), ∑ I : Fin (nH - 1), S i I ≤ 1 / (m : ℝ) := fun i ↦ by
    simp_rw [hS_split, Finset.sum_add_distrib]
    linarith [hunit (2 * i.val + 2), hunit (2 * i.val + 1),
      show (1 : ℝ) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) by ring]
  have hS_col : ∀ I : Fin (nH - 1), ∑ i : Fin (nH * m - 1), S i I = 1 := fun I ↦ by
    let f : ℕ → ℝ := fun k ↦ clampCoord1D m I.val (2 * k + 1)
    change ∑ i : Fin (nH * m - 1), (f (i.val + 1) - f i.val) = 1
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) (nH * m - 1), Finset.sum_range_sub]
    have : 1 ≤ nH * m := Nat.mul_pos hnH hm; have := I.isLt
    have : (2 * I.val + 3) * m = (2 * I.val + 1) * m + 2 * m := by ring
    have : (2 * I.val + 3) * m ≤ (2 * nH - 1) * m := Nat.mul_le_mul_right m (by omega)
    have : (2 * nH - 1) * m = 2 * (nH * m) - m := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
    have : m ≤ (2 * I.val + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    dsimp [f]; rw [clampCoord1D_eq_one hm (by omega), clampCoord1D_eq_zero hm (by omega), sub_zero]
  have hpt : ∀ i : Fin (nH * m - 1),
      (prolongCell1D nH m u ⟨i.val + 1, by omega⟩ -
        prolongCell1D nH m u ⟨i.val, by omega⟩) ^ 2 ≤
      (1 / (m : ℝ)) * ∑ I : Fin (nH - 1), S i I * du I ^ 2 := fun i ↦ by
    have hdiff : prolongCell1D nH m u ⟨i.val + 1, by omega⟩ -
        prolongCell1D nH m u ⟨i.val, by omega⟩ =
        ∑ I : Fin (nH - 1), Real.sqrt (S i I) * (Real.sqrt (S i I) * du I) := by
      rw [prolongCell1D_eq_add_sum_clampCoord1D hnH hm,
        prolongCell1D_eq_add_sum_clampCoord1D hnH hm, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun I _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hS_nn i I), ← sub_mul]
    rw [hdiff]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (nH - 1)))
      (fun I ↦ Real.sqrt (S i I)) (fun I ↦ Real.sqrt (S i I) * du I)
    simp only [Real.sq_sqrt (hS_nn i _), mul_pow] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hS_row i)
      (Finset.sum_nonneg fun I _ ↦ mul_nonneg (hS_nn i I) (sq_nonneg _)))
  calc ∑ i : Fin (nH * m - 1),
        (prolongCell1D nH m u ⟨i.val + 1, by omega⟩ - prolongCell1D nH m u ⟨i.val, by omega⟩) ^ 2
      ≤ ∑ i : Fin (nH * m - 1), (1 / (m : ℝ)) * ∑ I : Fin (nH - 1), S i I * du I ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (1 / (m : ℝ)) * ∑ I : Fin (nH - 1), (∑ i : Fin (nH * m - 1), S i I) * du I ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun I _ ↦ (Finset.sum_mul _ _ _).symm
    _ = (1 / (m : ℝ)) * ∑ I : Fin (nH - 1), du I ^ 2 := by simp_rw [hS_col, one_mul]

private lemma prolongCell1D_right_boundary {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (u : Fin nH → ℝ) :
    prolongCell1D nH m u ⟨nH * m - 1, Nat.sub_lt (Nat.mul_pos hnH hm) Nat.one_pos⟩ =
      u ⟨nH - 1, Nat.sub_lt hnH Nat.one_pos⟩ := by
  rw [prolongCell1D_eq_add_sum_clampCoord1D hnH hm]
  have hones : ∀ I : Fin (nH - 1), clampCoord1D m I.val (2 * (nH * m - 1) + 1) = 1 := fun I ↦ by
    apply clampCoord1D_eq_one hm
    have : 1 ≤ nH * m := Nat.mul_pos hnH hm; have := I.isLt
    have : (2 * I.val + 1) * m + 2 * m = (2 * I.val + 3) * m := by ring
    have : (2 * I.val + 3) * m ≤ (2 * nH - 1) * m := Nat.mul_le_mul_right m (by omega)
    have : (2 * nH - 1) * m = 2 * (nH * m) - m := by rw [Nat.sub_mul, one_mul, Nat.mul_assoc]
    omega
  simp_rw [hones, one_mul]
  let g : ℕ → ℝ := fun k ↦ if hk : k < nH then u ⟨k, hk⟩ else 0
  have htel : ∑ I : Fin (nH - 1), (u ⟨I.val + 1, by omega⟩ - u ⟨I.val, by omega⟩) =
      ∑ k ∈ Finset.range (nH - 1), (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) (nH - 1)]
    exact Finset.sum_congr rfl fun I _ ↦ by
      simp [g, show I.val + 1 < nH by omega, show I.val < nH by omega]
  rw [htel, Finset.sum_range_sub g (nH - 1)]
  simp [g, show nH - 1 < nH by omega, show 0 < nH by omega]

private lemma sum_prolongWeight1D_fine_le {nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (I : Fin nH) :
    ∑ i : Fin (nH * m), prolongWeight1D nH m I i ≤ 3 * (m : ℝ) := by
  let S := Finset.univ.filter (fun i : Fin (nH * m) ↦ prolongWeight1D nH m I i ≠ 0)
  have hsum_eq :
      ∑ i : Fin (nH * m), prolongWeight1D nH m I i = ∑ i ∈ S, prolongWeight1D nH m I i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (nH * m) ↦ prolongWeight1D nH m I i ≠ 0),
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2, add_zero]
  have hw_le1 : ∀ i : Fin (nH * m), prolongWeight1D nH m I i ≤ 1 := fun i ↦ by
    rw [← sum_prolongWeight1D_eq_one hnH hm i]
    exact Finset.single_le_sum (fun J _ ↦ prolongWeight1D_nonneg nH m J i) (Finset.mem_univ I)
  have hbound : ∀ i ∈ S, I.val * m ≤ i.val + m ∧ i.val + m - I.val * m < 3 * m := fun i hi ↦ by
    have ha := prolongWeight1D_support_adj hnH hm (Finset.mem_filter.mp hi).2
    have := Nat.div_mul_le_self i.val m; have := Nat.lt_div_mul_add hm (a := i.val)
    have : (i.val / m : ℕ) * m ≤ (I.val + 1) * m := Nat.mul_le_mul_right m (by omega)
    have : I.val * m ≤ (i.val / m + 1) * m := Nat.mul_le_mul_right m (by omega)
    have : (I.val + 1) * m = I.val * m + m := by ring
    have : (i.val / m + 1) * m = i.val / m * m + m := by ring
    omega
  have hcard : S.card ≤ 3 * m := by
    let enc : Fin (nH * m) → Fin (3 * m) := fun i ↦
      ⟨(i.val + m - I.val * m) % (3 * m), Nat.mod_lt _ (by omega)⟩
    have hinj : Set.InjOn enc (S : Set (Fin (nH * m))) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have hb₁ := hbound i₁ hi₁; have hb₂ := hbound i₂ hi₂
      have hval := congrArg Fin.val heq; dsimp only [enc] at hval
      rw [Nat.mod_eq_of_lt hb₁.2, Nat.mod_eq_of_lt hb₂.2] at hval; exact Fin.ext (by omega)
    simpa using Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [hsum_eq]
  calc ∑ i ∈ S, prolongWeight1D nH m I i ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw_le1 i
    _ = (S.card : ℝ) := by simp
    _ ≤ 3 * (m : ℝ) := by exact_mod_cast hcard

end OneDimProlongation

/-! ### 2. Tensor-Product `d`-Dimensional Prolongation `P_U` and Kernel Counterexample -/

section TensorProlongation

/-- Tensor-product scalar cell-centered prolongation mapping coarse scalar fields on `Cell d nH`
to fine scalar fields on `Cell d (nH * m)`. -/
noncomputable def coarseScalarProlong (d nH m : ℕ) :
    (Cell d nH → ℝ) →ₗ[ℝ] (Cell d (nH * m) → ℝ) where
  toFun u c := ∑ C : Cell d nH, (∏ j : Fin d, prolongWeight1D nH m (C j) (c j)) * u C
  map_add' _ _ := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext c; simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise evaluation formula for `coarseScalarProlong`. -/
@[simp, grind =]
theorem coarseScalarProlong_apply (d nH m : ℕ) (u : Cell d nH → ℝ) (c : Cell d (nH * m)) :
    coarseScalarProlong d nH m u c =
      ∑ C : Cell d nH, (∏ j : Fin d, prolongWeight1D nH m (C j) (c j)) * u C := rfl

/-- Constant reproduction of `coarseScalarProlong` for `1 ≤ nH` and `1 ≤ m`. -/
theorem coarseScalarProlong_const {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (r : ℝ) :
    coarseScalarProlong d nH m (fun _ ↦ r) = fun _ ↦ r := by
  ext c; rw [coarseScalarProlong_apply, ← Finset.sum_mul,
    ← Fintype.prod_sum (fun j I ↦ prolongWeight1D nH m I (c j)),
    Finset.prod_eq_one fun j _ ↦ sum_prolongWeight1D_eq_one hnH hm (c j), one_mul]

/-- Full column rank (injectivity) of `coarseScalarProlong` for `1 ≤ nH` and `1 ≤ m`. -/
theorem coarseScalarProlong_injective {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) :
    Function.Injective (coarseScalarProlong d nH m) := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (prolongCell1D nH m)
    (LinearMap.ker_eq_bot.mpr (prolongCell1D_injective hnH hm))
  have hkron : ∀ I J : Fin nH,
      ∑ i : Fin (nH * m), L (Pi.single i 1) I * prolongWeight1D nH m J i =
        if I = J then 1 else 0 := fun I J ↦ by
    have hid : L (prolongCell1D nH m (Pi.single J 1)) I = (Pi.single J (1 : ℝ) : Fin nH → ℝ) I :=
      congrFun (LinearMap.congr_fun hL (Pi.single J 1)) I
    have hexp : prolongCell1D nH m (Pi.single J 1) =
        ∑ i : Fin (nH * m), prolongWeight1D nH m J i • Pi.single i (1 : ℝ) := by
      ext k; simp only [prolongCell1D_single, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact ((Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)).symm
    rw [hexp, map_sum, Finset.sum_apply] at hid
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.single_apply, eq_comm] using hid
  intro u₁ u₂ hu; ext C
  have hrec : ∀ u : Cell d nH → ℝ,
      ∑ c : Cell d (nH * m), (∏ j : Fin d, L (Pi.single (c j) 1) (C j)) *
        coarseScalarProlong d nH m u c = u C := fun u ↦ by
    simp only [coarseScalarProlong_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ C' : Cell d nH,
        ∑ c : Cell d (nH * m), (∏ j : Fin d, L (Pi.single (c j) 1) (C j)) *
          ((∏ j : Fin d, prolongWeight1D nH m (C' j) (c j)) * u C') =
        (∏ j : Fin d, if C j = C' j then (1 : ℝ) else 0) * u C' := fun C' ↦ by
      simp_rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul,
        ← Fintype.prod_sum (fun j i ↦ L (Pi.single i 1) (C j) * prolongWeight1D nH m (C' j) i),
        hkron]
    simp_rw [hterm]
    refine (Finset.sum_eq_single C (fun C' _ hne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ C) h)).trans (by simp)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.symm
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj),
      zero_mul]
  rw [← hrec u₁, ← hrec u₂, hu]

/-- Componentwise `d`-dimensional cell-centered piecewise-linear coarse displacement prolongation
`P_U : DispSpace d nH →ₗ[ℝ] DispSpace d (nH * m)`. -/
noncomputable def coarseDispProlong (d nH m : ℕ) :
    DispSpace d nH →ₗ[ℝ] DispSpace d (nH * m) where
  toFun u c j := coarseScalarProlong d nH m (fun C ↦ u C j) c
  map_add' _ _ := by ext c j; exact congrFun ((coarseScalarProlong d nH m).map_add _ _) c
  map_smul' r _ := by ext c j; exact congrFun ((coarseScalarProlong d nH m).map_smul r _) c

/-- Pointwise evaluation formula for `coarseDispProlong`. -/
@[simp, grind =]
theorem coarseDispProlong_apply (d nH m : ℕ) (u : DispSpace d nH) (c : Cell d (nH * m))
    (j : Fin d) :
    coarseDispProlong d nH m u c j = coarseScalarProlong d nH m (fun C ↦ u C j) c := rfl

/-- Injectivity (full column rank) of `coarseDispProlong` for `1 ≤ nH` and `1 ≤ m`. -/
theorem coarseDispProlong_injective {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) :
    Function.Injective (coarseDispProlong d nH m) := fun _ _ hu ↦ by
  ext C j; exact congrFun (coarseScalarProlong_injective hnH hm
    (funext fun c ↦ congrFun (congrFun hu c) j)) C

/-- Dimension formula `dim(range P_U) = d * nH ^ d` for the coarse geometric prolongation space. -/
theorem finrank_range_coarseDispProlong {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) :
    Module.finrank ℝ (LinearMap.range (coarseDispProlong d nH m)) = d * nH ^ d := by
  rw [LinearMap.finrank_range_of_inj (coarseDispProlong_injective hnH hm)]
  have e : DispSpace d nH ≃ₗ[ℝ] (Cell d nH × Fin d → ℝ) :=
    { toFun := Function.uncurry, invFun := Function.curry,
      left_inv := Function.curry_uncurry, right_inv := Function.uncurry_curry,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Matrix representation of `coarseDispProlong` in the canonical basis of cell-component pairs. -/
noncomputable def coarseDispProlongMat (d nH m : ℕ) :
    Matrix (Cell d (nH * m) × Fin d) (Cell d nH × Fin d) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then ∏ k : Fin d, prolongWeight1D nH m (q.1 k) (p.1 k) else 0

/-- Definitional expansion of `coarseDispProlongMat`. -/
theorem coarseDispProlongMat_def (d nH m : ℕ) :
    coarseDispProlongMat d nH m = Matrix.of fun p q ↦
      if p.2 = q.2 then ∏ k : Fin d, prolongWeight1D nH m (q.1 k) (p.1 k) else 0 := rfl

/-- Entry formula for `coarseDispProlongMat`. -/
@[simp, grind =]
theorem coarseDispProlongMat_apply (d nH m : ℕ) (p : Cell d (nH * m) × Fin d)
    (q : Cell d nH × Fin d) :
    coarseDispProlongMat d nH m p q =
      if p.2 = q.2 then ∏ k : Fin d, prolongWeight1D nH m (q.1 k) (p.1 k) else 0 := rfl

/-- Action of `coarseDispProlongMat.mulVec` agrees with `coarseDispProlong`. -/
@[simp]
theorem coarseDispProlongMat_mulVec_apply (d nH m : ℕ) (w : Cell d nH × Fin d → ℝ)
    (p : Cell d (nH * m) × Fin d) :
    (coarseDispProlongMat d nH m *ᵥ w) p =
      coarseDispProlong d nH m (Function.curry w) p.1 p.2 := by
  simp only [Matrix.mulVec, dotProduct, coarseDispProlongMat_apply, Fintype.sum_prod_type,
    coarseDispProlong_apply, coarseScalarProlong_apply, Function.curry_apply]
  exact Finset.sum_congr rfl fun C _ ↦ (Finset.sum_eq_single p.2
    (fun j _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd (Finset.mem_univ p.2) h)).trans (by simp)

/-- Full column rank of `coarseDispProlongMat.mulVec` for `1 ≤ nH` and `1 ≤ m`. -/
theorem coarseDispProlongMat_mulVec_injective {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) :
    Function.Injective (coarseDispProlongMat d nH m).mulVec := fun w₁ w₂ hw ↦ by
  have hcur := coarseDispProlong_injective hnH hm
    (show coarseDispProlong d nH m (Function.curry w₁) =
        coarseDispProlong d nH m (Function.curry w₂) by ext c j; simpa using congrFun hw (c, j))
  ext ⟨C, j⟩; exact congrFun (congrFun hcur C) j

/-- Explicit `2 × 2` coarse discrete-divergence-free vortex displacement field on `(0, 1)^2`. -/
def vortexCoarse2D : DispSpace 2 2 := fun C j ↦
  match (C 0).val, (C 1).val, j.val with
  | 0, 0, 0 => 1  | 0, 0, 1 => -1
  | 1, 0, 0 => 1  | 1, 0, 1 => 1
  | 0, 1, 0 => -1 | 0, 1, 1 => -1
  | _, _, 0 => -1 | _, _, _ => 1

private lemma sum_cell2D {n : ℕ} (f : Cell 2 n → ℝ) :
    ∑ c : Cell 2 n, f c = ∑ c0 : Fin n, ∑ c1 : Fin n, f (fun j ↦ if j.val = 0 then c0 else c1) := by
  let e : Cell 2 n ≃ Fin n × Fin n :=
    { toFun := fun c ↦ (c 0, c 1), invFun := fun p j ↦ if j.val = 0 then p.1 else p.2,
      left_inv := fun c ↦ funext fun j ↦ by fin_cases j <;> rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun c ↦ congrArg f (e.symm_apply_apply c).symm),
    Fintype.sum_prod_type]; rfl

/-- The geometric coarse prolongation `P_U` does not preserve the discrete volumetric kernel:
there exists a coarse kernel field `zH ∈ ker D_H` whose prolongation leaves `ker D_h`. -/
theorem coarseDispProlong_not_kernel_preserving {h : ℝ} (hh : 0 < h) :
    ∃ zH : DispSpace 2 2,
      discreteDiv (2 * h) zH = 0 ∧ discreteDiv h (coarseDispProlong 2 2 2 zH) ≠ 0 := by
  refine ⟨vortexCoarse2D, ?_, ?_⟩
  · ext a; rw [discreteDiv_def, Pi.zero_apply]
    have hunw : unweightedDiv vortexCoarse2D a = 0 := by
      rw [unweightedDiv_def, incidentCells_def, Finset.sum_filter, sum_cell2D]
      generalize h0 : a 0 = a0; generalize h1 : a 1 = a1
      fin_cases a0 <;> fin_cases a1 <;>
        simp [Fin.sum_univ_two, Fin.forall_fin_two, incident_iff, sideSign_def, vortexCoarse2D,
          h0, h1]
    rw [hunw, mul_zero]
  · intro hzero
    let aFine : Vertex 2 (2 * 2) := fun j ↦ if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have ha := congrFun hzero aFine; rw [Pi.zero_apply, discreteDiv_def] at ha
    have hunw0 : unweightedDiv (coarseDispProlong 2 2 2 vortexCoarse2D) aFine = 0 :=
      (mul_eq_zero.mp ha).resolve_left (divWeight_pos (by omega) hh aFine).ne'
    have hunw_val : unweightedDiv (coarseDispProlong 2 2 2 vortexCoarse2D) aFine = 3 / 2 := by
      rw [unweightedDiv_def, incidentCells_def, Finset.sum_filter, sum_cell2D (n := 4)]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.forall_fin_two, incident_iff, aFine,
        sideSign_def, coarseDispProlong_apply, coarseScalarProlong_apply, sum_cell2D,
        Fin.prod_univ_two, prolongWeight1D_def, vortexCoarse2D]; norm_num
    linarith

end TensorProlongation

/-! ### 3. Grid-Line Jump Decomposition and Prolongation Jump Stability -/

section GridLineJump

/-- Grid-line embedding mapping a 1D coordinate `p : Fin n` along axis `k` with transverse
coordinates `q` to `Cell d n`. -/
def cellOnLine {d n : ℕ} (k : Fin d) (q : { l : Fin d // l ≠ k } → Fin n) (p : Fin n) :
    Cell d n := fun l ↦ if hl : l = k then p else q ⟨l, hl⟩

/-- Definitional expansion of `cellOnLine`. -/
theorem cellOnLine_def {d n : ℕ} (k : Fin d) (q : { l : Fin d // l ≠ k } → Fin n) (p : Fin n)
    (l : Fin d) :
    cellOnLine k q p l = if hl : l = k then p else q ⟨l, hl⟩ := rfl

/-- Evaluation of `cellOnLine` along its primary axis `k`. -/
@[simp, grind =]
theorem cellOnLine_same {d n : ℕ} (k : Fin d) (q : { l : Fin d // l ≠ k } → Fin n) (p : Fin n) :
    cellOnLine k q p k = p := by simp [cellOnLine]

/-- Evaluation of `cellOnLine` along any transverse axis `l ≠ k`. -/
@[simp, grind =]
theorem cellOnLine_ne {d n : ℕ} (k : Fin d) (q : { l : Fin d // l ≠ k } → Fin n) (p : Fin n)
    {l : Fin d} (hl : l ≠ k) :
    cellOnLine k q p l = q ⟨l, hl⟩ := by simp [cellOnLine, hl]

/-- One-dimensional discrete jump-and-boundary squared energy of a scalar cell field `u` along the
grid line indexed by axis `k` and transverse coordinates `q`. -/
noncomputable def lineSq {d n : ℕ} (hn : 1 ≤ n) (u : Cell d n → ℝ) (k : Fin d)
    (q : { l : Fin d // l ≠ k } → Fin n) : ℝ :=
  u (cellOnLine k q ⟨0, hn⟩) ^ 2 + u (cellOnLine k q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 +
  ∑ s : Fin (n - 1),
    (u (cellOnLine k q ⟨s.val + 1, by omega⟩) - u (cellOnLine k q ⟨s.val, by omega⟩)) ^ 2

/-- Definitional expansion of `lineSq`. -/
theorem lineSq_def {d n : ℕ} (hn : 1 ≤ n) (u : Cell d n → ℝ) (k : Fin d)
    (q : { l : Fin d // l ≠ k } → Fin n) :
    lineSq hn u k q =
      u (cellOnLine k q ⟨0, hn⟩) ^ 2 + u (cellOnLine k q ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ^ 2 +
      ∑ s : Fin (n - 1),
        (u (cellOnLine k q ⟨s.val + 1, by omega⟩) - u (cellOnLine k q ⟨s.val, by omega⟩)) ^ 2 :=
  rfl

/-- Nonnegativity of `lineSq`. -/
theorem lineSq_nonneg {d n : ℕ} (hn : 1 ≤ n) (u : Cell d n → ℝ) (k : Fin d)
    (q : { l : Fin d // l ≠ k } → Fin n) : 0 ≤ lineSq hn u k q :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma plusCell_eq_line {d n : ℕ} (k : Fin d) (p : Fin (n + 1)) (hp : p.val < n)
    (t : { l : Fin d // l ≠ k } → Fin (2 * n)) :
    PrimarySubface.plusCell ⟨k, p, t⟩ hp =
      cellOnLine k (fun l ↦ ⟨(t l).val / 2, by have := (t l).isLt; omega⟩) ⟨p.val, hp⟩ := rfl

private lemma minusCell_eq_line {d n : ℕ} (k : Fin d) (p : Fin (n + 1)) (hm : 0 < p.val)
    (t : { l : Fin d // l ≠ k } → Fin (2 * n)) :
    PrimarySubface.minusCell ⟨k, p, t⟩ hm =
      cellOnLine k (fun l ↦ ⟨(t l).val / 2, by have := (t l).isLt; omega⟩)
        ⟨p.val - 1, by have := p.isLt; omega⟩ := rfl

/-- Exact decomposition of the primary-subface jump norm squared into one-dimensional grid-line
squared jump energies across all components, coordinate directions, and transverse grid lines. -/
theorem jumpSqNorm_eq_sum_lineSq {d n : ℕ} (hn : 1 ≤ n) (h : ℝ) (v : DispSpace d n) :
    jumpSqNorm h v = h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1) *
      ∑ j : Fin d, ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin n,
        lineSq hn (fun c ↦ v c j) k q := by
  have heq_sub : ∀ (k : Fin d) (p : Fin (n + 1)) (t : { l : Fin d // l ≠ k } → Fin (2 * n))
      (j : Fin d), subfaceJump v ⟨k, p, t⟩ j =
        subfaceJump v ⟨k, p, fun l ↦ ⟨2 * ((t l).val / 2), by have := (t l).isLt; omega⟩⟩ j := by
    intro k p t j
    rw [subfaceJump_def, subfaceJump_def]
    by_cases hp : p.val < n <;> by_cases hm : 0 < p.val <;>
      simp [hp, hm, plusCell_eq_line, minusCell_eq_line]
  let bitEquiv (k : Fin d) :
      (({ l : Fin d // l ≠ k } → Fin n) × ({ l : Fin d // l ≠ k } → Bool)) ≃
        ({ l : Fin d // l ≠ k } → Fin (2 * n)) :=
    { toFun := fun qb l ↦ ⟨2 * (qb.1 l).val + (qb.2 l).toNat, by
        have := (qb.1 l).isLt; cases qb.2 l <;> dsimp <;> omega⟩
      invFun := fun t ↦ (fun l ↦ ⟨(t l).val / 2, by have := (t l).isLt; omega⟩,
        fun l ↦ decide ((t l).val % 2 = 1))
      left_inv := fun qb ↦ by
        ext l
        · dsimp only; cases qb.2 l <;> dsimp <;> omega
        · change decide ((2 * (qb.1 l).val + (qb.2 l).toNat) % 2 = 1) = qb.2 l
          cases qb.2 l <;> simp
      right_inv := fun t ↦ funext fun l ↦ Fin.ext (by
        dsimp only; by_cases hb : (t l).val % 2 = 1 <;> simp [hb] <;> omega) }
  have hcard_bool : ∀ k : Fin d,
      (Fintype.card ({ l : Fin d // l ≠ k } → Bool) : ℝ) = (2 : ℝ) ^ (d - 1) := fun k ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]; push_cast; rfl
  rw [jumpSqNorm_def, Fintype.sum_equiv (PrimarySubface.sigmaEquiv d n) _
    (fun x ↦ h⁻¹ * subfaceArea (d := d) h * ∑ j : Fin d, (subfaceJump v ⟨x.1, x.2.1, x.2.2⟩ j) ^ 2)
    (fun ⟨_, _, _⟩ ↦ rfl)]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, ← Finset.mul_sum]
  rw [mul_assoc (h⁻¹ * subfaceArea (d := d) h) ((2 : ℝ) ^ (d - 1))]; congr 1
  rw [Finset.mul_sum]
  have hswap1 : (∑ x : Fin d, ∑ y : Fin (n + 1), ∑ t : { j : Fin d // j ≠ x } → Fin (2 * n),
      ∑ j : Fin d, (subfaceJump v ⟨x, y, t⟩ j) ^ 2) =
      ∑ j : Fin d, ∑ x : Fin d, ∑ y : Fin (n + 1), ∑ t : { l : Fin d // l ≠ x } → Fin (2 * n),
        (subfaceJump v ⟨x, y, t⟩ j) ^ 2 := by
    have hs1 : ∀ x : Fin d,
        (∑ y : Fin (n + 1), ∑ t : { l : Fin d // l ≠ x } → Fin (2 * n),
          ∑ j : Fin d, (subfaceJump v ⟨x, y, t⟩ j) ^ 2) =
        ∑ j : Fin d, ∑ y : Fin (n + 1), ∑ t : { l : Fin d // l ≠ x } → Fin (2 * n),
          (subfaceJump v ⟨x, y, t⟩ j) ^ 2 := fun x ↦ by
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin d)))]
    simp_rw [hs1]; exact Finset.sum_comm
  rw [hswap1]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htrans : ∀ p : Fin (n + 1),
      ∑ t : { l : Fin d // l ≠ k } → Fin (2 * n), (subfaceJump v ⟨k, p, t⟩ j) ^ 2 =
      (2 : ℝ) ^ (d - 1) * ∑ q : { l : Fin d // l ≠ k } → Fin n,
        (subfaceJump v ⟨k, p, fun l ↦ ⟨2 * (q l).val, by have := (q l).isLt; omega⟩⟩ j) ^ 2 := by
    intro p
    rw [← Fintype.sum_equiv (bitEquiv k)
      (fun qb ↦ (subfaceJump v ⟨k, p, fun l ↦ ⟨2 * (qb.1 l).val, by have := (qb.1 l).isLt; omega⟩⟩
        j) ^ 2)
      (fun t ↦ (subfaceJump v ⟨k, p, t⟩ j) ^ 2) (fun qb ↦ by
        rw [heq_sub k p (bitEquiv k qb) j]
        have harg : (fun l : { l : Fin d // l ≠ k } ↦
            (⟨2 * ((bitEquiv k qb l).val / 2), by have := (bitEquiv k qb l).isLt; omega⟩ :
              Fin (2 * n))) = fun l ↦ ⟨2 * (qb.1 l).val, by have := (qb.1 l).isLt; omega⟩ :=
          funext fun l ↦ Fin.ext (by
            change 2 * ((2 * (qb.1 l).val + (qb.2 l).toNat) / 2) = 2 * (qb.1 l).val
            cases qb.2 l <;> dsimp <;> omega)
        rw [harg]),
      Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      change ∑ _y : { l : Fin d // l ≠ k } → Bool,
          (subfaceJump v ⟨k, p, fun l ↦ ⟨2 * (q l).val, by have := (q l).isLt; omega⟩⟩ j) ^ 2 = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool k]
  simp_rw [htrans]; rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let eOf (p : Fin (n + 1)) : PrimarySubface d n :=
    ⟨k, p, fun l ↦ ⟨2 * (q l).val, by have := (q l).isLt; omega⟩⟩
  rcases n with _ | n'; · omega
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : subfaceJump v (eOf 0) j ^ 2 = v (cellOnLine k q ⟨0, hn⟩) j ^ 2 := by
    simp [subfaceJump_def, eOf, plusCell_eq_line]
  have hlast : subfaceJump v (eOf (Fin.succ (Fin.last n'))) j ^ 2 =
      v (cellOnLine k q ⟨n', Nat.lt_succ_self n'⟩) j ^ 2 := by
    have hpos : 0 < (eOf (Fin.succ (Fin.last n'))).slab.val := by simp [eOf]
    have hsub : subfaceJump v (eOf (Fin.succ (Fin.last n'))) =
        0 - v ((eOf (Fin.succ (Fin.last n'))).minusCell hpos) := by simp [subfaceJump_def, eOf]
    rw [hsub, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_sq, minusCell_eq_line]; simp
  have hint : ∑ s : Fin n', subfaceJump v (eOf s.castSucc.succ) j ^ 2 =
      ∑ s : Fin n', (v (cellOnLine k q ⟨s.val + 1, by omega⟩) j -
        v (cellOnLine k q ⟨s.val, by omega⟩) j) ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ by
      have hp : (eOf s.castSucc.succ).slab.val < n' + 1 := by simp [eOf, s.isLt]
      have hm : 0 < (eOf s.castSucc.succ).slab.val := by simp [eOf]
      have hsub : subfaceJump v (eOf s.castSucc.succ) =
          v ((eOf s.castSucc.succ).plusCell hp) - v ((eOf s.castSucc.succ).minusCell hm) := by
        simp [subfaceJump_def, hp, hm]
      rw [hsub, Pi.sub_apply, plusCell_eq_line, minusCell_eq_line]; simp
  rw [h0, hlast, hint, lineSq_def, ← add_assoc, add_right_comm]; rfl

private lemma convex_sq_sum {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (f : ι → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  have heq : ∑ i, w i * f i = ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * f i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  rw [heq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * f i)
  simpa only [Real.sq_sqrt (hw _), mul_pow, hsum, one_mul] using hcs

/-- Grid-line squared jump stability of `coarseScalarProlong` along axis `k`. -/
theorem coarseScalarProlong_lineSq_sum_le {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (U : Cell d nH → ℝ) (k : Fin d) :
    ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
        lineSq (Nat.mul_pos hnH hm) (coarseScalarProlong d nH m U) k q ≤
      (3 * (m : ℝ)) ^ (d - 1) *
        ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH U k Q := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  let W (Q : { l : Fin d // l ≠ k } → Fin nH) (q : { l : Fin d // l ≠ k } → Fin (nH * m)) : ℝ :=
    ∏ l : { l : Fin d // l ≠ k }, prolongWeight1D nH m (Q l) (q l)
  have hW_nn : ∀ Q q, 0 ≤ W Q q := fun Q q ↦
    Finset.prod_nonneg fun l _ ↦ prolongWeight1D_nonneg nH m (Q l) (q l)
  have hW_sum : ∀ q, ∑ Q : { l : Fin d // l ≠ k } → Fin nH, W Q q = 1 := fun q ↦ by
    rw [← Fintype.prod_sum (fun l I ↦ prolongWeight1D nH m I (q l))]
    exact Finset.prod_eq_one fun l _ ↦ sum_prolongWeight1D_eq_one hnH hm (q l)
  have hfact : ∀ q p, coarseScalarProlong d nH m U (cellOnLine k q p) =
      ∑ Q : { l : Fin d // l ≠ k } → Fin nH,
        W Q q * prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) p := fun q p ↦ by
    let eC : (({ l : Fin d // l ≠ k } → Fin nH) × Fin nH) ≃ Cell d nH :=
      { toFun := fun QI ↦ cellOnLine k QI.1 QI.2
        invFun := fun C ↦ (fun l ↦ C l.1, C k)
        left_inv := fun _ ↦ Prod.ext (funext fun l ↦ by simp [l.2]) (by simp)
        right_inv := fun C ↦ funext fun l ↦ by by_cases hl : l = k <;> simp [hl] }
    rw [coarseScalarProlong_apply, ← Fintype.sum_equiv eC _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [prolongCell1D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hprod : ∏ j : Fin d, prolongWeight1D nH m (cellOnLine k Q I j) (cellOnLine k q p j) =
        prolongWeight1D nH m I p * W Q q := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      · simp
      · refine Finset.prod_bij
          (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : { l : Fin d // l ≠ k }))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun l _ ↦ ⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩, rfl⟩)
          fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    dsimp only [eC, Equiv.coe_fn_mk]; rw [hprod]; ring
  have hq_le : ∀ q, lineSq hfine (coarseScalarProlong d nH m U) k q ≤
      ∑ Q : { l : Fin d // l ≠ k } → Fin nH, W Q q * lineSq hnH U k Q := fun q ↦ by
    rw [lineSq_def]
    have h0 := convex_sq_sum (fun Q ↦ hW_nn Q q) (hW_sum q)
      (fun Q ↦ prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) ⟨0, hfine⟩)
    have hl := convex_sq_sum (fun Q ↦ hW_nn Q q) (hW_sum q)
      (fun Q ↦ prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I))
        ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩)
    have hs : ∀ s : Fin (nH * m - 1),
        (coarseScalarProlong d nH m U (cellOnLine k q ⟨s.val + 1, by omega⟩) -
          coarseScalarProlong d nH m U (cellOnLine k q ⟨s.val, by omega⟩)) ^ 2 ≤
        ∑ Q : { l : Fin d // l ≠ k } → Fin nH, W Q q *
          (prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) ⟨s.val + 1, by omega⟩ -
            prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) ⟨s.val, by omega⟩) ^ 2 := fun s ↦ by
      rw [hfact, hfact, ← Finset.sum_sub_distrib]
      simpa only [← mul_sub] using convex_sq_sum (fun Q ↦ hW_nn Q q) (hW_sum q)
        (fun Q ↦ prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) ⟨s.val + 1, by omega⟩ -
          prolongCell1D nH m (fun I ↦ U (cellOnLine k Q I)) ⟨s.val, by omega⟩)
    rw [hfact q ⟨0, hfine⟩, hfact q ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩]
    refine (add_le_add (add_le_add h0 hl) (Finset.sum_le_sum fun s _ ↦ hs s)).trans ?_
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Q _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_add, ← mul_add, lineSq_def]
    refine mul_le_mul_of_nonneg_left ?_ (hW_nn Q q)
    rw [prolongCell1D_left_boundary hnH hm, prolongCell1D_right_boundary hnH hm]
    have hstep := prolongCell1D_step_sq_sum_le hnH hm (fun I ↦ U (cellOnLine k Q I))
    have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hm
    have hsum_nn : 0 ≤ ∑ I : Fin (nH - 1),
        (U (cellOnLine k Q ⟨I.val + 1, by omega⟩) - U (cellOnLine k Q ⟨I.val, by omega⟩)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith
  calc ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
        lineSq hfine (coarseScalarProlong d nH m U) k q
      ≤ ∑ Q : { l : Fin d // l ≠ k } → Fin nH,
          (∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), W Q q) * lineSq hnH U k Q := by
        refine (Finset.sum_le_sum fun q _ ↦ hq_le q).trans_eq ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Q _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ (3 * (m : ℝ)) ^ (d - 1) * ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH U k Q := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun Q _ ↦
          mul_le_mul_of_nonneg_right ?_ (lineSq_nonneg hnH U k Q)
        rw [← Fintype.prod_sum (fun l i ↦ prolongWeight1D nH m (Q l) i)]
        have hcard : Fintype.card { l : Fin d // l ≠ k } = d - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        calc ∏ l : { l : Fin d // l ≠ k }, ∑ i : Fin (nH * m), prolongWeight1D nH m (Q l) i
            ≤ ∏ _l : { l : Fin d // l ≠ k }, (3 * (m : ℝ)) :=
              Finset.prod_le_prod₀ (fun l _ ↦ Finset.sum_nonneg fun i _ ↦
                prolongWeight1D_nonneg nH m (Q l) i)
                (fun l _ ↦ sum_prolongWeight1D_fine_le hnH hm (Q l))
          _ = (3 * (m : ℝ)) ^ (d - 1) := by rw [Finset.prod_const, Finset.card_univ, hcard]

/-- Jump-norm stability of `coarseDispProlong` between the coarse mesh of size `H = m * h` and the
nested fine mesh of size `h`. -/
theorem coarseDispProlong_jumpSqNorm_le {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) {h : ℝ}
    (hh : 0 < h) (W : DispSpace d nH) :
    jumpSqNorm h (coarseDispProlong d nH m W) ≤
      (3 : ℝ) ^ (d - 1) * (m : ℝ) * jumpSqNorm ((m : ℝ) * h) W := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  rw [jumpSqNorm_eq_sum_lineSq hfine h, jumpSqNorm_eq_sum_lineSq hnH ((m : ℝ) * h)]
  have hpref : h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1) * (3 * (m : ℝ)) ^ (d - 1) =
      (3 : ℝ) ^ (d - 1) * (m : ℝ) *
        (((m : ℝ) * h)⁻¹ * subfaceArea (d := d) ((m : ℝ) * h) * (2 : ℝ) ^ (d - 1)) := by
    rw [subfaceArea_def, subfaceArea_def, mul_pow 3 (m : ℝ) (d - 1)]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hh0 : h ≠ 0 := hh.ne'
    have hmh : ((m : ℝ) * h / 2) ^ (d - 1) = (m : ℝ) ^ (d - 1) * (h / 2) ^ (d - 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hmh, mul_inv]; field_simp [hm0, hh0]
  calc h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1) *
        ∑ j : Fin d, ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
          lineSq hfine (fun c ↦ coarseDispProlong d nH m W c j) k q
      ≤ h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1) *
          ((3 * (m : ℝ)) ^ (d - 1) * ∑ j : Fin d, ∑ k : Fin d,
            ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH (fun C ↦ W C j) k Q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by rw [subfaceArea_def]; positivity)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        exact coarseScalarProlong_lineSq_sum_le hnH hm (fun C ↦ W C j) k
    _ = (3 : ℝ) ^ (d - 1) * (m : ℝ) *
          (((m : ℝ) * h)⁻¹ * subfaceArea (d := d) ((m : ℝ) * h) * (2 : ℝ) ^ (d - 1) *
            ∑ j : Fin d, ∑ k : Fin d, ∑ Q : { l : Fin d // l ≠ k } → Fin nH,
              lineSq hnH (fun C ↦ W C j) k Q) := by
        rw [← mul_assoc (h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1)), hpref, mul_assoc]

end GridLineJump

end Papers.arxiv_2609_38871
