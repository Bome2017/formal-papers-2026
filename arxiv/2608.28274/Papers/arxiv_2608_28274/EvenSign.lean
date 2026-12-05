module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs
public import Papers.arxiv_2608_28274.ColomboThreshold

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Sign of Colombo's Difference-Power Determinant for Even Exponents

This file proves the sign formula
`\mathrm{sgn}\,\det \mathbf{A}_d(\boldsymbol{\lambda}) = (-1)^{n/2}` for even order `n ≥ 2` and
even exponent `d ≥ n` unconditionally once nonsingularity on strictly increasing node tuples is
available:

1. **Path-connectedness of strictly monotone node tuples and sign invariance**: convex combinations
   preserve `StrictMono`, `\boldsymbol{\lambda} \mapsto \det \mathbf{A}_d(\boldsymbol{\lambda})`
   is continuous, and therefore any nonvanishing of `\det \mathbf{A}_d` on `StrictMono` tuples
   forces constant sign across all `StrictMono` tuples (and all injective tuples via `Tuple.sort`
   and permutation invariance).
2. **Asymptotic sign via Cauchy–Binet on geometric nodes**: for `n = 2m` (`m ≥ 1`), even `d ≥ 2m`,
   and geometric nodes `\lambda_i = R^i` (`R > 1`), Cauchy–Binet expansion of
   `\mathbf{A}_d = V_{2m, d+1} D_d V_{2m, d+1}^{\mathsf{T}}` yields a unique strictly maximal
   exponent `W_{\max}` at the extremal column subset
   `\{0, \dots, m - 1\} \cup \{d - m + 1, \dots, d\}` and identity permutations, with leading
   coefficient `(-1)^m \prod_{a \in S_{\mathrm{ext}}} \binom{d}{a}`.

## Main declarations

- `Papers.«arxiv-2608.28274».strictMono_convex_comb`: convex combinations preserve `StrictMono`.
- `Papers.«arxiv-2608.28274».continuous_det_diffPowerMatrix`: continuity of
  `\boldsymbol{\lambda} \mapsto \det \mathbf{A}_d(\boldsymbol{\lambda})`.
- `Papers.«arxiv-2608.28274».det_diffPowerMatrix_same_sign_of_strictMono`: sign constancy of
  `\det \mathbf{A}_d` on `StrictMono` tuples when nonvanishing on `StrictMono` tuples.
- `Papers.«arxiv-2608.28274».exists_perm_strictMono`: sorting an injective tuple to `StrictMono`.
- `Papers.«arxiv-2608.28274».geomNodes`: the geometric node vector `i \mapsto R^i`.
- `Papers.«arxiv-2608.28274».exists_geomNodes_det_sign`: existence of `R > 1` with
  `(-1)^m \det \mathbf{A}_d(\mathrm{geomNodes}\,(2m)\,R) > 0`.
- `Papers.«arxiv-2608.28274».det_diffPowerMatrix_even_sign_of_forall_ne_zero`: conditional sign
  `0 < (-1)^{n/2} \det \mathbf{A}_d(\boldsymbol{\lambda})` for even `n ≥ 2` and even `d ≥ n`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Section 4, Proposition
`\ref{prop:det-sign}`): asymptotic Cauchy–Binet and intermediate-value deformation proof of the
even-exponent determinant sign `(-1)^{n/2}` from nonsingularity.
-/

public section

namespace Papers.arxiv_2608_28274

open scoped Matrix

/-! ### 1. Path-Connectedness of Strictly Monotone Node Tuples and Sign Invariance -/

/-- A convex combination of two strictly increasing real node tuples is strictly increasing. -/
theorem strictMono_convex_comb {n : ℕ} {lam₁ lam₂ : Fin n → ℝ} (h₁ : StrictMono lam₁)
    (h₂ : StrictMono lam₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (fun i ↦ (1 - t) * lam₁ i + t * lam₂ i) := by
  intro i j hij
  have hlt₁ : lam₁ i < lam₁ j := h₁ hij
  have hlt₂ : lam₂ i < lam₂ j := h₂ hij
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hmul₁ : (1 - t) * lam₁ i ≤ (1 - t) * lam₁ j := mul_le_mul_of_nonneg_left hlt₁.le h1t
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact hlt₁
  · exact add_lt_add_of_le_of_lt hmul₁ (mul_lt_mul_of_pos_left hlt₂ htp)

/-- The map `\boldsymbol{\lambda} \mapsto \det \mathbf{A}_d(\boldsymbol{\lambda})` is
continuous on `\mathbb{R}^n`. -/
theorem continuous_det_diffPowerMatrix (n d : ℕ) :
    Continuous (fun lam : Fin n → ℝ ↦ (diffPowerMatrix n d lam).det) := by
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun r s ↦ ?_
  have hsub : Continuous (fun lam : Fin n → ℝ ↦ lam r - lam s) :=
    (continuous_apply r).sub (continuous_apply s)
  simp only [diffPowerMatrix_apply]
  exact hsub.pow d

/-- If `\det \mathbf{A}_d(\boldsymbol{\mu}) \ne 0` for every strictly increasing tuple
`\boldsymbol{\mu}`, then `\det \mathbf{A}_d` has the same strict sign at all strictly increasing
node tuples. -/
theorem det_diffPowerMatrix_same_sign_of_strictMono {n d : ℕ}
    (hnez : ∀ μ : Fin n → ℝ, StrictMono μ → (diffPowerMatrix n d μ).det ≠ 0)
    {lam₁ lam₂ : Fin n → ℝ} (h₁ : StrictMono lam₁) (h₂ : StrictMono lam₂) :
    0 < (diffPowerMatrix n d lam₁).det * (diffPowerMatrix n d lam₂).det := by
  let path : ℝ → Fin n → ℝ := fun t i ↦ (1 - t) * lam₁ i + t * lam₂ i
  let g : ℝ → ℝ := fun t ↦ (diffPowerMatrix n d (path t)).det
  have hpath_cont : Continuous path := by
    refine continuous_pi fun i ↦ ?_
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hg_cont : Continuous g := (continuous_det_diffPowerMatrix n d).comp hpath_cont
  have hg0 : g 0 = (diffPowerMatrix n d lam₁).det := by
    simp [g, path]
  have hg1 : g 1 = (diffPowerMatrix n d lam₂).det := by
    simp [g, path]
  have hne0 : g 0 ≠ 0 := by
    rw [hg0]
    exact hnez lam₁ h₁
  by_contra hle
  rw [not_lt] at hle
  have hprod : g 0 * g 1 ≤ 0 := by rwa [hg0, hg1]
  have hzero : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
    rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
    · have hge1 : 0 ≤ g 1 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨hlt0.le, hge1⟩
      exact intermediate_value_Icc zero_le_one hg_cont.continuousOn hmem
    · have hle1 : g 1 ≤ 0 := by nlinarith
      have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hle1, hgt0.le⟩
      exact intermediate_value_Icc' zero_le_one hg_cont.continuousOn hmem
  obtain ⟨t, ht, hgt0⟩ := hzero
  have hstrict : StrictMono (path t) := strictMono_convex_comb h₁ h₂ ht.1 ht.2
  exact hnez (path t) hstrict hgt0

/-- Every injective real `n`-tuple can be sorted into a strictly increasing tuple by a permutation
of `Fin n`. -/
theorem exists_perm_strictMono {n : ℕ} {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (lam ∘ σ) :=
  ⟨Tuple.sort lam, (Tuple.monotone_sort lam).strictMono_of_injective
    (hlam.comp (Tuple.sort lam).injective)⟩

/-! ### 2. Asymptotic Cauchy–Binet Sign on Geometric Nodes -/

/-- The geometric node tuple `i \mapsto R^i`. -/
def geomNodes (n : ℕ) (R : ℝ) : Fin n → ℝ := fun i ↦ R ^ (i : ℕ)

/-- Definitional unfolding of `geomNodes`. -/
theorem geomNodes_def (n : ℕ) (R : ℝ) :
    geomNodes n R = fun (i : Fin n) ↦ R ^ (i : ℕ) := (rfl)

/-- Entrywise evaluation of `geomNodes`. -/
@[simp]
theorem geomNodes_apply (n : ℕ) (R : ℝ) (i : Fin n) : geomNodes n R i = R ^ (i : ℕ) := (rfl)

/-- For `R > 1`, `geomNodes n R` is strictly increasing. -/
theorem strictMono_geomNodes {n : ℕ} {R : ℝ} (hR : 1 < R) : StrictMono (geomNodes n R) := by
  intro i j hij
  rw [geomNodes_apply, geomNodes_apply]
  exact pow_right_strictMono₀ hR hij

private def dualEmb {k d : ℕ} (e : Fin k ↪o Fin (d + 1)) : Fin k ↪o Fin (d + 1) :=
  { toFun := fun i ↦ Fin.rev (e (Fin.rev i))
    inj' := fun i j hij ↦ Fin.rev_injective (e.injective (Fin.rev_injective hij))
    map_rel_iff' := by
      intro i j
      exact Fin.rev_le_rev.trans (e.map_rel_iff.trans Fin.rev_le_rev) }

private lemma dualEmb_apply {k d : ℕ} (e : Fin k ↪o Fin (d + 1)) (i : Fin k) :
    dualEmb e i = Fin.rev (e (Fin.rev i)) := rfl

private lemma sign_revPerm_even (m : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * m))) : ℝ) = (-1 : ℝ) ^ m := by
  rw [Fin.sign_revPerm, Nat.choose_two_right]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  have hparity : (2 * m) * (2 * m - 1) / 2 % 2 = m % 2 := by
    rcases m with _ | m
    · simp
    · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      have hmul : 2 * (m + 1) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      rw [hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod, h2, mul_one, Nat.mod_mod]
  have h1 : (-1 : ℝ) ^ ((2 * m) * (2 * m - 1) / 2) =
      (-1 : ℝ) ^ ((2 * m) * (2 * m - 1) / 2 % 2) := by
    have hdiv := Nat.div_add_mod ((2 * m) * (2 * m - 1) / 2) 2
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
    norm_num
  have h2 : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m % 2) := by
    have hdiv := Nat.div_add_mod m 2
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
    norm_num
  rw [h1, hparity, ← h2]

private lemma det_binAntiDiag_mul_rectVandermonde_transpose (m d : ℕ) (lam : Fin (2 * m) → ℝ)
    (e : Fin (2 * m) ↪o Fin (d + 1)) :
    ((binAntiDiag d * (Matrix.rectVandermonde lam 1 (d + 1))ᵀ).submatrix e id).det =
      (-1 : ℝ) ^ m *
        (∏ i : Fin (2 * m), (-1 : ℝ) ^ (d - (e i : ℕ)) * (Nat.choose d (e i : ℕ) : ℝ)) *
        ((Matrix.rectVandermonde lam 1 (d + 1)).submatrix id (dualEmb e)).det := by
  let V : Matrix (Fin (2 * m)) (Fin (d + 1)) ℝ := Matrix.rectVandermonde lam 1 (d + 1)
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (binAntiDiag d * Vᵀ).submatrix e id
  let w : Fin (2 * m) → ℝ := fun i ↦
    (-1 : ℝ) ^ (d - (e i : ℕ)) * (Nat.choose d (e i : ℕ) : ℝ)
  have hM_eq : M =
      Matrix.of fun i j ↦ w i * (V.submatrix id (dualEmb e)) j (Fin.rev i) := by
    ext i j
    simp only [M, V, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, binAntiDiag_apply,
      Matrix.transpose_apply, Matrix.rectVandermonde_apply, Pi.one_apply, one_pow, mul_one,
      Matrix.of_apply, w, dualEmb_apply, Fin.rev_rev]
    let k₀ : Fin (d + 1) := Fin.rev (e i)
    rw [Finset.sum_eq_single k₀]
    · have hk₀ : ((e i : ℕ) + (k₀ : ℕ) = d) := by
        have hei : (e i : ℕ) ≤ d := Nat.lt_succ_iff.mp (e i).2
        simp [k₀, Fin.val_rev]
        omega
      have hk0_val : (k₀ : ℕ) = d - (e i : ℕ) := by
        simp [k₀, Fin.val_rev]
      rw [hk0_val] at hk₀
      simp [hk₀, hk0_val, Nat.choose_symm (Nat.lt_succ_iff.mp (e i).2)]
    · intro k _ hne
      have hcond : ¬ ((e i : ℕ) + (k : ℕ) = d) := by
        intro hsum
        apply hne
        ext
        simp only [k₀, Fin.val_rev]
        omega
      simp [hcond]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot
  have hM_perm :
      M.submatrix (Fin.revPerm : Equiv.Perm (Fin (2 * m))) id =
        Matrix.of fun i j ↦ w (Fin.rev i) * (V.submatrix id (dualEmb e))ᵀ i j := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Matrix.of_apply,
      Fin.revPerm_apply]
    rw [hM_eq]
    simp [Fin.rev_rev]
  have hdiag :
      (Matrix.of fun i j ↦ w (Fin.rev i) * (V.submatrix id (dualEmb e))ᵀ i j) =
        Matrix.diagonal (fun i ↦ w (Fin.rev i)) * (V.submatrix id (dualEmb e))ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hdet_perm := Matrix.det_permute (Fin.revPerm : Equiv.Perm (Fin (2 * m))) M
  rw [hM_perm, hdiag, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
    sign_revPerm_even] at hdet_perm
  have hprod_rev : (∏ i : Fin (2 * m), w (Fin.rev i)) = ∏ i : Fin (2 * m), w i :=
    Fintype.prod_equiv (Fin.revPerm : Fin (2 * m) ≃ Fin (2 * m))
      (fun i ↦ w (Fin.rev i)) w fun _ ↦ rfl
  rw [hprod_rev] at hdet_perm
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    M.det = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * M.det) := by rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℝ) ^ m * ((∏ i, w i) * (V.submatrix id (dualEmb e)).det) := by
      rw [hdet_perm]
    _ = (-1 : ℝ) ^ m * (∏ i, w i) * (V.submatrix id (dualEmb e)).det := by ring

private lemma det_diffPowerMatrix_cauchyBinet (m d : ℕ) (lam : Fin (2 * m) → ℝ) :
    (diffPowerMatrix (2 * m) d lam).det =
      ∑ e : Fin (2 * m) ↪o Fin (d + 1),
        (-1 : ℝ) ^ m *
          (∏ i : Fin (2 * m), (-1 : ℝ) ^ (d - (e i : ℕ)) * (Nat.choose d (e i : ℕ) : ℝ)) *
          ((Matrix.rectVandermonde lam 1 (d + 1)).submatrix id e).det *
          ((Matrix.rectVandermonde lam 1 (d + 1)).submatrix id (dualEmb e)).det := by
  rw [diffPowerMatrix_eq_rectVandermonde_mul, Matrix.mul_assoc,
    Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [det_binAntiDiag_mul_rectVandermonde_transpose]
  ring

private lemma det_rectVandermonde_submatrix_geomNodes (m d : ℕ) (R : ℝ)
    (f : Fin (2 * m) ↪o Fin (d + 1)) :
    ((Matrix.rectVandermonde (geomNodes (2 * m) R) 1 (d + 1)).submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (Equiv.Perm.sign σ : ℝ) * R ^ (∑ i : Fin (2 * m), (i : ℕ) * (f (σ i) : ℕ)) := by
  rw [Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (2 * m)))) _ _ fun σ ↦ ?_
  simp only [Matrix.submatrix_apply, id_eq, Matrix.rectVandermonde_apply, Pi.one_apply, one_pow,
    mul_one, geomNodes_apply, ← pow_mul, Units.smul_def, zsmul_eq_mul, Equiv.inv_apply,
    Equiv.Perm.sign_inv, mul_comm (Equiv.Perm.sign σ : ℝ)]
  rw [Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin (2 * m) ↦ (σ i : ℕ) * (f i : ℕ)) R]
  have hsum : (∑ i : Fin (2 * m), (σ i : ℕ) * (f i : ℕ)) =
      ∑ i : Fin (2 * m), (i : ℕ) * (f (σ⁻¹ i) : ℕ) :=
    Fintype.sum_equiv (σ : Fin (2 * m) ≃ Fin (2 * m))
      (fun i ↦ (σ i : ℕ) * (f i : ℕ))
      (fun j ↦ (j : ℕ) * (f (σ⁻¹ j) : ℕ)) (fun i ↦ by simp)
  rw [hsum, mul_comm]

private def extEmb (m d : ℕ) (hd : 2 * m ≤ d) : Fin (2 * m) ↪o Fin (d + 1) :=
  { toFun := fun i ↦
      ⟨if (i : ℕ) < m then (i : ℕ) else d - (2 * m - 1 - (i : ℕ)), by
        have hi : (i : ℕ) < 2 * m := i.2
        split_ifs <;> omega⟩
    inj' := by
      intro i j hij
      have hval : (if (i : ℕ) < m then (i : ℕ) else d - (2 * m - 1 - (i : ℕ))) =
          (if (j : ℕ) < m then (j : ℕ) else d - (2 * m - 1 - (j : ℕ))) := by
        simpa using congrArg Fin.val hij
      have hi : (i : ℕ) < 2 * m := i.2
      have hj : (j : ℕ) < 2 * m := j.2
      ext
      split_ifs at hval <;> omega
    map_rel_iff' := by
      intro i j
      change (if (i : ℕ) < m then (i : ℕ) else d - (2 * m - 1 - (i : ℕ))) ≤
          (if (j : ℕ) < m then (j : ℕ) else d - (2 * m - 1 - (j : ℕ))) ↔ i ≤ j
      rw [← Fin.val_fin_le]
      have hi : (i : ℕ) < 2 * m := i.2
      have hj : (j : ℕ) < 2 * m := j.2
      split_ifs <;> omega }

private lemma extEmb_apply_val {m d : ℕ} (hd : 2 * m ≤ d) (i : Fin (2 * m)) :
    (extEmb m d hd i : ℕ) = if (i : ℕ) < m then (i : ℕ) else d - (2 * m - 1 - (i : ℕ)) := rfl

private lemma dualEmb_extEmb {m d : ℕ} (hd : 2 * m ≤ d) :
    dualEmb (extEmb m d hd) = extEmb m d hd := by
  ext i
  simp only [dualEmb_apply, Fin.val_rev, extEmb_apply_val]
  have hi : (i : ℕ) < 2 * m := i.2
  split_ifs <;> omega

private lemma prod_neg_one_extEmb {m d : ℕ} (hd_even : Even d) (hd : 2 * m ≤ d) :
    (∏ i : Fin (2 * m), (-1 : ℝ) ^ (d - (extEmb m d hd i : ℕ))) = 1 := by
  rw [Finset.prod_pow_eq_pow_sum Finset.univ
    (fun i : Fin (2 * m) ↦ d - (extEmb m d hd i : ℕ)) (-1 : ℝ)]
  have hsum_rev :
      2 * ∑ i : Fin (2 * m), (d - (extEmb m d hd i : ℕ)) =
        ∑ i : Fin (2 * m), ((d - (extEmb m d hd i : ℕ)) +
          (d - (extEmb m d hd (Fin.rev i) : ℕ))) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
    exact (Fintype.sum_equiv (Fin.revPerm : Fin (2 * m) ≃ Fin (2 * m))
      (fun i : Fin (2 * m) ↦ d - (extEmb m d hd (Fin.rev i) : ℕ))
      (fun i : Fin (2 * m) ↦ d - (extEmb m d hd i : ℕ)) fun _ ↦ rfl).symm
  have hpair : ∀ i : Fin (2 * m),
      (d - (extEmb m d hd i : ℕ)) + (d - (extEmb m d hd (Fin.rev i) : ℕ)) = d := by
    intro i
    have hi : (i : ℕ) < 2 * m := i.2
    simp only [extEmb_apply_val, Fin.val_rev]
    split_ifs <;> omega
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_rev
  obtain ⟨k, hk⟩ := hd_even
  have heven : Even (∑ i : Fin (2 * m), (d - (extEmb m d hd i : ℕ))) := by
    refine ⟨m * k, ?_⟩
    have hmul : 2 * ∑ i : Fin (2 * m), (d - (extEmb m d hd i : ℕ)) = 2 * (2 * (m * k)) := by
      rw [hsum_rev, hk]
      ring
    omega
  exact heven.neg_one_pow

private lemma fin_orderEmb_le_sub {k d : ℕ} (e : Fin k ↪o Fin (d + 1)) (i : Fin k) :
    (i : ℕ) ≤ (e i : ℕ) ∧ (e i : ℕ) ≤ d - (k - 1 - (i : ℕ)) := by
  have hk_lo : ∀ x : Fin k, (x : ℕ) ≤ (e x : ℕ) := by
    intro x
    induction hx : (x : ℕ) using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      rcases n with _ | n
      · exact Nat.zero_le _
      · have hxk : (x : ℕ) < k := x.2
        let x' : Fin k := ⟨n, by omega⟩
        have hlt : x' < x := by
          rw [← Fin.val_fin_lt]
          simp [x', hx]
        have hstep : (e x' : ℕ) < (e x : ℕ) := e.strictMono hlt
        have hih : n ≤ (e x' : ℕ) := ih n (Nat.lt_succ_self n) x' rfl
        omega
  have hk_hi : ∀ x : Fin k, (x : ℕ) ≤ d - (e (Fin.rev x) : ℕ) := by
    intro x
    induction hx : (x : ℕ) using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      rcases n with _ | n
      · exact Nat.zero_le _
      · have hxk : (x : ℕ) < k := x.2
        let x' : Fin k := ⟨n, by omega⟩
        have hlt : x' < x := by
          rw [← Fin.val_fin_lt]
          simp [x', hx]
        have hba : Fin.rev x < Fin.rev x' := Fin.rev_lt_rev.mpr hlt
        have he : (e (Fin.rev x) : ℕ) < (e (Fin.rev x') : ℕ) := e.strictMono hba
        have hle : (e (Fin.rev x') : ℕ) ≤ d := Nat.lt_succ_iff.mp (e (Fin.rev x')).2
        have hih : n ≤ d - (e (Fin.rev x') : ℕ) := ih n (Nat.lt_succ_self n) x' rfl
        omega
  refine ⟨hk_lo i, ?_⟩
  have hle := hk_hi (Fin.rev i)
  simp only [Fin.val_rev, Fin.rev_rev] at hle
  have hk : (i : ℕ) < k := i.2
  have hed : (e i : ℕ) ≤ d := Nat.lt_succ_iff.mp (e i).2
  omega

private lemma sum_weighted_emb_lt_extEmb {m d : ℕ} (hd : 2 * m ≤ d)
    (e : Fin (2 * m) ↪o Fin (d + 1)) (he : e ≠ extEmb m d hd) :
    ∑ i : Fin (2 * m), ((2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (e i : ℤ)) <
      ∑ i : Fin (2 * m), ((2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (extEmb m d hd i : ℤ)) := by
  have hle : ∀ i : Fin (2 * m),
      (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (e i : ℤ) ≤
        (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (extEmb m d hd i : ℤ) := by
    intro i
    obtain ⟨hlo, hhi⟩ := fin_orderEmb_le_sub e i
    have hi : (i : ℕ) < 2 * m := i.2
    rw [extEmb_apply_val]
    split_ifs with him
    · have hneg : (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) < 0 := by omega
      have hcast : (i : ℤ) ≤ (e i : ℤ) := Int.ofNat_le.mpr hlo
      nlinarith
    · have hpos : 0 < (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) := by omega
      have hcast : (e i : ℤ) ≤ ((d - (2 * m - 1 - (i : ℕ)) : ℕ) : ℤ) := Int.ofNat_le.mpr hhi
      nlinarith
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin (2 * m))),
      (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (e i : ℤ) <
        (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (extEmb m d hd i : ℤ) := by
    by_contra hnone
    push Not at hnone
    apply he
    ext i
    have heq : (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (e i : ℤ) =
        (2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (extEmb m d hd i : ℤ) :=
      le_antisymm (hle i) (hnone i (Finset.mem_univ i))
    have hcoeff : 2 * (i : ℤ) + 1 - 2 * (m : ℤ) ≠ 0 := by omega
    have hval : (e i : ℤ) = (extEmb m d hd i : ℤ) := mul_left_cancel₀ hcoeff heq
    exact Int.ofNat.inj hval
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) hex

private lemma sum_nat_mul_emb_perm_lt {m d : ℕ} (hd : 2 * m ≤ d)
    (e : Fin (2 * m) ↪o Fin (d + 1)) (σ : Equiv.Perm (Fin (2 * m)))
    (hnot : e ≠ extEmb m d hd ∨ σ ≠ 1) :
    ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ) +
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) <
      2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) := by
  let f : Fin (2 * m) → ℕ := fun i ↦ i
  let g : Fin (2 * m) → ℕ := fun i ↦ e i
  have hmono_fg : Monovary f g := by
    intro i j hij
    have he : (e i : ℕ) < (e j : ℕ) := hij
    have hij' : i < j := e.strictMono.lt_iff_lt.mp he
    exact hij'.le
  have hdual_sum :
      (∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) : ℤ) =
        ∑ i : Fin (2 * m), ((2 * (m : ℤ) - 1 - (i : ℤ)) * ((d : ℤ) - (e i : ℤ))) := by
    rw [← Fintype.sum_equiv (Fin.revPerm : Fin (2 * m) ≃ Fin (2 * m))
      (fun i : Fin (2 * m) ↦ ((Fin.rev i : ℕ) : ℤ) * ((dualEmb e (Fin.rev i) : ℕ) : ℤ))
      (fun i : Fin (2 * m) ↦ ((i : ℕ) : ℤ) * ((dualEmb e i : ℕ) : ℤ)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < 2 * m := i.2
    have hei : (e i : ℕ) ≤ d := Nat.lt_succ_iff.mp (e i).2
    simp only [dualEmb_apply, Fin.rev_rev, Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsum_int :
      (∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) +
          ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) : ℤ) =
        ∑ i : Fin (2 * m), ((2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (e i : ℤ)) +
          ∑ i : Fin (2 * m), ((2 * (m : ℤ) - 1 - (i : ℤ)) * (d : ℤ)) := by
    push_cast
    rw [hdual_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hmax_int :
      (2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) : ℤ) =
        ∑ i : Fin (2 * m), ((2 * (i : ℤ) + 1 - 2 * (m : ℤ)) * (extEmb m d hd i : ℤ)) +
          ∑ i : Fin (2 * m), ((2 * (m : ℤ) - 1 - (i : ℤ)) * (d : ℤ)) := by
    have hdual_ext :
        (∑ i : Fin (2 * m), (i : ℕ) * (dualEmb (extEmb m d hd) i : ℕ) : ℤ) =
          ∑ i : Fin (2 * m),
            ((2 * (m : ℤ) - 1 - (i : ℤ)) * ((d : ℤ) - (extEmb m d hd i : ℤ))) := by
      rw [← Fintype.sum_equiv (Fin.revPerm : Fin (2 * m) ≃ Fin (2 * m))
        (fun i : Fin (2 * m) ↦
          ((Fin.rev i : ℕ) : ℤ) * ((dualEmb (extEmb m d hd) (Fin.rev i) : ℕ) : ℤ))
        (fun i : Fin (2 * m) ↦ ((i : ℕ) : ℤ) * ((dualEmb (extEmb m d hd) i : ℕ) : ℤ))
        (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) < 2 * m := i.2
      have hei : (extEmb m d hd i : ℕ) ≤ d := Nat.lt_succ_iff.mp (extEmb m d hd i).2
      simp only [dualEmb_apply, Fin.rev_rev, Fin.val_rev]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hext_eq : (2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) : ℤ) =
        (∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) : ℤ) +
          (∑ i : Fin (2 * m), (i : ℕ) * (dualEmb (extEmb m d hd) i : ℕ) : ℤ) := by
      rw [dualEmb_extEmb hd]
      push_cast
      ring
    rw [hext_eq]
    rw [hdual_ext, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hperm_le : ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ) ≤
      ∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) :=
    hmono_fg.sum_mul_comp_perm_le_sum_mul
  rcases hnot with hne | hσ
  · have hwt := sum_weighted_emb_lt_extEmb hd e hne
    have h1 : (∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) +
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) : ℤ) <
        (2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) : ℤ) := by
      rw [hsum_int, hmax_int]
      linarith
    have h1nat : ∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) +
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) <
        2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) := by
      exact_mod_cast h1
    omega
  · have hnot_mono : ¬ Monovary f (g ∘ σ) := by
      intro hmon
      apply hσ
      have hinv_or : ∃ a b : Fin (2 * m), a < b ∧ σ b < σ a := by
        by_contra hno
        push Not at hno
        have hmono_σ : Monotone σ := monotone_iff_forall_lt.mpr fun a b hab ↦ hno a b hab
        exact hσ ((Equiv.Perm.monotone_iff σ).mp hmono_σ)
      obtain ⟨a, b, hab, hba⟩ := hinv_or
      have hg_lt : g (σ b) < g (σ a) := e.strictMono hba
      exact absurd (hmon hg_lt) (not_le.mpr hab)
    have hstrict : ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ) <
        ∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) :=
      hmono_fg.sum_mul_comp_perm_lt_sum_mul_iff.mpr hnot_mono
    have hle_ext : ∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) +
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) ≤
        2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) := by
      by_cases heq : e = extEmb m d hd
      · subst heq
        rw [dualEmb_extEmb hd]
        omega
      · have hwt := sum_weighted_emb_lt_extEmb hd e heq
        have h1 : (∑ i : Fin (2 * m), (i : ℕ) * (e i : ℕ) +
            ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) : ℤ) <
            (2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) : ℤ) := by
          rw [hsum_int, hmax_int]
          linarith
        exact_mod_cast h1.le
    omega

private lemma sum_nat_mul_emb_pair_lt {m d : ℕ} (hd : 2 * m ≤ d)
    (e : Fin (2 * m) ↪o Fin (d + 1)) (σ τ : Equiv.Perm (Fin (2 * m)))
    (hnot : e ≠ extEmb m d hd ∨ σ ≠ 1 ∨ τ ≠ 1) :
    ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ) +
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e (τ i) : ℕ) <
      2 * ∑ i : Fin (2 * m), (i : ℕ) * (extEmb m d hd i : ℕ) := by
  let f : Fin (2 * m) → ℕ := fun i ↦ i
  let gd : Fin (2 * m) → ℕ := fun i ↦ dualEmb e i
  have hmono_dual : Monovary f gd := by
    intro i j hij
    have hde : (dualEmb e i : ℕ) < (dualEmb e j : ℕ) := hij
    have hij' : i < j := (dualEmb e).strictMono.lt_iff_lt.mp hde
    exact hij'.le
  have hτ_le : ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e (τ i) : ℕ) ≤
      ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb e i : ℕ) :=
    hmono_dual.sum_mul_comp_perm_le_sum_mul
  by_cases h1 : e ≠ extEmb m d hd ∨ σ ≠ 1
  · exact lt_of_le_of_lt (Nat.add_le_add_left hτ_le _)
      (sum_nat_mul_emb_perm_lt hd e σ h1)
  · push Not at h1
    rcases h1 with ⟨rfl, rfl⟩
    have hτ : τ ≠ 1 := by simpa using hnot
    have hnot_mono : ¬ Monovary f (gd ∘ τ) := by
      intro hmon
      apply hτ
      have hinv_or : ∃ a b : Fin (2 * m), a < b ∧ τ b < τ a := by
        by_contra hno
        push Not at hno
        have hmono_τ : Monotone τ := monotone_iff_forall_lt.mpr fun a b hab ↦ hno a b hab
        exact hτ ((Equiv.Perm.monotone_iff τ).mp hmono_τ)
      obtain ⟨a, b, hab, hba⟩ := hinv_or
      exact absurd (hmon ((dualEmb (extEmb m d hd)).strictMono hba)) (not_le.mpr hab)
    have hstrict : ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb (extEmb m d hd) (τ i) : ℕ) <
        ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb (extEmb m d hd) i : ℕ) :=
      hmono_dual.sum_mul_comp_perm_lt_sum_mul_iff.mpr hnot_mono
    simp only [Equiv.Perm.one_apply, dualEmb_extEmb hd] at hstrict ⊢
    omega

/-- For every `m ≥ 1` and even `d ≥ 2m`, there exists `R > 1` such that
`(-1)^m \det \mathbf{A}_d(\mathrm{geomNodes}\,(2m)\,R) > 0`. -/
theorem exists_geomNodes_det_sign {m d : ℕ} (hm : 1 ≤ m) (hd_even : Even d) (hd_ge : 2 * m ≤ d) :
    ∃ R : ℝ, 1 < R ∧ 0 < (-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det := by
  classical
  let e₀ : Fin (2 * m) ↪o Fin (d + 1) := extEmb m d hd_ge
  let W : ℕ := 2 * ∑ i : Fin (2 * m), (i : ℕ) * (e₀ i : ℕ)
  let C_lead : ℝ := ∏ i : Fin (2 * m), (Nat.choose d (e₀ i : ℕ) : ℝ)
  have hC_pos : 0 < C_lead := by
    refine Finset.prod_pos fun i _ ↦ ?_
    exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (e₀ i).2))
  let w : (Fin (2 * m) ↪o Fin (d + 1)) → ℝ := fun e ↦
    ∏ i : Fin (2 * m), (-1 : ℝ) ^ (d - (e i : ℕ)) * (Nat.choose d (e i : ℕ) : ℝ)
  have hw_ext : w e₀ = C_lead := by
    dsimp [w]
    rw [Finset.prod_mul_distrib, prod_neg_one_extEmb hd_even hd_ge, one_mul]
  let coeff :
      (Fin (2 * m) ↪o Fin (d + 1)) × Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)) → ℝ :=
    fun t ↦ w t.1 * (Equiv.Perm.sign t.2.1 : ℝ) * (Equiv.Perm.sign t.2.2 : ℝ)
  let expon :
      (Fin (2 * m) ↪o Fin (d + 1)) × Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)) → ℕ :=
    fun t ↦ ∑ i : Fin (2 * m), (i : ℕ) * (t.1 (t.2.1 i) : ℕ) +
      ∑ i : Fin (2 * m), (i : ℕ) * (dualEmb t.1 (t.2.2 i) : ℕ)
  let t₀ :
      (Fin (2 * m) ↪o Fin (d + 1)) × Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)) :=
    (e₀, 1, 1)
  have hW_pos : 1 ≤ W := by
    have hidx : 1 < 2 * m := by omega
    let i₁ : Fin (2 * m) := ⟨1, hidx⟩
    have hi₁ : (i₁ : ℕ) = 1 := rfl
    have he₁ : 1 ≤ (e₀ i₁ : ℕ) := (fin_orderEmb_le_sub e₀ i₁).1
    have hterm : 1 ≤ (i₁ : ℕ) * (e₀ i₁ : ℕ) := by
      rw [hi₁, one_mul]
      exact he₁
    have hsum_le : (i₁ : ℕ) * (e₀ i₁ : ℕ) ≤ ∑ i : Fin (2 * m), (i : ℕ) * (e₀ i : ℕ) :=
      Finset.single_le_sum (f := fun i : Fin (2 * m) ↦ (i : ℕ) * (e₀ i : ℕ))
        (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₁)
    omega
  have hexp_t0 : expon t₀ = W := by
    simp only [expon, t₀, Equiv.Perm.one_apply, dualEmb_extEmb hd_ge, e₀, W]
    ring
  have hcoeff_t0 : coeff t₀ = C_lead := by
    simp only [coeff, t₀, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, mul_one, hw_ext]
  let rest := Finset.univ.erase t₀
  let B : ℝ := ∑ t ∈ rest, |coeff t|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun t _ ↦ abs_nonneg _
  let R : ℝ := 2 + B / C_lead
  have hR_gt : 1 < R := by
    have hdiv : 0 ≤ B / C_lead := div_nonneg hB_nonneg hC_pos.le
    linarith
  have hR_pos : 0 < R := by linarith
  let V : Matrix (Fin (2 * m)) (Fin (d + 1)) ℝ :=
    Matrix.rectVandermonde (geomNodes (2 * m) R) 1 (d + 1)
  have hdet_eq : (-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det =
      ∑ t : (Fin (2 * m) ↪o Fin (d + 1)) × Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)),
        coeff t * R ^ expon t := by
    rw [det_diffPowerMatrix_cauchyBinet, Finset.mul_sum]
    have hterm : ∀ e : Fin (2 * m) ↪o Fin (d + 1),
        (-1 : ℝ) ^ m *
            ((-1 : ℝ) ^ m * w e * (V.submatrix id e).det *
              (V.submatrix id (dualEmb e)).det) =
          ∑ σ : Equiv.Perm (Fin (2 * m)), ∑ τ : Equiv.Perm (Fin (2 * m)),
            coeff (e, σ, τ) * R ^ expon (e, σ, τ) := by
      intro e
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      have hmul :
          (-1 : ℝ) ^ m *
              ((-1 : ℝ) ^ m * w e * (V.submatrix id e).det *
                (V.submatrix id (dualEmb e)).det) =
            w e * (V.submatrix id e).det * (V.submatrix id (dualEmb e)).det := by
        calc
          _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * w e *
              (V.submatrix id e).det * (V.submatrix id (dualEmb e)).det := by ring
          _ = _ := by rw [hsq, one_mul]
      rw [hmul]
      dsimp only [V]
      rw [det_rectVandermonde_submatrix_geomNodes, det_rectVandermonde_submatrix_geomNodes]
      have hleft :
          w e * (∑ σ : Equiv.Perm (Fin (2 * m)),
              (Equiv.Perm.sign σ : ℝ) *
                R ^ ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ)) =
            ∑ σ : Equiv.Perm (Fin (2 * m)),
              w e * ((Equiv.Perm.sign σ : ℝ) *
                R ^ ∑ i : Fin (2 * m), (i : ℕ) * (e (σ i) : ℕ)) :=
        Finset.mul_sum _ _ _
      rw [hleft, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      dsimp only [coeff, expon]
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl fun e _ ↦ hterm e]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ t : (Fin (2 * m) ↪o Fin (d + 1)) × Equiv.Perm (Fin (2 * m)) × Equiv.Perm (Fin (2 * m)),
        coeff t * R ^ expon t) =
        C_lead * R ^ W + ∑ t ∈ rest, coeff t * R ^ expon t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀), hcoeff_t0, hexp_t0]
  have hrest_le : ∀ t ∈ rest, |coeff t * R ^ expon t| ≤ |coeff t| * R ^ (W - 1) := by
    intro t ht
    have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
    have hnot : t.1 ≠ e₀ ∨ t.2.1 ≠ 1 ∨ t.2.2 ≠ 1 := by
      by_contra h
      push Not at h
      rcases h with ⟨h1, h2, h3⟩
      exact hne (Prod.ext h1 (Prod.ext h2 h3))
    have hexp_lt : expon t < W := sum_nat_mul_emb_pair_lt hd_ge t.1 t.2.1 t.2.2 hnot
    have hexp_le : expon t ≤ W - 1 := Nat.le_pred_of_lt hexp_lt
    rw [abs_mul, abs_pow, abs_of_pos hR_pos]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR_gt.le hexp_le) (abs_nonneg _)
  have herr_abs : |∑ t ∈ rest, coeff t * R ^ expon t| ≤ B * R ^ (W - 1) := by
    calc
      |∑ t ∈ rest, coeff t * R ^ expon t| ≤ ∑ t ∈ rest, |coeff t * R ^ expon t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ rest, |coeff t| * R ^ (W - 1) := Finset.sum_le_sum hrest_le
      _ = B * R ^ (W - 1) := by rw [← Finset.sum_mul]
  have hdom : B * R ^ (W - 1) < C_lead * R ^ W := by
    have hpow : R ^ W = R * R ^ (W - 1) := by
      have hW_eq : W = (W - 1) + 1 := (Nat.sub_add_cancel hW_pos).symm
      conv_lhs => rw [hW_eq, pow_succ']
    have hlt_BR : B < C_lead * R := by
      have hCR : C_lead * R = 2 * C_lead + B := by
        dsimp [R]
        field_simp [hC_pos.ne']
      linarith
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hlt_BR (pow_pos hR_pos _)
  refine ⟨R, hR_gt, ?_⟩
  rw [hdet_eq, hsplit]
  have hneg_le := neg_le_abs (∑ t ∈ rest, coeff t * R ^ expon t)
  linarith

/-! ### 3. Final Bridge Theorem -/

/-- For even `n ≥ 2` and even `d ≥ n`, if `\det \mathbf{A}_d` is nonzero on all strictly
increasing node tuples, then `0 < (-1)^{n/2} \det \mathbf{A}_d(\boldsymbol{\lambda})` for every
injective node tuple `\boldsymbol{\lambda}`. -/
theorem det_diffPowerMatrix_even_sign_of_forall_ne_zero {n d : ℕ} (hn_pos : 2 ≤ n)
    (hn_even : Even n) (hd_even : Even d) (hd_ge : n ≤ d)
    (hnez : ∀ μ : Fin n → ℝ, StrictMono μ → (diffPowerMatrix n d μ).det ≠ 0)
    {lam : Fin n → ℝ} (hlam : Function.Injective lam) :
    0 < (-1 : ℝ) ^ (n / 2) * (diffPowerMatrix n d lam).det := by
  obtain ⟨m, hm_eq⟩ := hn_even
  have hn_eq : n = 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hd_ge' : 2 * m ≤ d := by omega
  have hdiv : n / 2 = m := by omega
  rw [hdiv]
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono hlam
  rw [← det_diffPowerMatrix_comp_perm n d lam σ]
  subst hn_eq
  obtain ⟨R, hR, hsignR⟩ := exists_geomNodes_det_sign hm_pos hd_even hd_ge'
  have hsame := det_diffPowerMatrix_same_sign_of_strictMono hnez hσ (strictMono_geomNodes hR)
  have hsq : 0 < ((-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det) *
      ((-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (lam ∘ σ)).det) := by
    have hpow2 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      ((-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det) *
          ((-1 : ℝ) ^ m * (diffPowerMatrix (2 * m) d (lam ∘ σ)).det) =
          ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            ((diffPowerMatrix (2 * m) d (lam ∘ σ)).det *
              (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det) := by ring
      _ = (diffPowerMatrix (2 * m) d (lam ∘ σ)).det *
            (diffPowerMatrix (2 * m) d (geomNodes (2 * m) R)).det := by rw [hpow2, one_mul]
      _ > 0 := hsame
  exact pos_of_mul_pos_right hsq hsignR.le

end Papers.arxiv_2608_28274
