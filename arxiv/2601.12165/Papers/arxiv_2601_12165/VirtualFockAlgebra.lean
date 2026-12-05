module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.VirtualFock

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic BCH Identities and Commutation Relations for $D_\ell^\pm$ and $W_m$

Formalization of Section 2.2 algebraic relations (adjoints, vacuum action, BCH commutation
relations `(1a)`, `(1b)`, `(2a)`, `(2b)`) of Schraven and Warzel,
*"Fractional Quantum Hall States: Infinite Matrix Product Representation and its Implications"*
(`arXiv:2601.12165v1`).

## Main declarations

- `inner_dPlus_left`, `inner_dMinusAdj_left`: formal adjoint relations for $D_\ell^\pm$.
- `dPlus_coreVac`, `dMinusAdj_coreVac`: vacuum action of $D_\ell^+$ and $(D_\ell^-)^*$.
- `dPlus_comm`, `dMinus_comm`: pairwise commutativity of $D_m^\pm$.
- `annihilMode_mul_dMinus`, `dPlus_mul_dMinus`: commutation relations `(1b)` and `(1a)`.
- `wOp_wOp_apply`, `wOp_mul_wOp`, `annihilMode_wOp_apply`, `annihilMode_mul_wOp`:
  vertex-operator commutation relations `(2a)` and `(2b)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12165

open scoped ComplexConjugate InnerProductSpace

noncomputable section

section AlgebraicBCHAndCommutation

private lemma modeProd_adjoint_inner {op adj : ℕ+ → Module.End ℂ VirtualFockCore}
    (hadj : ∀ n x y, ⟪toFock (op n x), toFock y⟫_ℂ = ⟪toFock x, toFock (adj n y)⟫_ℂ) :
    ∀ {k : ℕ} (j : Fin k → ℕ+) (x y : VirtualFockCore),
      ⟪toFock (modeProd op j x), toFock y⟫_ℂ =
        ⟪toFock x, toFock (modeProd adj (fun t ↦ j t.rev) y)⟫_ℂ
  | 0, _, x, y => by simp
  | k + 1, j, x, y => by
    have h0 : modeProd op j x = op (j 0) (modeProd op (fun t ↦ j t.succ) x) := by
      rw [modeProd_succ, mul_apply_eq_comp]
    have h1 : modeProd adj (fun t ↦ j t.rev.succ) (adj (j 0) y) =
        modeProd adj (fun t ↦ j t.rev) y := by
      rw [modeProd_succ' adj (fun t ↦ j t.rev), mul_apply_eq_comp, Fin.rev_last]
      simp_rw [Fin.rev_castSucc]
    rw [h0, hadj, modeProd_adjoint_inner hadj (fun t ↦ j t.succ) x (adj (j 0) y), h1]

private lemma dExpSeries_adjoint_inner {op adj : ℕ+ → Module.End ℂ VirtualFockCore}
    (hadj : ∀ n x y, ⟪toFock (op n x), toFock y⟫_ℂ = ⟪toFock x, toFock (adj n y)⟫_ℂ)
    (α : ℝ) (ℓ : ℕ) (x y : VirtualFockCore) :
    ⟪toFock (dExpSeries op (α : ℂ) ℓ x), toFock y⟫_ℂ =
      ⟪toFock x, toFock (dExpSeries adj (α : ℂ) ℓ y)⟫_ℂ := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · simp only [dExpSeries_of_ne_zero _ _ hℓ, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_natCast]
    have hmem : ∀ k (j : Fin k → ℕ+), j ∈ momentumComps k ℓ →
        (fun t ↦ j t.rev) ∈ momentumComps k ℓ := fun k j hj ↦ by
      simp only [mem_momentumComps_iff] at hj ⊢
      exact ⟨fun t ↦ hj.1 t.rev, (Equiv.sum_comp Fin.revPerm fun s ↦ (j s : ℕ)).trans hj.2⟩
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ <|
      Finset.sum_bij (s := momentumComps k ℓ) (t := momentumComps k ℓ)
        (fun j _ t ↦ j t.rev) (fun j hj ↦ hmem k j hj)
        (fun _ _ _ _ h ↦ funext fun t ↦ by simpa using congrFun h t.rev)
        (fun j hj ↦ ⟨fun t ↦ j t.rev, hmem k j hj, funext fun t ↦ by simp⟩)
        (fun j _ ↦ by
          have hprod : ∏ s : Fin k, (1 / ((j s.rev : ℕ) : ℂ)) =
              starRingEnd ℂ (∏ s : Fin k, (1 / ((j s : ℕ) : ℂ))) := by
            simp only [map_prod, map_div₀, map_one, Complex.conj_natCast]
            exact Equiv.prod_comp Fin.revPerm fun s ↦ (1 / ((j s : ℕ) : ℂ))
          rw [hprod, modeProd_adjoint_inner hadj])

/-- Adjoint relation $\langle D_\ell^+ x, y \rangle = \langle x, (D_\ell^+)^* y \rangle$. -/
theorem inner_dPlus_left (q : ℕ) (ℓ : ℤ) (x y : VirtualFockCore) :
    ⟪toFock (DPlus q ℓ x), toFock y⟫_ℂ = ⟪toFock x, toFock (dPlusAdj q ℓ y)⟫_ℂ := by
  by_cases hℓ : 0 ≤ ℓ
  · simpa [dPlus_def, dPlusAdj_def, dExpInt_def, hℓ, Complex.ofReal_neg] using
      dExpSeries_adjoint_inner inner_annihilMode_left (-Real.sqrt q) ℓ.toNat x y
  · simp [dPlus_def, dPlusAdj_def, dExpInt_def, hℓ]

/-- Adjoint relation $\langle (D_\ell^-)^* x, y \rangle = \langle x, D_\ell^- y \rangle$. -/
theorem inner_dMinusAdj_left (q : ℕ) (ℓ : ℤ) (x y : VirtualFockCore) :
    ⟪toFock (dMinusAdj q ℓ x), toFock y⟫_ℂ = ⟪toFock x, toFock (DMinus q ℓ y)⟫_ℂ := by
  by_cases hℓ : 0 ≤ ℓ
  · simpa [dMinusAdj_def, dMinus_def, dExpInt_def, hℓ] using
      dExpSeries_adjoint_inner inner_annihilMode_left (Real.sqrt q) ℓ.toNat x y
  · simp [dMinusAdj_def, dMinus_def, dExpInt_def, hℓ]

/-- Action of $D_\ell^+$ on the vacuum vector `coreVac`. -/
@[simp] theorem dPlus_coreVac (q : ℕ) (ℓ : ℤ) :
    DPlus q ℓ coreVac = if ℓ = 0 then coreVac else 0 := by
  split_ifs with h
  · simp [h]
  · by_cases h0 : 0 ≤ ℓ
    · exact dPlus_eq_zero_of_maxMomentum_lt q (by rw [maxMomentum_coreVac]; omega)
    · simp [dPlus_of_neg q (not_le.mp h0)]

/-- Action of $(D_\ell^-)^*$ on the vacuum vector `coreVac`. -/
@[simp] theorem dMinusAdj_coreVac (q : ℕ) (ℓ : ℤ) :
    dMinusAdj q ℓ coreVac = if ℓ = 0 then coreVac else 0 := by
  split_ifs with h
  · simp [h]
  · by_cases h0 : 0 ≤ ℓ
    · have h0ket : toFock coreVac ∈ momentumSubspace 0 := by
        simpa [coreVac_def] using coreKet_mem_momentumSubspace 0
      have hsh := dMinusAdj_mem_momentumSubspace q ℓ 0 h0ket
      rw [momentumSubspaceInt_of_neg (by omega), Submodule.mem_bot] at hsh
      exact toFock.injective (hsh.trans (map_zero toFock).symm)
    · simp [dMinusAdj_of_neg q (not_le.mp h0)]

private lemma modeProd_insertNth {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) :
    ∀ {n} (i : Fin (n + 1)) (x : ℕ+) (p : Fin n → ℕ+),
      modeProd op (i.insertNth x p) = op x * modeProd op p
  | n, ⟨0, _⟩, x, p => by
    rw [modeProd_succ]
    have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
    simp [h0, Fin.insertNth_apply_same]
  | 0, ⟨i + 1, hi⟩, _, _ => by omega
  | n + 1, ⟨i + 1, hi⟩, x, p => by
    obtain ⟨hd, tl, rfl⟩ := Fin.exists_cons p
    have ih := modeProd_insertNth hop ⟨i, Nat.lt_of_succ_lt_succ hi⟩ x tl
    rw [show (⟨i + 1, hi⟩ : Fin (n + 2)) =
        (⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin (n + 1)).succ from rfl,
      Fin.insertNth_succ_cons]
    conv_lhs => rw [modeProd_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    rw [ih, ← mul_assoc, hop hd x, mul_assoc]
    conv_rhs => rw [modeProd_succ]; simp only [Fin.cons_zero, Fin.cons_succ]

private lemma dExpSeries_eq_sum_range (op : ℕ+ → Module.End ℂ VirtualFockCore) (α : ℂ)
    {M m : ℕ} (hm : m < M) :
    dExpSeries op α m = ∑ k ∈ Finset.range M, (α ^ k / (k.factorial : ℂ)) •
      ∑ j ∈ momentumComps k m, (∏ s, (1 / (j s : ℂ))) • modeProd op j := by
  have hem : ∀ k : ℕ, m < k → momentumComps k m = ∅ := fun k hk ↦
    Finset.filter_eq_empty_iff.mpr fun j _ hs ↦ by
      have : k ≤ ∑ s : Fin k, (j s : ℕ) :=
        le_trans (by simp) (Finset.sum_le_sum fun s _ ↦ (j s).pos)
      omega
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases M with _ | M; · omega
    rw [Finset.sum_range_succ']
    have hz : ∑ k ∈ Finset.range M, (α ^ (k + 1) / ((k + 1).factorial : ℂ)) •
        ∑ j ∈ momentumComps (k + 1) 0, (∏ s, (1 / (j s : ℂ))) • modeProd op j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hem (k + 1) (Nat.succ_pos k), Finset.sum_empty, smul_zero]
    rw [hz, zero_add]; simp
  · rw [dExpSeries_of_ne_zero _ _ hm0]
    refine Finset.sum_subset (fun k hk ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hm)) fun k hk1 hk2 ↦ ?_
    simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk1 hk2
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hm0]
    · rw [hem k (hk2 (Nat.pos_of_ne_zero hk0)), Finset.sum_empty, smul_zero]

private lemma natCast_smul_dExpSeries {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) (α : ℂ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (ℓ : ℂ) • dExpSeries op α ℓ =
      ∑ n ∈ pnatIcc ℓ, (α • op n) * dExpSeries op α (ℓ - n) := by
  conv_lhs => rw [dExpSeries_of_ne_zero _ _ hℓ.ne']
  have hIcc : Finset.Icc 1 ℓ = (Finset.range ℓ).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.smul_sum]
  have hterm : ∀ d ∈ Finset.range ℓ,
      (ℓ : ℂ) • ((α ^ (d + 1) / ((d + 1).factorial : ℂ)) •
        ∑ j ∈ momentumComps (d + 1) ℓ, (∏ s, (1 / (j s : ℂ))) • modeProd op j) =
      ∑ n ∈ pnatIcc ℓ, (α • op n) * ((α ^ d / (d.factorial : ℂ)) •
        ∑ j' ∈ momentumComps d (ℓ - n), (∏ s, (1 / (j' s : ℂ))) • modeProd op j') :=
    fun d _ ↦ by
      have hmulℓ : (ℓ : ℂ) • ∑ j ∈ momentumComps (d + 1) ℓ,
            (∏ s, (1 / (j s : ℂ))) • modeProd op j =
          ∑ s : Fin (d + 1), ∑ j ∈ momentumComps (d + 1) ℓ,
            ((j s : ℂ) * ∏ t, (1 / (j t : ℂ))) • modeProd op j := by
        rw [Finset.smul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← (mem_momentumComps_iff.mp hj).2, Nat.cast_sum, Finset.sum_smul]
        simp_rw [smul_smul]
      have hfix : ∀ s : Fin (d + 1),
          ∑ j ∈ momentumComps (d + 1) ℓ, ((j s : ℂ) * ∏ t, (1 / (j t : ℂ))) • modeProd op j =
          ∑ n ∈ pnatIcc ℓ, ∑ j' ∈ momentumComps d (ℓ - n),
            op n * ((∏ t, (1 / (j' t : ℂ))) • modeProd op j') := fun s ↦ by
        refine (Finset.sum_bij'
          (fun j _ ↦ (⟨j s, s.removeNth j⟩ : Σ _ : ℕ+, Fin d → ℕ+))
          (fun (p : Σ _ : ℕ+, Fin d → ℕ+) _ ↦ s.insertNth p.1 p.2)
          (fun j hj ↦ ?_) (fun p hp ↦ ?_) (fun j _ ↦ Fin.insertNth_self_removeNth s j)
          (fun p _ ↦ by ext <;> simp [Fin.insertNth_apply_same, Fin.removeNth_insertNth])
          (fun j _ ↦ ?_)).trans
          (Finset.sum_sigma' (pnatIcc ℓ) (fun n ↦ momentumComps d (ℓ - n))
            (fun n j' ↦ op n * ((∏ t, (1 / (j' t : ℂ))) • modeProd op j'))).symm
        · simp only [mem_momentumComps_iff, Finset.mem_sigma, mem_pnatIcc_iff] at hj ⊢
          have hsum := Fin.add_sum_removeNth s (fun t ↦ (j t : ℕ))
          rw [hj.2] at hsum; change (j s : ℕ) + ∑ r, (s.removeNth j r : ℕ) = ℓ at hsum
          refine ⟨by omega, fun t ↦ ?_, by omega⟩
          have hle := Finset.single_le_sum (f := fun r ↦ (s.removeNth j r : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t); omega
        · simp only [Finset.mem_sigma, mem_momentumComps_iff, mem_pnatIcc_iff] at hp ⊢
          have hsum := Fin.add_sum_removeNth s
            (fun t ↦ ((s.insertNth (α := fun _ ↦ ℕ+) p.1 p.2 t : ℕ+) : ℕ))
          change (s.insertNth (α := fun _ ↦ ℕ+) p.1 p.2 s : ℕ) +
              ∑ x, (s.removeNth (s.insertNth (α := fun _ ↦ ℕ+) p.1 p.2) x : ℕ) =
            ∑ t, (s.insertNth (α := fun _ ↦ ℕ+) p.1 p.2 t : ℕ) at hsum
          rw [Fin.insertNth_apply_same, Fin.removeNth_insertNth] at hsum
          refine ⟨fun t ↦ ?_, by omega⟩
          induction t using s.succAboveCases with
          | x => simpa [Fin.insertNth_apply_same] using hp.1
          | p t =>
            simpa [Fin.insertNth_apply_succAbove] using le_trans (hp.2.1 t) (Nat.sub_le _ _)
        · have hjs : (j s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j s).ne_zero
          rw [← Fin.mul_prod_removeNth s (fun t ↦ (1 / (j t : ℂ))), ← mul_assoc,
            mul_one_div_cancel hjs, one_mul]
          have hmp : modeProd op j = op (j s) * modeProd op (s.removeNth j) := by
            simpa [Fin.insertNth_self_removeNth] using
              modeProd_insertNth hop s (j s) (s.removeNth j)
          rw [hmp, ← mul_smul_comm]; rfl
      rw [smul_comm, hmulℓ]
      simp_rw [hfix, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      congr 1; rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have hdf : (d.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      push_cast at hd1 ⊢; field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt : ℓ - n < ℓ := by have := mem_pnatIcc_iff.mp hn; have := n.pos; omega
  rw [← Finset.mul_sum, ← dExpSeries_eq_sum_range op α hlt]

private lemma intCast_smul_dExpInt {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) (α : ℂ) (m : ℤ) {N : ℕ} (hN : m ≤ N) :
    (m : ℂ) • dExpInt op α m = ∑ n ∈ pnatIcc N, (α • op n) * dExpInt op α (m - n) := by
  by_cases hm : 0 < m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [← Finset.sum_subset (s₁ := pnatIcc k) (s₂ := pnatIcc N)
      (fun n hn ↦ mem_pnatIcc_iff.mpr ((mem_pnatIcc_iff.mp hn).trans (by omega)))
      fun n _ hn ↦ by
        simp only [mem_pnatIcc_iff, not_le] at hn
        simp only [dExpInt_def, not_le.mpr (by omega : (k : ℤ) - n < 0), ↓reduceIte, mul_zero]]
    simp only [dExpInt_def, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.cast_natCast]
    rw [natCast_smul_dExpSeries hop α (by omega : 0 < k)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : (n : ℕ) ≤ k := mem_pnatIcc_iff.mp hn
    simp only [show 0 ≤ (k : ℤ) - n by omega, ↓reduceIte,
      show ((k : ℤ) - n).toNat = k - n by omega]
  · have hm0 : m ≤ 0 := not_lt.mp hm
    have hL : (m : ℂ) • dExpInt op α m = 0 := by
      rcases eq_or_lt_of_le hm0 with rfl | hlt
      · simp
      · simp only [dExpInt_def, not_le.mpr hlt, ↓reduceIte, smul_zero]
    rw [hL, Finset.sum_eq_zero]; intro n _
    simp only [dExpInt_def, not_le.mpr (by have := n.pos; omega : m - n < 0), ↓reduceIte,
      mul_zero]

private lemma op_modeProd_comm {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) (a : ℕ+) :
    ∀ {k : ℕ} (j : Fin k → ℕ+), op a * modeProd op j = modeProd op j * op a
  | 0, _ => by simp
  | k + 1, j => by
    have ih := op_modeProd_comm hop a (fun t ↦ j t.succ)
    rw [modeProd_succ, ← mul_assoc, hop a (j 0), mul_assoc, ih, ← mul_assoc]

private lemma op_dExpSeries_comm {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) (a : ℕ+) (α : ℂ) (ℓ : ℕ) :
    op a * dExpSeries op α ℓ = dExpSeries op α ℓ * op a := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · simp only [dExpSeries_of_ne_zero _ _ hℓ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, op_modeProd_comm hop a]

private lemma annihilMode_dPlus_comm (q : ℕ) (n : ℕ+) (ℓ : ℤ) :
    annihilMode n * DPlus q ℓ = DPlus q ℓ * annihilMode n := by
  by_cases hℓ : 0 ≤ ℓ
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ
    simpa [dPlus_def, dExpInt_def] using
      op_dExpSeries_comm annihilMode_comm n (-(Real.sqrt q : ℂ)) m
  · simp [dPlus_of_neg q (not_le.mp hℓ)]

private lemma dExpSeries_comm {op : ℕ+ → Module.End ℂ VirtualFockCore}
    (hop : ∀ a b, op a * op b = op b * op a) (α β : ℂ) (m k : ℕ) :
    dExpSeries op α m * dExpSeries op β k = dExpSeries op β k * dExpSeries op α m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      suffices h : (m : ℂ) • (dExpSeries op α m * dExpSeries op β k) =
          (m : ℂ) • (dExpSeries op β k * dExpSeries op α m) by
        rw [← inv_smul_smul₀ hm0 (_ * _), h, inv_smul_smul₀ hm0]
      rw [← smul_mul_assoc, ← mul_smul_comm,
        natCast_smul_dExpSeries hop α (Nat.pos_of_ne_zero hm), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnl : (n : ℕ) ≤ m := mem_pnatIcc_iff.mp hn
      rw [mul_assoc, ih (m - n) (by have := n.pos; omega), ← mul_assoc, smul_mul_assoc,
        op_dExpSeries_comm hop n β k, ← mul_smul_comm, mul_assoc]

/-- $D_\ell^+$ operators commute pairwise: $D_m^+ D_k^+ = D_k^+ D_m^+$. -/
theorem dPlus_comm (q : ℕ) (m k : ℤ) : DPlus q m * DPlus q k = DPlus q k * DPlus q m := by
  by_cases hm : 0 ≤ m <;> by_cases hk : 0 ≤ k <;>
    simp [dPlus_def, dExpInt_def, hm, hk, dExpSeries_comm annihilMode_comm]

/-- $D_\ell^-$ operators commute pairwise: $D_m^- D_k^- = D_k^- D_m^-$. -/
theorem dMinus_comm (q : ℕ) (m k : ℤ) : DMinus q m * DMinus q k = DMinus q k * DMinus q m := by
  by_cases hm : 0 ≤ m <;> by_cases hk : 0 ≤ k <;>
    simp [dMinus_def, dExpInt_def, hm, hk, dExpSeries_comm createMode_comm]

/-- Commutation relation $a_n D_\ell^- = D_\ell^- a_n + \sqrt{q} D_{\ell - n}^-$. -/
theorem annihilMode_mul_dMinus (q : ℕ) (n : ℕ+) (ℓ : ℤ) :
    annihilMode n * DMinus q ℓ =
      DMinus q ℓ * annihilMode n + (Real.sqrt q : ℂ) • DMinus q (ℓ - n) := by
  by_cases hℓ : 0 ≤ ℓ
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ
    clear hℓ
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Nat.cast_zero, dMinus_of_neg q (by have := n.pos; omega : (0 : ℤ) - n < 0)]; simp
      · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        suffices hmul : (m : ℂ) • (annihilMode n * DMinus q (m : ℤ)) =
            (m : ℂ) • (DMinus q (m : ℤ) * annihilMode n +
              (Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - n)) by
          rw [← inv_smul_smul₀ hm0 (_ * _), hmul, inv_smul_smul₀ hm0]
        have hrec : (m : ℂ) • DMinus q (m : ℤ) =
            ∑ r ∈ pnatIcc m, ((Real.sqrt q : ℂ) • createMode r) * DMinus q ((m : ℤ) - r) := by
          simpa [dMinus_def] using
            intCast_smul_dExpInt createMode_comm (Real.sqrt q : ℂ) (m : ℤ) (N := m) le_rfl
        rw [← mul_smul_comm, smul_add, ← smul_mul_assoc, hrec, Finset.mul_sum, Finset.sum_mul]
        have hstep : ∀ r ∈ pnatIcc m,
            annihilMode n * (((Real.sqrt q : ℂ) • createMode r) * DMinus q ((m : ℤ) - r)) =
            ((Real.sqrt q : ℂ) • createMode r) * DMinus q ((m : ℤ) - r) * annihilMode n +
            ((if r = n then (r : ℂ) else 0) • ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - r)) +
              ((Real.sqrt q : ℂ) • createMode r) *
                ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - r - n))) := fun r hr ↦ by
          have hrle : (r : ℕ) ≤ m := mem_pnatIcc_iff.mp hr
          have hcr := annihilMode_createMode_commutator n r; rw [sub_eq_iff_eq_add] at hcr
          rw [← mul_assoc, mul_smul_comm, hcr, smul_add, add_mul]
          have hih : annihilMode n * DMinus q ((m : ℤ) - r) =
              DMinus q ((m : ℤ) - r) * annihilMode n +
              (Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - r - n) := by
            simpa [show ((m - r : ℕ) : ℤ) = (m : ℤ) - r by omega] using
              ih (m - r) (by have := r.pos; omega)
          simp only [smul_mul_assoc, mul_assoc, hih, mul_add, smul_add, mul_smul_comm, one_mul,
            ← add_assoc]
          refine congrArg (· + _) ?_
          rw [add_comm]; congr 1
          by_cases hnr : n = r
          · subst hnr; simp [smul_comm]
          · simp [hnr, Ne.symm hnr]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
        congr 1
        by_cases hnm : (n : ℕ) ≤ m
        · have h1 : (∑ r ∈ pnatIcc m, (if r = n then (r : ℂ) else 0) •
              ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - r))) =
              (n : ℂ) • ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - n)) := by
            rw [Finset.sum_eq_single n (fun _ _ h ↦ by simp [h])
              (fun h ↦ absurd (mem_pnatIcc_iff.mpr hnm) h)]; simp
          have h2 : (∑ r ∈ pnatIcc m, ((Real.sqrt q : ℂ) • createMode r) *
                ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - r - n))) =
              ((m : ℂ) - n) • ((Real.sqrt q : ℂ) • DMinus q ((m : ℤ) - n)) := by
            have hrec2 := intCast_smul_dExpInt createMode_comm (Real.sqrt q : ℂ)
              ((m : ℤ) - n) (N := m) (by omega)
            simp only [dMinus_def] at *; push_cast at hrec2
            simp_rw [mul_smul_comm, ← Finset.smul_sum, show ∀ r : ℕ+,
              (m : ℤ) - r - n = (m : ℤ) - n - r from fun _ ↦ by ring]
            rw [← hrec2, smul_comm]
          rw [h1, h2, ← add_smul, smul_smul, add_sub_cancel, ← smul_smul]
        · rw [dMinus_of_neg q (by omega), smul_zero, smul_zero, Finset.sum_eq_zero,
            Finset.sum_eq_zero, add_zero]
          · intro r hr; have := mem_pnatIcc_iff.mp hr
            rw [dMinus_of_neg q (by omega), smul_zero, mul_zero]
          · intro r hr; have := mem_pnatIcc_iff.mp hr
            simp [show r ≠ n from fun h ↦ hnm (h ▸ this)]
  · simp [dMinus_of_neg q (not_le.mp hℓ), dMinus_of_neg q (by omega : ℓ - n < 0)]

private lemma sum_neg_one_pow_mul_choose (r n : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), (-1 : ℂ) ^ ℓ * ((r + 1).choose ℓ : ℂ) =
      (-1 : ℂ) ^ n * (r.choose n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ r n, Nat.cast_add, pow_succ]; ring

private lemma neg_mul_sum_choose (q s : ℕ) :
    -(q : ℂ) * ∑ ℓ ∈ Finset.range (min (q + 1) s), (-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) =
      (-1 : ℂ) ^ s * (s : ℂ) * (q.choose s : ℂ) := by
  rcases q with _ | q <;> rcases s with _ | s
  · simp
  · simp
  · simp
  · have hmin : min (q + 2) (s + 1) = min (q + 1) s + 1 := by omega
    rw [hmin, sum_neg_one_pow_mul_choose]
    by_cases hsq : s ≤ q
    · rw [min_eq_right (by omega)]
      have hch : ((q + 1 : ℕ) : ℂ) * (q.choose s : ℂ) =
          ((q + 1).choose (s + 1) : ℂ) * ((s + 1 : ℕ) : ℂ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq q s
      rw [pow_succ]; linear_combination -(-1 : ℂ) ^ s * hch
    · rw [min_eq_left (by omega : q + 1 ≤ s), Nat.choose_eq_zero_of_lt (by omega),
        Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Exchange relation for $D_m^+ D_k^-$:
$D_m^+ D_k^- = \sum_{\ell=0}^q (-1)^\ell \binom{q}{\ell} D_{k-\ell}^- D_{m-\ell}^+$. -/
theorem dPlus_mul_dMinus (q : ℕ) (m k : ℤ) :
    DPlus q m * DMinus q k = ∑ ℓ ∈ Finset.range (q + 1),
      ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ)) • (DMinus q (k - ℓ) * DPlus q (m - ℓ)) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    clear hm
    induction m using Nat.strong_induction_on generalizing k with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero, dPlus_zero, one_mul, Finset.sum_range_succ']
        have hz : ∑ x ∈ Finset.range q, ((-1 : ℂ) ^ (x + 1) * (q.choose (x + 1) : ℂ)) •
            (DMinus q (k - ↑(x + 1)) * DPlus q (0 - ↑(x + 1))) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [dPlus_of_neg q (by omega : (0 : ℤ) - ↑(x + 1) < 0), mul_zero, smul_zero]
        simpa using hz
      · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        suffices hmul : (m : ℂ) • (DPlus q (m : ℤ) * DMinus q k) =
            (m : ℂ) • ∑ ℓ ∈ Finset.range (q + 1),
              ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ)) • (DMinus q (k - ℓ) * DPlus q ((m : ℤ) - ℓ)) by
          rw [← inv_smul_smul₀ hmC (_ * _), hmul, inv_smul_smul₀ hmC]
        have hrec : (m : ℂ) • DPlus q (m : ℤ) =
            ∑ n ∈ pnatIcc m,
              ((-(Real.sqrt q : ℂ)) • annihilMode n) * DPlus q ((m : ℤ) - n) :=
          intCast_smul_dExpInt annihilMode_comm (-(Real.sqrt q : ℂ)) (m : ℤ) (N := m) le_rfl
        rw [← smul_mul_assoc, hrec, Finset.sum_mul]
        have hstep : ∀ n ∈ pnatIcc m,
            (((-(Real.sqrt q : ℂ)) • annihilMode n) * DPlus q ((m : ℤ) - n)) * DMinus q k =
            ∑ ℓ ∈ Finset.range (q + 1), ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ)) •
              (DMinus q (k - ℓ) * (((-(Real.sqrt q : ℂ)) • annihilMode n) *
                DPlus q ((m : ℤ) - ℓ - n))) +
            ∑ ℓ ∈ Finset.range (q + 1),
              ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) * -(q : ℂ)) •
                (DMinus q (k - ((n : ℕ) + ℓ : ℕ)) * DPlus q ((m : ℤ) - ((n : ℕ) + ℓ : ℕ))) := by
          intro n hn
          have hnle : (n : ℕ) ≤ m := mem_pnatIcc_iff.mp hn
          have hih : DPlus q ((m : ℤ) - n) * DMinus q k = ∑ ℓ ∈ Finset.range (q + 1),
              ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ)) •
                (DMinus q (k - ℓ) * DPlus q ((m : ℤ) - n - ℓ)) := by
            simpa [show ((m - n : ℕ) : ℤ) = (m : ℤ) - n by omega] using
              ih (m - n) (by have := n.pos; omega) k
          rw [mul_assoc, hih, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_comm (-(Real.sqrt q : ℂ)) ((-1 : ℂ) ^ ℓ * _),
            ← mul_assoc, annihilMode_mul_dMinus, add_mul, smul_add, smul_add]
          congr 1
          · rw [smul_mul_assoc, mul_smul_comm, mul_assoc,
              show (m : ℤ) - n - ℓ = (m : ℤ) - ℓ - n by ring]
          · rw [smul_smul, smul_mul_assoc, smul_smul]
            have hsq : (-(Real.sqrt q : ℂ)) * Real.sqrt q = -(q : ℂ) := by
              rw [neg_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]; simp
            rw [show k - ℓ - n = k - ((n : ℕ) + ℓ : ℕ) by push_cast; ring,
              show (m : ℤ) - n - ℓ = (m : ℤ) - ((n : ℕ) + ℓ : ℕ) by push_cast; ring,
              mul_assoc _ (-(Real.sqrt q : ℂ)), hsq]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have hT1 : (∑ n ∈ pnatIcc m, ∑ ℓ ∈ Finset.range (q + 1),
              ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ)) • (DMinus q (k - ℓ) *
                (((-(Real.sqrt q : ℂ)) • annihilMode n) * DPlus q ((m : ℤ) - ℓ - n)))) =
            ∑ ℓ ∈ Finset.range (q + 1),
              (((m : ℤ) - ℓ : ℂ) * ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ))) •
              (DMinus q (k - ℓ) * DPlus q ((m : ℤ) - ℓ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hrec3 := intCast_smul_dExpInt annihilMode_comm (-(Real.sqrt q : ℂ))
            ((m : ℤ) - ℓ) (N := m) (by omega)
          simp only [dPlus_def] at *; push_cast at hrec3 ⊢
          rw [← Finset.smul_sum, ← Finset.mul_sum, ← hrec3, mul_smul_comm, smul_smul,
            mul_comm ((m : ℂ) - ℓ)]
        have hT2 : (∑ n ∈ pnatIcc m, ∑ ℓ ∈ Finset.range (q + 1),
              ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) * -(q : ℂ)) •
                (DMinus q (k - ((n : ℕ) + ℓ : ℕ)) *
                  DPlus q ((m : ℤ) - ((n : ℕ) + ℓ : ℕ)))) =
            ∑ s ∈ Finset.range (q + 1), ((s : ℂ) * ((-1 : ℂ) ^ s * (q.choose s : ℂ))) •
              (DMinus q (k - s) * DPlus q ((m : ℤ) - s)) := by
          rw [Finset.sum_comm]
          have hreidx : ∀ ℓ ∈ Finset.range (q + 1),
              (∑ n ∈ pnatIcc m, ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) * -(q : ℂ)) •
                (DMinus q (k - ((n : ℕ) + ℓ : ℕ)) *
                  DPlus q ((m : ℤ) - ((n : ℕ) + ℓ : ℕ)))) =
              ∑ s ∈ Finset.range (m + 1), if ℓ < s then
                ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) * -(q : ℂ)) •
                  (DMinus q (k - s) * DPlus q ((m : ℤ) - s)) else 0 := fun ℓ _ ↦ by
            conv_lhs => rw [← Finset.sum_filter_of_ne (s := pnatIcc m)
              (p := fun n ↦ (n : ℕ) + ℓ ≤ m) fun n _ hne ↦ by
                by_contra hgt; apply hne
                rw [dPlus_of_neg q (by omega : (m : ℤ) - ((n : ℕ) + ℓ : ℕ) < 0), mul_zero,
                  smul_zero]]
            rw [← Finset.sum_filter]
            let invFn : ℕ → ℕ+ := fun s ↦
              ⟨max 1 (s - ℓ), Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩
            have hj_mem : ∀ s ∈ (Finset.range (m + 1)).filter (ℓ < ·),
                invFn s ∈ (pnatIcc m).filter (fun n : ℕ+ ↦ (n : ℕ) + ℓ ≤ m) := by
              intro s hs
              rw [Finset.mem_filter, Finset.mem_range] at hs
              rw [Finset.mem_filter, mem_pnatIcc_iff]
              change max 1 (s - ℓ) ≤ m ∧ max 1 (s - ℓ) + ℓ ≤ m
              omega
            apply Finset.sum_nbij' (fun n : ℕ+ ↦ (n : ℕ) + ℓ) invFn
            · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
              exact ⟨by omega, by have := n.pos; omega⟩
            · exact hj_mem
            · intro n _; apply PNat.coe_inj.mp; dsimp [invFn]; have := n.pos; omega
            · intro s hs; simp only [Finset.mem_filter] at hs; dsimp [invFn]; omega
            · intro _ _; rfl
          rw [Finset.sum_congr rfl hreidx, Finset.sum_comm]
          have hfiber : ∀ s ∈ Finset.range (m + 1),
              (∑ ℓ ∈ Finset.range (q + 1), if ℓ < s then
                ((-1 : ℂ) ^ ℓ * (q.choose ℓ : ℂ) * -(q : ℂ)) •
                  (DMinus q (k - s) * DPlus q ((m : ℤ) - s)) else 0) =
              ((s : ℂ) * ((-1 : ℂ) ^ s * (q.choose s : ℂ))) •
                (DMinus q (k - s) * DPlus q ((m : ℤ) - s)) := fun s _ ↦ by
            rw [← Finset.sum_filter, show (Finset.range (q + 1)).filter (· < s) =
                Finset.range (min (q + 1) s) from by ext ℓ; simp, ← Finset.sum_smul]
            congr 1; rw [← Finset.sum_mul, mul_comm _ (-(q : ℂ)), neg_mul_sum_choose q s]; ring
          rw [Finset.sum_congr rfl hfiber]
          refine Finset.sum_congr_of_eq_on_inter (fun s _ hs2 ↦ ?_) (fun s _ hs2 ↦ ?_)
            (fun _ _ _ ↦ rfl)
          · rw [Finset.mem_range, not_lt] at hs2; simp [Nat.choose_eq_zero_of_lt hs2]
          · rw [Finset.mem_range, not_lt] at hs2
            rw [dPlus_of_neg q (by omega : (m : ℤ) - s < 0), mul_zero, smul_zero]
        rw [hT1, hT2, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← add_smul, smul_smul]; congr 1; push_cast; ring
  · rw [dPlus_of_neg q (not_le.mp hm), zero_mul]
    exact (Finset.sum_eq_zero fun ℓ _ ↦ by
      rw [dPlus_of_neg q (by omega : m - (ℓ : ℤ) < 0), mul_zero, smul_zero]).symm

private lemma dPlus_eq_zero_of_outside (q : ℕ) {ℓ : ℤ} {x : VirtualFockCore}
    (h : ℓ < 0 ∨ (maxMomentum x : ℤ) < ℓ) : DPlus q ℓ x = 0 :=
  h.elim (fun h1 ↦ by simp [dPlus_of_neg q h1]) (dPlus_eq_zero_of_maxMomentum_lt q)

private lemma dPlus_ne_zero_bounds {q : ℕ} {ℓ : ℤ} {x : VirtualFockCore}
    (h : DPlus q ℓ x ≠ 0) : 0 ≤ ℓ ∧ ℓ ≤ maxMomentum x := by
  by_contra hne; rw [not_and_or, not_le, not_le] at hne
  exact h (dPlus_eq_zero_of_outside q hne)

private lemma linearMap_tsum_of_box {f : ℤ → VirtualFockCore} (a b : ℤ)
    (hf : ∀ ℓ : ℤ, f ℓ ≠ 0 → a ≤ ℓ ∧ ℓ ≤ b) (T : Module.End ℂ VirtualFockCore) :
    T (∑' ℓ : ℤ, f ℓ) = ∑' ℓ : ℤ, T (f ℓ) := by
  have h1 : ∀ ℓ ∉ Finset.Icc a b, f ℓ = 0 := fun ℓ h ↦ by
    by_contra h0; exact h (Finset.mem_Icc.mpr (hf ℓ h0))
  rw [tsum_eq_sum h1, map_sum, tsum_eq_sum fun ℓ h ↦ by rw [h1 ℓ h, map_zero]]

private lemma tsum_smul_of_box {f : ℤ → VirtualFockCore} (a b : ℤ)
    (hf : ∀ ℓ : ℤ, f ℓ ≠ 0 → a ≤ ℓ ∧ ℓ ≤ b) (c : ℂ) :
    (∑' ℓ : ℤ, c • f ℓ) = c • ∑' ℓ : ℤ, f ℓ := by
  simpa using (linearMap_tsum_of_box a b hf (c • (1 : Module.End ℂ VirtualFockCore))).symm

private lemma tsum_finset_sum_of_box {F : ℕ → ℤ → VirtualFockCore} (s : Finset ℕ) (a b : ℤ)
    (hF : ∀ n ∈ s, ∀ ℓ : ℤ, F n ℓ ≠ 0 → a ≤ ℓ ∧ ℓ ≤ b) :
    (∑' ℓ : ℤ, ∑ n ∈ s, F n ℓ) = ∑ n ∈ s, ∑' ℓ : ℤ, F n ℓ := by
  have h1 : ∀ ℓ ∉ Finset.Icc a b, (∑ n ∈ s, F n ℓ) = 0 := fun ℓ h ↦
    Finset.sum_eq_zero fun n hn ↦ by
      by_contra h0; exact h (Finset.mem_Icc.mpr (hF n hn ℓ h0))
  rw [tsum_eq_sum h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun n hn ↦ (tsum_eq_sum fun ℓ h ↦ by
    by_contra h0; exact h (Finset.mem_Icc.mpr (hF n hn ℓ h0))).symm

/-- Vertex-operator exchange identity on vectors: $W_m W_k x = (-1)^q W_{k-q} W_{m+q} x$. -/
theorem wOp_wOp_apply (q : ℕ) (m k : ℤ) (x : VirtualFockCore) :
    WOp q m (WOp q k x) = (-1 : ℂ) ^ q • WOp q (k - q) (WOp q (m + q) x) := by
  set M := maxMomentum x
  set M₁ := (Finset.Icc 0 (M : ℤ)).sup fun ℓ ↦ maxMomentum (DPlus q ℓ x)
  have hbox_x : ∀ {ℓ : ℤ} {T : Module.End ℂ VirtualFockCore},
      T (DPlus q ℓ x) ≠ 0 → 0 ≤ ℓ ∧ ℓ ≤ M :=
    fun h ↦ dPlus_ne_zero_bounds fun h0 ↦ h (by rw [h0, map_zero])
  have hbox_dpx : ∀ {ℓ ℓ' : ℤ}, DPlus q ℓ' (DPlus q ℓ x) ≠ 0 →
      0 ≤ ℓ ∧ ℓ ≤ M ∧ 0 ≤ ℓ' ∧ ℓ' ≤ M₁ := fun {ℓ ℓ'} h ↦ by
    have h1 := dPlus_ne_zero_bounds (q := q) (ℓ := ℓ) (x := x) fun h0 ↦ h (by rw [h0, map_zero])
    have h2 := dPlus_ne_zero_bounds h
    have hle : maxMomentum (DPlus q ℓ x) ≤ M₁ :=
      Finset.le_sup (f := fun ℓ ↦ maxMomentum (DPlus q ℓ x)) (Finset.mem_Icc.mpr h1)
    exact ⟨h1.1, h1.2, h2.1, le_trans h2.2 (Int.ofNat_le.mpr hle)⟩
  rw [wOp_apply_eq_tsum q k x, linearMap_tsum_of_box 0 M (fun _ h ↦ hbox_x h)]
  simp_rw [wOp_apply_eq_tsum q m (DMinus q _ (DPlus q _ x)), ← mul_apply_eq_comp (DPlus q _),
    dPlus_mul_dMinus, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, map_sum, map_smul]
  have hswap1 : ∀ ℓ : ℤ, (∑' ℓ' : ℤ, ∑ n ∈ Finset.range (q + 1),
      ((-1 : ℂ) ^ n * (q.choose n : ℂ)) •
        DMinus q (m + ℓ') (DMinus q (k + ℓ - n) (DPlus q (ℓ' - n) (DPlus q ℓ x)))) =
      ∑ n ∈ Finset.range (q + 1), ∑' ℓ' : ℤ, ((-1 : ℂ) ^ n * (q.choose n : ℂ)) •
        DMinus q (k + ℓ - n) (DMinus q (m + ℓ') (DPlus q ℓ (DPlus q (ℓ' - n) x))) := fun ℓ ↦ by
    rw [tsum_finset_sum_of_box _ 0 (M₁ + q) fun n hn ℓ' h ↦ by
      have hn' := Finset.mem_range.mp hn
      have hb := hbox_dpx (ℓ := ℓ) (ℓ' := ℓ' - n)
        fun h0 ↦ h (by rw [h0, map_zero, map_zero, smul_zero])
      exact ⟨by omega, by omega⟩]
    refine Finset.sum_congr rfl fun n _ ↦ tsum_congr fun ℓ' ↦ congrArg _ ?_
    rw [← mul_apply_eq_comp (DMinus q _), dMinus_comm, mul_apply_eq_comp,
      ← mul_apply_eq_comp (DPlus q _), dPlus_comm, mul_apply_eq_comp]
  simp_rw [hswap1]
  rw [tsum_finset_sum_of_box _ 0 M fun n _ ↦ fun ℓ h ↦ by
    by_contra hne; rw [not_and_or, not_le, not_le] at hne
    exact h ((tsum_congr fun ℓ' ↦ by
      rw [← mul_apply_eq_comp (DPlus q _), dPlus_comm, mul_apply_eq_comp,
        dPlus_eq_zero_of_outside q hne, map_zero, map_zero, map_zero,
        smul_zero]).trans tsum_zero)]
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  have hshift : ∀ n ∈ Finset.range (q + 1),
      (∑' ℓ : ℤ, ∑' ℓ' : ℤ, ((-1 : ℂ) ^ (q - n) * (q.choose (q - n) : ℂ)) •
        DMinus q (k + ℓ - ((q - n : ℕ) : ℤ))
          (DMinus q (m + ℓ') (DPlus q ℓ (DPlus q (ℓ' - ((q - n : ℕ) : ℤ)) x)))) =
      (-1 : ℂ) ^ q • ∑' ℓ : ℤ, ∑' ℓ' : ℤ, ((-1 : ℂ) ^ n * (q.choose n : ℂ)) •
        DMinus q (k + ℓ) (DMinus q (m + q + ℓ' - n) (DPlus q (ℓ + q - n) (DPlus q ℓ' x))) := by
    intro n hn
    have hnq : n ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hcoef : (-1 : ℂ) ^ (q - n) * (q.choose (q - n) : ℂ) =
        (-1 : ℂ) ^ q * ((-1 : ℂ) ^ n * (q.choose n : ℂ)) := by
      rw [Nat.choose_symm hnq, ← mul_assoc]; congr 1
      have h1 : (-1 : ℂ) ^ q = (-1 : ℂ) ^ (q - n) * (-1 : ℂ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hnq]
      rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    have hsplit_inner : ∀ ℓ : ℤ,
        (∑' ℓ' : ℤ, ((-1 : ℂ) ^ (q - n) * (q.choose (q - n) : ℂ)) •
          DMinus q (k + ℓ - ((q - n : ℕ) : ℤ))
            (DMinus q (m + ℓ') (DPlus q ℓ (DPlus q (ℓ' - ((q - n : ℕ) : ℤ)) x)))) =
        (-1 : ℂ) ^ q • ∑' ℓ' : ℤ, ((-1 : ℂ) ^ n * (q.choose n : ℂ)) •
          DMinus q (k + ℓ - ((q - n : ℕ) : ℤ))
            (DMinus q (m + ℓ') (DPlus q ℓ (DPlus q (ℓ' - ((q - n : ℕ) : ℤ)) x))) := fun ℓ ↦ by
      rw [← tsum_smul_of_box 0 (M₁ + q) (fun ℓ' h ↦ by
        have hb := hbox_dpx (ℓ := ℓ) (ℓ' := ℓ' - ((q - n : ℕ) : ℤ)) fun h0 ↦ h <| by
          rw [← mul_apply_eq_comp (DPlus q ℓ), dPlus_comm, mul_apply_eq_comp, h0,
            map_zero, map_zero, smul_zero]
        exact ⟨by omega, by omega⟩)]
      refine tsum_congr fun ℓ' ↦ ?_
      rw [hcoef, mul_smul]
    simp_rw [hsplit_inner]
    rw [tsum_smul_of_box 0 M (fun ℓ h ↦ by
      by_contra hne; rw [not_and_or, not_le, not_le] at hne
      apply h; refine (tsum_congr fun ℓ' ↦ ?_).trans tsum_zero
      rw [← mul_apply_eq_comp (DPlus q _), dPlus_comm, mul_apply_eq_comp,
        dPlus_eq_zero_of_outside q hne, map_zero, map_zero, map_zero, smul_zero])]
    congr 1
    rw [← (Equiv.addRight ((q - n : ℕ) : ℤ)).tsum_eq]
    refine tsum_congr fun ℓ ↦ ?_
    rw [← (Equiv.addRight ((q - n : ℕ) : ℤ)).tsum_eq]
    refine tsum_congr fun ℓ' ↦ ?_
    simp only [Equiv.coe_addRight]
    rw [show k + (ℓ + ((q - n : ℕ) : ℤ)) - ((q - n : ℕ) : ℤ) = k + ℓ by ring,
      show m + (ℓ' + ((q - n : ℕ) : ℤ)) = m + q + ℓ' - n by omega,
      show ℓ + ((q - n : ℕ) : ℤ) = ℓ + q - n by omega,
      show ℓ' + ((q - n : ℕ) : ℤ) - ((q - n : ℕ) : ℤ) = ℓ' by ring]
  rw [Finset.sum_congr rfl hshift, ← Finset.smul_sum]
  congr 1
  rw [← tsum_finset_sum_of_box _ (-q) M₁ fun n hn ℓ h ↦ by
    have hn' := Finset.mem_range.mp hn
    by_contra hne; apply h; refine (tsum_congr fun ℓ' ↦ ?_).trans tsum_zero
    by_contra h0
    have hb := hbox_dpx (ℓ := ℓ') (ℓ' := ℓ + q - n)
      fun h1 ↦ h0 (by rw [h1, map_zero, map_zero, smul_zero])
    omega]
  have hswap2 : ∀ ℓ : ℤ, (∑ n ∈ Finset.range (q + 1), ∑' ℓ' : ℤ,
      ((-1 : ℂ) ^ n * (q.choose n : ℂ)) •
        DMinus q (k + ℓ) (DMinus q (m + q + ℓ' - n) (DPlus q (ℓ + q - n) (DPlus q ℓ' x)))) =
      ∑' ℓ' : ℤ,
        DMinus q (k + ℓ) (DPlus q (ℓ + q) (DMinus q (m + q + ℓ') (DPlus q ℓ' x))) := by
    intro ℓ
    rw [← tsum_finset_sum_of_box _ 0 M fun n _ ℓ' h ↦ by
      by_contra hne; rw [not_and_or, not_le, not_le] at hne
      apply h; rw [dPlus_eq_zero_of_outside q hne, map_zero, map_zero, map_zero, smul_zero]]
    refine tsum_congr fun ℓ' ↦ ?_
    simp_rw [← map_smul, ← map_sum]
    congr 1
    simpa [mul_apply_eq_comp] using
      (congrArg (· (DPlus q ℓ' x)) (dPlus_mul_dMinus q (ℓ + q) (m + q + ℓ'))).symm
  simp_rw [hswap2]
  rw [wOp_apply_eq_tsum q (k - q) (WOp q (m + q) x), ← (Equiv.addRight (-q : ℤ)).tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  simp only [Equiv.coe_addRight, show k + (ℓ + (-q : ℤ)) = (k - q) + ℓ by ring,
    show ℓ + (-q : ℤ) + q = ℓ by ring]
  rw [← linearMap_tsum_of_box 0 M
      (fun ℓ' h ↦ hbox_x (T := DPlus q ℓ * DMinus q (m + q + ℓ'))
        (by simpa [mul_apply_eq_comp] using h))
      (DMinus q ((k - q) + ℓ)),
    ← linearMap_tsum_of_box 0 M (fun _ h ↦ hbox_x h) (DPlus q ℓ),
    ← wOp_apply_eq_tsum q (m + q) x]

/-- Vertex-operator exchange identity $W_m W_k = (-1)^q W_{k-q} W_{m+q}$ on `VirtualFockCore`. -/
theorem wOp_mul_wOp (q : ℕ) (m k : ℤ) :
    WOp q m * WOp q k = (-1 : ℂ) ^ q • (WOp q (k - q) * WOp q (m + q)) :=
  LinearMap.ext fun x ↦ wOp_wOp_apply q m k x

/-- Commutation relation $a_n W_m x = W_m a_n x + \sqrt{q} W_{m-n} x$ on vectors. -/
theorem annihilMode_wOp_apply (q : ℕ) (n : ℕ+) (m : ℤ) (x : VirtualFockCore) :
    annihilMode n (WOp q m x) =
      WOp q m (annihilMode n x) + (Real.sqrt q : ℂ) • WOp q (m - n) x := by
  rw [wOp_apply_eq_sum q m x (le_max_left _ (maxMomentum (annihilMode n x))),
    wOp_apply_eq_sum q m (annihilMode n x) (le_max_right _ _),
    wOp_apply_eq_sum q (m - n) x (le_max_left _ _), map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have h1 := congrArg (· (DPlus q ℓ x)) (annihilMode_mul_dMinus q n (m + ℓ))
  have h2 := congrArg (· x) (annihilMode_dPlus_comm q n ℓ)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply] at h1 h2
  rw [h1, h2, show m + ℓ - n = m - n + ℓ by omega]

/-- Commutation relation $a_n W_m = W_m a_n + \sqrt{q} W_{m-n}$ on `VirtualFockCore`. -/
theorem annihilMode_mul_wOp (q : ℕ) (n : ℕ+) (m : ℤ) :
    annihilMode n * WOp q m = WOp q m * annihilMode n + (Real.sqrt q : ℂ) • WOp q (m - n) :=
  LinearMap.ext fun x ↦ annihilMode_wOp_apply q n m x

end AlgebraicBCHAndCommutation

end

end Papers.arxiv_2601_12165
