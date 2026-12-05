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

public import Papers.arxiv_2609_38871.GeometricProlongation

/-!
# Coarse Averaging, Quasi-Interpolation, and Two-Grid Jump Decomposition (`arXiv:2609.38871`)

Formalization of the cellwise coarse-grid averaging operator `Π_H`, the cell-centered
piecewise-linear quasi-interpolant `I_H^U = P_U Π_H`, its uniform jump-norm stability and `O(H)`
discrete `L^2` approximation estimates, and the two-grid jump-norm stable decomposition onto the
coarse geometric prolongation space and enlarged vertex-patch spaces from Shubin Fu and Xiang Zhong,
*A Kernel-Aware Two-Grid Preconditioner for Cell-Centered Nearly Incompressible Elasticity*
(`arXiv:2609.38871`, `nearly-2g-arxiv.tex`).

## Main declarations

* **Coarse cellwise averaging & quasi-interpolant**: `coarseCellAvg`, `coarseCellAvg_apply`,
  `quasiInterpU`, `quasiInterpU_def`, and `quasiInterpU_apply`.
* **Uniform jump stability & `L^2` approximation**: `quasiInterpU_jump_and_l2_bound`.
* **Two-grid jump-norm decomposition**: `cellBaseVertex`, `cellBaseVertex_def`,
  `cellBaseVertex_apply`, `mem_incidentCells_cellBaseVertex`, and `twoGridJumpDecomp`.

## Source correspondence

`nearly-2g-arxiv.tex` (`arXiv:2609.38871`):

* Section 4.3 (`\label{lem:shear-decomposition}`, lines 1622–1671): `coarseCellAvg`, `quasiInterpU`,
  `quasiInterpU_jump_and_l2_bound`, `cellBaseVertex`, `mem_incidentCells_cellBaseVertex`, and
  `twoGridJumpDecomp`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_38871

/-! ### 1. Coarse Cellwise Averaging `Π_H` and Quasi-Interpolant `I_H^U` -/

section CoarseAveraging

/-- Cellwise coarse-grid average `Π_H : DispSpace d (nH * m) →ₗ[ℝ] DispSpace d nH`. -/
noncomputable def coarseCellAvg (d nH m : ℕ) :
    DispSpace d (nH * m) →ₗ[ℝ] DispSpace d nH where
  toFun v T j := (m : ℝ)⁻¹ ^ d * ∑ c ∈ Finset.univ.filter
    (fun c : Cell d (nH * m) ↦ ∀ k : Fin d, (c k).val / m = (T k).val), v c j
  map_add' _ _ := by ext T j; simp [Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := by ext T j; simp [Finset.mul_sum, mul_left_comm]

/-- Pointwise evaluation formula for `coarseCellAvg`. -/
@[simp, grind =]
theorem coarseCellAvg_apply (d nH m : ℕ) (v : DispSpace d (nH * m)) (T : Cell d nH) (j : Fin d) :
    coarseCellAvg d nH m v T j = (m : ℝ)⁻¹ ^ d * ∑ c ∈ Finset.univ.filter
      (fun c : Cell d (nH * m) ↦ ∀ k : Fin d, (c k).val / m = (T k).val), v c j := rfl

/-- Cell-centered piecewise-linear coarse quasi-interpolant `I_H^U = P_U ∘ Π_H`. -/
noncomputable def quasiInterpU (d nH m : ℕ) :
    DispSpace d (nH * m) →ₗ[ℝ] DispSpace d (nH * m) :=
  (coarseDispProlong d nH m).comp (coarseCellAvg d nH m)

/-- Definitional expansion of `quasiInterpU`. -/
theorem quasiInterpU_def (d nH m : ℕ) :
    quasiInterpU d nH m = (coarseDispProlong d nH m).comp (coarseCellAvg d nH m) := rfl

/-- Pointwise evaluation formula for `quasiInterpU`. -/
@[simp, grind =]
theorem quasiInterpU_apply (d nH m : ℕ) (v : DispSpace d (nH * m)) (c : Cell d (nH * m))
    (j : Fin d) :
    quasiInterpU d nH m v c j = coarseDispProlong d nH m (coarseCellAvg d nH m v) c j := rfl

private def fineCellEquiv (d nH m : ℕ) (hm : 1 ≤ m) :
    (Cell d nH × (Fin d → Fin m)) ≃ Cell d (nH * m) where
  toFun Tr k := ⟨(Tr.1 k).val * m + (Tr.2 k).val, by
    have := (Tr.1 k).isLt; have := (Tr.2 k).isLt
    calc (Tr.1 k).val * m + (Tr.2 k).val < (Tr.1 k).val * m + m := by omega
      _ = ((Tr.1 k).val + 1) * m := by ring
      _ ≤ nH * m := Nat.mul_le_mul_right m (by omega)⟩
  invFun c := (fun k ↦ ⟨(c k).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (c k).isLt⟩,
    fun k ↦ ⟨(c k).val % m, Nat.mod_lt _ hm⟩)
  left_inv Tr := by
    ext k
    · dsimp only; rw [mul_comm (Tr.1 k).val m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt (Tr.2 k).isLt, add_zero]
    · dsimp only; rw [mul_comm (Tr.1 k).val m, Nat.mul_add_mod, Nat.mod_eq_of_lt (Tr.2 k).isLt]
  right_inv c := funext fun k ↦ Fin.ext (by
    dsimp only; rw [mul_comm ((c k).val / m) m, Nat.div_add_mod])

private def fineTransverse {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (k : Fin d)
    (Q : { l : Fin d // l ≠ k } → Fin nH) (r : Fin d → Fin m) :
    { l : Fin d // l ≠ k } → Fin (nH * m) :=
  fun l ↦ fineCellEquiv d nH m hm (cellOnLine k Q ⟨0, hnH⟩, r) l.1

private lemma fineCellEquiv_cellOnLine_update {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (k : Fin d) (Q : { l : Fin d // l ≠ k } → Fin nH) (r : Fin d → Fin m) (I : Fin nH)
    (rk : Fin m) :
    fineCellEquiv d nH m hm (cellOnLine k Q I, Function.update r k rk) =
      cellOnLine k (fineTransverse hnH hm k Q r) ⟨I.val * m + rk.val, by
        have := I.isLt; have := rk.isLt
        calc I.val * m + rk.val < I.val * m + m := by omega
          _ = (I.val + 1) * m := by ring
          _ ≤ nH * m := Nat.mul_le_mul_right m (by omega)⟩ := by
  funext l; by_cases hl : l = k
  · subst hl; simp [fineCellEquiv]
  · simp [fineCellEquiv, fineTransverse, hl]

private lemma fineCellEquiv_cellOnLine {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (k : Fin d)
    (Q : { l : Fin d // l ≠ k } → Fin nH) (r : Fin d → Fin m) (I : Fin nH) :
    fineCellEquiv d nH m hm (cellOnLine k Q I, r) =
      cellOnLine k (fineTransverse hnH hm k Q r) ⟨I.val * m + (r k).val, by
        have := I.isLt; have := (r k).isLt
        calc I.val * m + (r k).val < I.val * m + m := by omega
          _ = (I.val + 1) * m := by ring
          _ ≤ nH * m := Nat.mul_le_mul_right m (by omega)⟩ := by
  simpa [Function.update_eq_self] using fineCellEquiv_cellOnLine_update hnH hm k Q r I (r k)

private def transverseLineEquiv {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m) (k : Fin d) :
    (({ l : Fin d // l ≠ k } → Fin nH) × (Fin d → Fin m)) ≃
      (({ l : Fin d // l ≠ k } → Fin (nH * m)) × Fin m) where
  toFun Qr := (fineTransverse hnH hm k Qr.1 Qr.2, Qr.2 k)
  invFun qrk :=
    (fun l ↦ ⟨(qrk.1 l).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (qrk.1 l).isLt⟩,
     fun l ↦ if hl : l = k then qrk.2 else ⟨(qrk.1 ⟨l, hl⟩).val % m, Nat.mod_lt _ hm⟩)
  left_inv Qr := by
    ext l
    · dsimp only [fineTransverse, fineCellEquiv, Equiv.coe_fn_mk]
      rw [cellOnLine_ne _ _ _ l.2, mul_comm (Qr.1 l).val m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt (Qr.2 l.1).isLt, add_zero]
    · by_cases hl : l = k
      · subst hl; simp
      · dsimp only [fineTransverse, fineCellEquiv, Equiv.coe_fn_mk]
        simp only [hl, ↓reduceDIte]
        rw [cellOnLine_ne _ _ _ hl, mul_comm (Qr.1 ⟨l, hl⟩).val m, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (Qr.2 l).isLt]
  right_inv qrk := by
    ext l
    · dsimp only [fineTransverse, fineCellEquiv, Equiv.coe_fn_mk]
      rw [cellOnLine_ne _ _ _ l.2]
      simp only [l.2, ↓reduceDIte]
      rw [mul_comm ((qrk.1 l).val / m) m, Nat.div_add_mod]
    · simp

private def cellSplitLineEquiv (d n : ℕ) (k : Fin d) :
    Cell d n ≃ (({ l : Fin d // l ≠ k } → Fin n) × Fin n) where
  toFun T := (fun l ↦ T l.1, T k)
  invFun QI := cellOnLine k QI.1 QI.2
  left_inv T := funext fun l ↦ by by_cases hl : l = k <;> simp [hl]
  right_inv _ := Prod.ext (funext fun l ↦ by simp [l.2]) (by simp)

private def swapCoordPrefix {d : ℕ} {α : Type*} (k : Fin d) :
    ((Fin d → α) × (Fin d → α)) ≃ ((Fin d → α) × (Fin d → α)) where
  toFun p := (fun l ↦ if l.val < k.val then p.2 l else p.1 l,
    fun l ↦ if l.val < k.val then p.1 l else p.2 l)
  invFun p := (fun l ↦ if l.val < k.val then p.2 l else p.1 l,
    fun l ↦ if l.val < k.val then p.1 l else p.2 l)
  left_inv p := by ext l <;> by_cases h : l.val < k.val <;> simp [h]
  right_inv p := by ext l <;> by_cases h : l.val < k.val <;> simp [h]

private lemma swapCoordPrefix_update {d : ℕ} {α : Type*} (k : Fin d)
    (p : (Fin d → α) × (Fin d → α)) :
    (fun l : Fin d ↦ if l.val < k.val + 1 then p.2 l else p.1 l) =
      Function.update (swapCoordPrefix k p).1 k ((swapCoordPrefix k p).2 k) := by
  funext l; by_cases h1 : l = k
  · subst h1; simp [swapCoordPrefix]
  · have : l.val ≠ k.val := fun h ↦ h1 (Fin.ext h)
    rw [Function.update_of_ne h1]; dsimp only [swapCoordPrefix, Equiv.coe_fn_mk]
    split_ifs <;> first | rfl | omega

private lemma coarseCellAvg_eq_sum_rem {d nH m : ℕ} (hm : 1 ≤ m) (v : DispSpace d (nH * m))
    (T : Cell d nH) (j : Fin d) :
    coarseCellAvg d nH m v T j =
      (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, v (fineCellEquiv d nH m hm (T, r)) j := by
  rw [coarseCellAvg_apply]; congr 1; symm
  refine Finset.sum_nbij' (fun r ↦ fineCellEquiv d nH m hm (T, r))
    (fun c k ↦ ⟨(c k).val % m, Nat.mod_lt _ hm⟩) ?_ (fun _ _ ↦ Finset.mem_univ _)
    ?_ ?_ fun _ _ ↦ rfl
  · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun k ↦ congrArg Fin.val (congrFun (congrArg Prod.fst
      ((fineCellEquiv d nH m hm).left_inv (T, r))) k)
  · intro r _; exact funext fun k ↦ congrFun (congrArg Prod.snd
      ((fineCellEquiv d nH m hm).left_inv (T, r))) k
  · intro c hc
    have hT : (fun k ↦ ⟨(c k).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (c k).isLt⟩) = T :=
      funext fun k ↦ Fin.ext ((Finset.mem_filter.mp hc).2 k)
    simpa [fineCellEquiv, hT] using (fineCellEquiv d nH m hm).right_inv c

private lemma convex_sq_sum {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (f : ι → ℝ) :
    (∑ i, w i * f i) ^ 2 ≤ ∑ i, w i * f i ^ 2 := by
  have heq : ∑ i, w i * f i = ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * f i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  rw [heq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * f i)
  simpa only [Real.sq_sqrt (hw _), mul_pow, hsum, one_mul] using hcs

private lemma oneDim_telescope_sq {n : ℕ} (f : Fin n → ℝ) {a b : Fin n} (hab : a.val ≤ b.val) :
    (f b - f a) ^ 2 ≤ (b.val - a.val : ℝ) * ∑ s : Fin (n - 1),
      if a.val ≤ s.val ∧ s.val < b.val then
        (f ⟨s.val + 1, by omega⟩ - f ⟨s.val, by omega⟩) ^ 2 else 0 := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else 0
  have htel : f b - f a = ∑ k ∈ Finset.Ico a.val b.val, 1 * (g (k + 1) - g k) := by
    simpa [g, a.isLt, b.isLt] using (Finset.sum_Ico_sub g hab).symm
  rw [htel]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico a.val b.val)
    (fun _ ↦ (1 : ℝ)) (fun k ↦ g (k + 1) - g k)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico,
    Nat.cast_sub hab] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (by exact_mod_cast hab)))
  rw [← Finset.sum_filter]
  refine le_of_eq (Finset.sum_bij
    (fun k (hk : k ∈ Finset.Ico a.val b.val) ↦
      (⟨k, by have := (Finset.mem_Ico.mp hk).2; have := b.isLt; omega⟩ : Fin (n - 1)))
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hk⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun s hs ↦ ⟨s.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hs).2, rfl⟩) fun k hk ↦ by
      have := (Finset.mem_Ico.mp hk).2; have := b.isLt
      simp [g, show k + 1 < n by omega, show k < n by omega])

private lemma lineSq_boundary_sq_le {n m : ℕ} (hm : 1 ≤ m) (f : Fin n → ℝ)
    (a b : Fin n) (hdist : (b.val - a.val : ℕ) ≤ m) (hab : a.val ≤ b.val) (p e : Fin n)
    (he : (p = a ∧ e = b) ∨ (p = b ∧ e = a)) :
    f p ^ 2 ≤ 2 * (m : ℝ) ^ 2 * (f e ^ 2 +
      ∑ s : Fin (n - 1), (f ⟨s.val + 1, by omega⟩ - f ⟨s.val, by omega⟩) ^ 2) := by
  have hbd : f p ^ 2 ≤ 2 * f e ^ 2 + 2 * (f b - f a) ^ 2 := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [sq_nonneg (f p - 2 * f e)]
  have htel := oneDim_telescope_sq f hab
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdiff : ((b.val : ℝ) - (a.val : ℝ)) ≤ (m : ℝ) ^ 2 := by
    have : ((b.val : ℝ) - (a.val : ℝ)) ≤ m := by rw [← Nat.cast_sub hab]; exact_mod_cast hdist
    nlinarith
  have hstep : ((b.val : ℝ) - (a.val : ℝ)) * ∑ s : Fin (n - 1),
      (if a.val ≤ s.val ∧ s.val < b.val then
        (f ⟨s.val + 1, by omega⟩ - f ⟨s.val, by omega⟩) ^ 2 else 0) ≤
      (m : ℝ) ^ 2 * ∑ s : Fin (n - 1), (f ⟨s.val + 1, by omega⟩ - f ⟨s.val, by omega⟩) ^ 2 :=
    mul_le_mul hdiff (Finset.sum_le_sum fun s _ ↦ by split_ifs <;> [exact le_rfl; positivity])
      (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity) (by positivity)
  have hf_le : 2 * f e ^ 2 ≤ 2 * (m : ℝ) ^ 2 * f e ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith [htel.trans hstep]

private lemma coarse_lineSq_sum_le {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (u : Cell d (nH * m) → ℝ) (k : Fin d) :
    ∑ Q : { l : Fin d // l ≠ k } → Fin nH,
        lineSq hnH (fun T ↦ (m : ℝ)⁻¹ ^ d *
          ∑ r : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r))) k Q ≤
      5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d *
        ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq (Nat.mul_pos hnH hm) u k q := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  let qOf := fineTransverse hnH hm k
  let avg (T : Cell d nH) : ℝ :=
    (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r))
  have hw_rem : ∀ _r : Fin d → Fin m, (0 : ℝ) ≤ (m : ℝ)⁻¹ ^ d := fun _ ↦ by positivity
  have hsum_rem : ∑ _r : Fin d → Fin m, (m : ℝ)⁻¹ ^ d = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_pow]
  have hline_Q : ∀ Q : { l : Fin d // l ≠ k } → Fin nH,
      lineSq hnH avg k Q ≤ 5 * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d *
        ∑ r : Fin d → Fin m, lineSq hfine u k (qOf Q r) := fun Q ↦ by
    have h0_sq : avg (cellOnLine k Q ⟨0, hnH⟩) ^ 2 ≤
        2 * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m,
          (u (cellOnLine k (qOf Q r) ⟨0, hfine⟩) ^ 2 + ∑ s : Fin (nH * m - 1),
            (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
              u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2) := by
      have hconv := convex_sq_sum hw_rem hsum_rem
        (fun r ↦ u (fineCellEquiv d nH m hm (cellOnLine k Q ⟨0, hnH⟩, r)))
      simp only [← Finset.mul_sum] at hconv
      refine hconv.trans ?_
      rw [mul_comm (2 * (m : ℝ) ^ 2) ((m : ℝ)⁻¹ ^ d), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [fineCellEquiv_cellOnLine hnH hm k Q r ⟨0, hnH⟩]
      exact lineSq_boundary_sq_le hm (fun p ↦ u (cellOnLine k (qOf Q r) p)) ⟨0, hfine⟩
        ⟨0 * m + (r k).val, by have := (r k).isLt; nlinarith⟩
        (by dsimp only; have := (r k).isLt; omega)
        (Nat.zero_le _) _ _ (Or.inr ⟨rfl, rfl⟩)
    have hlast_sq : avg (cellOnLine k Q ⟨nH - 1, Nat.sub_lt hnH Nat.one_pos⟩) ^ 2 ≤
        2 * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m,
          (u (cellOnLine k (qOf Q r) ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩) ^ 2 +
            ∑ s : Fin (nH * m - 1),
              (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2) := by
      have hconv := convex_sq_sum hw_rem hsum_rem
        (fun r ↦ u (fineCellEquiv d nH m hm
          (cellOnLine k Q ⟨nH - 1, Nat.sub_lt hnH Nat.one_pos⟩, r)))
      simp only [← Finset.mul_sum] at hconv
      refine hconv.trans ?_
      rw [mul_comm (2 * (m : ℝ) ^ 2) ((m : ℝ)⁻¹ ^ d), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [fineCellEquiv_cellOnLine hnH hm k Q r ⟨nH - 1, Nat.sub_lt hnH Nat.one_pos⟩]
      have hsub_nm : (nH - 1) * m + m = nH * m := by
        rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hnH)
      have := (r k).isLt
      exact lineSq_boundary_sq_le hm (fun p ↦ u (cellOnLine k (qOf Q r) p))
        ⟨(nH - 1) * m + (r k).val, by omega⟩ ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩
        (by dsimp only; omega) (by dsimp only; omega) _ _ (Or.inl ⟨rfl, rfl⟩)
    have hint_sq : ∑ I : Fin (nH - 1),
        (avg (cellOnLine k Q ⟨I.val + 1, by omega⟩) - avg (cellOnLine k Q ⟨I.val, by omega⟩)) ^ 2 ≤
        (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, ∑ s : Fin (nH * m - 1),
          (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
            u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 := by
      have hterm_I : ∀ I : Fin (nH - 1),
          (avg (cellOnLine k Q ⟨I.val + 1, by omega⟩) -
            avg (cellOnLine k Q ⟨I.val, by omega⟩)) ^ 2 ≤
          (m : ℝ) * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, ∑ s : Fin (nH * m - 1),
            if I.val * m + (r k).val ≤ s.val ∧ s.val < (I.val + 1) * m + (r k).val then
              (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 else 0 := fun I ↦ by
        have hdiff_avg : avg (cellOnLine k Q ⟨I.val + 1, by omega⟩) -
            avg (cellOnLine k Q ⟨I.val, by omega⟩) =
            ∑ r : Fin d → Fin m, (m : ℝ)⁻¹ ^ d *
              (u (fineCellEquiv d nH m hm (cellOnLine k Q ⟨I.val + 1, by omega⟩, r)) -
                u (fineCellEquiv d nH m hm (cellOnLine k Q ⟨I.val, by omega⟩, r))) := by
          dsimp only [avg]; rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hdiff_avg]
        refine (convex_sq_sum hw_rem hsum_rem _).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [mul_comm (m : ℝ) ((m : ℝ)⁻¹ ^ d), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [fineCellEquiv_cellOnLine hnH hm k Q r ⟨I.val + 1, by omega⟩,
          fineCellEquiv_cellOnLine hnH hm k Q r ⟨I.val, by omega⟩]
        refine (oneDim_telescope_sq (fun p ↦ u (cellOnLine k (qOf Q r) p)) ?_).trans_eq ?_
        · dsimp only; rw [Nat.add_mul, one_mul]; omega
        · congr 1; dsimp only; push_cast; ring
      calc ∑ I : Fin (nH - 1), (avg (cellOnLine k Q ⟨I.val + 1, by omega⟩) -
              avg (cellOnLine k Q ⟨I.val, by omega⟩)) ^ 2
          ≤ (m : ℝ) * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, ∑ s : Fin (nH * m - 1),
              (∑ I : Fin (nH - 1),
                if I.val * m + (r k).val ≤ s.val ∧ s.val < (I.val + 1) * m + (r k).val then
                  (1 : ℝ) else 0) *
                (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                  u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 := by
            refine (Finset.sum_le_sum fun I _ ↦ hterm_I I).trans_eq ?_
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> ring
        _ ≤ (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, ∑ s : Fin (nH * m - 1),
              (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 := by
            have hfac : (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, ∑ s : Fin (nH * m - 1),
                (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                  u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 =
                (m : ℝ) * (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, (m : ℝ) * ∑ s : Fin (nH * m - 1),
                  (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
                    u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 := by
              rw [← Finset.mul_sum]; ring
            rw [hfac]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦
              mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle1 : ∑ I : Fin (nH - 1),
                (if I.val * m + (r k).val ≤ s.val ∧ s.val < (I.val + 1) * m + (r k).val then
                  (1 : ℝ) else 0) ≤ 1 := by
              by_cases hex : ∃ I₀ : Fin (nH - 1),
                  I₀.val * m + (r k).val ≤ s.val ∧ s.val < (I₀.val + 1) * m + (r k).val
              · rcases hex with ⟨I₀, hI₀⟩
                rw [Finset.sum_eq_single I₀]
                · simp [hI₀]
                · intro I _ hIne
                  have hnot : ¬ (I.val * m + (r k).val ≤ s.val ∧
                      s.val < (I.val + 1) * m + (r k).val) := by
                    rintro ⟨ha, hb⟩
                    rcases Nat.lt_or_gt_of_ne (fun h ↦ hIne (Fin.ext h)) with h | h
                    · have : (I.val + 1) * m ≤ I₀.val * m := Nat.mul_le_mul_right m h
                      omega
                    · have : (I₀.val + 1) * m ≤ I.val * m := Nat.mul_le_mul_right m h
                      omega
                  simp [hnot]
                · exact fun h ↦ absurd (Finset.mem_univ _) h
              · push Not at hex
                rw [Finset.sum_eq_zero fun I _ ↦
                  ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd hb (Nat.not_lt_of_ge (hex I ha))]
                norm_num
            have : (1 : ℝ) ≤ m := by exact_mod_cast hm
            linarith
    have hsum3 := add_le_add (add_le_add h0_sq hlast_sq) hint_sq
    rw [lineSq_def]; refine hsum3.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [lineSq_def]
    have : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d := by positivity
    have : 0 ≤ ∑ s : Fin (nH * m - 1), (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
        u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (u (cellOnLine k (qOf Q r) ⟨0, hfine⟩)),
      sq_nonneg (u (cellOnLine k (qOf Q r) ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩))]
  calc ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH avg k Q
      ≤ 5 * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d *
          ∑ Qr : ({ l : Fin d // l ≠ k } → Fin nH) × (Fin d → Fin m),
            lineSq hfine u k (qOf Qr.1 Qr.2) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]; exact Finset.sum_le_sum fun Q _ ↦ hline_Q Q
    _ = 5 * (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ d *
          ∑ qrk : ({ l : Fin d // l ≠ k } → Fin (nH * m)) × Fin m, lineSq hfine u k qrk.1 := by
        congr 1; exact Fintype.sum_equiv (transverseLineEquiv hnH hm k) _ _ fun _ ↦ rfl
    _ = 5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d *
          ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; ring

end CoarseAveraging

/-! ### 2. Uniform Jump Stability and `O(H)` Discrete `L^2` Approximation -/

section ApproximationBounds

private lemma coord_telescope_sq {d : ℕ} {α : Type*} (f : (Fin d → α) → ℝ) (x y : Fin d → α) :
    (f y - f x) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d,
      (f (fun l ↦ if l.val < k.val + 1 then y l else x l) -
        f (fun l ↦ if l.val < k.val then y l else x l)) ^ 2 := by
  let st : ℕ → Fin d → α := fun i l ↦ if l.val < i then y l else x l
  have htel : f y - f x = ∑ k : Fin d, 1 * (f (st (k.val + 1)) - f (st k.val)) := by
    simp_rw [one_mul]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (st (i + 1)) - f (st i)) d,
      Finset.sum_range_sub (fun i ↦ f (st i)) d]
    have hstd : st d = y := funext fun l ↦ by simp [st, l.isLt]
    have hst0 : st 0 = x := funext fun l ↦ by simp [st]
    rw [hstd, hst0]
  rw [htel]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ f (st (k.val + 1)) - f (st k.val))
  simpa only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hcs

private lemma fine_to_avg_sq_sum_le {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (u : Cell d (nH * m) → ℝ) :
    ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
        (u (fineCellEquiv d nH m hm (T, r)) -
          (m : ℝ)⁻¹ ^ d * ∑ r' : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r'))) ^ 2 ≤
      (d : ℝ) * (m : ℝ) ^ 2 * ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
        lineSq (Nat.mul_pos hnH hm) u k q := by
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  have hw : ∀ _r : Fin d → Fin m, (0 : ℝ) ≤ (m : ℝ)⁻¹ ^ d := fun _ ↦ by positivity
  have hsum : ∑ _r : Fin d → Fin m, (m : ℝ)⁻¹ ^ d = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_pow]
  have h1 : ∀ T : Cell d nH, ∑ r : Fin d → Fin m,
      (u (fineCellEquiv d nH m hm (T, r)) -
        (m : ℝ)⁻¹ ^ d * ∑ r' : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r'))) ^ 2 ≤
      (d : ℝ) * (m : ℝ)⁻¹ ^ d * ∑ k : Fin d, ∑ rr' : (Fin d → Fin m) × (Fin d → Fin m),
        (u (fineCellEquiv d nH m hm
            (T, fun l ↦ if l.val < k.val + 1 then rr'.2 l else rr'.1 l)) -
          u (fineCellEquiv d nH m hm
            (T, fun l ↦ if l.val < k.val then rr'.2 l else rr'.1 l))) ^ 2 :=
    fun T ↦ by
      calc ∑ r : Fin d → Fin m, (u (fineCellEquiv d nH m hm (T, r)) -
              (m : ℝ)⁻¹ ^ d * ∑ r' : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r'))) ^ 2
          ≤ ∑ r : Fin d → Fin m, ∑ r' : Fin d → Fin m, (m : ℝ)⁻¹ ^ d *
              (u (fineCellEquiv d nH m hm (T, r')) - u (fineCellEquiv d nH m hm (T, r))) ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ by
              have hd : u (fineCellEquiv d nH m hm (T, r)) -
                  (m : ℝ)⁻¹ ^ d * ∑ r' : Fin d → Fin m, u (fineCellEquiv d nH m hm (T, r')) =
                  -(∑ r' : Fin d → Fin m, (m : ℝ)⁻¹ ^ d *
                    (u (fineCellEquiv d nH m hm (T, r')) -
                      u (fineCellEquiv d nH m hm (T, r)))) := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul,
                  ← Finset.mul_sum]; ring
              rw [hd, neg_sq]; exact convex_sq_sum hw hsum _
        _ ≤ ∑ r : Fin d → Fin m, ∑ r' : Fin d → Fin m, (m : ℝ)⁻¹ ^ d * ((d : ℝ) * ∑ k : Fin d,
              (u (fineCellEquiv d nH m hm
                  (T, fun l ↦ if l.val < k.val + 1 then r' l else r l)) -
                u (fineCellEquiv d nH m hm
                  (T, fun l ↦ if l.val < k.val then r' l else r l))) ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun r' _ ↦
              mul_le_mul_of_nonneg_left
                (coord_telescope_sq (fun x ↦ u (fineCellEquiv d nH m hm (T, x))) r r')
                (by positivity)
        _ = (d : ℝ) * (m : ℝ)⁻¹ ^ d * ∑ k : Fin d, ∑ rr' : (Fin d → Fin m) × (Fin d → Fin m),
              (u (fineCellEquiv d nH m hm
                  (T, fun l ↦ if l.val < k.val + 1 then rr'.2 l else rr'.1 l)) -
                u (fineCellEquiv d nH m hm
                  (T, fun l ↦ if l.val < k.val then rr'.2 l else rr'.1 l))) ^ 2 := by
            simp_rw [← mul_assoc, mul_comm ((m : ℝ)⁻¹ ^ d) (d : ℝ), ← Finset.mul_sum]
            congr 1; rw [← Fintype.sum_prod_type']; exact Finset.sum_comm
  refine (Finset.sum_le_sum fun T _ ↦ h1 T).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc (d : ℝ) ((m : ℝ) ^ 2),
    mul_assoc (d : ℝ) ((m : ℝ)⁻¹ ^ d)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hswap_eq : ∀ T : Cell d nH, ∑ rr' : (Fin d → Fin m) × (Fin d → Fin m),
      (u (fineCellEquiv d nH m hm (T, fun l ↦ if l.val < k.val + 1 then rr'.2 l else rr'.1 l)) -
        u (fineCellEquiv d nH m hm (T, fun l ↦ if l.val < k.val then rr'.2 l else rr'.1 l))) ^ 2 =
      (m : ℝ) ^ (d - 1) * ∑ r : Fin d → Fin m, ∑ rk' : Fin m,
        (u (fineCellEquiv d nH m hm (T, Function.update r k rk')) -
          u (fineCellEquiv d nH m hm (T, r))) ^ 2 := fun T ↦ by
    rw [Fintype.sum_equiv (swapCoordPrefix k) _ (fun p ↦
      (u (fineCellEquiv d nH m hm (T, Function.update p.1 k (p.2 k))) -
        u (fineCellEquiv d nH m hm (T, p.1))) ^ 2) (fun p ↦ by
          congr 2; exact congrArg (fun x ↦ u (fineCellEquiv d nH m hm (T, x)))
            (swapCoordPrefix_update k p)), Fintype.sum_prod_type]
    let eR : (Fin d → Fin m) ≃ (Fin m × ({ l : Fin d // l ≠ k } → Fin m)) :=
      { toFun := fun r ↦ (r k, fun l ↦ r l.1)
        invFun := fun p l ↦ if hl : l = k then p.1 else p.2 ⟨l, hl⟩
        left_inv := fun r ↦ funext fun l ↦ by by_cases hl : l = k <;> simp [hl]
        right_inv := fun _ ↦ Prod.ext (by simp) (funext fun l ↦ by simp [l.2]) }
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Fintype.sum_equiv eR.symm
      (fun p ↦ (u (fineCellEquiv d nH m hm (T, Function.update r k p.1)) -
        u (fineCellEquiv d nH m hm (T, r))) ^ 2) _ (fun p ↦ by simp [eR]), Fintype.sum_prod_type]
    have hcard : (Fintype.card ({ l : Fin d // l ≠ k } → Fin m) : ℝ) = (m : ℝ) ^ (d - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_fin, Nat.cast_pow]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  simp_rw [hswap_eq, ← Finset.mul_sum]
  let qOf := fineTransverse hnH hm k
  have h1d : ∀ Q r (rk' : Fin m), ∑ I : Fin nH,
      (u (fineCellEquiv d nH m hm (cellOnLine k Q I, Function.update r k rk')) -
        u (fineCellEquiv d nH m hm (cellOnLine k Q I, r))) ^ 2 ≤
      (m : ℝ) * lineSq hfine u k (qOf Q r) := fun Q r rk' ↦ by
    have hI : ∀ I : Fin nH,
        (u (fineCellEquiv d nH m hm (cellOnLine k Q I, Function.update r k rk')) -
          u (fineCellEquiv d nH m hm (cellOnLine k Q I, r))) ^ 2 ≤
        (m : ℝ) * ∑ s : Fin (nH * m - 1),
          if I.val * m ≤ s.val ∧ s.val < (I.val + 1) * m then
            (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
              u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 else 0 := fun I ↦ by
      rw [fineCellEquiv_cellOnLine_update hnH hm k Q r I rk',
        fineCellEquiv_cellOnLine hnH hm k Q r I]
      let f1 : Fin (nH * m) → ℝ := fun p ↦ u (cellOnLine k (qOf Q r) p)
      let p1 : Fin (nH * m) := ⟨I.val * m + rk'.val, by
        have := I.isLt; have := rk'.isLt
        calc I.val * m + rk'.val < I.val * m + m := by omega
          _ = (I.val + 1) * m := by ring
          _ ≤ nH * m := Nat.mul_le_mul_right m (by omega)⟩
      let p0 : Fin (nH * m) := ⟨I.val * m + (r k).val, by
        have := I.isLt; have := (r k).isLt
        calc I.val * m + (r k).val < I.val * m + m := by omega
          _ = (I.val + 1) * m := by ring
          _ ≤ nH * m := Nat.mul_le_mul_right m (by omega)⟩
      have hsub_le : ∀ {a b : Fin (nH * m)}, I.val * m ≤ a.val → a.val ≤ b.val →
          b.val < (I.val + 1) * m → (f1 b - f1 a) ^ 2 ≤
          (m : ℝ) * ∑ s : Fin (nH * m - 1),
            if I.val * m ≤ s.val ∧ s.val < (I.val + 1) * m then
              (f1 ⟨s.val + 1, by omega⟩ - f1 ⟨s.val, by omega⟩) ^ 2 else 0 :=
        fun {a b} ha hab hb ↦ by
          refine (oneDim_telescope_sq f1 hab).trans (mul_le_mul ?_ (Finset.sum_le_sum fun s _ ↦ by
            split_ifs <;> first | exact le_rfl | positivity | omega)
            (Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity) (by positivity))
          have : (I.val + 1) * m = I.val * m + m := by ring
          rw [← Nat.cast_sub hab]; exact_mod_cast (show b.val - a.val ≤ m by omega)
      have h1m : (I.val + 1) * m = I.val * m + m := by ring
      have := rk'.isLt; have := (r k).isLt
      rcases le_total p0.val p1.val with hle | hle
      · exact hsub_le (by dsimp [p0]; omega) hle (by dsimp [p1]; omega)
      · rw [← neg_sub (f1 p0) (f1 p1), neg_sq]
        exact hsub_le (by dsimp [p1]; omega) hle (by dsimp [p0]; omega)
    refine (Finset.sum_le_sum fun I _ ↦ hI I).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, lineSq_def]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
    have hdisj : ∑ s : Fin (nH * m - 1), ∑ I : Fin nH,
        (if I.val * m ≤ s.val ∧ s.val < (I.val + 1) * m then
          (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
            u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 else 0) ≤
        ∑ s : Fin (nH * m - 1), (u (cellOnLine k (qOf Q r) ⟨s.val + 1, by omega⟩) -
          u (cellOnLine k (qOf Q r) ⟨s.val, by omega⟩)) ^ 2 := Finset.sum_le_sum fun s _ ↦ by
      let I₀ : Fin nH := ⟨s.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by omega)⟩
      rw [Finset.sum_eq_single I₀]
      · split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      · intro I _ hIne
        have hnot : ¬ (I.val * m ≤ s.val ∧ s.val < (I.val + 1) * m) := by
          rintro ⟨ha, hb⟩; apply hIne; apply Fin.ext; symm
          exact Nat.div_eq_of_lt_le ha (by simpa [Nat.add_mul, one_mul] using hb)
        simp [hnot]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    linarith [sq_nonneg (u (cellOnLine k (qOf Q r) ⟨0, hfine⟩)),
      sq_nonneg (u (cellOnLine k (qOf Q r) ⟨nH * m - 1, Nat.sub_lt hfine Nat.one_pos⟩))]
  have hpow : (m : ℝ)⁻¹ ^ d * (m : ℝ) ^ (d - 1) * (m : ℝ) * (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : 1 ≤ d := Fin.pos k
    have hsplit : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
    rw [inv_pow]; field_simp [hm_ne]; rw [hsplit]
  rw [← mul_assoc]
  calc (m : ℝ)⁻¹ ^ d * (m : ℝ) ^ (d - 1) *
        ∑ T : Cell d nH, ∑ r : Fin d → Fin m, ∑ rk' : Fin m,
          (u (fineCellEquiv d nH m hm (T, Function.update r k rk')) -
            u (fineCellEquiv d nH m hm (T, r))) ^ 2
      = (m : ℝ)⁻¹ ^ d * (m : ℝ) ^ (d - 1) *
          ∑ Q : { l : Fin d // l ≠ k } → Fin nH, ∑ r : Fin d → Fin m, ∑ rk' : Fin m, ∑ I : Fin nH,
            (u (fineCellEquiv d nH m hm (cellOnLine k Q I, Function.update r k rk')) -
              u (fineCellEquiv d nH m hm (cellOnLine k Q I, r))) ^ 2 := by
        congr 1; rw [← Fintype.sum_equiv (cellSplitLineEquiv d nH k).symm _ _ fun _ ↦ rfl,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    _ ≤ (m : ℝ)⁻¹ ^ d * (m : ℝ) ^ (d - 1) *
          ∑ Q : { l : Fin d // l ≠ k } → Fin nH, ∑ r : Fin d → Fin m, ∑ _rk' : Fin m,
            (m : ℝ) * lineSq hfine u k (qOf Q r) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q _ ↦ Finset.sum_le_sum fun r _ ↦
          Finset.sum_le_sum fun rk' _ ↦ h1d Q r rk') (by positivity)
    _ = (m : ℝ) ^ 2 * ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← Finset.mul_sum, ← mul_assoc]
        rw [← Fintype.sum_prod_type',
          Fintype.sum_equiv (transverseLineEquiv hnH hm k)
            (fun Qr ↦ lineSq hfine u k (qOf Qr.1 Qr.2))
            (fun qrk ↦ lineSq hfine u k qrk.1) fun _ ↦ rfl, Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← mul_assoc, hpow]

private lemma avg_to_prolong_sq_sum_le {d nH m : ℕ} (hnH : 1 ≤ nH) (hm : 1 ≤ m)
    (U : Cell d nH → ℝ) :
    ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
        (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 ≤
      2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ d *
        ∑ k : Fin d, ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH U k Q := by
  let adj (T C : Cell d nH) : Prop :=
    ∀ l : Fin d, (T l).val ≤ (C l).val + 1 ∧ (C l).val ≤ (T l).val + 1
  have hadj_symm : ∀ T C, adj T C → adj C T := fun _ _ h l ↦ ⟨(h l).2, (h l).1⟩
  have h1 : ∀ T r, (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 ≤
      ∑ C : Cell d nH, if adj T C then (U C - U T) ^ 2 else 0 := fun T r ↦ by
    let w : Cell d nH → ℝ := fun C ↦
      ∏ l : Fin d, prolongWeight1D nH m (C l) (fineCellEquiv d nH m hm (T, r) l)
    have hw_nn : ∀ C, 0 ≤ w C := fun C ↦
      Finset.prod_nonneg fun l _ ↦ prolongWeight1D_nonneg nH m (C l) _
    have hw_sum : ∑ C : Cell d nH, w C = 1 := by
      rw [← Fintype.prod_sum (fun l I ↦ prolongWeight1D nH m I (fineCellEquiv d nH m hm (T, r) l))]
      exact Finset.prod_eq_one fun l _ ↦ sum_prolongWeight1D_eq_one hnH hm _
    have hdiff : U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r)) =
        -(∑ C : Cell d nH, w C * (U C - U T)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul,
        coarseScalarProlong_apply]; ring
    rw [hdiff, neg_sq]
    refine (convex_sq_sum hw_nn hw_sum (fun C ↦ U C - U T)).trans (Finset.sum_le_sum fun C _ ↦ ?_)
    by_cases hC : adj T C
    · simp only [hC, ↓reduceIte]
      have hw1 : w C ≤ 1 := by
        rw [← hw_sum]; exact Finset.single_le_sum (fun C' _ ↦ hw_nn C') (Finset.mem_univ C)
      nlinarith [sq_nonneg (U C - U T)]
    · simp only [hC, ↓reduceIte]
      have hw0 : w C = 0 := by
        by_contra hne; apply hC; intro l
        have hl : prolongWeight1D nH m (C l) (fineCellEquiv d nH m hm (T, r) l) ≠ 0 := fun hz ↦
          hne (Finset.prod_eq_zero (Finset.mem_univ l) hz)
        have ha := prolongWeight1D_support_adj hnH hm hl
        have hdiv : (fineCellEquiv d nH m hm (T, r) l).val / m = (T l).val :=
          congrArg Fin.val
            (congrFun (congrArg Prod.fst ((fineCellEquiv d nH m hm).left_inv (T, r))) l)
        rw [hdiv] at ha; omega
      rw [hw0, zero_mul]
  have h2 : ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
      (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 ≤
      (m : ℝ) ^ d * ∑ T : Cell d nH, ∑ C : Cell d nH, if adj T C then (U C - U T) ^ 2 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T _ ↦ ?_
    refine (Finset.sum_le_sum fun r _ ↦ h1 T r).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  refine h2.trans ?_
  rw [show 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ d =
      (m : ℝ) ^ d * ((d : ℝ) * (2 * (3 : ℝ) ^ (d - 1))) by ring, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htele : ∑ T : Cell d nH, ∑ C : Cell d nH, (if adj T C then (U C - U T) ^ 2 else 0) ≤
      (d : ℝ) * ∑ k : Fin d, ∑ TC : Cell d nH × Cell d nH,
        if adj TC.1 TC.2 then
          (U (fun l ↦ if l.val < k.val + 1 then TC.2 l else TC.1 l) -
            U (fun l ↦ if l.val < k.val then TC.2 l else TC.1 l)) ^ 2 else 0 := by
    calc ∑ T : Cell d nH, ∑ C : Cell d nH, (if adj T C then (U C - U T) ^ 2 else 0)
        ≤ ∑ T : Cell d nH, ∑ C : Cell d nH, (d : ℝ) * ∑ k : Fin d,
            if adj T C then
              (U (fun l ↦ if l.val < k.val + 1 then C l else T l) -
                U (fun l ↦ if l.val < k.val then C l else T l)) ^ 2 else 0 :=
          Finset.sum_le_sum fun T _ ↦ Finset.sum_le_sum fun C _ ↦ by
            by_cases h : adj T C
            · simpa [h] using coord_telescope_sq U T C
            · simp [h]
      _ = _ := by
          simp_rw [← Finset.mul_sum]; congr 1
          rw [← Fintype.sum_prod_type']; exact Finset.sum_comm
  rw [mul_assoc (d : ℝ)]
  refine htele.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  have hadj_swap : ∀ p : Cell d nH × Cell d nH,
      adj p.1 p.2 ↔ adj (swapCoordPrefix k p).1 (swapCoordPrefix k p).2 := fun p ↦
    ⟨fun h l ↦ by
       dsimp only [swapCoordPrefix, Equiv.coe_fn_mk]; split_ifs
       exacts [hadj_symm _ _ h l, h l],
     fun h l ↦ by
       have hl := h l; dsimp only [swapCoordPrefix, Equiv.coe_fn_mk] at hl
       split_ifs at hl; exacts [⟨hl.2, hl.1⟩, hl]⟩
  rw [Fintype.sum_equiv (swapCoordPrefix k) _ (fun p ↦ if adj p.1 p.2 then
      (U (Function.update p.1 k (p.2 k)) - U p.1) ^ 2 else 0) (fun p ↦ by
        simp only [hadj_swap p]; split_ifs
        · congr 2; exact congrArg U (swapCoordPrefix_update k p)
        · rfl), Fintype.sum_prod_type]
  let eC := cellSplitLineEquiv d nH k
  rw [← Fintype.sum_equiv eC.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ ↦ ?_
  have hQ_inner : ∀ I : Fin nH, ∑ C : Cell d nH,
      (if adj (cellOnLine k Q I) C then
        (U (Function.update (cellOnLine k Q I) k (C k)) - U (cellOnLine k Q I)) ^ 2 else 0) ≤
      (3 : ℝ) ^ (d - 1) * ∑ J : Fin nH,
        if I.val ≤ J.val + 1 ∧ J.val ≤ I.val + 1 then
          (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0 := fun I ↦ by
    rw [← Fintype.sum_equiv eC.symm _ _ fun _ ↦ rfl, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    let S := Finset.univ.filter (fun Q' : { l : Fin d // l ≠ k } → Fin nH ↦
      ∀ l, (Q l).val ≤ (Q' l).val + 1 ∧ (Q' l).val ≤ (Q l).val + 1)
    have hcard_S : S.card ≤ 3 ^ (d - 1) := by
      let enc : ({ l : Fin d // l ≠ k } → Fin nH) → ({ l : Fin d // l ≠ k } → Fin 3) :=
        fun Q' l ↦ ⟨((Q' l).val + 1 - (Q l).val) % 3, Nat.mod_lt _ (by omega)⟩
      have hinj : Set.InjOn enc (S : Set ({ l : Fin d // l ≠ k } → Fin nH)) :=
        fun Q₁ h₁ Q₂ h₂ heq ↦ by
          funext l
          have hb₁ := (Finset.mem_filter.mp h₁).2 l
          have hb₂ := (Finset.mem_filter.mp h₂).2 l
          have hv := congrArg Fin.val (congrFun heq l); dsimp only [enc] at hv
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
          exact Fin.ext (by omega)
      have h3 : (Finset.univ : Finset ({ l : Fin d // l ≠ k } → Fin 3)).card = 3 ^ (d - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, Fintype.card_fin]
      exact (Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj).trans h3.le
    by_cases hIJ : I.val ≤ J.val + 1 ∧ J.val ≤ I.val + 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hIJ h]
      calc ∑ Q' : { l : Fin d // l ≠ k } → Fin nH,
            (if adj (cellOnLine k Q I) (cellOnLine k Q' J) then
              (U (Function.update (cellOnLine k Q I) k (cellOnLine k Q' J k)) -
                U (cellOnLine k Q I)) ^ 2 else 0)
          = ∑ Q' ∈ S, (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun Q' _ ↦ ?_
            have hiff : adj (cellOnLine k Q I) (cellOnLine k Q' J) ↔
                ∀ l, (Q l).val ≤ (Q' l).val + 1 ∧ (Q' l).val ≤ (Q l).val + 1 := by
              constructor
              · intro h l; simpa [l.2] using h l.1
              · intro h l; by_cases hl : l = k
                · subst hl; simpa using hIJ
                · simpa [hl] using h ⟨l, hl⟩
            have hup' : Function.update (cellOnLine k Q I) k (cellOnLine k Q' J k) =
                cellOnLine k Q J := by funext l; by_cases hl : l = k <;> simp [hl]
            rw [hup']; simp [hiff]
        _ = (S.card : ℝ) * (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 : ℝ) ^ (d - 1) * (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S) (sq_nonneg _)
    · simp only [hIJ, ↓reduceIte, mul_zero]
      exact le_of_eq (Finset.sum_eq_zero fun Q' _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by simpa [eC, cellSplitLineEquiv] using h k) hIJ)
  refine (Finset.sum_le_sum fun I _ ↦ hQ_inner I).trans ?_
  rw [← Finset.mul_sum, mul_comm (2 : ℝ) ((3 : ℝ) ^ (d - 1)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hIJ_sum : ∑ I : Fin nH, ∑ J : Fin nH,
      (if I.val ≤ J.val + 1 ∧ J.val ≤ I.val + 1 then
        (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) =
      2 * ∑ s : Fin (nH - 1),
        (U (cellOnLine k Q ⟨s.val + 1, by omega⟩) - U (cellOnLine k Q ⟨s.val, by omega⟩)) ^ 2 := by
    have hsplit : ∀ I J : Fin nH,
        (if I.val ≤ J.val + 1 ∧ J.val ≤ I.val + 1 then
          (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) =
        (if J.val = I.val + 1 then (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) +
        (if I.val = J.val + 1 then (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) :=
      fun I J ↦ by
        by_cases hIJ : I = J
        · subst hIJ; split_ifs <;> first | omega | ring
        · have : I.val ≠ J.val := fun h ↦ hIJ (Fin.ext h)
          split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hup : ∑ I : Fin nH, ∑ J : Fin nH,
        (if J.val = I.val + 1 then (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) =
        ∑ s : Fin (nH - 1),
          (U (cellOnLine k Q ⟨s.val + 1, by omega⟩) -
            U (cellOnLine k Q ⟨s.val, by omega⟩)) ^ 2 := by
      rcases nH with _ | n'; · omega
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun J _ ↦
        ite_eq_right_iff.mpr fun h ↦ by have := J.isLt; simp at h; omega, add_zero]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.sum_eq_single s.succ]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        · intro J _ hJ
          exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa using h)) hJ
        · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hdn : ∑ I : Fin nH, ∑ J : Fin nH,
        (if I.val = J.val + 1 then (U (cellOnLine k Q J) - U (cellOnLine k Q I)) ^ 2 else 0) =
        ∑ s : Fin (nH - 1),
          (U (cellOnLine k Q ⟨s.val + 1, by omega⟩) -
            U (cellOnLine k Q ⟨s.val, by omega⟩)) ^ 2 := by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_).trans hup
      split_ifs <;> ring
    rw [hup, hdn, two_mul]
  rw [hIJ_sum, lineSq_def]
  linarith [sq_nonneg (U (cellOnLine k Q ⟨0, hnH⟩)),
    sq_nonneg (U (cellOnLine k Q ⟨nH - 1, Nat.sub_lt hnH Nat.one_pos⟩))]

/-- Uniform jump-norm stability and `O(H)` discrete `L^2` approximation of `quasiInterpU`, with
constants depending only on the dimension `d` and coarsening factor `m`. -/
theorem quasiInterpU_jump_and_l2_bound {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ C_I C_A : ℝ, 0 < C_I ∧ 0 < C_A ∧
      ∀ {nH : ℕ}, 1 ≤ nH → ∀ {h : ℝ}, 0 < h → ∀ v : DispSpace d (nH * m),
        jumpSqNorm h (quasiInterpU d nH m v) ≤ C_I * jumpSqNorm h v ∧
        dispL2SqNorm h (v - quasiInterpU d nH m v) ≤
          C_A * ((m : ℝ) * h) ^ 2 * jumpSqNorm h v := by
  let C_I : ℝ := 5 * (3 * (m : ℝ)) ^ (d - 1) * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d
  let C_A : ℝ := 2 * (d : ℝ) + 20 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ)
  refine ⟨C_I, C_A, by positivity, by positivity, fun {nH} hnH {h} hh v ↦ ?_⟩
  have hfine : 1 ≤ nH * m := Nat.mul_pos hnH hm
  have hpref_nn : 0 ≤ h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1) := by
    rw [subfaceArea_def]; positivity
  have havg_eq : ∀ j : Fin d, (fun T ↦ coarseCellAvg d nH m v T j) =
      fun T ↦ (m : ℝ)⁻¹ ^ d * ∑ r : Fin d → Fin m, v (fineCellEquiv d nH m hm (T, r)) j :=
    fun j ↦ funext fun T ↦ coarseCellAvg_eq_sum_rem hm v T j
  constructor
  · rw [jumpSqNorm_eq_sum_lineSq hfine h (quasiInterpU d nH m v),
      jumpSqNorm_eq_sum_lineSq hfine h v, mul_left_comm C_I]
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hqi_eq : (fun c ↦ quasiInterpU d nH m v c j) =
        coarseScalarProlong d nH m (fun T ↦ coarseCellAvg d nH m v T j) := by
      ext c; simp [quasiInterpU_apply, coarseDispProlong_apply]
    calc ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
          lineSq hfine (fun c ↦ quasiInterpU d nH m v c j) k q
        ≤ (3 * (m : ℝ)) ^ (d - 1) * ∑ Q : { l : Fin d // l ≠ k } → Fin nH,
            lineSq hnH (fun T ↦ coarseCellAvg d nH m v T j) k Q := by
          rw [hqi_eq]
          exact coarseScalarProlong_lineSq_sum_le hnH hm (fun T ↦ coarseCellAvg d nH m v T j) k
      _ ≤ (3 * (m : ℝ)) ^ (d - 1) * (5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d *
            ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine (fun c ↦ v c j) k q) := by
          rw [havg_eq j]
          exact mul_le_mul_of_nonneg_left (coarse_lineSq_sum_le hnH hm (fun c ↦ v c j) k)
            (by positivity)
      _ = C_I * ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
            lineSq hfine (fun c ↦ v c j) k q := by dsimp only [C_I]; ring
  · rw [dispL2SqNorm_def, jumpSqNorm_eq_sum_lineSq hfine h v]
    have hscale : ((m : ℝ) * h) ^ 2 * (h⁻¹ * subfaceArea (d := d) h * (2 : ℝ) ^ (d - 1)) =
        h ^ d * (m : ℝ) ^ 2 := by
      rw [subfaceArea_def]; have hh0 : h ≠ 0 := hh.ne'
      have h2 : (h / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1) = h ^ (d - 1) := by
        rw [← mul_pow]; field_simp
      have hhd : h ^ d = h * h ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      calc ((m : ℝ) * h) ^ 2 * (h⁻¹ * (h / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1))
          = (m : ℝ) ^ 2 * (h ^ 2 * h⁻¹) * ((h / 2) ^ (d - 1) * (2 : ℝ) ^ (d - 1)) := by ring
        _ = (m : ℝ) ^ 2 * h * h ^ (d - 1) := by rw [h2]; field_simp [hh0]
        _ = h ^ d * (m : ℝ) ^ 2 := by rw [hhd]; ring
    rw [mul_assoc C_A, ← mul_assoc (((m : ℝ) * h) ^ 2), hscale, mul_assoc (h ^ d),
      mul_left_comm C_A (h ^ d), ← mul_assoc C_A]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    let u : Cell d (nH * m) → ℝ := fun c ↦ v c j
    let U : Cell d nH → ℝ := fun T ↦ coarseCellAvg d nH m v T j
    have hsub_eq : ∀ c, (v - quasiInterpU d nH m v) c j = u c - coarseScalarProlong d nH m U c :=
      fun c ↦ by simp [u, U, quasiInterpU_apply, coarseDispProlong_apply]
    simp_rw [hsub_eq]
    rw [← Fintype.sum_equiv (fineCellEquiv d nH m hm) (fun Tr ↦
      (u (fineCellEquiv d nH m hm Tr) -
        coarseScalarProlong d nH m U (fineCellEquiv d nH m hm Tr)) ^ 2)
      _ fun _ ↦ rfl, Fintype.sum_prod_type]
    have hsplit : ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
        (u (fineCellEquiv d nH m hm (T, r)) -
          coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 ≤
        2 * ∑ T : Cell d nH, ∑ r : Fin d → Fin m, (u (fineCellEquiv d nH m hm (T, r)) - U T) ^ 2 +
        2 * ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
          (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      nlinarith [sq_nonneg ((u (fineCellEquiv d nH m hm (T, r)) - U T) -
        (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))))]
    have hA : ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
        (u (fineCellEquiv d nH m hm (T, r)) - U T) ^ 2 ≤
        (d : ℝ) * (m : ℝ) ^ 2 * ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m),
          lineSq hfine u k q := by
      simpa only [U, havg_eq j] using fine_to_avg_sq_sum_le hnH hm u
    have hB1 := avg_to_prolong_sq_sum_le hnH hm U
    have hB2 : ∑ k : Fin d, ∑ Q : { l : Fin d // l ≠ k } → Fin nH, lineSq hnH U k Q ≤
        5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d *
          ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [U, havg_eq j] using coarse_lineSq_sum_le hnH hm u k
    have hm_canc : (m : ℝ) ^ d * (5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d) = 5 * (m : ℝ) ^ 3 := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_pow]; field_simp [hm_ne]
    have hB : ∑ T : Cell d nH, ∑ r : Fin d → Fin m,
        (U T - coarseScalarProlong d nH m U (fineCellEquiv d nH m hm (T, r))) ^ 2 ≤
        10 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ 3 *
          ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
      calc _ ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ d *
              (5 * (m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ d *
                ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q) :=
            hB1.trans (mul_le_mul_of_nonneg_left hB2 (by positivity))
        _ = 10 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ 3 *
              ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
            rw [mul_assoc (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1)) ((m : ℝ) ^ d),
              ← mul_assoc ((m : ℝ) ^ d), hm_canc]; ring
    refine hsplit.trans ?_
    have hcomb : 2 * ((d : ℝ) * (m : ℝ) ^ 2 *
          ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q) +
        2 * (10 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (m : ℝ) ^ 3 *
          ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q) =
        C_A * (m : ℝ) ^ 2 *
          ∑ k : Fin d, ∑ q : { l : Fin d // l ≠ k } → Fin (nH * m), lineSq hfine u k q := by
      dsimp only [C_A]; ring
    linarith

end ApproximationBounds

/-! ### 3. Two-Grid Jump-Norm Stable Decomposition -/

section TwoGridDecomposition

/-- Lower-left (lexicographically first) incident vertex of macro-cell `c`. -/
def cellBaseVertex {d n : ℕ} (c : Cell d n) : Vertex d n := fun j ↦ (c j).castSucc

/-- Definitional expansion of `cellBaseVertex`. -/
theorem cellBaseVertex_def {d n : ℕ} (c : Cell d n) :
    cellBaseVertex c = fun j ↦ (c j).castSucc := rfl

/-- Coordinatewise evaluation of `cellBaseVertex`. -/
@[simp, grind =]
theorem cellBaseVertex_apply {d n : ℕ} (c : Cell d n) (j : Fin d) :
    cellBaseVertex c j = (c j).castSucc := rfl

/-- Every cell lies in the basic interaction region of its `cellBaseVertex`. -/
theorem mem_incidentCells_cellBaseVertex {d n : ℕ} (c : Cell d n) :
    c ∈ incidentCells (cellBaseVertex c) :=
  mem_incidentCells.mpr fun _ ↦ Or.inl rfl

/-- Two-grid jump-norm stable decomposition of `DispSpace d (nH * m)` into the coarse geometric
prolongation space and enlarged vertex-patch spaces, with stability constant depending only on `d`
and `m`. -/
theorem twoGridJumpDecomp {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {nH : ℕ}, 1 ≤ nH → ∀ (P : ColoredVertexPatches d (nH * m)) {h : ℝ}, 0 < h →
        ∀ v : DispSpace d (nH * m),
          ∃ (wU : Cell d nH × Fin d → ℝ)
            (wi : ∀ a : Vertex d (nH * m),
              { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ),
            Function.uncurry v = coarseDispProlongMat d nH m *ᵥ wU +
              ∑ a : Vertex d (nH * m), (patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a ∧
            jumpSqNorm h (Function.curry (coarseDispProlongMat d nH m *ᵥ wU)) +
              ∑ a : Vertex d (nH * m),
                jumpSqNorm h (Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
              C_J * jumpSqNorm h v := by
  obtain ⟨C_I, C_A, hCI, hCA, hQI⟩ := quasiInterpU_jump_and_l2_bound hd hm
  refine ⟨C_I + (4 * d : ℝ) * (m : ℝ) ^ 2 * C_A, by positivity, fun {nH} hnH P {h} hh v ↦ ?_⟩
  let wU : Cell d nH × Fin d → ℝ := Function.uncurry (coarseCellAvg d nH m v)
  let e : DispSpace d (nH * m) := v - quasiInterpU d nH m v
  let wi : ∀ a : Vertex d (nH * m), { c : Cell d (nH * m) // c ∈ P.patchCells a } × Fin d → ℝ :=
    fun a p ↦ if cellBaseVertex p.1.1 = a then e p.1.1 p.2 else 0
  refine ⟨wU, wi, ?_, ?_⟩
  · ext ⟨c, j⟩
    simp only [Function.uncurry_apply_pair, Pi.add_apply, coarseDispProlongMat_mulVec_apply,
      Finset.sum_apply, patchRestrictMat_transpose_mulVec_apply, wi]
    rw [Finset.sum_eq_single (cellBaseVertex c)]
    · have hmem : c ∈ P.patchCells (cellBaseVertex c) :=
        P.enlarges (cellBaseVertex c) (mem_incidentCells_cellBaseVertex c)
      have hcur : Function.curry wU = coarseCellAvg d nH m v := Function.curry_uncurry _
      simp only [hcur, hmem, ↓reduceDIte, ↓reduceIte, e, Pi.sub_apply, quasiInterpU_apply]; ring
    · intro a _ ha; by_cases hc : c ∈ P.patchCells a <;> simp [hc, ha.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hcurU : Function.curry (coarseDispProlongMat d nH m *ᵥ wU) = quasiInterpU d nH m v := by
      ext c j; simp [wU, Function.curry_uncurry]
    rw [hcurU]
    have ⟨hJ, hL2⟩ := hQI hnH hh v
    have hinv_sum : ∑ a : Vertex d (nH * m),
        jumpSqNorm h (Function.curry ((patchRestrictMat (P.patchCells a))ᵀ *ᵥ wi a)) ≤
        (4 * d : ℝ) * h⁻¹ ^ 2 * dispL2SqNorm h e := by
      refine (Finset.sum_le_sum fun a _ ↦ jumpSqNorm_le_inv_sq_dispL2SqNorm hh _).trans_eq ?_
      rw [← Finset.mul_sum]; congr 1
      simp only [dispL2SqNorm_def, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (cellBaseVertex c)]
      · have hmem : c ∈ P.patchCells (cellBaseVertex c) :=
          P.enlarges (cellBaseVertex c) (mem_incidentCells_cellBaseVertex c)
        simp [Function.curry_apply, patchRestrictMat_transpose_mulVec_apply, hmem, wi]
      · intro a _ ha
        by_cases hc : c ∈ P.patchCells a <;>
          simp [Function.curry_apply, patchRestrictMat_transpose_mulVec_apply, hc, wi, ha.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hinv2 : (4 * d : ℝ) * h⁻¹ ^ 2 * dispL2SqNorm h e ≤
        (4 * d : ℝ) * (m : ℝ) ^ 2 * C_A * jumpSqNorm h v := by
      calc (4 * d : ℝ) * h⁻¹ ^ 2 * dispL2SqNorm h e
          ≤ (4 * d : ℝ) * h⁻¹ ^ 2 * (C_A * ((m : ℝ) * h) ^ 2 * jumpSqNorm h v) :=
            mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = (4 * d : ℝ) * (m : ℝ) ^ 2 * C_A * jumpSqNorm h v := by
            have hh0 : h ≠ 0 := hh.ne'; field_simp [hh0]
    linarith [hinv_sum.trans hinv2]

end TwoGridDecomposition

end Papers.arxiv_2609_38871
