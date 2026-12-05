/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Ummer Mushtaq, Leonardo de
   Lima, "On distance integral and distance Laplacian integral graphs", arXiv:2603.07232,
   https://arxiv.org/abs/2603.07232. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_07232/README.md.
-/

public import Papers.arxiv_2603_07232.Spectra

/-!
# Distance Spectrum of `K_{p,p} \nabla C_n` for `arXiv:2603.07232`

This module formalizes the exact characteristic polynomial factorization and distance-spectrum
integrality equivalence for the complete-bipartite–cycle join `K_{p,p} \nabla C_n`:

- `charpoly_distanceMatrix_bipartiteCycleJoinGraph`: exact characteristic polynomial of
  `D(K_{p,p} \nabla C_n)` for `1 ≤ p` and `3 ≤ n`, including the simple eigenvalue `p - 2` omitted
  from the source statement.
- `hasIntegralSpectrum_distanceMatrix_bipartiteCycleJoinGraph_iff`: `D(K_{p,p} \nabla C_n)` has
  integral spectrum iff `n ∈ {3, 4, 6}` and `(2n + 3p - 6)^2 - 16pn + 48p + 16n - 32` is an
  integer square.

## Source correspondence

Corresponds to Theorem `\ref{t3}` of `main_after_referee.tex`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2603_07232

section BipartiteCycleSpectrum

private lemma dist_bipartiteCycle_eq_block {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    (bipartiteCycleJoinGraph p n).distanceMatrix ℝ =
      Matrix.reindex
        (Equiv.sumCongr (sigmaFinTwoEquiv (Fin p)) (Equiv.refl (Fin n)))
        (Equiv.sumCongr (sigmaFinTwoEquiv (Fin p)) (Equiv.refl (Fin n)))
        (Matrix.fromBlocks
          (Matrix.shiftedBlockEquitableMatrix (fun _ : Fin 2 ↦ p) (fun _ ↦ 0) (fun _ ↦ 2)
            (Matrix.of fun i j ↦ if i = j then 2 else 1))
          (Matrix.of fun _ _ ↦ 1)
          (Matrix.of fun _ _ ↦ 1)
          ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
            (2 : ℝ) • (Matrix.of fun _ _ ↦ 1) +
            (-1 : ℝ) • (SimpleGraph.cycleGraph n).adjMatrix ℝ)) := by
  ext x y
  rcases x with (i | i) | u <;> rcases y with (j | j) | v
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      sigmaFinTwoEquiv_symm_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.shiftedBlockEquitableMatrix_apply, SimpleGraph.distanceMatrix_apply]
    rw [dist_bipartiteCycleJoinGraph hp (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨0, i⟩ : Σ _ : Fin 2, Fin p) ≠ ⟨0, j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.mk.inj h).2)
      simp [hij, hne]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
      sigmaFinTwoEquiv_symm_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.shiftedBlockEquitableMatrix_apply, SimpleGraph.distanceMatrix_apply]
    rw [dist_bipartiteCycleJoinGraph hp (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨1, i⟩ : Σ _ : Fin 2, Fin p) ≠ ⟨1, j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.mk.inj h).2)
      simp [hij, hne]
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.distanceMatrix_apply,
      dist_bipartiteCycleJoinGraph hp (by omega)]
    simp
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, SimpleGraph.distanceMatrix_apply]
    rw [dist_bipartiteCycleJoinGraph hp (by omega)]
    by_cases huv : u = v
    · subst huv
      simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : (SimpleGraph.cycleGraph n).Adj u v
      · have hadj' : (bipartiteCycleJoinGraph p n).Adj (.inr u) (.inr v) := hadj
        simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]; norm_num
      · have hadj' : ¬ (bipartiteCycleJoinGraph p n).Adj (.inr u) (.inr v) := hadj
        simp [huv, hadj, hadj', SimpleGraph.adjMatrix_apply]

/-- Repaired Theorem `\ref{t3}`: exact characteristic polynomial of `D(K_{p,p} \nabla C_n)`
(`1 ≤ p`, `3 ≤ n`), including the simple eigenvalue `p - 2` omitted in the source statement. -/
theorem charpoly_distanceMatrix_bipartiteCycleJoinGraph {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    ((bipartiteCycleJoinGraph p n).distanceMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (n : ℝ) + 3 * (p : ℝ) - 6) * Polynomial.X +
          Polynomial.C (4 * (p : ℝ) * (n : ℝ) - 12 * (p : ℝ) - 4 * (n : ℝ) + 8)) *
        (Polynomial.X + Polynomial.C 2) ^ (2 * p - 2) *
        ∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))) := by
  rw [dist_bipartiteCycle_eq_block hp hn, Matrix.charpoly_reindex]
  rw [charpoly_fromBlocks_shiftedBlockEquitable_cycle (fun _ : Fin 2 ↦ p) (fun _ ↦ hp) hn
    (fun _ ↦ 0) (fun _ ↦ 2) (Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1)
    (fun _ ↦ 1) (fun _ ↦ 1) (-2) 2 (-1)]
  let Q : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
    Matrix.fromBlocks
      (Matrix.shiftedBlockEquitableQuotient (fun _ : Fin 2 ↦ p) (fun _ ↦ 0) (fun _ ↦ 2)
        (Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1))
      (Matrix.of fun _ (_ : Unit) ↦ (n : ℝ) * 1)
      (Matrix.of fun (_ : Unit) _ ↦ (p : ℝ) * 1)
      (Matrix.of fun (_ _ : Unit) ↦ (-2 : ℝ) + (n : ℝ) * 2 + 2 * (-1))
  let Q3 : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 2 * (p : ℝ) - 2
      | 0, 1 => (p : ℝ)
      | 0, 2 => (n : ℝ)
      | 1, 0 => (p : ℝ)
      | 1, 1 => 2 * (p : ℝ) - 2
      | 1, 2 => (n : ℝ)
      | 2, 0 => (p : ℝ)
      | 2, 1 => (p : ℝ)
      | 2, 2 => 2 * (n : ℝ) - 4
  let e3 : Fin 3 ≃ Fin 2 ⊕ Unit :=
    { toFun := fun i ↦
        match i with
        | 0 => .inl 0
        | 1 => .inl 1
        | 2 => .inr ()
      invFun := Sum.elim (fun i ↦ if i = 0 then 0 else 1) (fun _ ↦ 2)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with i | ⟨⟨⟩⟩
        · fin_cases i <;> rfl
        · rfl }
  have hQ_re : Matrix.reindex e3 e3 Q3 = Q := by
    ext x y
    rcases x with i | ⟨⟨⟩⟩ <;> rcases y with j | ⟨⟨⟩⟩
    · fin_cases i <;> fin_cases j <;>
        rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      · dsimp only [Q3, Q, e3, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
        rw [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply]
        simp only [Fin.zero_eta, ↓reduceIte, zero_add]
        rw [Nat.cast_sub hp, Nat.cast_one]; ring
      · dsimp only [Q3, Q, e3, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
        rw [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply]
        simp [Fin.ext_iff]
      · dsimp only [Q3, Q, e3, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
        rw [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply]
        simp [Fin.ext_iff]
      · dsimp only [Q3, Q, e3, Equiv.coe_fn_symm_mk, Sum.elim_inl,
          Matrix.fromBlocks_apply₁₁]
        rw [Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply]
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, zero_add]
        rw [Nat.cast_sub hp, Nat.cast_one]; ring
    · fin_cases i <;> simp [e3, Q3, Q]
    · fin_cases j <;> simp [e3, Q3, Q]
    · simp [e3, Q3, Q]; ring
  have hQ_cp : Q.charpoly =
      (Polynomial.X - Polynomial.C ((p : ℝ) - 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (2 * (n : ℝ) + 3 * (p : ℝ) - 6) * Polynomial.X +
          Polynomial.C (4 * (p : ℝ) * (n : ℝ) - 12 * (p : ℝ) - 4 * (n : ℝ) + 8)) := by
    rw [← hQ_re, Matrix.charpoly_reindex, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      Q3, Matrix.of_apply, map_sub, map_add, map_mul, map_ofNat]
    ring
  have hprod :
      (∏ i : Fin 2, (Polynomial.X - Polynomial.C ((0 : ℝ) - 2)) ^ (p - 1)) =
        (Polynomial.X + Polynomial.C 2) ^ (2 * p - 2) := by
    rw [Fin.prod_univ_two]
    have h0 : Polynomial.X - Polynomial.C ((0 : ℝ) - 2) = Polynomial.X + Polynomial.C 2 := by
      simp [sub_eq_add_neg]
    rw [h0, ← pow_add, show p - 1 + (p - 1) = 2 * p - 2 by omega]
  rw [hQ_cp, hprod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [sub_eq_add_neg]
  ring

/-- Necessary and sufficient integrality condition for `D(K_{p,p} \nabla C_n)` (`1 ≤ p`, `3 ≤ n`).
Since `p - 2` is already an integer, the corrected integrality condition agrees with the paper's
condition. -/
theorem hasIntegralSpectrum_distanceMatrix_bipartiteCycleJoinGraph_iff {p n : ℕ} (hp : 1 ≤ p)
    (hn : 3 ≤ n) :
    ((bipartiteCycleJoinGraph p n).distanceMatrix ℝ).HasIntegralSpectrum ↔
      (n = 3 ∨ n = 4 ∨ n = 6) ∧
        ∃ c : ℤ, (2 * (n : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
          16 * (p : ℝ) * (n : ℝ) + 48 * (p : ℝ) + 16 * (n : ℝ) - 32 = (c : ℝ) ^ 2 := by
  let b : ℝ := 2 * (n : ℝ) + 3 * (p : ℝ) - 6
  let c : ℝ := 4 * (p : ℝ) * (n : ℝ) - 12 * (p : ℝ) - 4 * (n : ℝ) + 8
  let q : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C c
  have hcp := charpoly_distanceMatrix_bipartiteCycleJoinGraph hp hn
  have hcp_ne : ((bipartiteCycleJoinGraph p n).distanceMatrix ℝ).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hd_pos : 0 ≤ b ^ 2 - 4 * c := by
    have hid : b ^ 2 - 4 * c =
        (3 * (p : ℝ) - 2 * (n : ℝ) + 2) ^ 2 + 8 * (p : ℝ) * (n : ℝ) := by
      dsimp [b, c]; ring
    rw [hid]
    positivity
  have hroots :
      ∀ r : ℝ, r ∈ ((bipartiteCycleJoinGraph p n).distanceMatrix ℝ).charpoly.roots ↔
        r = (p : ℝ) - 2 ∨ q.IsRoot r ∨ (1 < p ∧ r = -2) ∨
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
    intro r
    rw [Polynomial.mem_roots hcp_ne, Polynomial.IsRoot.def, hcp, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_mul, mul_eq_zero, mul_eq_zero, mul_eq_zero,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    have hpow :
        ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ (2 * p - 2)).eval r = 0 ↔ r = -2 ∧ 1 < p := by
      rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        pow_eq_zero_iff', add_eq_zero_iff_eq_neg, show 2 * p - 2 ≠ 0 ↔ 1 < p by omega]
    have hprod :
        (∏ k ∈ Finset.Ico 1 n,
          (Polynomial.X + Polynomial.C (2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))).eval
            r = 0 ↔
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            r = -(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) := by
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Finset.mem_Ico, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        add_eq_zero_iff_eq_neg]
      exact ⟨fun ⟨k, ⟨hk1, hkn⟩, hr⟩ ↦ ⟨k, hk1, hkn, hr⟩,
        fun ⟨k, hk1, hkn, hr⟩ ↦ ⟨k, ⟨hk1, hkn⟩, hr⟩⟩
    have hq_eval : q.eval r =
        (Polynomial.X ^ 2 - Polynomial.C (2 * (n : ℝ) + 3 * (p : ℝ) - 6) * Polynomial.X +
          Polynomial.C (4 * (p : ℝ) * (n : ℝ) - 12 * (p : ℝ) - 4 * (n : ℝ) + 8)).eval r := rfl
    rw [← hq_eval, hpow, hprod]
    constructor
    · rintro (((hr0 | hq) | ⟨hr, hp1⟩) | hcyc)
      · exact Or.inl hr0
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (Or.inl ⟨hp1, hr⟩))
      · exact Or.inr (Or.inr (Or.inr hcyc))
    · rintro (hr0 | hq | ⟨hp1, hr⟩ | hcyc)
      · exact Or.inl (Or.inl (Or.inl hr0))
      · exact Or.inl (Or.inl (Or.inr hq))
      · exact Or.inl (Or.inr ⟨hr, hp1⟩)
      · exact Or.inr hcyc
  rw [Matrix.hasIntegralSpectrum_iff]
  constructor
  · intro hint
    have hcos : n = 3 ∨ n = 4 ∨ n = 6 := by
      refine (forall_Ico_two_mul_cos_isInt_iff hn).mp fun k hk1 hkn ↦ ?_
      have hmem := (hroots (-(2 + 2 * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))))).mpr
        (Or.inr (Or.inr (Or.inr ⟨k, hk1, hkn, rfl⟩)))
      obtain ⟨z, hz⟩ := hint _ hmem
      exact ⟨-z - 2, by push_cast; linarith⟩
    refine ⟨hcos, ?_⟩
    let r₁ : ℝ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    let r₂ : ℝ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    have hr₁_root : q.IsRoot r₁ := (isRoot_quadratic_iff hd_pos).mpr (Or.inl rfl)
    have hr₂_root : q.IsRoot r₂ := (isRoot_quadratic_iff hd_pos).mpr (Or.inr rfl)
    obtain ⟨z₁, hz₁⟩ := hint r₁ ((hroots r₁).mpr (Or.inr (Or.inl hr₁_root)))
    obtain ⟨z₂, hz₂⟩ := hint r₂ ((hroots r₂).mpr (Or.inr (Or.inl hr₂_root)))
    have hdiff : Real.sqrt (b ^ 2 - 4 * c) = ((z₁ - z₂ : ℤ) : ℝ) := by
      have : r₁ - r₂ = Real.sqrt (b ^ 2 - 4 * c) := by dsimp [r₁, r₂]; ring
      push_cast; linarith
    have hsq : b ^ 2 - 4 * c = ((z₁ - z₂ : ℤ) : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt hd_pos, hdiff]
    have hid : b ^ 2 - 4 * c =
        (2 * (n : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
          16 * (p : ℝ) * (n : ℝ) + 48 * (p : ℝ) + 16 * (n : ℝ) - 32 := by
      dsimp [b, c]; ring
    exact ⟨z₁ - z₂, by linarith⟩
  · rintro ⟨hn', ⟨s, hs⟩⟩ r hr
    rcases (hroots r).mp hr with rfl | hq | ⟨_, rfl⟩ | ⟨k, _, _, rfl⟩
    · exact ⟨(p : ℤ) - 2, by push_cast; rfl⟩
    · have hdisc : b ^ 2 - 4 * c = (s : ℝ) ^ 2 := by
        have hid : b ^ 2 - 4 * c =
            (2 * (n : ℝ) + 3 * (p : ℝ) - 6) ^ 2 -
              16 * (p : ℝ) * (n : ℝ) + 48 * (p : ℝ) + 16 * (n : ℝ) - 32 := by
          dsimp [b, c]; ring
        linarith
      rw [isRoot_quadratic_iff hd_pos, hdisc, Real.sqrt_sq_eq_abs] at hq
      have hsq_par : ((2 * (n : ℤ) + 3 * (p : ℤ) - 6) ^ 2 - s ^ 2 : ℤ) =
          4 * (4 * (p : ℤ) * (n : ℤ) - 12 * (p : ℤ) - 4 * (n : ℤ) + 8) := by
        have hr_eq : ((2 * (n : ℤ) + 3 * (p : ℤ) - 6) ^ 2 - s ^ 2 : ℝ) =
            4 * (4 * (p : ℝ) * (n : ℝ) - 12 * (p : ℝ) - 4 * (n : ℝ) + 8) := by
          push_cast; linarith
        exact_mod_cast hr_eq
      have hs_par := even_add_abs_and_sub_abs_of_sq_sub_eq_four_mul
        (2 * (n : ℤ) + 3 * (p : ℤ) - 6) s _ hsq_par
      have habs : |(s : ℝ)| = ((|s| : ℤ) : ℝ) := Int.cast_abs.symm
      rcases hq with hr | hr
      · obtain ⟨k, hk⟩ := hs_par.1
        refine ⟨k, ?_⟩
        have hkR : (2 * (n : ℝ) + 3 * (p : ℝ) - 6 + ((|s| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 2 * (n : ℤ) + 3 * (p : ℤ) - 6 + |s| = 2 * k by omega
        dsimp [b] at hr
        rw [habs] at hr
        linarith
      · obtain ⟨k, hk⟩ := hs_par.2
        refine ⟨k, ?_⟩
        have hkR : (2 * (n : ℝ) + 3 * (p : ℝ) - 6 - ((|s| : ℤ) : ℝ)) = 2 * (k : ℝ) := by
          exact_mod_cast show 2 * (n : ℤ) + 3 * (p : ℤ) - 6 - |s| = 2 * k by omega
        dsimp [b] at hr
        rw [habs] at hr
        linarith
    · exact ⟨-2, by norm_num⟩
    · obtain ⟨z, hz⟩ := (forall_two_mul_cos_isInt_iff hn).mpr hn' k
      exact ⟨-(2 + z), by push_cast; linarith⟩

end BipartiteCycleSpectrum

end Papers.arxiv_2603_07232
