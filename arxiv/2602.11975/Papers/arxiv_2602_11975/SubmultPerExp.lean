module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.SubmultGridBlock
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grid block contraction and exponential permanent bounds

This module formalizes:

* `isProjection_permTensor_pad`, `circuitComplexity_permTensor_mono`: padding a permanent tensor
  `per_n` into `per_M` (`n ≤ M`).
* `lem_contract_grid`: block contraction complexity of `gridGraph n n` into `gridGraph k k` with
  edge dimension `b ^ (n / k)`:
  `C(T_{G_{n, n}, b}) ≤ 3 * b ^ 2 * n ^ 2 * b ^ (4 * (n / k)) + C(T_{G_{k, k}, b ^ (n / k)})`.
* `circuitComplexity_permTensor_grid_block_bound`: monotone cell-by-cell permanent block DP bound
  `C(per_{k m - 2}) ≤ 18 * k ^ 2 * m * 9 ^ m + C(T_{m · G_{k, k}, 2})`.
* `thm_intro_submult_per`: Theorem 1.3 (`main.tex:288-292, 1199-1206`) literally — for every
  `0 < c < 1`, submultiplicativity on `⌈4 / c⌉^2`-mode tensors implies `C(per_n) ≤ C · 2^{c n}`
  (and likewise `ComputedWithin` for `permFamily F` in `thm_intro_submult_per_computedWithin`).
-/

public section

namespace Papers.arxiv_2602_11975

open Finset

/-- Concatenate a finite family of `ArithDAG`s (each of size `≤ B`) into a single `ArithDAG` of
size `≤ Fintype.card ι * B`. -/
theorem exists_all_blocks_dag.{u} {F σ ι : Type*} [CommSemiring F] [Fintype ι]
    (B : ℕ) (P : ι → Type u)
    (evalTarget : ∀ i : ι, P i → MvPolynomial σ F)
    (hEach : ∀ i : ι, ∃ (D : ArithDAG F σ) (out : P i → Fin D.numGates),
      D.size ≤ B ∧ ∀ p : P i, D.evalGate (out p) = evalTarget i p) :
    ∃ (D : ArithDAG F σ) (out : ∀ i : ι, P i → Fin D.numGates),
      D.size ≤ Fintype.card ι * B ∧ ∀ (i : ι) (p : P i), D.evalGate (out i p) = evalTarget i p := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin : ∀ (n : ℕ) (P' : Fin n → Type u) (tgt : ∀ i : Fin n, P' i → MvPolynomial σ F),
      (∀ i : Fin n, ∃ (D : ArithDAG F σ) (out : P' i → Fin D.numGates),
        D.size ≤ B ∧ ∀ p : P' i, D.evalGate (out p) = tgt i p) →
      ∃ (D : ArithDAG F σ) (out : ∀ i : Fin n, P' i → Fin D.numGates),
        D.size ≤ n * B ∧ ∀ (i : Fin n) (p : P' i), D.evalGate (out i p) = tgt i p := by
    intro n
    induction n with
    | zero =>
      intro P' tgt _
      refine ⟨{ numGates := 0, gates := fun i => Fin.elim0 i }, fun i => Fin.elim0 i,
        by simp [ArithDAG.size_eq_sum], fun i => Fin.elim0 i⟩
    | succ n ih =>
      intro P' tgt hE
      obtain ⟨D1, out1, hs1, he1⟩ :=
        ih (fun i => P' i.castSucc) (fun i => tgt i.castSucc) (fun i => hE i.castSucc)
      obtain ⟨D2, out2, hs2, he2⟩ := hE (Fin.last n)
      have hcast_eq : ∀ {j₁ j₂ : Fin (n + 1)} (h : j₁ = j₂) (q : P' j₁),
          tgt j₂ (cast (congrArg P' h) q) = tgt j₁ q := by
        rintro j₁ _ rfl _; rfl
      refine ⟨D1.append D2, fun i =>
          if hi : i.1 < n then fun p =>
            let hEq : i = (⟨i.1, hi⟩ : Fin n).castSucc := Fin.ext rfl
            ⟨(out1 ⟨i.1, hi⟩ (cast (congrArg P' hEq) p)).1,
              Nat.lt_add_right D2.numGates (out1 _ _).2⟩
          else fun p =>
            let hEq : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.2; omega)
            ⟨D1.numGates + (out2 (cast (congrArg P' hEq) p)).1,
              Nat.add_lt_add_left (out2 _).2 D1.numGates⟩,
        ?_, ?_⟩
      · rw [ArithDAG.size_append, Nat.succ_mul]
        exact Nat.add_le_add hs1 hs2
      · intro i p
        by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte]
          rw [ArithDAG.evalGate_append_left]
          exact (he1 ⟨i.1, hi⟩ _).trans (hcast_eq (Fin.ext rfl) p)
        · simp only [hi, ↓reduceDIte]
          rw [ArithDAG.evalGate_append_right]
          exact (he2 _).trans
            (hcast_eq (Fin.ext (by rw [Fin.val_last]; have := i.2; omega)) p)
  obtain ⟨D, out, hs, he⟩ := hfin (Fintype.card ι) (fun j => P (e.symm j))
    (fun j => evalTarget (e.symm j)) (fun j => hEach (e.symm j))
  refine ⟨D, fun i p => out (e i) (cast (by rw [Equiv.symm_apply_apply]) p), hs, fun i p => ?_⟩
  have h1 := he (e i) (cast (by rw [Equiv.symm_apply_apply]) p)
  have h2 : ∀ (j : ι) (heq : j = i) (q : P j),
      evalTarget j q = evalTarget i (cast (by rw [heq]) q) := by
    rintro _ rfl _; rfl
  rw [h2 (e.symm (e i)) (Equiv.symm_apply_apply e i)] at h1
  simpa using h1

/-! ### Permanent padding (`n ≤ M`) -/

/-- For `n ≤ M`, `permTensor F n` is a projection of `permTensor F M` via block-diagonal padding
`diag(A, I_{M - n})`. -/
theorem isProjection_permTensor_pad (F : Type*) [CommSemiring F] {n M : ℕ} (h : n ≤ M) :
    IsProjection (permTensor F n) (permTensor F M) := by
  classical
  let σ : SimpleSub F (fun _ : Fin n => Fin n) (fun _ : Fin M => Fin M) :=
    fun ⟨i, j⟩ =>
      if hi : i.1 < n then
        if hj : j.1 < n then Sum.inr ⟨⟨i.1, hi⟩, ⟨j.1, hj⟩⟩ else Sum.inl 0
      else if i = j then Sum.inl 1 else Sum.inl 0
  refine ⟨σ, fun i j₁ j₂ k₁ x₁ k₂ x₂ h₁ h₂ => ?_, ?_⟩
  · have hfst : ∀ (j : Fin M) (k x : Fin n), σ ⟨i, j⟩ = Sum.inr ⟨k, x⟩ → k.1 = i.1 := by
      intro j k x heq
      dsimp only [σ] at heq
      split_ifs at heq
      cases heq
      rfl
    exact Fin.ext ((hfst j₁ k₁ x₁ h₁).trans (hfst j₂ k₂ x₂ h₂).symm)
  rw [toMvPolynomial_permTensor, toMvPolynomial_permTensor, applySimpleSub_eq_eval₂,
    MvPolynomial.eval₂_sum]
  let extPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin M) :=
    { toFun := fun i =>
        if hi : i.1 < n then ⟨(π ⟨i.1, hi⟩).1, lt_of_lt_of_le (π ⟨i.1, hi⟩).2 h⟩ else i
      invFun := fun i =>
        if hi : i.1 < n then ⟨(π.symm ⟨i.1, hi⟩).1, lt_of_lt_of_le (π.symm ⟨i.1, hi⟩).2 h⟩ else i
      left_inv := fun i => by
        by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte, Fin.is_lt]
          apply Fin.ext
          dsimp only
          have hfin : (⟨(π ⟨i.1, hi⟩).1, (π ⟨i.1, hi⟩).2⟩ : Fin n) = π ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply]
        · simp [hi]
      right_inv := fun i => by
        by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte, Fin.is_lt]
          apply Fin.ext
          dsimp only
          have hfin : (⟨(π.symm ⟨i.1, hi⟩).1, (π.symm ⟨i.1, hi⟩).2⟩ : Fin n) =
              π.symm ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hfin, Equiv.apply_symm_apply]
        · simp [hi] }
  have hext_inj : Function.Injective extPerm := by
    intro π₁ π₂ heq
    ext i
    have hval := congrArg (fun (e : Equiv.Perm (Fin M)) => (e ⟨i.1, lt_of_lt_of_le i.2 h⟩).1) heq
    simp only [extPerm, Equiv.coe_fn_mk, i.2, ↓reduceDIte] at hval
    exact hval
  let good : Finset (Equiv.Perm (Fin M)) := Finset.univ.image extPerm
  rw [← Finset.sum_subset (Finset.subset_univ good)]
  · rw [Finset.sum_image (fun _ _ _ _ heq => hext_inj heq)]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [MvPolynomial.eval₂_prod]
    let small : Finset (Fin M) := Finset.univ.filter fun i : Fin M => i.1 < n
    rw [← Finset.prod_subset (Finset.subset_univ small)]
    · refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ heq => Fin.ext (congrArg (fun x : Fin n => x.1) heq))
        (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun i hi => ?_)
      have hilt : i.1 < n := (Finset.mem_filter.mp hi).2
      rw [MvPolynomial.eval₂_X]
      dsimp only [σ, extPerm, Equiv.coe_fn_mk]
      simp only [hilt, ↓reduceDIte, Fin.is_lt, Sum.elim_inr]
    · intro i _ hi
      have hnot : ¬ i.1 < n := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [MvPolynomial.eval₂_X]
      dsimp only [σ, extPerm, Equiv.coe_fn_mk]
      simp only [hnot, ↓reduceDIte, ↓reduceIte, Sum.elim_inl, map_one]
  · intro τ _ hτ
    have hex : ∃ i : Fin M, ¬ i.1 < n ∧ τ i ≠ i := by
      by_contra hall
      push Not at hall
      have hlt_closed : ∀ i : Fin M, i.1 < n → (τ i).1 < n := by
        intro i hi
        by_contra hge
        have hfix := hall (τ i) (Nat.le_of_not_lt hge)
        have hinv := τ.injective hfix
        rw [hinv] at hge
        exact hge hi
      have hinv_closed : ∀ i : Fin M, i.1 < n → (τ.symm i).1 < n := by
        intro i hi
        by_contra hge
        have hfix := hall (τ.symm i) (Nat.le_of_not_lt hge)
        rw [Equiv.apply_symm_apply] at hfix
        rw [← hfix] at hge
        exact hge hi
      let π : Equiv.Perm (Fin n) :=
        { toFun := fun i => ⟨(τ ⟨i.1, lt_of_lt_of_le i.2 h⟩).1,
            hlt_closed ⟨i.1, lt_of_lt_of_le i.2 h⟩ i.2⟩
          invFun := fun i => ⟨(τ.symm ⟨i.1, lt_of_lt_of_le i.2 h⟩).1,
            hinv_closed ⟨i.1, lt_of_lt_of_le i.2 h⟩ i.2⟩
          left_inv := fun i => Fin.ext (by
            dsimp only
            have hfin : (⟨(τ ⟨i.1, lt_of_lt_of_le i.2 h⟩).1,
                lt_of_lt_of_le (hlt_closed ⟨i.1, lt_of_lt_of_le i.2 h⟩ i.2) h⟩ : Fin M) =
                τ ⟨i.1, lt_of_lt_of_le i.2 h⟩ := Fin.ext rfl
            rw [hfin, Equiv.symm_apply_apply])
          right_inv := fun i => Fin.ext (by
            dsimp only
            have hfin : (⟨(τ.symm ⟨i.1, lt_of_lt_of_le i.2 h⟩).1,
                lt_of_lt_of_le (hinv_closed ⟨i.1, lt_of_lt_of_le i.2 h⟩ i.2) h⟩ : Fin M) =
                τ.symm ⟨i.1, lt_of_lt_of_le i.2 h⟩ := Fin.ext rfl
            rw [hfin, Equiv.apply_symm_apply]) }
      apply hτ
      refine Finset.mem_image.mpr ⟨π, Finset.mem_univ π, ?_⟩
      ext i
      by_cases hi : i.1 < n
      · simp [extPerm, π, hi]
      · simp only [extPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]
        exact congrArg Fin.val (hall i (Nat.le_of_not_lt hi)).symm
    rcases hex with ⟨i, hnot, hne⟩
    rw [MvPolynomial.eval₂_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [MvPolynomial.eval₂_X]
    dsimp only [σ]
    have hne' : ¬ i = τ i := fun heq => hne heq.symm
    simp only [hnot, hne', ↓reduceDIte, ↓reduceIte, Sum.elim_inl, map_zero]

/-- Monotonicity of permanent tensor circuit complexity in `n`. -/
theorem circuitComplexity_permTensor_mono (F : Type*) [CommSemiring F] {n M : ℕ} (h : n ≤ M) :
    circuitComplexity (permTensor F n) ≤ circuitComplexity (permTensor F M) :=
  circuitComplexity_le_of_isProjection (isProjection_permTensor_pad F h)

/-! ### Block boundary incidence helpers -/

private theorem val_finProdFinEquiv' {a b : ℕ} (p : Fin a × Fin b) :
    (finProdFinEquiv p).1 = p.1.1 * b + p.2.1 := by
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

private def blockTopInc {k m : ℕ} (bi bj : Fin k) (s : Fin m) (h : 0 < bi.1) :
    ((gridGraph k k).smul m).Incident (bi, bj) :=
  ⟨(s, .vert ⟨bi.1 - 1, by have := bi.2; omega⟩ bj),
    Or.inr (Prod.ext (Fin.ext (by simp; omega)) rfl)⟩

private def blockBotInc {k m : ℕ} (bi bj : Fin k) (s : Fin m) (h : bi.1 + 1 < k) :
    ((gridGraph k k).smul m).Incident (bi, bj) :=
  ⟨(s, .vert ⟨bi.1, by omega⟩ bj), Or.inl (Prod.ext (Fin.ext rfl) rfl)⟩

private def blockLeftInc {k m : ℕ} (bi bj : Fin k) (r : Fin m) (h : 0 < bj.1) :
    ((gridGraph k k).smul m).Incident (bi, bj) :=
  ⟨(r, .horiz bi ⟨bj.1 - 1, by have := bj.2; omega⟩),
    Or.inr (Prod.ext rfl (Fin.ext (by simp; omega)))⟩

private def blockRightInc {k m : ℕ} (bi bj : Fin k) (r : Fin m) (h : bj.1 + 1 < k) :
    ((gridGraph k k).smul m).Incident (bi, bj) :=
  ⟨(r, .horiz bi ⟨bj.1, by omega⟩), Or.inl (Prod.ext rfl (Fin.ext rfl))⟩

private theorem cellIncToBlock_top {k m b : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (hi : 0 < (finProdFinEquiv (bi, r)).1)
    (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b)
    (fInt : BlockIntraEdge m → Fin b) :
    Sum.elim g fInt
        (cellIncToBlock hm bi bj r s
          (gridTopInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi)) =
      if hr : r.1 = 0 then
        g (blockTopInc bi bj s (by rw [val_finProdFinEquiv'] at hi; nlinarith))
      else fInt (.v ⟨r.1 - 1, by have := r.2; omega⟩ s) := by
  have hval : (finProdFinEquiv (bi, r)).1 = bi.1 * m + r.1 := val_finProdFinEquiv' (bi, r)
  by_cases hr : r.1 = 0
  · have hbi : 0 < bi.1 := by rw [hval, hr] at hi; nlinarith
    have hm1 : (m - 1) + 1 = m := by omega
    have hbi1 : (bi.1 - 1) + 1 = bi.1 := by omega
    have heq : (finProdFinEquiv (bi, r)).1 - 1 = (bi.1 - 1) * m + (m - 1) := by
      have h1 : 1 ≤ bi.1 * m := Nat.mul_pos hbi hm
      have h2 : (bi.1 - 1) * m + m = bi.1 * m := by rw [← Nat.add_one_mul, hbi1]
      rw [hval, hr, add_zero]; omega
    have hq : ((finProdFinEquiv (bi, r)).1 - 1) / m = bi.1 - 1 := by
      rw [heq, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : ((finProdFinEquiv (bi, r)).1 - 1) % m = m - 1 := by
      rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hge : ¬ ((finProdFinEquiv (bi, r)).1 - 1) % m < m - 1 := by rw [hmod]; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridTopInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi).1 =
        .inl (blockTopInc bi bj s hbi).1 := by
      simp only [gridTopInc_val, blockTopInc, gridEdgeBlockEquiv_vert, hge, ↓reduceDIte]
      have hqj : (finProdFinEquiv (bj, s)).1 / m = bj.1 := by
        rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
      have hrj : (finProdFinEquiv (bj, s)).1 % m = s.1 := by
        rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
      exact congrArg Sum.inl
        (Prod.ext (Fin.ext hrj) (congrArg₂ GridEdge.vert (Fin.ext hq) (Fin.ext hqj)))
    simp only [hr, ↓reduceDIte]
    rw [cellIncToBlock_eq_inl_of hm bi bj r s _ (blockTopInc bi bj s hbi) hmap]; rfl
  · have heq : (finProdFinEquiv (bi, r)).1 - 1 = bi.1 * m + (r.1 - 1) := by
      rw [hval]; omega
    have hmod : ((finProdFinEquiv (bi, r)).1 - 1) % m = r.1 - 1 := by
      rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := r.2; omega)]
    have hlt : ((finProdFinEquiv (bi, r)).1 - 1) % m < m - 1 := by rw [hmod]; have := r.2; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridTopInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi).1 =
        .inr ((bi, bj), .v ⟨r.1 - 1, by have := r.2; omega⟩ s) := by
      simp only [gridTopInc_val, gridEdgeBlockEquiv_vert, hlt, ↓reduceDIte]
      have hq : ((finProdFinEquiv (bi, r)).1 - 1) / m = bi.1 := by
        rw [heq, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by have := r.2; omega), add_zero]
      have hqj : (finProdFinEquiv (bj, s)).1 / m = bj.1 := by
        rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
      have hrj : (finProdFinEquiv (bj, s)).1 % m = s.1 := by
        rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
      exact congrArg Sum.inr
        (Prod.ext (Prod.ext (Fin.ext hq) (Fin.ext hqj))
          (congrArg₂ BlockIntraEdge.v (Fin.ext hmod) (Fin.ext hrj)))
    simp only [hr, ↓reduceDIte]
    rw [cellIncToBlock_eq_inr_of hm bi bj r s _ (bi, bj) _ hmap]; rfl

private theorem cellIncToBlock_bot {k m b : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (hi : (finProdFinEquiv (bi, r)).1 + 1 < k * m)
    (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b)
    (fInt : BlockIntraEdge m → Fin b) :
    Sum.elim g fInt
        (cellIncToBlock hm bi bj r s
          (gridBotInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi)) =
      if hr : r.1 + 1 < m then fInt (.v ⟨r.1, by omega⟩ s)
      else g (blockBotInc bi bj s (by
        rw [val_finProdFinEquiv'] at hi
        by_contra hge
        have h1 : k ≤ bi.1 + 1 := by omega
        have h2 : k * m ≤ (bi.1 + 1) * m := Nat.mul_le_mul_right m h1
        nlinarith)) := by
  have hval : (finProdFinEquiv (bi, r)).1 = bi.1 * m + r.1 := val_finProdFinEquiv' (bi, r)
  have hq : (finProdFinEquiv (bi, r)).1 / m = bi.1 := by
    rw [hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
  have hmod : (finProdFinEquiv (bi, r)).1 % m = r.1 := by
    rw [hval, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hqj : (finProdFinEquiv (bj, s)).1 / m = bj.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
  have hrj : (finProdFinEquiv (bj, s)).1 % m = s.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  by_cases hr : r.1 + 1 < m
  · have hlt : (finProdFinEquiv (bi, r)).1 % m < m - 1 := by rw [hmod]; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridBotInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi).1 =
        .inr ((bi, bj), .v ⟨r.1, by omega⟩ s) := by
      simp only [gridBotInc_val, gridEdgeBlockEquiv_vert, hlt, ↓reduceDIte]
      exact congrArg Sum.inr
        (Prod.ext (Prod.ext (Fin.ext hq) (Fin.ext hqj))
          (congrArg₂ BlockIntraEdge.v (Fin.ext hmod) (Fin.ext hrj)))
    simp only [hr, ↓reduceDIte]
    rw [cellIncToBlock_eq_inr_of hm bi bj r s _ (bi, bj) _ hmap]; rfl
  · have hbi : bi.1 + 1 < k := by
      rw [hval] at hi
      by_contra hge
      have h1 : k ≤ bi.1 + 1 := by omega
      have h2 : k * m ≤ (bi.1 + 1) * m := Nat.mul_le_mul_right m h1
      nlinarith
    have hge : ¬ (finProdFinEquiv (bi, r)).1 % m < m - 1 := by rw [hmod]; have := r.2; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridBotInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi).1 =
        .inl (blockBotInc bi bj s hbi).1 := by
      simp only [gridBotInc_val, blockBotInc, gridEdgeBlockEquiv_vert, hge, ↓reduceDIte]
      exact congrArg Sum.inl
        (Prod.ext (Fin.ext hrj) (congrArg₂ GridEdge.vert (Fin.ext hq) (Fin.ext hqj)))
    simp only [hr, ↓reduceDIte]
    rw [cellIncToBlock_eq_inl_of hm bi bj r s _ (blockBotInc bi bj s hbi) hmap]; rfl

private theorem cellIncToBlock_left {k m b : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (hj : 0 < (finProdFinEquiv (bj, s)).1)
    (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b)
    (fInt : BlockIntraEdge m → Fin b) :
    Sum.elim g fInt
        (cellIncToBlock hm bi bj r s
          (gridLeftInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj)) =
      if hs : s.1 = 0 then
        g (blockLeftInc bi bj r (by rw [val_finProdFinEquiv'] at hj; nlinarith))
      else fInt (.h r ⟨s.1 - 1, by have := s.2; omega⟩) := by
  have hval : (finProdFinEquiv (bj, s)).1 = bj.1 * m + s.1 := val_finProdFinEquiv' (bj, s)
  have hqi : (finProdFinEquiv (bi, r)).1 / m = bi.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
  have hri : (finProdFinEquiv (bi, r)).1 % m = r.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  by_cases hs : s.1 = 0
  · have hbj : 0 < bj.1 := by rw [hval, hs] at hj; nlinarith
    have hm1 : (m - 1) + 1 = m := by omega
    have hbj1 : (bj.1 - 1) + 1 = bj.1 := by omega
    have heq : (finProdFinEquiv (bj, s)).1 - 1 = (bj.1 - 1) * m + (m - 1) := by
      have h1 : 1 ≤ bj.1 * m := Nat.mul_pos hbj hm
      have h2 : (bj.1 - 1) * m + m = bj.1 * m := by rw [← Nat.add_one_mul, hbj1]
      rw [hval, hs, add_zero]; omega
    have hq : ((finProdFinEquiv (bj, s)).1 - 1) / m = bj.1 - 1 := by
      rw [heq, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : ((finProdFinEquiv (bj, s)).1 - 1) % m = m - 1 := by
      rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hge : ¬ ((finProdFinEquiv (bj, s)).1 - 1) % m < m - 1 := by rw [hmod]; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridLeftInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj).1 =
        .inl (blockLeftInc bi bj r hbj).1 := by
      simp only [gridLeftInc_val, blockLeftInc, gridEdgeBlockEquiv_horiz, hge, ↓reduceDIte]
      exact congrArg Sum.inl
        (Prod.ext (Fin.ext hri) (congrArg₂ GridEdge.horiz (Fin.ext hqi) (Fin.ext hq)))
    simp only [hs, ↓reduceDIte]
    rw [cellIncToBlock_eq_inl_of hm bi bj r s _ (blockLeftInc bi bj r hbj) hmap]; rfl
  · have heq : (finProdFinEquiv (bj, s)).1 - 1 = bj.1 * m + (s.1 - 1) := by rw [hval]; omega
    have hmod : ((finProdFinEquiv (bj, s)).1 - 1) % m = s.1 - 1 := by
      rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := s.2; omega)]
    have hlt : ((finProdFinEquiv (bj, s)).1 - 1) % m < m - 1 := by rw [hmod]; have := s.2; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridLeftInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj).1 =
        .inr ((bi, bj), .h r ⟨s.1 - 1, by have := s.2; omega⟩) := by
      simp only [gridLeftInc_val, gridEdgeBlockEquiv_horiz, hlt, ↓reduceDIte]
      have hq : ((finProdFinEquiv (bj, s)).1 - 1) / m = bj.1 := by
        rw [heq, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (by have := s.2; omega), add_zero]
      exact congrArg Sum.inr
        (Prod.ext (Prod.ext (Fin.ext hqi) (Fin.ext hq))
          (congrArg₂ BlockIntraEdge.h (Fin.ext hri) (Fin.ext hmod)))
    simp only [hs, ↓reduceDIte]
    rw [cellIncToBlock_eq_inr_of hm bi bj r s _ (bi, bj) _ hmap]; rfl

private theorem cellIncToBlock_right {k m b : ℕ} (hm : 0 < m) (bi bj : Fin k) (r s : Fin m)
    (hj : (finProdFinEquiv (bj, s)).1 + 1 < k * m)
    (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b)
    (fInt : BlockIntraEdge m → Fin b) :
    Sum.elim g fInt
        (cellIncToBlock hm bi bj r s
          (gridRightInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj)) =
      if hs : s.1 + 1 < m then fInt (.h r ⟨s.1, by omega⟩)
      else g (blockRightInc bi bj r (by
        rw [val_finProdFinEquiv'] at hj
        by_contra hge
        have h1 : k ≤ bj.1 + 1 := by omega
        have h2 : k * m ≤ (bj.1 + 1) * m := Nat.mul_le_mul_right m h1
        nlinarith)) := by
  have hval : (finProdFinEquiv (bj, s)).1 = bj.1 * m + s.1 := val_finProdFinEquiv' (bj, s)
  have hqi : (finProdFinEquiv (bi, r)).1 / m = bi.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
  have hri : (finProdFinEquiv (bi, r)).1 % m = r.1 := by
    rw [val_finProdFinEquiv', mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hq : (finProdFinEquiv (bj, s)).1 / m = bj.1 := by
    rw [hval, mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
  have hmod : (finProdFinEquiv (bj, s)).1 % m = s.1 := by
    rw [hval, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  by_cases hs : s.1 + 1 < m
  · have hlt : (finProdFinEquiv (bj, s)).1 % m < m - 1 := by rw [hmod]; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridRightInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj).1 =
        .inr ((bi, bj), .h r ⟨s.1, by omega⟩) := by
      simp only [gridRightInc_val, gridEdgeBlockEquiv_horiz, hlt, ↓reduceDIte]
      exact congrArg Sum.inr
        (Prod.ext (Prod.ext (Fin.ext hqi) (Fin.ext hq))
          (congrArg₂ BlockIntraEdge.h (Fin.ext hri) (Fin.ext hmod)))
    simp only [hs, ↓reduceDIte]
    rw [cellIncToBlock_eq_inr_of hm bi bj r s _ (bi, bj) _ hmap]; rfl
  · have hbj : bj.1 + 1 < k := by
      rw [hval] at hj
      by_contra hge
      have h1 : k ≤ bj.1 + 1 := by omega
      have h2 : k * m ≤ (bj.1 + 1) * m := Nat.mul_le_mul_right m h1
      nlinarith
    have hge : ¬ (finProdFinEquiv (bj, s)).1 % m < m - 1 := by rw [hmod]; have := s.2; omega
    have hmap : gridEdgeBlockEquiv k m hm
        (gridRightInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj).1 =
        .inl (blockRightInc bi bj r hbj).1 := by
      simp only [gridRightInc_val, blockRightInc, gridEdgeBlockEquiv_horiz, hge, ↓reduceDIte]
      exact congrArg Sum.inl
        (Prod.ext (Fin.ext hri) (congrArg₂ GridEdge.horiz (Fin.ext hqi) (Fin.ext hq)))
    simp only [hs, ↓reduceDIte]
    rw [cellIncToBlock_eq_inl_of hm bi bj r s _ (blockRightInc bi bj r hbj) hmap]; rfl

/-! ### Grid block contraction (`lem:contract-grid`) -/

/-- Reconstruct an incident-edge assignment on `gridGraph M M` at `(gi, gj)` from the four side
values `(t, b', l, r')`. -/
private def gridIncFromFour {M b : ℕ} (gi gj : Fin M) (t b' l r' : Fin b) :
    (gridGraph M M).Incident (gi, gj) → Fin b :=
  fun ⟨e, _⟩ =>
    match e with
    | .horiz _ ej => if ej.1 = gj.1 then r' else l
    | .vert ei _ => if ei.1 = gi.1 then b' else t

private theorem gridIncFromFour_eq {M b : ℕ} (gi gj : Fin M)
    (f : (gridGraph M M).Incident (gi, gj) → Fin b) (d : Fin b) :
    gridIncFromFour gi gj
      (if hi : 0 < gi.1 then f (gridTopInc gi gj hi) else d)
      (if hi : gi.1 + 1 < M then f (gridBotInc gi gj hi) else d)
      (if hj : 0 < gj.1 then f (gridLeftInc gi gj hj) else d)
      (if hj : gj.1 + 1 < M then f (gridRightInc gi gj hj) else d) = f := by
  funext ⟨e, he⟩
  cases e with
  | horiz ei ej =>
    simp only [gridIncFromFour]
    simp only [gridGraph_u, gridGraph_v] at he
    rcases he with h1 | h2
    · have hei : ei = gi := congrArg Prod.fst h1
      have hej : ej.1 = gj.1 := congrArg Fin.val (congrArg Prod.snd h1)
      have hjN : gj.1 + 1 < M := by have := ej.2; omega
      simp only [hej, hjN, ↓reduceIte, ↓reduceDIte]
      exact congrArg f (Subtype.ext (congrArg₂ GridEdge.horiz hei.symm (Fin.ext hej.symm)))
    · have hei : ei = gi := congrArg Prod.fst h2
      have hej : ej.1 + 1 = gj.1 := congrArg Fin.val (congrArg Prod.snd h2)
      have hne : ¬ ej.1 = gj.1 := by omega
      have hj0 : 0 < gj.1 := by omega
      simp only [hne, hj0, ↓reduceIte, ↓reduceDIte]
      exact congrArg f (Subtype.ext (congrArg₂ GridEdge.horiz hei.symm
        (Fin.ext (by dsimp only; omega))))
  | vert ei ej =>
    simp only [gridIncFromFour]
    simp only [gridGraph_u, gridGraph_v] at he
    rcases he with h1 | h2
    · have hej : ej = gj := congrArg Prod.snd h1
      have hei : ei.1 = gi.1 := congrArg Fin.val (congrArg Prod.fst h1)
      have hiN : gi.1 + 1 < M := by have := ei.2; omega
      simp only [hei, hiN, ↓reduceIte, ↓reduceDIte]
      exact congrArg f (Subtype.ext (congrArg₂ GridEdge.vert (Fin.ext hei.symm) hej.symm))
    · have hej : ej = gj := congrArg Prod.snd h2
      have hei : ei.1 + 1 = gi.1 := congrArg Fin.val (congrArg Prod.fst h2)
      have hne : ¬ ei.1 = gi.1 := by omega
      have hi0 : 0 < gi.1 := by omega
      simp only [hne, hi0, ↓reduceIte, ↓reduceDIte]
      exact congrArg f (Subtype.ext (congrArg₂ GridEdge.vert
        (Fin.ext (by dsimp only; omega)) hej.symm))

/-- Lemma 4.5 (cell-by-cell grid block contraction, `lem:contract-grid`): for `k ∣ n` with
`0 < k`, `0 < n / k`, `G = gridGraph n n`, `H = gridGraph k k`, and `B = b ^ (n / k)`,
`C(T_{G, b}) ≤ 3 * b ^ 2 * n ^ 2 * b ^ (4 * (n / k)) + C(T_{H, B})`. -/
theorem lem_contract_grid (F : Type*) [CommSemiring F] {k n b : ℕ}
    (hk : 0 < k) (hdvd : k ∣ n) (hm : 0 < n / k) :
    circuitComplexity (graphTensor F (gridGraph n n) b) ≤
      3 * b ^ 2 * n ^ 2 * b ^ (4 * (n / k)) +
        circuitComplexity (graphTensor F (gridGraph k k) (b ^ (n / k))) := by
  classical
  obtain ⟨m, rfl⟩ := hdvd
  rw [Nat.mul_div_right m hk] at hm ⊢
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · by_cases hkm1 : k * m = 1
    · have hk1 : k = 1 := by nlinarith
      have hm1 : m = 1 := by nlinarith
      subst hk1; subst hm1
      simp
    · have hge2 : 2 ≤ k * m := by
        have : 1 ≤ k * m := Nat.mul_pos hk hm; omega
      have hEmpty : IsEmpty (GridEdge (k * m) (k * m) → Fin 0) :=
        ⟨fun f => Fin.elim0 (f (.horiz ⟨0, by omega⟩ ⟨0, by omega⟩))⟩
      have h0 : (graphTensor F (gridGraph (k * m) (k * m)) 0).toMvPolynomial = 0 := by
        rw [toMvPolynomial_graphTensor]
        exact Finset.sum_eq_zero fun f _ => hEmpty.elim f
      have hle : circuitComplexity (graphTensor F (gridGraph (k * m) (k * m)) 0) ≤ 0 := by
        simpa [ArithCircuit.size_const] using
          circuitComplexity_le_of_circuit (T := graphTensor F (gridGraph (k * m) (k * m)) 0)
            (ArithCircuit.const 0) (by rw [ArithCircuit.eval_const, h0, map_zero])
      omega
  -- `0 < b`: instantiate the unified block DP with the universal relation `True`.
  let d0 : Fin b := ⟨0, hb⟩
  let V : ∀ x : Fin (k * m) × Fin (k * m),
      ((gridGraph (k * m) (k * m)).Incident x → Fin b) →
      MvPolynomial (Σ x : Fin (k * m) × Fin (k * m),
        (gridGraph (k * m) (k * m)).Incident x → Fin b) F :=
    fun x g => MvPolynomial.X ⟨x, g⟩
  let blockVcell (bi bj : Fin k) (r s : Fin m) (t b' l r' : Fin b) :
      MvPolynomial (Σ x : Fin (k * m) × Fin (k * m),
        (gridGraph (k * m) (k * m)).Incident x → Fin b) F :=
    MvPolynomial.X ⟨(finProdFinEquiv (bi, r), finProdFinEquiv (bj, s)),
      gridIncFromFour (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) t b' l r'⟩
  have hEach : ∀ B : Fin k × Fin k,
      ∃ (D : ArithDAG F (Σ x : Fin (k * m) × Fin (k * m),
          (gridGraph (k * m) (k * m)).Incident x → Fin b))
        (out : (((gridGraph k k).smul m).Incident B → Fin b) → Fin D.numGates),
        D.size ≤ 3 * b ^ 2 * m ^ 2 * b ^ (4 * m) ∧
        ∀ g, D.evalGate (out g) = gridBlockPoly k m b hm V B g := by
    intro ⟨bi, bj⟩
    let R : Fin b → Fin b → Prop := fun _ _ => True
    obtain ⟨D, _z, out, hsize, _hz, hout⟩ := exists_block_dp_dag R (fun _ => trivial)
      (fun _ _ _ _ _ => trivial) (blockVcell bi bj) (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
      (fun r s t b' l r' => Or.inr ⟨_, rfl⟩)
    let topOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b) (c : Fin m) : Fin b :=
      if h : 0 < bi.1 then g (blockTopInc bi bj c h) else d0
    let botOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b) (c : Fin m) : Fin b :=
      if h : bi.1 + 1 < k then g (blockBotInc bi bj c h) else d0
    let leftOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b) (r : Fin m) : Fin b :=
      if h : 0 < bj.1 then g (blockLeftInc bi bj r h) else d0
    let rightOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin b) (r : Fin m) : Fin b :=
      if h : bj.1 + 1 < k then g (blockRightInc bi bj r h) else d0
    refine ⟨D, fun g => out (fun c => ⟨(topOf g c, botOf g c), trivial⟩)
      (fun r => ⟨(leftOf g r, rightOf g r), trivial⟩), ?_, ?_⟩
    · have hq : Fintype.card {p : Fin b × Fin b // R p.1 p.2} = b ^ 2 := by
        rw [Fintype.card_of_subtype Finset.univ (by simp [R]), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, sq]
      have hsum : ∑ r : Fin m, (b ^ 2) ^ (m + r.1 + 1) ≤ m * b ^ (4 * m) := by
        calc ∑ r : Fin m, (b ^ 2) ^ (m + r.1 + 1)
            ≤ ∑ _r : Fin m, b ^ (4 * m) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← pow_mul]
              exact Nat.pow_le_pow_right hb (by have := r.2; omega)
          _ = m * b ^ (4 * m) := by simp
      rw [hq] at hsize
      calc D.size ≤ 3 * b ^ 2 * m * ∑ r : Fin m, (b ^ 2) ^ (m + r.1 + 1) := hsize
        _ ≤ 3 * b ^ 2 * m * (m * b ^ (4 * m)) := Nat.mul_le_mul_left _ hsum
        _ = 3 * b ^ 2 * m ^ 2 * b ^ (4 * m) := by ring
    · intro g
      rw [hout, blockRowEndDP_eq_blockSum hm (blockVcell bi bj)]
      simp only [gridBlockPoly_eq_sum]
      refine Finset.sum_congr rfl fun fInt _ => Finset.prod_congr rfl fun ⟨r, s⟩ _ => ?_
      dsimp only [blockVcell, V]
      congr 1
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [← gridIncFromFour_eq (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s))
        (fun e => Sum.elim g fInt (cellIncToBlock hm bi bj r s e)) d0]
      have hgi : (finProdFinEquiv (bi, r)).1 = bi.1 * m + r.1 := val_finProdFinEquiv' (bi, r)
      have hgj : (finProdFinEquiv (bj, s)).1 = bj.1 * m + s.1 := val_finProdFinEquiv' (bj, s)
      refine congr (congr (congr (congrArg (gridIncFromFour _ _) ?_) ?_) ?_) ?_
      · by_cases hi : 0 < (finProdFinEquiv (bi, r)).1
        · simp only [hi, ↓reduceDIte]
          rw [cellIncToBlock_top hm bi bj r s hi]
          by_cases hr : r.1 = 0
          · have hbi : 0 < bi.1 := by rw [hgi, hr] at hi; nlinarith
            simp [hr, topOf, hbi]
          · simp [hr]
        · have hbi0 : bi.1 = 0 := by
            rw [hgi] at hi; by_contra hne
            have hmul : 1 ≤ bi.1 * m := Nat.mul_pos (by omega) hm; omega
          have hr0 : r.1 = 0 := by rw [hgi, hbi0] at hi; omega
          simp only [hi, ↓reduceDIte]
          simp [hr0, topOf, hbi0]
      · by_cases hi : (finProdFinEquiv (bi, r)).1 + 1 < k * m
        · simp only [hi, ↓reduceDIte]
          rw [cellIncToBlock_bot hm bi bj r s hi]
          by_cases hr : r.1 + 1 < m
          · simp [hr]
          · have hbi : bi.1 + 1 < k := by
              rw [hgi] at hi
              by_contra hge
              have h1 : k ≤ bi.1 + 1 := by omega
              have h2 : k * m ≤ (bi.1 + 1) * m := Nat.mul_le_mul_right m h1
              nlinarith
            simp [hr, botOf, hbi]
        · have hrN : ¬ r.1 + 1 < m := by
            intro hlt; apply hi; rw [hgi]
            have h1 : (bi.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
            nlinarith
          have hbiN : ¬ bi.1 + 1 < k := by
            intro hlt; apply hi; rw [hgi]
            have h1 : (bi.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
            have := r.2; nlinarith
          simp only [hi, ↓reduceDIte]
          simp [hrN, botOf, hbiN]
      · by_cases hj : 0 < (finProdFinEquiv (bj, s)).1
        · simp only [hj, ↓reduceDIte]
          rw [cellIncToBlock_left hm bi bj r s hj]
          by_cases hs : s.1 = 0
          · have hbj : 0 < bj.1 := by rw [hgj, hs] at hj; nlinarith
            simp [hs, leftOf, hbj]
          · simp [hs]
        · have hbj0 : bj.1 = 0 := by
            rw [hgj] at hj; by_contra hne
            have hmul : 1 ≤ bj.1 * m := Nat.mul_pos (by omega) hm; omega
          have hs0 : s.1 = 0 := by rw [hgj, hbj0] at hj; omega
          simp only [hj, ↓reduceDIte]
          simp [hs0, leftOf, hbj0]
      · by_cases hj : (finProdFinEquiv (bj, s)).1 + 1 < k * m
        · simp only [hj, ↓reduceDIte]
          rw [cellIncToBlock_right hm bi bj r s hj]
          by_cases hs : s.1 + 1 < m
          · simp [hs]
          · have hbj : bj.1 + 1 < k := by
              rw [hgj] at hj
              by_contra hge
              have h1 : k ≤ bj.1 + 1 := by omega
              have h2 : k * m ≤ (bj.1 + 1) * m := Nat.mul_le_mul_right m h1
              nlinarith
            simp [hs, rightOf, hbj]
        · have hsN : ¬ s.1 + 1 < m := by
            intro hlt; apply hj; rw [hgj]
            have h1 : (bj.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
            nlinarith
          have hbjN : ¬ bj.1 + 1 < k := by
            intro hlt; apply hj; rw [hgj]
            have h1 : (bj.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
            have := s.2; nlinarith
          simp only [hj, ↓reduceDIte]
          simp [hsN, rightOf, hbjN]
  obtain ⟨Dall, outAll, hDall_size, hDall_eval⟩ := exists_all_blocks_dag
    (3 * b ^ 2 * m ^ 2 * b ^ (4 * m))
    (fun B : Fin k × Fin k => ((gridGraph k k).smul m).Incident B → Fin b)
    (fun B g => gridBlockPoly k m b hm V B g) hEach
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit
    (graphTensor F ((gridGraph k k).smul m) b).toMvPolynomial
  let Ccomp := C.composeInputs Dall (fun v => Sum.inl (outAll v.1 v.2))
  have hCcomp_eval : Ccomp.eval = (graphTensor F (gridGraph (k * m) (k * m)) b).toMvPolynomial := by
    rw [ArithCircuit.eval_composeInputs, hCe]
    have heq : (fun v : Σ B : Fin k × Fin k, ((gridGraph k k).smul m).Incident B → Fin b =>
        Sum.elim Dall.evalGate MvPolynomial.X (Sum.inl (outAll v.1 v.2))) =
      fun v => gridBlockPoly k m b hm V v.1 v.2 := funext fun v => hDall_eval v.1 v.2
    rw [heq, grid_block_factor, toMvPolynomial_graphTensor]
  have hsmul : circuitComplexity (graphTensor F ((gridGraph k k).smul m) b) =
      circuitComplexity (graphTensor F (gridGraph k k) (b ^ m)) :=
    circuitComplexity_eq_of_isEquiv (rem_sum_rule F (gridGraph k k) m b)
  calc circuitComplexity (graphTensor F (gridGraph (k * m) (k * m)) b)
      ≤ Ccomp.size := circuitComplexity_le_of_circuit Ccomp hCcomp_eval
    _ = Dall.size + C.size := ArithCircuit.size_composeInputs Dall C _
    _ ≤ Fintype.card (Fin k × Fin k) * (3 * b ^ 2 * m ^ 2 * b ^ (4 * m)) +
          circuitComplexity (graphTensor F ((gridGraph k k).smul m) b) := by
        rw [hCs]; exact Nat.add_le_add_right hDall_size _
    _ = 3 * b ^ 2 * (k * m) ^ 2 * b ^ (4 * m) +
          circuitComplexity (graphTensor F (gridGraph k k) (b ^ m)) := by
        rw [hsmul, Fintype.card_prod, Fintype.card_fin]; ring

/-! ### Monotone permanent block DP and Theorem 1.3 (`thm:intro-submult-per`) -/

private theorem card_monoPair : Fintype.card {p : Fin 2 × Fin 2 // p.1 ≤ p.2} = 3 := by
  decide

private theorem two_mul_sum_three_pow (m : ℕ) :
    2 * ∑ r : Fin m, 3 ^ (m + r.1 + 1) ≤ 3 * 9 ^ m := by
  have hgeom : ∀ t : ℕ, 2 * ∑ r : Fin t, 3 ^ r.1 + 1 = 3 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.sum_univ_castSucc, mul_add, add_right_comm]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring
  have hfact : ∑ r : Fin m, 3 ^ (m + r.1 + 1) = 3 ^ (m + 1) * ∑ r : Fin m, 3 ^ r.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pow_add]
    congr 1; omega
  rw [hfact]
  have h1 := hgeom m
  have h9 : 9 ^ m = 3 ^ m * 3 ^ m := by
    calc 9 ^ m = (3 * 3) ^ m := rfl
      _ = 3 ^ m * 3 ^ m := mul_pow 3 3 m
  calc 2 * (3 ^ (m + 1) * ∑ r : Fin m, 3 ^ r.1)
      = 3 * 3 ^ m * (2 * ∑ r : Fin m, 3 ^ r.1) := by rw [pow_succ]; ring
    _ ≤ 3 * 3 ^ m * 3 ^ m := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * 9 ^ m := by rw [h9]; ring

private theorem mul_nine_pow_le_sixteen_pow (m : ℕ) : m * 9 ^ m ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ m =>
        have hstep : (m + 3) * 9 ≤ (m + 2) * 16 := by omega
        calc (m + 3) * 9 ^ (m + 3)
            = (m + 3) * 9 * 9 ^ (m + 2) := by rw [pow_succ]; ring
          _ ≤ (m + 2) * 16 * 9 ^ (m + 2) := Nat.mul_le_mul_right _ hstep
          _ = 16 * ((m + 2) * 9 ^ (m + 2)) := by ring
          _ ≤ 16 * 16 ^ (m + 2) := Nat.mul_le_mul_left 16 ih
          _ = 16 ^ (m + 3) := by rw [pow_succ]; ring

/-- Monotone permanent block DP bound: for `1 ≤ m`, `2 ≤ k * m`, letting `N = k * m - 2`,
`C(per_N) ≤ 18 * k ^ 2 * m * 9 ^ m + C(T_{m · G_{k, k}, 2})`. -/
theorem circuitComplexity_permTensor_grid_block_bound (F : Type*) [CommSemiring F]
    {k m : ℕ} (hm : 1 ≤ m) (hkm : 2 ≤ k * m) :
    circuitComplexity (permTensor F (k * m - 2)) ≤
      18 * k ^ 2 * m * 9 ^ m + circuitComplexity (graphTensor F ((gridGraph k k).smul m) 2) := by
  classical
  set N := k * m - 2
  have hN2 : N + 2 = k * m := by omega
  let σ := Σ _ : Fin N, Fin N
  let V : ∀ x : Fin (k * m) × Fin (k * m),
      ((gridGraph (k * m) (k * m)).Incident x → Fin 2) → MvPolynomial σ F :=
    fun x g =>
      let t : Fin 2 := if hi : 0 < x.1.1 then g (gridTopInc x.1 x.2 hi) else 0
      let b' : Fin 2 := if hi : x.1.1 + 1 < k * m then g (gridBotInc x.1 x.2 hi) else 1
      let l : Fin 2 := if hj : 0 < x.2.1 then g (gridLeftInc x.1 x.2 hj) else 0
      let r' : Fin 2 := if hj : x.2.1 + 1 < k * m then g (gridRightInc x.1 x.2 hj) else 1
      Sum.elim MvPolynomial.C MvPolynomial.X (permGridSubVal F N x.1.1 x.2.1 t b' l r')
  let permVcell (bi bj : Fin k) (r s : Fin m) (t b' l r' : Fin 2) : MvPolynomial σ F :=
    if t ≤ b' ∧ l ≤ r' then
      Sum.elim MvPolynomial.C MvPolynomial.X
        (permGridSubVal F N (bi.1 * m + r.1) (bj.1 * m + s.1) t b' l r')
    else 0
  have hEach : ∀ B : Fin k × Fin k,
      ∃ (D : ArithDAG F σ)
        (out : (((gridGraph k k).smul m).Incident B → Fin 2) → Fin D.numGates),
        D.size ≤ 18 * m * 9 ^ m ∧
        ∀ g, D.evalGate (out g) = gridBlockPoly k m 2 hm V B g := by
    intro ⟨bi, bj⟩
    have hV_R : ∀ r s t b' l r', permVcell bi bj r s t b' l r' ≠ 0 → t ≤ b' ∧ l ≤ r' := by
      intro r s t b' l r' hne
      dsimp only [permVcell] at hne
      split_ifs at hne with h
      · exact h
      · exact absurd rfl hne
    have hV_atom : ∀ r s t b' l r',
        (∃ c : F, permVcell bi bj r s t b' l r' = MvPolynomial.C c) ∨
        (∃ v : σ, permVcell bi bj r s t b' l r' = MvPolynomial.X v) := by
      intro r s t b' l r'
      dsimp only [permVcell]
      split_ifs
      · cases h : permGridSubVal F N (bi.1 * m + r.1) (bj.1 * m + s.1) t b' l r' with
        | inl c => exact Or.inl ⟨c, rfl⟩
        | inr v => exact Or.inr ⟨v, rfl⟩
      · exact Or.inl ⟨0, MvPolynomial.C.map_zero.symm⟩
    obtain ⟨D, z, out, hsize, hz, hout⟩ := exists_block_dp_dag (R := (· ≤ ·))
      (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h1 h2)
      (permVcell bi bj) hV_R hV_atom
    let topOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin 2) (c : Fin m) : Fin 2 :=
      if h : 0 < bi.1 then g (blockTopInc bi bj c h) else 0
    let botOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin 2) (c : Fin m) : Fin 2 :=
      if h : bi.1 + 1 < k then g (blockBotInc bi bj c h) else 1
    let leftOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin 2) (r : Fin m) : Fin 2 :=
      if h : 0 < bj.1 then g (blockLeftInc bi bj r h) else 0
    let rightOf (g : ((gridGraph k k).smul m).Incident (bi, bj) → Fin 2) (r : Fin m) : Fin 2 :=
      if h : bj.1 + 1 < k then g (blockRightInc bi bj r h) else 1
    refine ⟨D, fun g =>
        if hok : (∀ c, topOf g c ≤ botOf g c) ∧ (∀ r, leftOf g r ≤ rightOf g r) then
          out (fun c => ⟨(topOf g c, botOf g c), hok.1 c⟩)
            (fun r => ⟨(leftOf g r, rightOf g r), hok.2 r⟩)
        else z, ?_, ?_⟩
    · rw [card_monoPair] at hsize
      have h3 := two_mul_sum_three_pow m
      have h12 : 3 * 2 ^ 2 * m = 6 * m * 2 := by ring
      calc D.size ≤ 3 * 2 ^ 2 * m * ∑ r : Fin m, 3 ^ (m + r.1 + 1) := hsize
        _ = 6 * m * (2 * ∑ r : Fin m, 3 ^ (m + r.1 + 1)) := by ring
        _ ≤ 6 * m * (3 * 9 ^ m) := Nat.mul_le_mul_left _ h3
        _ = 18 * m * 9 ^ m := by ring
    · intro g
      have hblock : blockRowEndDP (permVcell bi bj) m le_rfl (topOf g) (botOf g) (leftOf g)
          (rightOf g) = gridBlockPoly k m 2 hm V (bi, bj) g := by
        rw [blockRowEndDP_eq_blockSum hm (permVcell bi bj)]
        simp only [gridBlockPoly_eq_sum]
        refine Finset.sum_congr rfl fun fInt _ => Finset.prod_congr rfl fun ⟨r, s⟩ _ => ?_
        have hgi : (finProdFinEquiv (bi, r)).1 = bi.1 * m + r.1 := val_finProdFinEquiv' (bi, r)
        have hgj : (finProdFinEquiv (bj, s)).1 = bj.1 * m + s.1 := val_finProdFinEquiv' (bj, s)
        have htEq : (if hi : 0 < (finProdFinEquiv (bi, r)).1 then
              Sum.elim g fInt (cellIncToBlock hm bi bj r s
                (gridTopInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi)) else 0) =
            if hp : r.1 = 0 then topOf g s else fInt (.v ⟨r.1 - 1, by omega⟩ s) := by
          by_cases hi : 0 < (finProdFinEquiv (bi, r)).1
          · simp only [hi, ↓reduceDIte]
            rw [cellIncToBlock_top hm bi bj r s hi]
            by_cases hr : r.1 = 0
            · have hbi : 0 < bi.1 := by rw [hgi, hr] at hi; nlinarith
              simp [hr, topOf, hbi]
            · simp [hr]
          · have hbi0 : bi.1 = 0 := by
              rw [hgi] at hi; by_contra hne
              have hmul : 1 ≤ bi.1 * m := Nat.mul_pos (by omega) hm; omega
            have hr0 : r.1 = 0 := by rw [hgi, hbi0] at hi; omega
            simp only [hi, ↓reduceDIte]
            simp [hr0, topOf, hbi0]
        have hbEq : (if hi : (finProdFinEquiv (bi, r)).1 + 1 < k * m then
              Sum.elim g fInt (cellIncToBlock hm bi bj r s
                (gridBotInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hi)) else 1) =
            if hp : r.1 + 1 < m then fInt (.v ⟨r.1, by omega⟩ s) else botOf g s := by
          by_cases hi : (finProdFinEquiv (bi, r)).1 + 1 < k * m
          · simp only [hi, ↓reduceDIte]
            rw [cellIncToBlock_bot hm bi bj r s hi]
            by_cases hr : r.1 + 1 < m
            · simp [hr]
            · have hbi : bi.1 + 1 < k := by
                rw [hgi] at hi; by_contra hge
                have h1 : k ≤ bi.1 + 1 := by omega
                have h2 : k * m ≤ (bi.1 + 1) * m := Nat.mul_le_mul_right m h1
                nlinarith
              simp [hr, botOf, hbi]
          · have hrN : ¬ r.1 + 1 < m := by
              intro hlt; apply hi; rw [hgi]
              have h1 : (bi.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
              nlinarith
            have hbiN : ¬ bi.1 + 1 < k := by
              intro hlt; apply hi; rw [hgi]
              have h1 : (bi.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
              have := r.2; nlinarith
            simp only [hi, ↓reduceDIte]
            simp [hrN, botOf, hbiN]
        have hlEq : (if hj : 0 < (finProdFinEquiv (bj, s)).1 then
              Sum.elim g fInt (cellIncToBlock hm bi bj r s
                (gridLeftInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj)) else 0) =
            if hp : s.1 = 0 then leftOf g r else fInt (.h r ⟨s.1 - 1, by omega⟩) := by
          by_cases hj : 0 < (finProdFinEquiv (bj, s)).1
          · simp only [hj, ↓reduceDIte]
            rw [cellIncToBlock_left hm bi bj r s hj]
            by_cases hs : s.1 = 0
            · have hbj : 0 < bj.1 := by rw [hgj, hs] at hj; nlinarith
              simp [hs, leftOf, hbj]
            · simp [hs]
          · have hbj0 : bj.1 = 0 := by
              rw [hgj] at hj; by_contra hne
              have hmul : 1 ≤ bj.1 * m := Nat.mul_pos (by omega) hm; omega
            have hs0 : s.1 = 0 := by rw [hgj, hbj0] at hj; omega
            simp only [hj, ↓reduceDIte]
            simp [hs0, leftOf, hbj0]
        have hrEq : (if hj : (finProdFinEquiv (bj, s)).1 + 1 < k * m then
              Sum.elim g fInt (cellIncToBlock hm bi bj r s
                (gridRightInc (finProdFinEquiv (bi, r)) (finProdFinEquiv (bj, s)) hj)) else 1) =
            if hp : s.1 + 1 < m then fInt (.h r ⟨s.1, by omega⟩) else rightOf g r := by
          by_cases hj : (finProdFinEquiv (bj, s)).1 + 1 < k * m
          · simp only [hj, ↓reduceDIte]
            rw [cellIncToBlock_right hm bi bj r s hj]
            by_cases hs : s.1 + 1 < m
            · simp [hs]
            · have hbj : bj.1 + 1 < k := by
                rw [hgj] at hj; by_contra hge
                have h1 : k ≤ bj.1 + 1 := by omega
                have h2 : k * m ≤ (bj.1 + 1) * m := Nat.mul_le_mul_right m h1
                nlinarith
              simp [hs, rightOf, hbj]
          · have hsN : ¬ s.1 + 1 < m := by
              intro hlt; apply hj; rw [hgj]
              have h1 : (bj.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
              nlinarith
            have hbjN : ¬ bj.1 + 1 < k := by
              intro hlt; apply hj; rw [hgj]
              have h1 : (bj.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
              have := s.2; nlinarith
            simp only [hj, ↓reduceDIte]
            simp [hsN, rightOf, hbjN]
        dsimp only [V, permVcell]
        rw [htEq, hbEq, hlEq, hrEq, hgi, hgj]
        set tv : Fin 2 := if hp : r.1 = 0 then topOf g s else fInt (.v ⟨r.1 - 1, by omega⟩ s)
        set bv : Fin 2 := if hp : r.1 + 1 < m then fInt (.v ⟨r.1, by omega⟩ s) else botOf g s
        set lv : Fin 2 := if hp : s.1 = 0 then leftOf g r else fInt (.h r ⟨s.1 - 1, by omega⟩)
        set rv : Fin 2 := if hp : s.1 + 1 < m then fInt (.h r ⟨s.1, by omega⟩) else rightOf g r
        by_cases hmono : tv ≤ bv ∧ lv ≤ rv
        · simp only [iff_true_intro hmono, ↓reduceIte]
        · simp only [iff_false_intro hmono, ↓reduceIte]
          symm
          have hval0 : permGridSubVal F N (bi.1 * m + r.1) (bj.1 * m + s.1) tv bv lv rv =
              Sum.inl (0 : F) := by
            by_contra hne
            apply hmono
            refine permGridSubVal_mono ?_ ?_ ?_ ?_ hne
            · intro h0
              have hbi0 : bi.1 = 0 := by
                by_contra h1; have hmul : 1 ≤ bi.1 * m := Nat.mul_pos (by omega) hm; omega
              have hr0 : r.1 = 0 := by omega
              simp [tv, hr0, topOf, hbi0]
            · intro hge
              have hrN : ¬ r.1 + 1 < m := by
                intro hlt; have h1 : (bi.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
                nlinarith
              have hbiN : ¬ bi.1 + 1 < k := by
                intro hlt; have h1 : (bi.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
                have := r.2; nlinarith
              simp [bv, hrN, botOf, hbiN]
            · intro h0
              have hbj0 : bj.1 = 0 := by
                by_contra h1; have hmul : 1 ≤ bj.1 * m := Nat.mul_pos (by omega) hm; omega
              have hs0 : s.1 = 0 := by omega
              simp [lv, hs0, leftOf, hbj0]
            · intro hge
              have hsN : ¬ s.1 + 1 < m := by
                intro hlt; have h1 : (bj.1 + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
                nlinarith
              have hbjN : ¬ bj.1 + 1 < k := by
                intro hlt; have h1 : (bj.1 + 2) * m ≤ k * m := Nat.mul_le_mul_right m (by omega)
                have := s.2; nlinarith
              simp [rv, hsN, rightOf, hbjN]
          rw [hval0, Sum.elim_inl, map_zero]
      by_cases hok : (∀ c, topOf g c ≤ botOf g c) ∧ (∀ r, leftOf g r ≤ rightOf g r)
      · dsimp only
        split_ifs
        exact (hout (fun c => ⟨(topOf g c, botOf g c), hok.1 c⟩)
          (fun r => ⟨(leftOf g r, rightOf g r), hok.2 r⟩)).trans hblock
      · dsimp only
        split_ifs
        rw [hz, ← hblock]
        exact (blockRowEndDP_eq_zero_of_not_rel (· ≤ ·) (fun _ => le_rfl)
          (fun _ _ _ h1 h2 => le_trans h1 h2) (permVcell bi bj) hV_R m le_rfl _ _ _ _ hok).symm
  obtain ⟨Dall, outAll, hDall_size, hDall_eval⟩ := exists_all_blocks_dag
    (18 * m * 9 ^ m)
    (fun B : Fin k × Fin k => ((gridGraph k k).smul m).Incident B → Fin 2)
    (fun B g => gridBlockPoly k m 2 hm V B g) hEach
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit
    (graphTensor F ((gridGraph k k).smul m) 2).toMvPolynomial
  let Ccomp := C.composeInputs Dall (fun v => Sum.inl (outAll v.1 v.2))
  have hCcomp_eval : Ccomp.eval = (permTensor F N).toMvPolynomial := by
    rw [ArithCircuit.eval_composeInputs, hCe]
    have heq : (fun v : Σ B : Fin k × Fin k, ((gridGraph k k).smul m).Incident B → Fin 2 =>
        Sum.elim Dall.evalGate MvPolynomial.X (Sum.inl (outAll v.1 v.2))) =
      fun v => gridBlockPoly k m 2 hm V v.1 v.2 := funext fun v => hDall_eval v.1 v.2
    rw [heq, grid_block_factor]
    have hperm := permGridSub_eval F N
    rw [toMvPolynomial_graphTensor, applySimpleSub_eq_eval₂, MvPolynomial.eval₂_sum] at hperm
    rw [← hperm]
    -- Transport `Fin (N + 2)` to `Fin (k * m)` via `hN2 : N + 2 = k * m`.
    have htrans : ∀ (M : ℕ) (hEq : N + 2 = M),
        (∑ f : GridEdge M M → Fin 2, ∏ x : Fin M × Fin M,
          Sum.elim MvPolynomial.C MvPolynomial.X
            (permGridSubVal F N x.1.1 x.2.1
              (if hi : 0 < x.1.1 then f (gridTopInc x.1 x.2 hi).1 else 0)
              (if hi : x.1.1 + 1 < M then f (gridBotInc x.1 x.2 hi).1 else 1)
              (if hj : 0 < x.2.1 then f (gridLeftInc x.1 x.2 hj).1 else 0)
              (if hj : x.2.1 + 1 < M then f (gridRightInc x.1 x.2 hj).1 else 1))) =
        ∑ f : GridEdge (N + 2) (N + 2) → Fin 2,
          MvPolynomial.eval₂ MvPolynomial.C
            (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (permGridSub F N v))
            (∏ x : Fin (N + 2) × Fin (N + 2), MvPolynomial.X ⟨x, fun e => f e.1⟩) := by
      rintro _ rfl
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.eval₂_prod]
      refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => by
        rw [MvPolynomial.eval₂_X]
        rfl
    exact htrans (k * m) hN2
  calc circuitComplexity (permTensor F N)
      ≤ Ccomp.size := circuitComplexity_le_of_circuit Ccomp hCcomp_eval
    _ = Dall.size + C.size := ArithCircuit.size_composeInputs Dall C _
    _ ≤ Fintype.card (Fin k × Fin k) * (18 * m * 9 ^ m) +
          circuitComplexity (graphTensor F ((gridGraph k k).smul m) 2) := by
        rw [hCs]; exact Nat.add_le_add_right hDall_size _
    _ = 18 * k ^ 2 * m * 9 ^ m +
          circuitComplexity (graphTensor F ((gridGraph k k).smul m) 2) := by
        rw [Fintype.card_prod, Fintype.card_fin]; ring

/-- Theorem 1.3 (`thm:intro-submult-per`, `main.tex:288-292, 1199-1206`): for every `0 < c < 1`,
if circuit complexity is submultiplicative on `⌈4 / c⌉^2`-mode tensors, then `per_n` admits
arithmetic circuits of size `O(2^{c n})`. -/
theorem thm_intro_submult_per (F : Type*) [CommSemiring F] {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hSub : IsSubmultOn F ((Nat.ceil (4 / c)) ^ 2)) :
    ∃ C : ℝ, ∀ n : ℕ, (circuitComplexity (permTensor F n) : ℝ) ≤ C * (2 : ℝ) ^ (c * (n : ℝ)) := by
  set k := Nat.ceil (4 / c)
  have h4c : (4 : ℝ) < 4 / c := by
    rw [lt_div_iff₀ hc0]; linarith
  have hk_real : (4 : ℝ) / c ≤ k := Nat.le_ceil (4 / c)
  have hk_ge5 : 5 ≤ k := by
    have h4lt : (4 : ℝ) < (k : ℝ) := lt_of_lt_of_le h4c hk_real
    have : 4 < k := by exact_mod_cast h4lt
    omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have h4k_le : (4 : ℝ) / k ≤ c := by
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hc0).mp hk_real
    linarith
  have hSub' : IsSubmultOn F (k * k) := by rwa [sq] at hSub
  refine ⟨256 * (18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8), fun n => ?_⟩
  let m := (n + 2 + k - 1) / k
  have hm1 : 1 ≤ m := by
    dsimp only [m]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkm_ge : n + 2 ≤ k * m := by
    dsimp only [m]
    have hmod := Nat.mod_lt (n + 2 + k - 1) (show 0 < k by omega)
    have hdiv := Nat.div_add_mod (n + 2 + k - 1) k
    omega
  have hkm_le : k * m ≤ n + 2 + k - 1 := Nat.mul_div_le (n + 2 + k - 1) k
  have hle_pad : circuitComplexity (permTensor F n) ≤
    circuitComplexity (permTensor F (k * m - 2)) :=
    circuitComplexity_permTensor_mono F (by omega)
  have hblk := circuitComplexity_permTensor_grid_block_bound F (k := k) (m := m) hm1 (by omega)
  have hgrid := cor_submult_grid F k k m 2 (by omega) hSub'
  have h24 : 2 ^ (4 * m) = 16 ^ m := by
    rw [pow_mul]; norm_num
  have h9le16 := mul_nine_pow_le_sixteen_pow m
  have hnat : circuitComplexity (permTensor F n) ≤ (18 * k ^ 2 + 16 * k ^ 8) * 16 ^ m := by
    have h1 : circuitComplexity (permTensor F n) ≤
        18 * k ^ 2 * (m * 9 ^ m) + 16 * k ^ 4 * k ^ 4 * 16 ^ m := by
      have := hle_pad.trans (hblk.trans (Nat.add_le_add_left hgrid _))
      rw [h24] at this
      linarith
    have h2 : 18 * k ^ 2 * (m * 9 ^ m) ≤ 18 * k ^ 2 * 16 ^ m := Nat.mul_le_mul_left _ h9le16
    calc circuitComplexity (permTensor F n)
        ≤ 18 * k ^ 2 * 16 ^ m + 16 * k ^ 4 * k ^ 4 * 16 ^ m := by linarith
      _ = (18 * k ^ 2 + 16 * k ^ 8) * 16 ^ m := by ring
  have hreal_m : (4 : ℝ) * (m : ℝ) ≤ c * (n : ℝ) + 8 := by
    have hkm_r : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) + 2 * (k : ℝ) := by
      have hkm_n : k * m ≤ n + 2 * k := by omega
      exact_mod_cast hkm_n
    have hm_le : (m : ℝ) ≤ (n : ℝ) / k + 2 := by
      have hdiv : (n : ℝ) / k * k = (n : ℝ) := div_mul_cancel₀ _ (ne_of_gt hk_pos)
      nlinarith
    have hcn : (4 : ℝ) / k * (n : ℝ) ≤ c * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h4k_le (Nat.cast_nonneg n)
    calc (4 : ℝ) * (m : ℝ) ≤ 4 * ((n : ℝ) / k + 2) := by linarith
      _ = (4 / k) * (n : ℝ) + 8 := by ring
      _ ≤ c * (n : ℝ) + 8 := by linarith
  have h16_le : ((16 : ℝ) ^ m) ≤ 256 * (2 : ℝ) ^ (c * (n : ℝ)) := by
    have hpow16 : (16 : ℝ) ^ m = (2 : ℝ) ^ ((4 : ℝ) * (m : ℝ)) := by
      rw [show (4 : ℝ) * (m : ℝ) = ((4 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_mul]
      norm_num
    rw [hpow16]
    calc (2 : ℝ) ^ ((4 : ℝ) * (m : ℝ))
        ≤ (2 : ℝ) ^ (c * (n : ℝ) + 8) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hreal_m
      _ = (2 : ℝ) ^ (c * (n : ℝ)) * (2 : ℝ) ^ (8 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 256 * (2 : ℝ) ^ (c * (n : ℝ)) := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num; ring
  have hnat_r : (circuitComplexity (permTensor F n) : ℝ) ≤
      (18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8) * (16 : ℝ) ^ m := by
    exact_mod_cast hnat
  have hcoeff_nn : (0 : ℝ) ≤ 18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8 := by positivity
  calc (circuitComplexity (permTensor F n) : ℝ)
      ≤ (18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8) * (16 : ℝ) ^ m := hnat_r
    _ ≤ (18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8) * (256 * (2 : ℝ) ^ (c * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left h16_le hcoeff_nn
    _ = 256 * (18 * (k : ℝ) ^ 2 + 16 * (k : ℝ) ^ 8) * (2 : ℝ) ^ (c * (n : ℝ)) := by ring

/-- `Cslib.Circuits.Arithmetic.ComputedWithin` formulation of Theorem 1.3 (`thm:intro-submult-per`):
under submultiplicativity on `⌈4 / c⌉^2`-mode tensors, `(permFamily F).poly n` is computed within
`O(2^{c n})` standard fan-in-2 arithmetic gates. -/
theorem thm_intro_submult_per_computedWithin (F : Type*) [CommSemiring F] {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hSub : IsSubmultOn F ((Nat.ceil (4 / c)) ^ 2)) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ s : ℕ, (s : ℝ) ≤ C * (2 : ℝ) ^ (c * (n : ℝ)) ∧
      Cslib.Circuits.Arithmetic.ComputedWithin
        ((Cslib.Circuits.Arithmetic.permFamily F).poly n) s := by
  obtain ⟨C, hC⟩ := thm_intro_submult_per F hc0 hc1 hSub
  refine ⟨5 * max C 0 + 2, fun n =>
    ⟨5 * circuitComplexity (permTensor F n) + 2, ?_,
      computedWithin_permFamily_of_circuitComplexity F n⟩⟩
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (le_of_lt hc0) (Nat.cast_nonneg n))
  have hle : (circuitComplexity (permTensor F n) : ℝ) ≤ max C 0 * (2 : ℝ) ^ (c * (n : ℝ)) :=
    (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by linarith))
  push_cast
  nlinarith

end Papers.arxiv_2602_11975
