module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.ParamSolve
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Field Nonsingularity Test, Rank Binary Search, and Engine Summary (Section 4)

This module formalizes the remaining three results of Section 4 of `arXiv:2607.05800`:

- **Lemma 4.3 (`lem:nonsingularity-test`, `main.tex:673-694`)**: `verified_nonsingularity_test` —
  one-sided verified sparse-block solve test reporting "nonsingular" with probability `≥ 1 - η`
  (and `≥ 1 - η^R` over `R` trials) on nonsingular `N`, and with probability at most
  `|F|^{-δ h} ≤ |F|^{-h}` (and `≤ R * |F|^{-h}` over `R` trials) on singular `N` of nullity
  `δ = r - rank(N) ≥ 1`, at cost `softO(r * L_N + r^2 + r * h^{ω-1})` per trial.
- **Theorem 4.4 (`thm:rank-binary-search`, `main.tex:722-737`)**: `rank_by_binary_search_bb`,
  `rank_by_binary_search_field`, and `rank_by_binary_search` — Monte Carlo rank computation via
  Wiedemann binary search (`O(log m)` steps), PRECONDSXS Beneš rank-profile conditioning, and
  Lemma 4.3 with `h = min r s`, over an explicit extension field of degree `O(log m + log(1/ε))`
  in both block-oracle (`FieldBBQuery`) and vector-oracle (`FieldVecQuery`) models.
- **Corollary 4.5 (`cor:field-engine`, `main.tex:767-787`)**: `finite_field_engine` and
  `finite_field_engine_ext` — unified summary of (a) Las Vegas sparse-block solving and
  (b) Monte Carlo sparse-block rank in `softO(m * L + m^2 + m * s^{ω-1})`.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Lemma 4.3 (`lem:nonsingularity-test`): Verified sparse-block nonsingularity test -/

/-- Randomness for one trial of the verified nonsingularity test on an `r × r` matrix with
block size `h`: a random right-hand side `C ∈ F^{r × h}` and EGGSV solve randomness. -/
abbrev NonsingTestRand (r h : ℕ) (F : Type) :=
  Matrix (Fin r) (Fin h) F × EggsvSolveRand (paddedBlockCount r h) h F

/-- Single trial of the verified sparse-block nonsingularity test (`lem:nonsingularity-test`):
attempts to solve `N * X = C` with `eggsvSolveTrialM` and succeeds iff verification `N * X = C`
passes. -/
noncomputable def nonsingTestTrialM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (rand : NonsingTestRand r h F) :
    FreeM (FieldBBQuery F r h) (Option (Matrix (Fin r) (Fin h) F)) :=
  eggsvSolveTrialM hmm hr hh rand.1 rand.2

/-- `R`-trial verified nonsingularity test accepting (`true`) iff at least one of `R` independent
trials produces a verified solution `N * X = C`. -/
noncomputable def nonsingTestRepM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (R : ℕ)
    (rands : Fin R → NonsingTestRand r h F) :
    FreeM (FieldBBQuery F r h) Bool := do
  let o ← cappedResample (nonsingTestTrialM hmm hr hh) R rands
  pure o.isSome

/-- Cardinality of the column space `LinearMap.range N.mulVecLin` over a finite field `F` equals
`|F| ^ N.rank`. -/
theorem card_range_mulVecLin {F : Type} [Field F] [Fintype F] {r : ℕ}
    (N : Matrix (Fin r) (Fin r) F) :
    let _ : Fintype (LinearMap.range N.mulVecLin) := Fintype.ofFinite _
    Fintype.card (LinearMap.range N.mulVecLin) = Fintype.card F ^ N.rank := by
  let _ : Fintype (LinearMap.range N.mulVecLin) := Fintype.ofFinite _
  let b := Module.finBasis F (LinearMap.range N.mulVecLin)
  have hcard := Fintype.card_congr b.equivFun.toEquiv
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

/-- Probability that a uniformly random `r × h` matrix `C` has every column in the image of
`N : Matrix (Fin r) (Fin r) F` is `(|F| ^ ((r - N.rank) * h))⁻¹`. -/
theorem successProb_cols_in_range {F : Type} [Field F] [Fintype F] {r h : ℕ}
    (N : Matrix (Fin r) (Fin r) F) :
    successProb (fun C : Matrix (Fin r) (Fin h) F =>
        ∀ j : Fin h, (fun i => C i j) ∈ LinearMap.range N.mulVecLin) =
      ((Fintype.card F : ℝ) ^ ((r - N.rank) * h))⁻¹ := by
  classical
  let _ : Fintype (LinearMap.range N.mulVecLin) := Fintype.ofFinite _
  have hrank_le : N.rank ≤ r := rank_le_dim N
  have hcard_good : (Finset.univ.filter fun C : Matrix (Fin r) (Fin h) F =>
      ∀ j : Fin h, (fun i => C i j) ∈ LinearMap.range N.mulVecLin).card =
      Fintype.card (Fin h → LinearMap.range N.mulVecLin) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun C hC j => ⟨fun i => C i j, (Finset.mem_filter.mp hC).2 j⟩) ?_ ?_ ?_
    · intro C _; exact Finset.mem_univ _
    · intro C₁ _ C₂ _ heq
      ext i j
      have hj := congrArg (fun f => (f j).1 i) heq
      exact hj
    · intro f _
      refine ⟨Matrix.of fun i j => (f j).1 i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j; exact (f j).2
      · funext j; apply Subtype.ext; rfl
  have hcard_mat : Fintype.card (Matrix (Fin r) (Fin h) F) = Fintype.card F ^ (r * h) := by
    change Fintype.card (Fin r → Fin h → F) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
      mul_comm h r]
  have hcard_fun : Fintype.card (Fin h → LinearMap.range N.mulVecLin) =
      Fintype.card F ^ (N.rank * h) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_range_mulVecLin N, ← pow_mul]
  rw [successProb_eq_card_div, hcard_good, hcard_fun, hcard_mat]
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hexp : r * h = N.rank * h + (r - N.rank) * h := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hrank_le]
  rw [hexp, pow_add]
  push_cast
  have hne1 : (Fintype.card F : ℝ) ^ (N.rank * h) ≠ 0 := pow_ne_zero _ hFpos.ne'
  have hne2 : (Fintype.card F : ℝ) ^ ((r - N.rank) * h) ≠ 0 := pow_ne_zero _ hFpos.ne'
  field_simp [hne1, hne2]

/-- Single-trial false-negative bound of `nonsingTestTrialM` on nonsingular `N`. -/
theorem nonsingTestTrialM_nonsing_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (N : Matrix (Fin r) (Fin r) F) (hN : IsUnit N) :
    failProb (fun rand : NonsingTestRand r h F =>
        ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome) ≤
      (eggsvSolveFailNum (paddedBlockCount r h) h : ℝ) / (Fintype.card F : ℝ) := by
  have hcond : ∀ C : Matrix (Fin r) (Fin h) F, True →
      failProb (fun r_eggsv : EggsvSolveRand (paddedBlockCount r h) h F =>
        ((nonsingTestTrialM hmm hr hh (C, r_eggsv)).eval (fieldBBOracle N)).isSome) ≤
      (eggsvSolveFailNum (paddedBlockCount r h) h : ℝ) / (Fintype.card F : ℝ) := by
    intro C _
    have hmono : failProb (fun r_eggsv =>
        ((eggsvSolveTrialM hmm hr hh C r_eggsv).eval (fieldBBOracle N)).isSome) ≤
        failProb (fun r_eggsv =>
          (eggsvSolveTrialM hmm hr hh C r_eggsv).eval (fieldBBOracle N) = some (N⁻¹ * C)) := by
      apply failProb_mono; intro r_eggsv hok; rw [hok]; rfl
    exact hmono.trans (eggsvSolveTrialM_failProb_le hmm hr hh N hN C)
  have htot := failProb_prod_cond_le (fun _ : Matrix (Fin r) (Fin h) F => True)
    (fun C r_eggsv => ((nonsingTestTrialM hmm hr hh (C, r_eggsv)).eval (fieldBBOracle N)).isSome)
    (by positivity) hcond
  have h0 : failProb (fun _ : Matrix (Fin r) (Fin h) F => True) = 0 := by
    classical
    rw [failProb_eq_card_div]
    simp
  rw [h0, zero_add] at htot
  exact htot

/-- Single-trial false-positive bound of `nonsingTestTrialM` on singular `N` of nullity
`δ = r - N.rank ≥ 1`: accepts with probability at most `|F|^{-(δ * h)} ≤ |F|^{-h}`. -/
theorem nonsingTestTrialM_sing_acceptProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h)
    (N : Matrix (Fin r) (Fin r) F) :
    successProb (fun rand : NonsingTestRand r h F =>
        ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome) ≤
      ((Fintype.card F : ℝ) ^ ((r - N.rank) * h))⁻¹ := by
  have himp : ∀ rand : NonsingTestRand r h F,
      ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome →
      ∀ j : Fin h, (fun i => rand.1 i j) ∈ LinearMap.range N.mulVecLin := by
    intro ⟨C, r_eggsv⟩ hsome j
    rw [Option.isSome_iff_exists] at hsome
    obtain ⟨X, hX⟩ := hsome
    have hNX := eggsvSolveTrialM_sound hmm hr hh N C r_eggsv X hX
    refine ⟨fun i => X i j, ?_⟩
    funext i
    have h1 := congrFun (congrFun hNX i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
  rw [successProb_eq_failProb_not]
  have hmono : failProb (fun rand : NonsingTestRand r h F =>
      ¬ ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome) ≤
      failProb (fun rand : NonsingTestRand r h F =>
        ¬ ∀ j : Fin h, (fun i => rand.1 i j) ∈ LinearMap.range N.mulVecLin) := by
    apply failProb_mono
    intro rand hnot hsome
    exact hnot (himp rand hsome)
  refine hmono.trans ?_
  have hfp := failProb_prod_left (Ω₁ := Matrix (Fin r) (Fin h) F)
    (Ω₂ := EggsvSolveRand (paddedBlockCount r h) h F)
    (fun C => ¬ ∀ j : Fin h, (fun i => C i j) ∈ LinearMap.range N.mulVecLin)
  rw [hfp, ← successProb_eq_failProb_not, successProb_cols_in_range N]

/-- **Lemma 4.3 (`lem:nonsingularity-test`, `main.tex:673-694`)**:
For any finite field `F`, matrix `N ∈ F^{r × r}`, block size `1 ≤ h ≤ r`, vector-product cost
`L_N`, and repetition count `R`, the verified sparse-block solve test `nonsingTestTrialM` /
`nonsingTestRepM` compiled to `FieldVecQuery F r` satisfies:
- (cost) each trial uses at most `paramSolveTrialCost ω c r h L_N =
  softO(r * L_N + r^2 + r * h^{ω - 1})` operations in `F` (so `R` trials use at most
  `R * paramSolveTrialCost ω c r h L_N`);
- (i) if `N` is nonsingular, a single trial reports "nonsingular" with probability `≥ 1 - η`, and
  `R` independent trials (accepting if any succeeds) have false-negative probability `≤ η ^ R`,
  where `η = eggsvSolveFailNum (paddedBlockCount r h) h / |F|`;
- (ii) if `N` is singular with nullity `δ = r - N.rank ≥ 1`, a single trial reports "nonsingular"
  with probability `≤ |F|^{-(δ * h)} ≤ |F|^{-h}`, and `R` independent trials report "nonsingular"
  with probability `≤ R * |F|^{-(δ * h)} ≤ R * |F|^{-h}`. -/
theorem verified_nonsingularity_test {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) (hhr : h ≤ r)
    (N : Matrix (Fin r) (Fin r) F) (L_N R : ℕ) :
    let η : ℝ := (eggsvSolveFailNum (paddedBlockCount r h) h : ℝ) / (Fintype.card F : ℝ)
    let trial := fun rand => compileBlockFromVec (nonsingTestTrialM hmm hr hh rand)
    let repTest := fun rands => compileBlockFromVec (nonsingTestRepM hmm hr hh R rands)
    (∀ rand, (((trial rand).cost (fieldVecOracle N) (fieldVecWeight L_N) : ℕ) : ℝ) ≤
      paramSolveTrialCost ω c r h L_N) ∧
    (IsUnit N →
      failProb (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome) ≤ η ∧
      failProb (fun rands => (repTest rands).eval (fieldVecOracle N) = true) ≤ η ^ R) ∧
    (¬ IsUnit N →
      let δ := r - N.rank
      1 ≤ δ ∧
      successProb (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome) ≤
        ((Fintype.card F : ℝ) ^ (δ * h))⁻¹ ∧
      ((Fintype.card F : ℝ) ^ (δ * h))⁻¹ ≤ ((Fintype.card F : ℝ) ^ h)⁻¹ ∧
      successProb (fun rands => (repTest rands).eval (fieldVecOracle N) = true) ≤
        (R : ℝ) * ((Fintype.card F : ℝ) ^ h)⁻¹) := by
  intro η trial repTest
  have hcost : ∀ rand, (((trial rand).cost (fieldVecOracle N) (fieldVecWeight L_N) : ℕ) : ℝ) ≤
      paramSolveTrialCost ω c r h L_N := fun rand =>
    cost_eggsvSolveTrialVecM_le hmm hω hc hr hh hhr N L_N rand.1 rand.2
  refine ⟨hcost, ?_, ?_⟩
  · intro hN
    have h1 : failProb (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome) ≤ η := by
      have heq : (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome = true) =
          (fun rand => ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome =
            true) := by
        funext rand; simp [trial, eval_compileBlockFromVec]
      rw [heq]
      exact nonsingTestTrialM_nonsing_failProb_le hmm hr hh N hN
    have hR : failProb (fun rands => (repTest rands).eval (fieldVecOracle N) = true) ≤ η ^ R := by
      have heq : (fun rands => (repTest rands).eval (fieldVecOracle N) = true) =
          (fun rands => ((cappedResample (nonsingTestTrialM hmm hr hh) R rands).eval
            (fieldBBOracle N)).isSome = true) := by
        funext rands
        simp [repTest, nonsingTestRepM, eval_compileBlockFromVec]
      rw [heq]
      exact cappedResample_failProb_le (nonsingTestTrialM hmm hr hh) (fieldBBOracle N)
        (nonsingTestTrialM_nonsing_failProb_le hmm hr hh N hN) R
    exact ⟨h1, hR⟩
  · intro hsing
    have hrank_lt : N.rank < r := by
      by_contra hge
      have heq : N.rank = r := le_antisymm (rank_le_dim N) (by omega)
      apply hsing
      have htop : LinearMap.range N.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, Module.finrank_fin_fun] using heq)
      have hsurj : Function.Surjective N.mulVecLin := LinearMap.range_eq_top.mp htop
      have hinj : Function.Injective N.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
      let e := LinearEquiv.ofBijective N.mulVecLin ⟨hinj, hsurj⟩
      let G : Matrix (Fin r) (Fin r) F := LinearMap.toMatrix' e.symm.toLinearMap
      have hNG : N * G = 1 := by
        ext i j
        have hcol : (N * G) i j = (N.mulVecLin (fun k => G k j)) i := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hGj : (fun k => G k j) = e.symm (Pi.single j 1) := by
          funext k
          simp [G, LinearMap.toMatrix'_apply]
        rw [hcol, hGj]
        change (e (e.symm (Pi.single j 1))) i = (1 : Matrix (Fin r) (Fin r) F) i j
        rw [e.apply_symm_apply]
        simp [Pi.single_apply, Matrix.one_apply]
      have hdet : IsUnit N.det := by
        rw [isUnit_iff_ne_zero]
        intro h0
        have h1 : N.det * G.det = 1 := by rw [← Matrix.det_mul, hNG, Matrix.det_one]
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      exact (Matrix.isUnit_iff_isUnit_det N).mpr hdet
    have hδ1 : 1 ≤ r - N.rank := by omega
    have hFge2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := F))
    have hpow_le : (Fintype.card F : ℝ) ^ h ≤ (Fintype.card F : ℝ) ^ ((r - N.rank) * h) :=
      pow_le_pow_right₀ hFge2 (Nat.le_mul_of_pos_left h hδ1)
    have hinv_le : ((Fintype.card F : ℝ) ^ ((r - N.rank) * h))⁻¹ ≤
        ((Fintype.card F : ℝ) ^ h)⁻¹ := by
      have hpos : (0 : ℝ) < (Fintype.card F : ℝ) ^ h :=
        pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) h
      exact (inv_le_inv₀ (lt_of_lt_of_le hpos hpow_le) hpos).mpr hpow_le
    have h1 : successProb (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome) ≤
        ((Fintype.card F : ℝ) ^ ((r - N.rank) * h))⁻¹ := by
      have heq : (fun rand => ((trial rand).eval (fieldVecOracle N)).isSome = true) =
          (fun rand => ((nonsingTestTrialM hmm hr hh rand).eval (fieldBBOracle N)).isSome =
            true) := by
        funext rand; simp [trial, eval_compileBlockFromVec]
      rw [heq]
      exact nonsingTestTrialM_sing_acceptProb_le hmm hr hh N
    have hR : successProb (fun rands => (repTest rands).eval (fieldVecOracle N) = true) ≤
        (R : ℝ) * ((Fintype.card F : ℝ) ^ h)⁻¹ := by
      have heq : (fun rands => (repTest rands).eval (fieldVecOracle N) = true) =
          (fun rands => ((cappedResample (nonsingTestTrialM hmm hr hh) R rands).eval
            (fieldBBOracle N)).isSome = true) := by
        funext rands; simp [repTest, nonsingTestRepM, eval_compileBlockFromVec]
      rw [heq]
      exact cappedResample_acceptProb_le (nonsingTestTrialM hmm hr hh) (fieldBBOracle N)
        ((nonsingTestTrialM_sing_acceptProb_le hmm hr hh N).trans hinv_le) R
    exact ⟨hδ1, h1, hinv_le, hR⟩

/-! ### Theorem 4.4 (`thm:rank-binary-search`): Wiedemann rank by binary search -/

/-- Rank of any leading submatrix is at most the rank of the ambient matrix. -/
theorem rank_leadingBlock_le {F : Type} [Field F] {m r : ℕ} (hr : r ≤ m)
    (M : Matrix (Fin m) (Fin m) F) :
    (leadingBlock r hr M).rank ≤ M.rank := by
  let P_row : Matrix (Fin r) (Fin m) F :=
    Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  let P_col : Matrix (Fin m) (Fin r) F :=
    Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  have hfac : leadingBlock r hr M = P_row * M * P_col := by
    ext i j
    rw [leadingBlock_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hr⟩]
    · simp only [P_col, Matrix.of_apply, ite_true, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hr⟩]
      · simp [P_row]
      · intro k _ hk
        have hne : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [P_row, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk
      have hne : k.1 ≠ j.1 := fun h => hk (Fin.ext h)
      simp [P_col, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Implement block products by `leadingBlock r hr (benesMat m θ₁ * M * benesMat m θ₂)` on an
`r × h` block (`h ≤ s`) using 1 `FieldBBQuery F m s` query and two `m × s` Beneš applications. -/
def applyPrecondLeadingBlockM {F : Type} [Field F] {m s r h : ℕ} (hrm : r ≤ m) (hhs : h ≤ s)
    (θ : BenesPair m F) (X : Matrix (Fin r) (Fin h) F) :
    FreeM (FieldBBQuery F m s) (Matrix (Fin r) (Fin h) F) := do
  let X_pad : Matrix (Fin m) (Fin s) F := Matrix.of fun i j =>
    if hi : i.1 < r then
      if hj : j.1 < h then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0
  let x1 ← liftFieldOp (applyBenesBlockM m θ.2 X_pad)
  let x2 ← matBlockM x1
  let x3 ← liftFieldOp (applyBenesBlockM m θ.1 x2)
  pure (Matrix.of fun i j => x3 ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ ⟨j.1, lt_of_lt_of_le j.2 hhs⟩)

private theorem eval_applyPrecondLeadingBlockM {F : Type} [Field F] [DecidableEq F]
    {m s r h : ℕ} (hrm : r ≤ m) (hhs : h ≤ s) (M : Matrix (Fin m) (Fin m) F) (θ : BenesPair m F)
    (X : Matrix (Fin r) (Fin h) F) :
    (applyPrecondLeadingBlockM hrm hhs θ X).eval (fieldBBOracle M) =
      leadingBlock r hrm (benesMat m θ.1 * M * benesMat m θ.2) * X := by
  ext i j
  simp only [applyPrecondLeadingBlockM, eval_bind, eval_liftFieldOp, eval_matBlockM,
    eval_applyBenesBlockM, eval_pure, Matrix.of_apply, ← Matrix.mul_assoc]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let e : Fin r ⊕ Fin (m - r) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hbot : (∑ k : Fin (m - r), (benesMat m θ.1 * M * benesMat m θ.2)
      ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ (e (Sum.inr k)) *
      (if hi : (e (Sum.inr k)).1 < r then
        if hj : (⟨j.1, lt_of_lt_of_le j.2 hhs⟩ : Fin s).1 < h then
          X ⟨(e (Sum.inr k)).1, hi⟩ ⟨j.1, hj⟩ else 0 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : ¬ (e (Sum.inr k)).1 < r := by simp [e]
    simp [hnot]
  simp only [Matrix.of_apply]
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hek : e (Sum.inl k) = ⟨k.1, lt_of_lt_of_le k.2 hrm⟩ := Fin.ext (by simp [e])
  simp only [hek, dite_eq_left k.2, dite_eq_left j.2, leadingBlock_apply]

private theorem cost_applyPrecondLeadingBlockM_fun_le {F : Type} [Field F] [DecidableEq F]
    {m s r h : ℕ} (hrm : r ≤ m) (hhs : h ≤ s)
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk : ℕ)
    (θ : BenesPair m F) (X : Matrix (Fin r) (Fin h) F) :
    (applyPrecondLeadingBlockM hrm hhs θ X).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) ≤
      L_blk + 12 * m * s * Nat.clog 2 m := by
  simp only [applyPrecondLeadingBlockM, cost_bind, cost_liftFieldOp_fun, cost_matBlockM_fun,
    cost_pure, eval_liftFieldOp_fun, eval_matBlockM_fun, eval_applyBenesBlockM, add_zero]
  set X_pad : Matrix (Fin m) (Fin s) F := Matrix.of fun i j =>
    if hi : i.1 < r then
      if hj : j.1 < h then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0
  have h1 := countQueries_applyBenesBlockM_le m θ.2 X_pad
  have h2 := countQueries_applyBenesBlockM_le m θ.1 (f (benesMat m θ.2 * X_pad))
  have h6 : 6 * m * s * Nat.clog 2 m + 6 * m * s * Nat.clog 2 m = 12 * m * s * Nat.clog 2 m := by
    ring
  omega

/-- Uniform per-trial randomness for rank binary search predicate test at any `1 ≤ r ≤ m` with
block size `s`, indexed by `r : Fin m` so the randomness space is independent of candidate `r`. -/
@[ext] structure RankSingleTrialRand (m s : ℕ) (F : Type) where
  /-- Independent randomness slot for each candidate rank `r.1 + 1 ∈ {1, ..., m}`. -/
  slot : (r : Fin m) → BenesPair m F × NonsingTestRand (r.1 + 1) (min (r.1 + 1) s) F

noncomputable instance instFintypeRankSingleTrialRand {m s : ℕ} {F : Type} [Fintype F] :
    Fintype (RankSingleTrialRand m s F) :=
  @Fintype.ofEquiv _ _ (@Pi.instFintype _ _ _ _ fun _ => inferInstance)
    { toFun := RankSingleTrialRand.mk
      invFun := RankSingleTrialRand.slot
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instNonemptyRankSingleTrialRand {m s : ℕ} {F : Type} [Nonempty F] :
    Nonempty (RankSingleTrialRand m s F) := by
  let x := Classical.arbitrary F
  exact ⟨⟨fun _ => ((fun _ => x, fun _ => x),
    (Matrix.of fun _ _ => x, (((fun _ => x, fun _ => x), fun _ => x),
      fun _ => (fun _ => x, fun _ => x))))⟩⟩

/-- Numerator constant for one predicate-test trial failure probability at `r ≤ rank(M)`. -/
@[expose] def rankPredFailNum (m s : ℕ) : ℕ :=
  12 * m * Nat.clog 2 m + eggsvSolveFailNum (paddedBlockCount m s) s

/-- Monotonic upper bound on `rankPredFailNum m s` for `1 ≤ m ≤ n`, `1 ≤ s ≤ n`. -/
theorem rankPredFailNum_le_bound {m s n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hs : 1 ≤ s) (hsn : s ≤ n) :
    rankPredFailNum m s ≤ 12 * n * Nat.clog 2 n + eggsvSolveFailNum n n := by
  unfold rankPredFailNum
  have h1 : 12 * m * Nat.clog 2 m ≤ 12 * n * Nat.clog 2 n := by
    have ha := Nat.mul_le_mul_left 12 (Nat.mul_le_mul hmn (Nat.clog_mono_right 2 hmn))
    simpa [Nat.mul_assoc] using ha
  have h2 : eggsvSolveFailNum (paddedBlockCount m s) s ≤ eggsvSolveFailNum n n :=
    eggsvSolveFailNum_mono ((paddedBlockCount_le_self hm hs).trans hmn) hsn
  omega

/-- Single predicate-test trial for `r ≤ rank(M)` in `FieldBBQuery F m s`, returning `some ()`
iff PRECONDSXS + Lemma 4.3 certifies that `leadingBlock r (P_r M Q_r)` is nonsingular. -/
noncomputable def rankPredTrialBBM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m s : ℕ} (hs : 1 ≤ s) (r : ℕ)
    (rand : RankSingleTrialRand m s F) :
    FreeM (FieldBBQuery F m s) (Option Unit) :=
  if hr : 1 ≤ r ∧ r ≤ m then do
    let slot := rand.slot ⟨r - 1, by omega⟩
    let r' : ℕ := (⟨r - 1, by omega⟩ : Fin m).1 + 1
    have hr1 : 1 ≤ r' := by omega
    have hrm : r' ≤ m := by omega
    let h := min r' s
    have hh1 : 1 ≤ h := by omega
    have hhs : h ≤ s := min_le_right _ _
    let oX ← compileBlockSub (applyPrecondLeadingBlockM hrm hhs slot.1)
      (nonsingTestTrialM hmm hr1 hh1 slot.2)
    pure (oX.map fun _ => ())
  else
    pure none

/-- `R`-trial predicate test for `r ≤ rank(M)` in `FieldBBQuery F m s`. -/
noncomputable def rankPredTestBBM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m s : ℕ} (hs : 1 ≤ s) (R : ℕ) (r : ℕ)
    (rands : Fin R → RankSingleTrialRand m s F) :
    FreeM (FieldBBQuery F m s) Bool := do
  let o ← cappedResample (rankPredTrialBBM hmm hs r) R rands
  pure o.isSome

/-- Full Wiedemann rank-by-binary-search algorithm in `FieldBBQuery F m s` (using `Nat.log 2 m + 1`
binary search steps, each with `R` trials of PRECONDSXS + Lemma 4.3). -/
noncomputable def rankBinarySearchBBM {F : Type} [Field F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) {m s : ℕ} (hs : 1 ≤ s) (R : ℕ)
    (ω : Fin (Nat.log 2 m + 1) → Fin R → RankSingleTrialRand m s F) :
    FreeM (FieldBBQuery F m s) ℕ :=
  binarySearchRankM (rankPredTestBBM hmm hs R) m ω

private theorem failProb_eval_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) (P : α i₀ → Prop) :
    failProb (fun f : (i : ι) → α i => P (f i₀)) = failProb P := by
  classical
  let e : ((i : ι) → α i) ≃ α i₀ × ((j : {j : ι // j ≠ i₀}) → α j.1) :=
    { toFun := fun f => (f i₀, fun j => f j.1)
      invFun := fun p i => if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
      left_inv := fun f => funext fun i => by
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp [j.2] }
  rw [failProb_eq_card_div, failProb_eq_card_div]
  have hcard : (Finset.univ.filter fun f : (i : ι) → α i => ¬ P (f i₀)).card =
      (Finset.univ.filter fun x : α i₀ => ¬ P x).card *
      Fintype.card ((j : {j : ι // j ≠ i₀}) → α j.1) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, e,
        Equiv.coe_fn_mk] at hf ⊢
      exact ⟨hf, trivial⟩
    · intro a _ b _ hab; exact e.injective hab
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [e] using hp.1
  have htot : Fintype.card ((i : ι) → α i) =
      Fintype.card (α i₀) * Fintype.card ((j : {j : ι // j ≠ i₀}) → α j.1) := by
    simpa [Fintype.card_prod] using Fintype.card_congr e
  rw [hcard, htot]
  have hpos : (Fintype.card ((j : {j : ι // j ≠ i₀}) → α j.1) : ℝ) ≠ 0 := by
    have : Nonempty ((j : {j : ι // j ≠ i₀}) → α j.1) :=
      ⟨fun j => Classical.arbitrary (α j.1)⟩
    exact_mod_cast (Fintype.card_pos (α := (j : {j : ι // j ≠ i₀}) → α j.1)).ne'
  push_cast
  exact mul_div_mul_right _ _ hpos

private theorem failProb_rankSingleTrialRand_slot {m s : ℕ} {F : Type} [Fintype F] [Nonempty F]
    (i₀ : Fin m)
    (P : BenesPair m F × NonsingTestRand (i₀.1 + 1) (min (i₀.1 + 1) s) F → Prop) :
    failProb (fun rand : RankSingleTrialRand m s F => P (rand.slot i₀)) = failProb P := by
  classical
  let α : Fin m → Type := fun r => BenesPair m F × NonsingTestRand (r.1 + 1) (min (r.1 + 1) s) F
  let e : RankSingleTrialRand m s F ≃ ((r : Fin m) → α r) :=
    { toFun := RankSingleTrialRand.slot
      invFun := RankSingleTrialRand.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let x := Classical.arbitrary F
  let _ : ∀ r : Fin m, Fintype (α r) := fun _ => inferInstance
  let _ : ∀ r : Fin m, Nonempty (α r) := fun _ =>
    ⟨((fun _ => x, fun _ => x),
      (Matrix.of fun _ _ => x, (((fun _ => x, fun _ => x), fun _ => x),
        fun _ => (fun _ => x, fun _ => x))))⟩
  let _ : Fintype ((r : Fin m) → α r) := @Pi.instFintype _ _ _ _ fun _ => inferInstance
  have hev := failProb_eval_coord (α := α) i₀ P
  rw [← hev, failProb_eq_card_div, failProb_eq_card_div]
  have hcard :
      (Finset.univ.filter fun rand : RankSingleTrialRand m s F => ¬ P (rand.slot i₀)).card =
      (Finset.univ.filter fun f : (r : Fin m) → α r => ¬ P (f i₀)).card := by
    refine Finset.card_bij (fun rand _ => e rand) ?_ ?_ ?_
    · intro rand hr; simpa [e] using hr
    · intro a _ b _ hab; exact e.injective hab
    · intro f hf; exact ⟨e.symm f, by simpa [e] using hf, e.apply_symm_apply f⟩
  have htot : Fintype.card (RankSingleTrialRand m s F) = Fintype.card ((r : Fin m) → α r) :=
    Fintype.card_congr e
  rw [hcard, htot]

private theorem rankPredTestBBM_failProb_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (M : Matrix (Fin m) (Fin m) F) (R r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    let η_fn : ℝ := (rankPredFailNum m s : ℝ) / (Fintype.card F : ℝ)
    failProb (fun rands : Fin R → RankSingleTrialRand m s F =>
        (rankPredTestBBM hmm hs R r rands).eval (fieldBBOracle M) = decide (r ≤ M.rank)) ≤
      max (η_fn ^ R) ((R : ℝ) * ((Fintype.card F : ℝ))⁻¹) := by
  intro η_fn
  have hr_and : 1 ≤ r ∧ r ≤ m := ⟨hr1, hrm⟩
  set i₀ : Fin m := ⟨r - 1, by omega⟩
  have hr_eq : i₀.1 + 1 = r := by dsimp only [i₀]; omega
  set h := min (i₀.1 + 1) s
  have hh1 : 1 ≤ h := by omega
  have hhs : h ≤ s := min_le_right _ _
  have hrm' : i₀.1 + 1 ≤ m := by omega
  have hr1' : 1 ≤ i₀.1 + 1 := by omega
  by_cases hle : r ≤ M.rank
  · -- Case 1: `r ≤ M.rank` (false negative bound `≤ η_fn ^ R`)
    have heq_pred : (fun rands => (rankPredTestBBM hmm hs R r rands).eval (fieldBBOracle M) =
        decide (r ≤ M.rank)) =
        (fun rands => ((cappedResample (rankPredTrialBBM hmm hs r) R rands).eval
          (fieldBBOracle M)).isSome = true) := by
      funext rands
      simp [rankPredTestBBM, decide_eq_true hle]
    rw [heq_pred]
    refine (cappedResample_failProb_le (rankPredTrialBBM hmm hs r) (fieldBBOracle M) ?_ R).trans
      (le_max_left _ _)
    have htrial_eq : (fun rand : RankSingleTrialRand m s F =>
        ((rankPredTrialBBM hmm hs r rand).eval (fieldBBOracle M)).isSome = true) =
        (fun rand : RankSingleTrialRand m s F =>
          ((nonsingTestTrialM hmm hr1' hh1 (rand.slot i₀).2).eval
            (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
              (benesMat m (rand.slot i₀).1.1 * M * benesMat m (rand.slot i₀).1.2)))).isSome =
            true) := by
      funext rand
      simp only [rankPredTrialBBM, dite_eq_left hr_and, eval_bind, eval_pure, Option.isSome_map]
      rw [eval_compileBlockSub _ M (applyPrecondLeadingBlockM hrm' hhs (rand.slot i₀).1)
        (eval_applyPrecondLeadingBlockM hrm' hhs M (rand.slot i₀).1)]
    rw [htrial_eq]
    have hslot := failProb_rankSingleTrialRand_slot i₀
      (fun sl => ((nonsingTestTrialM hmm hr1' hh1 sl.2).eval
        (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
          (benesMat m sl.1.1 * M * benesMat m sl.1.2)))).isSome = true)
    rw [hslot]
    let Good₁ : BenesPair m F → Prop := fun θ =>
      (leadingBlock (i₀.1 + 1) hrm' (benesMat m θ.1 * M * benesMat m θ.2)).det ≠ 0
    have hcond : ∀ θ : BenesPair m F, Good₁ θ →
        failProb (fun nr : NonsingTestRand (i₀.1 + 1) h F =>
          ((nonsingTestTrialM hmm hr1' hh1 nr).eval
            (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
              (benesMat m θ.1 * M * benesMat m θ.2)))).isSome) ≤
          (eggsvSolveFailNum (paddedBlockCount m s) s : ℝ) / (Fintype.card F : ℝ) := by
      intro θ hdet
      have hunit : IsUnit (leadingBlock (i₀.1 + 1) hrm' (benesMat m θ.1 * M * benesMat m θ.2)) := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact hdet
      refine (nonsingTestTrialM_nonsing_failProb_le hmm hr1' hh1 _ hunit).trans ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast eggsvSolveFailNum_mono (paddedBlockCount_min_le hm hs hr1' hrm') hhs
    have htot := failProb_prod_cond_le Good₁
      (fun θ nr => ((nonsingTestTrialM hmm hr1' hh1 nr).eval
        (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
          (benesMat m θ.1 * M * benesMat m θ.2)))).isSome)
      (by positivity) hcond
    have hpre : failProb Good₁ ≤ (12 * (m : ℝ) * (Nat.clog 2 m : ℝ)) / (Fintype.card F : ℝ) := by
      have h1 := precondsxs_benes_failProb_le M (show i₀.1 + 1 ≤ M.rank by omega)
      refine h1.trans ?_
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have : ((i₀.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm'
      have hc0 : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine htot.trans ?_
    have hsum_eq : (12 * (m : ℝ) * (Nat.clog 2 m : ℝ)) / (Fintype.card F : ℝ) +
        (eggsvSolveFailNum (paddedBlockCount m s) s : ℝ) / (Fintype.card F : ℝ) = η_fn := by
      simp only [η_fn, rankPredFailNum]; push_cast; ring
    linarith
  · -- Case 2: `r > M.rank` (false positive bound `≤ R / |F|`)
    have heq_pred : (fun rands => (rankPredTestBBM hmm hs R r rands).eval (fieldBBOracle M) =
        decide (r ≤ M.rank)) =
        (fun rands => ¬ ((cappedResample (rankPredTrialBBM hmm hs r) R rands).eval
          (fieldBBOracle M)).isSome = true) := by
      funext rands
      simp [rankPredTestBBM, decide_eq_false hle]
    rw [heq_pred, ← successProb_eq_failProb_not]
    refine (cappedResample_acceptProb_le (rankPredTrialBBM hmm hs r) (fieldBBOracle M) ?_ R).trans
      (le_max_right _ _)
    rw [successProb_eq_failProb_not]
    have htrial_eq : (fun rand : RankSingleTrialRand m s F =>
        ¬ ((rankPredTrialBBM hmm hs r rand).eval (fieldBBOracle M)).isSome = true) =
        (fun rand : RankSingleTrialRand m s F =>
          ¬ ((nonsingTestTrialM hmm hr1' hh1 (rand.slot i₀).2).eval
            (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
              (benesMat m (rand.slot i₀).1.1 * M * benesMat m (rand.slot i₀).1.2)))).isSome =
            true) := by
      funext rand
      simp only [rankPredTrialBBM, dite_eq_left hr_and, eval_bind, eval_pure, Option.isSome_map]
      rw [eval_compileBlockSub _ M (applyPrecondLeadingBlockM hrm' hhs (rand.slot i₀).1)
        (eval_applyPrecondLeadingBlockM hrm' hhs M (rand.slot i₀).1)]
    rw [htrial_eq]
    have hslot := failProb_rankSingleTrialRand_slot i₀
      (fun sl => ¬ ((nonsingTestTrialM hmm hr1' hh1 sl.2).eval
        (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
          (benesMat m sl.1.1 * M * benesMat m sl.1.2)))).isSome = true)
    rw [hslot]
    have hcond : ∀ θ : BenesPair m F, True →
        failProb (fun nr : NonsingTestRand (i₀.1 + 1) h F =>
          ¬ ((nonsingTestTrialM hmm hr1' hh1 nr).eval
            (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
              (benesMat m θ.1 * M * benesMat m θ.2)))).isSome) ≤
          ((Fintype.card F : ℝ))⁻¹ := by
      intro θ _
      rw [← successProb_eq_failProb_not]
      set Nθ := leadingBlock (i₀.1 + 1) hrm' (benesMat m θ.1 * M * benesMat m θ.2)
      have hrankN : Nθ.rank ≤ M.rank :=
        (rank_leadingBlock_le hrm' _).trans
          ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
      have hδh : 1 ≤ (i₀.1 + 1 - Nθ.rank) * h := by
        have hδ : 1 ≤ i₀.1 + 1 - Nθ.rank := by omega
        exact Nat.mul_pos hδ hh1
      have hFge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      have hpow : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ ((i₀.1 + 1 - Nθ.rank) * h) := by
        simpa only [pow_one] using pow_le_pow_right₀ hFge1 hδh
      have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
      exact (nonsingTestTrialM_sing_acceptProb_le hmm hr1' hh1 Nθ).trans
        ((inv_le_inv₀ (lt_of_lt_of_le hpos hpow) hpos).mpr hpow)
    have htot := failProb_prod_cond_le (fun _ : BenesPair m F => True)
      (fun θ nr => ¬ ((nonsingTestTrialM hmm hr1' hh1 nr).eval
        (fieldBBOracle (leadingBlock (i₀.1 + 1) hrm'
          (benesMat m θ.1 * M * benesMat m θ.2)))).isSome)
      (by positivity) hcond
    have h0 : failProb (fun _ : BenesPair m F => True) = 0 := by
      classical
      rw [failProb_eq_card_div]; simp
    rw [h0, zero_add] at htot
    exact htot

/-- Block-oracle worst-case cost envelope of `rankBinarySearchBBM` in `FieldBBQuery F m s`
(essential for Step A8 on the divided Schur complement `T`). -/
@[expose] noncomputable def rankSearchBBCost (ω c : ℝ) (m s L_blk R : ℕ) : ℝ :=
  let q := paddedBlockCount m s
  ((Nat.log 2 m + 1 : ℕ) : ℝ) * (R : ℝ) *
    (4 * (q : ℝ) * (L_blk : ℝ) +
     384 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) +
     120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
       ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
       (c * (s : ℝ) ^ ω))

/-- Explicit expansion of `rankSearchBBCost`. -/
theorem rankSearchBBCost_eq (ω c : ℝ) (m s L_blk R : ℕ) :
    rankSearchBBCost ω c m s L_blk R =
      let q := paddedBlockCount m s
      ((Nat.log 2 m + 1 : ℕ) : ℝ) * (R : ℝ) *
        (4 * (q : ℝ) * (L_blk : ℝ) +
         384 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) +
         120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
           ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
           (c * (s : ℝ) ^ ω)) :=
  rfl

/-- Unconditional worst-case cost of `rankBinarySearchBBM` against an arbitrary (possibly
nonlinear) block oracle `fieldBBOracleFun f` (`1 ≤ s ≤ m`). -/
theorem cost_rankBinarySearchBBM_fun_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {m s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (f : Matrix (Fin m) (Fin s) F → Matrix (Fin m) (Fin s) F) (L_blk R : ℕ)
    (rand : Fin (Nat.log 2 m + 1) → Fin R → RankSingleTrialRand m s F) :
    (((rankBinarySearchBBM hmm hs R rand).cost (fieldBBOracleFun f)
      (fieldBBWeight L_blk) : ℕ) : ℝ) ≤ rankSearchBBCost ω c m s L_blk R := by
  set q := paddedBlockCount m s
  have hspec := paddedBlockCount_spec hm hs
  let B_trial : ℝ :=
    4 * (q : ℝ) * (L_blk : ℝ) +
    384 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) +
    120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
      (c * (s : ℝ) ^ ω)
  have htrial_le : ∀ (r : ℕ) (tr : RankSingleTrialRand m s F), 1 ≤ r → r ≤ m →
      (((rankPredTrialBBM hmm hs r tr).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
        B_trial := by
    intro r tr hr1 hrm
    have hr_and : 1 ≤ r ∧ r ≤ m := ⟨hr1, hrm⟩
    simp only [rankPredTrialBBM, dite_eq_left hr_and, cost_bind, cost_pure, add_zero]
    set r' := (⟨r - 1, by omega⟩ : Fin m).1 + 1
    set h := min r' s
    have hr1' : 1 ≤ r' := by omega
    have hrm' : r' ≤ m := by omega
    have hh1 : 1 ≤ h := by omega
    have hhs : h ≤ s := min_le_right _ _
    set slot := tr.slot ⟨r - 1, by omega⟩
    have hcomp := cost_compileBlockSub_fun_le f L_blk (L_blk + 12 * m * s * Nat.clog 2 m)
      (applyPrecondLeadingBlockM hrm' hhs slot.1)
      (cost_applyPrecondLeadingBlockM_fun_le hrm' hhs f L_blk slot.1)
      (nonsingTestTrialM hmm hr1' hh1 slot.2)
    have hcore := cost_eggsvSolveTrialM_fun_le hmm hω hc hr1' hh1
      (fun X => (applyPrecondLeadingBlockM hrm' hhs slot.1 X).eval (fieldBBOracleFun f))
      (L_blk + 12 * m * s * Nat.clog 2 m) slot.2.1 slot.2.2
    rw [eggsvPadCostBound_eq] at hcore
    refine (show (_ : ℝ) ≤ _ by exact_mod_cast hcomp).trans (hcore.trans ?_)
    set qr := paddedBlockCount r' h
    have hqr_le : qr ≤ q := paddedBlockCount_min_le hm hs hr1' hrm'
    have hqr_h_le : qr * h ≤ 2 * m := by
      have hspec_r := paddedBlockCount_spec hr1' hh1
      have h2 : qr * h ≤ r' + h - 1 := hspec_r.2.2
      have : h ≤ r' := min_le_left _ _
      omega
    have hqs_le : q * s ≤ 2 * m := by
      have h2 : q * s ≤ m + s - 1 := hspec.2.2
      omega
    have hqrR : (qr : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqr_le
    have h1 : 4 * (qr : ℝ) * ((L_blk + 12 * m * s * Nat.clog 2 m : ℕ) : ℝ) ≤
        4 * (q : ℝ) * (L_blk : ℝ) + 96 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
      have hL : 4 * (qr : ℝ) * (L_blk : ℝ) ≤ 4 * (q : ℝ) * (L_blk : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hclog : (Nat.clog 2 m : ℝ) ≤ ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.clog_mono_right 2 (by omega : m ≤ 2 * m)).trans (Nat.le_succ _)
      have hbenes : 48 * (qr : ℝ) * (m : ℝ) * (s : ℝ) * (Nat.clog 2 m : ℝ) ≤
          96 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
        have hqms : (qr : ℝ) * (s : ℝ) ≤ 2 * (m : ℝ) := by
          have : (qr : ℝ) * (s : ℝ) ≤ (q : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hqrR (by positivity)
          have h2 : (q : ℝ) * (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hqs_le
          linarith
        have h1' : 48 * ((qr : ℝ) * (s : ℝ)) * (m : ℝ) ≤ 96 * (m : ℝ) ^ 2 := by nlinarith
        have h2' := mul_le_mul h1' hclog (by positivity) (by positivity)
        linarith
      push_cast at hL hclog hbenes ⊢
      linarith
    have h2 : 72 * ((qr * h : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (qr * h) + 1 : ℕ) : ℝ) ≤
        288 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
      have hsq : ((qr * h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqr_h_le) 2
      have hlog : ((Nat.clog 2 (qr * h) + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hqr_h_le) 1
      have hmul := mul_le_mul hsq hlog (by positivity) (by positivity)
      linarith
    have h3 : 120000 * (qr : ℝ) * ((4 + Nat.clog 2 qr : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (qr + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 qr + 1 : ℕ) : ℝ) *
        (c * (h : ℝ) ^ ω) ≤
        120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
          (c * (s : ℝ) ^ ω) := by
      have hl1 : ((4 + Nat.clog 2 qr : ℕ) : ℝ) ^ 2 ≤ ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_left (Nat.clog_mono_right 2 hqr_le) 4) 2
      have hl2 : ((Nat.clog 2 (qr + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
          ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) 3
      have hl3 : ((Nat.clog 2 qr + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 q + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hqr_le) 1
      have hhpow : (h : ℝ) ^ ω ≤ (s : ℝ) ^ ω :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhs) (by linarith)
      have hcs : c * (h : ℝ) ^ ω ≤ c * (s : ℝ) ^ ω :=
        mul_le_mul_of_nonneg_left hhpow (by linarith)
      have m1 := mul_le_mul hqrR hl1 (by positivity) (by positivity)
      have m2 := mul_le_mul m1 hl2 (by positivity) (by positivity)
      have m3 := mul_le_mul m2 hl3 (by positivity) (by positivity)
      have m4 := mul_le_mul m3 hcs (by positivity) (by positivity)
      linarith
    dsimp only [B_trial]; linarith
  have hBnn : 0 ≤ B_trial := by dsimp only [B_trial]; positivity
  have hrep_le : ∀ (r : ℕ) (rs : Fin R → RankSingleTrialRand m s F), 1 ≤ r → r ≤ m →
      (((rankPredTestBBM hmm hs R r rs).cost (fieldBBOracleFun f) (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
        (R : ℝ) * B_trial := by
    intro r rs hr1 hrm
    simp only [rankPredTestBBM, cost_bind, cost_pure, add_zero]
    exact cost_cappedResample_real_le (rankPredTrialBBM hmm hs r) (fieldBBOracleFun f)
      (fieldBBWeight L_blk) hBnn (fun tr => htrial_le r tr hr1 hrm) R rs
  unfold rankBinarySearchBBM rankSearchBBCost
  have hres := cost_binarySearchRankM_real_le (rankPredTestBBM hmm hs R) (fieldBBOracleFun f)
    (fieldBBWeight L_blk) m (by positivity) hrep_le rand
  dsimp only [B_trial] at hres
  linarith

/-- Unconditional worst-case cost of `rankBinarySearchBBM` in `FieldBBQuery F m s` (`1 ≤ s ≤ m`). -/
theorem cost_rankBinarySearchBBM_le {F : Type} [Field F] [DecidableEq F] {ω c : ℝ}
    (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c) {m s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (M : Matrix (Fin m) (Fin m) F) (L_blk R : ℕ)
    (rand : Fin (Nat.log 2 m + 1) → Fin R → RankSingleTrialRand m s F) :
    (((rankBinarySearchBBM hmm hs R rand).cost (fieldBBOracle M) (fieldBBWeight L_blk) : ℕ) : ℝ) ≤
      rankSearchBBCost ω c m s L_blk R := by
  rw [fieldBBOracle_eq_fun M]
  exact cost_rankBinarySearchBBM_fun_le hmm hω hc hm hs hsm (M * ·) L_blk R rand

/-- **Theorem 4.4 (`thm:rank-binary-search`, block-oracle form)**:
For any finite field `F`, arbitrary `M ∈ F^{m × m}` (`1 ≤ s ≤ m`), block-product cost `L_blk`,
and repetition count `R`, `rankBinarySearchBBM` computes `M.rank` with:
- failure probability at most `(Nat.log 2 m + 1) * max (η_fn ^ R) (R / |F|)`, where
  `η_fn = rankPredFailNum m s / |F|`;
- unconditional worst-case cost at most `rankSearchBBCost ω c m s L_blk R =
  O((log m) * R * ((m / s) * L_blk + m^2 * log m + (m / s) * polylog(m) * s^ω))`. -/
theorem rank_by_binary_search_bb {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (M : Matrix (Fin m) (Fin m) F) (L_blk R : ℕ) :
    let η_fn : ℝ := (rankPredFailNum m s : ℝ) / (Fintype.card F : ℝ)
    failProb (fun rand => (rankBinarySearchBBM hmm hs R rand).eval (fieldBBOracle M) = M.rank) ≤
      ((Nat.log 2 m + 1 : ℕ) : ℝ) * max (η_fn ^ R) ((R : ℝ) * ((Fintype.card F : ℝ))⁻¹) ∧
    ∀ rand, (((rankBinarySearchBBM hmm hs R rand).cost (fieldBBOracle M)
      (fieldBBWeight L_blk) : ℕ) : ℝ) ≤ rankSearchBBCost ω c m s L_blk R := by
  intro η_fn
  refine ⟨?_, fun rand => cost_rankBinarySearchBBM_le hmm hω hc hm hs hsm M L_blk R rand⟩
  have hmax_nn : 0 ≤ max (η_fn ^ R) ((R : ℝ) * ((Fintype.card F : ℝ))⁻¹) :=
    le_trans (by positivity) (le_max_right _ _)
  exact failProb_binarySearchRankM_le (rankPredTestBBM hmm hs R) (fieldBBOracle M) m M.rank
    (rank_le_dim M) hmax_nn (fun r hr1 hrm => rankPredTestBBM_failProb_le hmm hm hs M R r hr1 hrm)

/-- Explicit vector-oracle soft-O cost envelope for Theorem 4.4 (`thm:rank-binary-search`):
`O((log m) * R * (m * L_vec + m^2 * log m + m * (log m)^6 * c * s^(ω - 1)))`. -/
@[expose] noncomputable def rankSearchVecCost (ω c : ℝ) (m s L_vec R : ℕ) : ℝ :=
  ((Nat.log 2 m + 1 : ℕ) : ℝ) * (R : ℝ) *
    (8 * (m : ℝ) * (L_vec : ℝ) +
     384 * (m : ℝ) ^ 2 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) +
     240000 * (m : ℝ) * ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 *
       ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) *
       (c * (s : ℝ) ^ (ω - 1)))

/-- Helper relating `rankSearchBBCost` at `L_blk = s * L_vec` to `rankSearchVecCost`. -/
theorem rankSearchBBCost_vec_le {ω c : ℝ} (hc : 1 ≤ c) {m s : ℕ}
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m) (L_vec R : ℕ) :
    rankSearchBBCost ω c m s (s * L_vec) R ≤ rankSearchVecCost ω c m s L_vec R := by
  unfold rankSearchBBCost rankSearchVecCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set q := paddedBlockCount m s
  have hspec := paddedBlockCount_spec hm hs
  have hqs_le : q * s ≤ 2 * m := by
    have h2 : q * s ≤ m + s - 1 := hspec.2.2
    omega
  have hq_le : q ≤ 2 * m := by
    have : q ≤ q * s := Nat.le_mul_of_pos_right q (by omega)
    omega
  have hqs_R : ((q * s : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hqs_le
  have hterm1 : 4 * (q : ℝ) * ((s * L_vec : ℕ) : ℝ) ≤ 8 * (m : ℝ) * (L_vec : ℝ) := by
    have : 4 * (q : ℝ) * ((s * L_vec : ℕ) : ℝ) = 4 * ((q * s : ℕ) : ℝ) * (L_vec : ℝ) := by
      push_cast; ring
    rw [this]; nlinarith [show (0 : ℝ) ≤ (L_vec : ℝ) by positivity]
  have hterm3 : 120000 * (q : ℝ) * ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 *
      ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 q + 1 : ℕ) : ℝ) *
      (c * (s : ℝ) ^ ω) ≤
      240000 * (m : ℝ) * ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 *
        ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 * ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) *
        (c * (s : ℝ) ^ (ω - 1)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hpow : (s : ℝ) ^ ω = (s : ℝ) * (s : ℝ) ^ (ω - 1) := by
      conv_lhs => rw [show ω = 1 + (ω - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hqs_mul : (q : ℝ) * (c * (s : ℝ) ^ ω) ≤ 2 * (m : ℝ) * (c * (s : ℝ) ^ (ω - 1)) := by
      rw [hpow]
      have h1 : (q : ℝ) * (c * ((s : ℝ) * (s : ℝ) ^ (ω - 1))) =
          ((q * s : ℕ) : ℝ) * (c * (s : ℝ) ^ (ω - 1)) := by push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hqs_R (by positivity)
    have hl1 : ((4 + Nat.clog 2 q : ℕ) : ℝ) ^ 2 ≤ ((4 + Nat.clog 2 (2 * m) : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_left (Nat.clog_mono_right 2 hq_le) 4) 2
    have hl2 : ((Nat.clog 2 (q + 2) + 1 : ℕ) : ℝ) ^ 3 ≤
        ((Nat.clog 2 (2 * m + 2) + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1) 3
    have hl3 : ((Nat.clog 2 q + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 (2 * m) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.clog_mono_right 2 hq_le) 1
    have h12 := mul_le_mul hl1 hl2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hl3 (by positivity) (by positivity)
    have hall := mul_le_mul h123 hqs_mul (by positivity) (by positivity)
    linarith
  linarith

/-- **Theorem 4.4 (`thm:rank-binary-search`, fixed-field vector-oracle form)**:
Over any finite field `F` with `|F| ≥ ((Nat.log 2 m + 1) * (rankPredFailNum m s + 1)) / ε`,
`compileBlockFromVec (rankBinarySearchBBM hmm hs 1 ...)` computes `M.rank` with failure
probability `≤ ε` and worst-case cost `≤ rankSearchVecCost ω c m s L_vec 1 =
softO(m * L_vec + m^2 + m * s^(ω - 1))`. -/
theorem rank_by_binary_search_field {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hF : ((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) / ε ≤
      (Fintype.card F : ℝ))
    (M : Matrix (Fin m) (Fin m) F) (L_vec : ℕ) :
    let alg := fun rand => compileBlockFromVec (rankBinarySearchBBM hmm hs 1 rand)
    failProb (fun rand => (alg rand).eval (fieldVecOracle M) = M.rank) ≤ ε ∧
    ∀ rand, (((alg rand).cost (fieldVecOracle M) (fieldVecWeight L_vec) : ℕ) : ℝ) ≤
      rankSearchVecCost ω c m s L_vec 1 := by
  intro alg
  obtain ⟨hfp, hcost⟩ := rank_by_binary_search_bb hmm hω hc hm hs hsm M (s * L_vec) 1
  refine ⟨?_, ?_⟩
  · have heq : (fun rand => (alg rand).eval (fieldVecOracle M) = M.rank) =
        (fun rand => (rankBinarySearchBBM hmm hs 1 rand).eval (fieldBBOracle M) = M.rank) := by
      funext rand; simp [alg, eval_compileBlockFromVec]
    rw [heq]
    refine hfp.trans ?_
    have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    have hK_pos : (0 : ℝ) < ((Nat.log 2 m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (Nat.log 2 m)
    have hbound : ((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) ≤
        ε * (Fintype.card F : ℝ) := by
      have := (div_le_iff₀ hε).mp hF
      linarith
    have hmax_le : max (((rankPredFailNum m s : ℝ) / (Fintype.card F : ℝ)) ^ 1)
        ((1 : ℕ) * ((Fintype.card F : ℝ))⁻¹) ≤
        ((rankPredFailNum m s + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
      rw [pow_one, Nat.cast_one, one_mul, max_le_iff]
      constructor
      · apply div_le_div_of_nonneg_right _ hcard_pos.le
        push_cast; linarith
      · rw [← one_div]
        apply div_le_div_of_nonneg_right _ hcard_pos.le
        have : (1 : ℝ) ≤ ((rankPredFailNum m s + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
        exact this
    have h1 := mul_le_mul_of_nonneg_left hmax_le hK_pos.le
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ hcard_pos]
    exact hbound
  · intro rand
    have h1 : (((alg rand).cost (fieldVecOracle M) (fieldVecWeight L_vec) : ℕ) : ℝ) =
        (((rankBinarySearchBBM hmm hs 1 rand).cost (fieldBBOracle M)
          (fieldBBWeight (s * L_vec)) : ℕ) : ℝ) := by
      simp [alg, cost_compileBlockFromVec]
    rw [h1]
    exact (hcost rand).trans (rankSearchBBCost_vec_le hc hm hs hsm L_vec 1)

/-- **Theorem 4.4 (`thm:rank-binary-search`, `main.tex:722-737`)**:
For any prime `p`, arbitrary `M ∈ (ZMod p)^{m × m}` (`1 ≤ s ≤ m`), target failure probability
`ε > 0`, vector-product cost `L_vec`, and uniform matrix multiplication bound
`HasUniformMatMulBound p ω c` (`ω ≥ 2`, `c ≥ 1`), over an explicit extension `ResField p f` of
degree `d = Nat.log p (Nat.ceil ((Nat.log 2 m + 1) * (rankPredFailNum m s + 1) / ε)) + 1 =
O(log m + log(1/ε))`, Wiedemann binary search + PRECONDSXS + Lemma 4.3 computes `M.rank` with:
1. failure probability at most `ε`;
2. worst-case cost at most `rankSearchVecCost ω c m s L_vec 1 =
   softO(m * L_vec + m^2 + m * s^(ω - 1))`. -/
theorem rank_by_binary_search {p m s : ℕ} [Fact p.Prime]
    {ω c : ℝ} (humm : HasUniformMatMulBound p ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    (M : Matrix (Fin m) (Fin m) (ZMod p)) (L_vec : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let d := Nat.log p (Nat.ceil
      (((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) / ε)) + 1
    ∃ (f : Polynomial ℤ) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let Mext : Matrix (Fin m) (Fin m) (ResField p f) := M.map (AdjoinRoot.of _)
      let alg := fun rand =>
        compileBlockFromVec (rankBinarySearchBBM (humm.2 f hf hirr) hs 1 rand)
      failProb (fun rand => (alg rand).eval (fieldVecOracle Mext) = M.rank) ≤ ε ∧
      ∀ rand, (((alg rand).cost (fieldVecOracle Mext) (fieldVecWeight L_vec) : ℕ) : ℝ) ≤
        rankSearchVecCost ω c m s L_vec 1 := by
  intro d
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨f, hf, hdeg, hirr⟩ := exists_monic_irreducible_mod_p p d hd
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  set Mext : Matrix (Fin m) (Fin m) (ResField p f) := M.map (AdjoinRoot.of _)
  have hrank_eq : Mext.rank = M.rank := Matrix.rank_map_of_field (AdjoinRoot.of _) M
  have hcard : Fintype.card (ResField p f) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact GaloisRing.natCard_adjoinRoot hf
  have hF : ((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) / ε ≤
      (Fintype.card (ResField p f) : ℝ) := by
    rw [hcard]
    have h1 : Nat.ceil
        (((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) / ε) < p ^ d :=
      Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
  obtain ⟨hfp, hcost⟩ :=
    rank_by_binary_search_field (humm.2 f hf hirr) hω hc hm hs hsm hε hF Mext L_vec
  rw [hrank_eq] at hfp
  exact ⟨f, hf, hirr, hdeg, hfp, hcost⟩

/-! ### Corollary 4.5 (`cor:field-engine`): Finite-field sparse-block linear algebra engine -/

/-- **Corollary 4.5 (`cor:field-engine`, `main.tex:767-787`)**:
Over any finite field `F` satisfying the size condition
`|F| ≥ max (2 * eggsvSolveFailNum q s) ((Nat.log 2 m + 1) * (rankPredFailNum m s + 1) / ε)`,
for any `M ∈ F^{m × m}` (`1 ≤ s ≤ m`) with vector-product cost `L_vec`, BOTH operations are
available in `softO(m * L_vec + m^2 + m * s^(ω - 1))` operations in `F`:
- (a) if `M` is nonsingular, Las Vegas computation of `M⁻¹ * C` for any `C ∈ F^{m × s}` in
  expected cost `≤ 2 * paramSolveTrialCost ω c m s L_vec`;
- (b) Monte Carlo computation of `M.rank` with failure probability `≤ ε` and expected (in fact
  worst-case) cost `≤ rankSearchVecCost ω c m s L_vec 1`. -/
theorem finite_field_engine {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {ω c : ℝ} (hmm : HasMatMulBound F ω c) (hω : 2 ≤ ω) (hc : 1 ≤ c)
    {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m)
    {ε : ℝ} (hε : 0 < ε)
    (hF_solve : 2 * eggsvSolveFailNum (paddedBlockCount m s) s ≤ Fintype.card F)
    (hF_rank : ((Nat.log 2 m + 1 : ℕ) : ℝ) * ((rankPredFailNum m s + 1 : ℕ) : ℝ) / ε ≤
      (Fintype.card F : ℝ))
    (M : Matrix (Fin m) (Fin m) F) (L_vec : ℕ) :
    (IsUnit M → ∀ C : Matrix (Fin m) (Fin s) F,
      let trial := fun rand => compileBlockFromVec (eggsvSolveTrialM hmm hm hs C rand)
      (∀ rand X, (trial rand).eval (fieldVecOracle M) = some X → X = M⁻¹ * C) ∧
      failProb (fun rand => ((trial rand).eval (fieldVecOracle M)).isSome) ≤ 1 / 2 ∧
      lasVegasExpectedCost trial (fieldVecOracle M) (fieldVecWeight L_vec) ≤
        2 * paramSolveTrialCost ω c m s L_vec) ∧
    (let alg := fun rand => compileBlockFromVec (rankBinarySearchBBM hmm hs 1 rand)
     failProb (fun rand => (alg rand).eval (fieldVecOracle M) = M.rank) ≤ ε ∧
     expectedCost alg (fieldVecOracle M) (fieldVecWeight L_vec) ≤
       rankSearchVecCost ω c m s L_vec 1) := by
  refine ⟨fun hM C => param_sparse_block_solve hmm hω hc hm hs hsm hF_solve M hM L_vec C, ?_⟩
  obtain ⟨hfp, hcost⟩ := rank_by_binary_search_field hmm hω hc hm hs hsm hε hF_rank M L_vec
  exact ⟨hfp, expectedCost_le _ (fieldVecOracle M) (fieldVecWeight L_vec) _ hcost⟩

end Papers.arxiv_2607_05800
