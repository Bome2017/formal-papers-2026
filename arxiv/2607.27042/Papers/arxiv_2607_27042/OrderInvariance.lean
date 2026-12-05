module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27042.Defs
public import Papers.arxiv_2607_27042.KroneckerLDL

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Order Invariance of One-Dimensional Adaptive Rounding (`thm:order`)

This module formalizes Section 3.1 (`eq:1d-feedback`) and Section 4.1 (`thm:order`) of
*GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042`).

## Main results

* `adaptiveRound1DByOrder_y_eq_feedback`, `alg1D_y_eq_feedback`: the implicit feedback identity
  `y = x + F E` (`eq:1d-feedback`).
* `isAdmissibleOrder_refl`: the forward sweep of Algorithm 1 (`alg:1d`) is admissible for every
  lower triangular feedback matrix `F`.
* `order_invariance`: **Theorem 1 (`thm:order`)** — for any unit lower triangular `F`,
  deterministic rounding operator `rnd : ℝ → ℤ`, and admissible visitation order `σ`, adaptive
  rounding produces the identical corrected values, local errors, and rounded vector as Algorithm 1.
* `antiDiagPerm`, `isAdmissibleOrder_antiDiagPerm`, `isAdmissibleOrder_of_antiDiag_mono`: every
  anti-diagonal sweep order is admissible for the Kronecker feedback `Uᵀ ⊗ L` (`main.tex:385–386`).
* `twoSided_eq_alg1D_of_antiDiag_recurrence`: characterization of the unique two-sided rounding
  trajectory by its anti-diagonal recurrence.
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix

/-! ### Loop Invariants and Implicit Feedback Representation (`eq:1d-feedback`) -/

section LoopInvariants

/-- The forward sweep (`Equiv.refl`) is an admissible visitation order whenever `F` is lower
triangular (`thm:order`, final sentence of proof). -/
theorem isAdmissibleOrder_refl {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsLowerTriangular) :
    IsAdmissibleOrder F (Equiv.refl (Fin d)) := by
  rw [isAdmissibleOrder_iff]
  intro k' k hdep
  obtain ⟨hne, hne'⟩ := (dependsOn_iff F k' k).1 hdep
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exact hlt
  · exact absurd rfl hne'
  · exact absurd (hF hgt) hne

/-- Fundamental loop invariant of `adaptiveRound1DPrefix` after `t ≤ d` steps under any visitation
order `σ`. -/
theorem adaptiveRound1DPrefix_invariant {d : ℕ} (x : Fin d → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) :
    ∀ t : ℕ, t ≤ d →
      let st := adaptiveRound1DPrefix x F rnd σ t
      (∀ k : Fin d, t ≤ (σ.symm k).val → st.e k = 0) ∧
      (∀ i : Fin d, st.y i = x i + ∑ k' : Fin d, F i k' * st.e k') ∧
      (∀ k : Fin d, (σ.symm k).val < t →
        st.z k = rnd (st.yAtRound k) ∧ st.e k = (st.z k : ℝ) - st.yAtRound k) ∧
      (∀ k : Fin d, (σ.symm k).val < t →
        st.yAtRound k =
          x k + ∑ k' : Fin d, if (σ.symm k').val < (σ.symm k).val then F k k' * st.e k' else 0) :=
  by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun _ _ ↦ by simp, fun i ↦ by simp, fun k hk ↦ absurd hk (Nat.not_lt_zero _),
      fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro htd
    have ht : t < d := Nat.lt_of_succ_le htd
    obtain ⟨he0, hy, hze, hyAt⟩ := ih (Nat.le_of_lt ht)
    set st := adaptiveRound1DPrefix x F rnd σ t
    set k₀ : Fin d := σ ⟨t, ht⟩
    have hk₀_symm : (σ.symm k₀).val = t := by simp [k₀]
    have hk₀_e0 : st.e k₀ = 0 := he0 k₀ (by omega)
    rw [adaptiveRound1DPrefix_succ x F rnd σ ht]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Unvisited coordinates still have zero error.
      intro k hk
      rw [adaptiveRound1DStep_e]
      have hne : k ≠ k₀ := by
        intro heq
        rw [heq, hk₀_symm] at hk
        omega
      rw [Function.update_of_ne hne]
      exact he0 k (Nat.le_of_succ_le hk)
    · -- Feedback representation `y = x + F *ᵥ e`.
      intro i
      rw [adaptiveRound1DStep_y, adaptiveRound1DStep_e, hy i]
      set ek₀ : ℝ := (rnd (st.y k₀) : ℝ) - st.y k₀
      have hsum :
          ∑ k' : Fin d, F i k' * Function.update st.e k₀ ek₀ k' =
            (∑ k' : Fin d, F i k' * st.e k') + F i k₀ * ek₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ (fun k' ↦ F i k' * st.e k') (Finset.mem_univ k₀),
          Function.update_self, hk₀_e0, mul_zero, zero_add, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hk').1]
      rw [hsum, add_assoc]
    · -- Visited coordinates satisfy `z = rnd yAtRound` and `e = z - yAtRound`.
      intro k hk
      rw [adaptiveRound1DStep_z, adaptiveRound1DStep_e, adaptiveRound1DStep_yAtRound]
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        rw [Function.update_self, Function.update_self, Function.update_self]
        exact ⟨rfl, rfl⟩
      · rw [Function.update_of_ne hkk₀, Function.update_of_ne hkk₀, Function.update_of_ne hkk₀]
        have hlt : (σ.symm k).val < t := by
          have hne_val : (σ.symm k).val ≠ t := by
            intro hval
            apply hkk₀
            have hsym : σ.symm k = ⟨t, ht⟩ := Fin.ext hval
            simpa [k₀] using congrArg σ hsym
          omega
        exact hze k hlt
    · -- Visited coordinates satisfy the strict-prefix sum formula for `yAtRound`.
      intro k hk
      rw [adaptiveRound1DStep_yAtRound, adaptiveRound1DStep_e]
      by_cases hkk₀ : k = k₀
      · subst hkk₀
        rw [Function.update_self, hy k₀]
        congr 1
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases hlt : (σ.symm k').val < (σ.symm k₀).val
        · have hne : k' ≠ k₀ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
          simp only [hlt, ↓reduceIte]
          rw [Function.update_of_ne hne]
        · simp only [hlt, ↓reduceIte]
          have hge : t ≤ (σ.symm k').val := by rw [hk₀_symm] at hlt; omega
          rw [he0 k' hge, mul_zero]
      · rw [Function.update_of_ne hkk₀]
        have hlt : (σ.symm k).val < t := by
          have hne_val : (σ.symm k).val ≠ t := by
            intro hval
            apply hkk₀
            have hsym : σ.symm k = ⟨t, ht⟩ := Fin.ext hval
            simpa [k₀] using congrArg σ hsym
          omega
        rw [hyAt k hlt]
        congr 1
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases hlt' : (σ.symm k').val < (σ.symm k).val
        · have hne : k' ≠ k₀ := by
            intro heq
            rw [heq, hk₀_symm] at hlt'
            omega
          simp only [hlt', ↓reduceIte]
          rw [Function.update_of_ne hne]
        · simp only [hlt', ↓reduceIte]

/-- Equation `eq:1d-feedback` (`main.tex:221`): after sweeping all coordinates under any order `σ`,
the corrected vector satisfies `y = x + F *ᵥ e`. -/
theorem adaptiveRound1DByOrder_y_eq_feedback {d : ℕ} (x : Fin d → ℝ)
    (F : Matrix (Fin d) (Fin d) ℝ) (rnd : ℝ → ℤ) (σ : Equiv.Perm (Fin d)) :
    (adaptiveRound1DByOrder x F rnd σ).y = x + F *ᵥ (adaptiveRound1DByOrder x F rnd σ).e := by
  have ⟨_, hy, _, _⟩ := adaptiveRound1DPrefix_invariant x F rnd σ d (le_refl d)
  rw [adaptiveRound1DPrefix_full] at hy
  funext i
  exact hy i

/-- Equation `eq:1d-feedback` for Algorithm 1 (`alg:1d`) when `F` is lower triangular. -/
theorem alg1D_y_eq_feedback {d : ℕ} (x : Fin d → ℝ) {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : F.IsLowerTriangular) (rnd : ℝ → ℤ) :
    (alg1D x F rnd).y = x + F *ᵥ (alg1D x F rnd).e := by
  rw [alg1D_eq_adaptiveRound1DByOrder_refl x hF rnd]
  exact adaptiveRound1DByOrder_y_eq_feedback x F rnd (Equiv.refl (Fin d))

/-- Under any lower triangular `F` and admissible order `σ`, the rounding-time corrected value at
coordinate `k` depends solely on the errors of coordinates `k' < k`. -/
theorem adaptiveRound1DByOrder_yAtRound_eq_sum_lt {d : ℕ} (x : Fin d → ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsLowerTriangular) (rnd : ℝ → ℤ)
    {σ : Equiv.Perm (Fin d)} (hσ : IsAdmissibleOrder F σ) (k : Fin d) :
    (adaptiveRound1DByOrder x F rnd σ).yAtRound k =
      x k + ∑ k' : Fin d, if k' < k then F k k' * (adaptiveRound1DByOrder x F rnd σ).e k' else 0 :=
  by
  have ⟨_, _, _, hyAt⟩ := adaptiveRound1DPrefix_invariant x F rnd σ d (le_refl d)
  rw [adaptiveRound1DPrefix_full] at hyAt
  rw [hyAt k (σ.symm k).isLt]
  congr 1
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  by_cases hlt : k' < k
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : F k k' = 0
    · simp [h0]
    · have hdep : DependsOn F k' k := (dependsOn_iff F k' k).2 ⟨h0, hlt.ne⟩
      have hord : (σ.symm k').val < (σ.symm k).val := (isAdmissibleOrder_iff F σ).1 hσ k' k hdep
      simp only [hord, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    rcases eq_or_lt_of_le (le_of_not_gt hlt) with rfl | hgt
    · simp
    · simp [hF hgt]

/-- At the end of any admissible sweep with unit lower triangular `F`, the final corrected vector
`y` equals the rounded integer vector `z`. -/
theorem adaptiveRound1DByOrder_y_eq_z {d : ℕ} (x : Fin d → ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : IsUnitLowerTriangular F) (rnd : ℝ → ℤ)
    {σ : Equiv.Perm (Fin d)} (hσ : IsAdmissibleOrder F σ) (k : Fin d) :
    (adaptiveRound1DByOrder x F rnd σ).y k = ((adaptiveRound1DByOrder x F rnd σ).z k : ℝ) := by
  have ⟨_, _, hze, _⟩ := adaptiveRound1DPrefix_invariant x F rnd σ d (le_refl d)
  rw [adaptiveRound1DPrefix_full] at hze
  have hy := congrFun (adaptiveRound1DByOrder_y_eq_feedback x F rnd σ) k
  have hyAt := adaptiveRound1DByOrder_yAtRound_eq_sum_lt x hF.isLowerTriangular rnd hσ k
  have hsplit :
      (F *ᵥ (adaptiveRound1DByOrder x F rnd σ).e) k =
        (∑ k' : Fin d, if k' < k then F k k' * (adaptiveRound1DByOrder x F rnd σ).e k' else 0) +
          F k k * (adaptiveRound1DByOrder x F rnd σ).e k := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ (fun k' ↦ if k' < k then
        F k k' * (adaptiveRound1DByOrder x F rnd σ).e k' else 0) (Finset.mem_univ k)]
    simp only [lt_irrefl, ↓reduceIte, zero_add, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
    by_cases hlt : k' < k
    · simp only [hlt, ↓reduceIte]
    · have hgt : k < k' := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      simp only [hlt, ↓reduceIte, hF.apply_of_lt hgt, zero_mul]
  rw [hy, Pi.add_apply, hsplit, ← add_assoc, ← hyAt, hF.apply_diag k, one_mul,
    (hze k (σ.symm k).isLt).2]
  ring

end LoopInvariants

/-! ### Theorem 1: Order Invariance (`thm:order`) -/

section OrderInvariance

/-- Uniqueness of the strict lower-triangular recurrence: any `(yAt, z, e)` satisfying the
1D adaptive rounding recurrence equals `(alg1D x F rnd)`. -/
theorem adaptiveRound1D_unique_of_recurrence {d : ℕ} (x : Fin d → ℝ)
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.IsLowerTriangular) (rnd : ℝ → ℤ)
    {yAt : Fin d → ℝ} {z : Fin d → ℤ} {e : Fin d → ℝ}
    (hyAt : ∀ k : Fin d, yAt k = x k + ∑ k' : Fin d, if k' < k then F k k' * e k' else 0)
    (hz : ∀ k : Fin d, z k = rnd (yAt k))
    (he : ∀ k : Fin d, e k = (z k : ℝ) - yAt k) :
    yAt = (alg1D x F rnd).yAtRound ∧ z = (alg1D x F rnd).z ∧ e = (alg1D x F rnd).e := by
  have hrefl := isAdmissibleOrder_refl hF
  have h1d := alg1D_eq_adaptiveRound1DByOrder_refl x hF rnd
  have ⟨_, _, hze0, _⟩ := adaptiveRound1DPrefix_invariant x F rnd (Equiv.refl (Fin d)) d (le_refl d)
  rw [adaptiveRound1DPrefix_full, ← h1d] at hze0
  have hmain : ∀ m : ℕ, ∀ hk : m < d,
      yAt ⟨m, hk⟩ = (alg1D x F rnd).yAtRound ⟨m, hk⟩ ∧
      z ⟨m, hk⟩ = (alg1D x F rnd).z ⟨m, hk⟩ ∧
      e ⟨m, hk⟩ = (alg1D x F rnd).e ⟨m, hk⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hk
      set k : Fin d := ⟨m, hk⟩
      have hy_eq : yAt k = (alg1D x F rnd).yAtRound k := by
        rw [hyAt k, h1d, adaptiveRound1DByOrder_yAtRound_eq_sum_lt x hF rnd hrefl k, ← h1d]
        congr 1
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases hlt : k' < k
        · simp only [hlt, ↓reduceIte, (ih k'.val hlt k'.isLt).2.2]
        · simp only [hlt, ↓reduceIte]
      have hz_eq : z k = (alg1D x F rnd).z k := by
        rw [hz k, hy_eq, (hze0 k k.isLt).1]
      have he_eq : e k = (alg1D x F rnd).e k := by
        rw [he k, hz_eq, hy_eq, (hze0 k k.isLt).2]
      exact ⟨hy_eq, hz_eq, he_eq⟩
  refine ⟨funext fun k ↦ (hmain k.val k.isLt).1,
          funext fun k ↦ (hmain k.val k.isLt).2.1,
          funext fun k ↦ (hmain k.val k.isLt).2.2⟩

/-- **Theorem 1 (Order invariance, `thm:order`, `main.tex:371–383`)**:
Fix `x ∈ ℝᵈ`, a unit lower triangular feedback matrix `F ∈ ℝᵈˣᵈ`, and a deterministic rounding
rule `rnd : ℝ → ℤ`. Adaptive rounding under every admissible visitation order `σ` produces the
exact same corrected values, local errors, rounded vector `z`, and final corrected vector `y` as
the forward sweep of Algorithm 1 (`alg:1d`). -/
theorem order_invariance {d : ℕ} (x : Fin d → ℝ) {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnitLowerTriangular F) (rnd : ℝ → ℤ) {σ : Equiv.Perm (Fin d)}
    (hσ : IsAdmissibleOrder F σ) :
    adaptiveRound1DByOrder x F rnd σ = alg1D x F rnd := by
  have ⟨_, _, hze, _⟩ := adaptiveRound1DPrefix_invariant x F rnd σ d (le_refl d)
  rw [adaptiveRound1DPrefix_full] at hze
  have huniq := adaptiveRound1D_unique_of_recurrence x hF.isLowerTriangular rnd
    (fun k ↦ adaptiveRound1DByOrder_yAtRound_eq_sum_lt x hF.isLowerTriangular rnd hσ k)
    (fun k ↦ (hze k (σ.symm k).isLt).1)
    (fun k ↦ (hze k (σ.symm k).isLt).2)
  ext k
  · rw [congrFun (adaptiveRound1DByOrder_y_eq_feedback x F rnd σ) k,
      congrFun (alg1D_y_eq_feedback x hF.isLowerTriangular rnd) k, huniq.2.2]
  · exact congrFun huniq.1 k
  · exact congrFun huniq.2.1 k
  · exact congrFun huniq.2.2 k

/-- Corollary of Theorem 1: any two admissible orders yield identical adaptive rounding states. -/
theorem order_invariance_pair {d : ℕ} (x : Fin d → ℝ) {F : Matrix (Fin d) (Fin d) ℝ}
    (hF : IsUnitLowerTriangular F) (rnd : ℝ → ℤ) {σ₁ σ₂ : Equiv.Perm (Fin d)}
    (hσ₁ : IsAdmissibleOrder F σ₁) (hσ₂ : IsAdmissibleOrder F σ₂) :
    adaptiveRound1DByOrder x F rnd σ₁ = adaptiveRound1DByOrder x F rnd σ₂ :=
  (order_invariance x hF rnd hσ₁).trans (order_invariance x hF rnd hσ₂).symm

end OrderInvariance

/-! ### Admissibility of Anti-Diagonal Sweeps for `Uᵀ ⊗ L` (`main.tex:385–386`) -/

section AntiDiagAdmissibility

/-- Under the Kronecker feedback `Uᵀ ⊗ L` with `L` lower triangular and `U` upper triangular,
a dependency `(i', j') ≺ (i, j)` forces `i' ≤ i`, `j' ≤ j`, and strictly earlier anti-diagonal
`i' + j' < i + j` (`main.tex:385–386`). -/
theorem dependsOn_kronColMajor {m n : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    {i' i : Fin m} {j' j : Fin n}
    (hdep : DependsOn (kronColMajor Uᵀ L) (finProdFinEquiv (j', i')) (finProdFinEquiv (j, i))) :
    i' ≤ i ∧ j' ≤ j ∧ i'.val + j'.val < i.val + j.val := by
  obtain ⟨hne, hneIdx⟩ := (dependsOn_iff _ _ _).1 hdep
  rw [kronColMajor_apply_finProdFinEquiv, transpose_apply] at hne
  have hU_ne : U j' j ≠ 0 := left_ne_zero_of_mul hne
  have hL_ne : L i i' ≠ 0 := right_ne_zero_of_mul hne
  have hi : i' ≤ i := by
    by_contra hlt
    exact hL_ne (hL (lt_of_not_ge hlt))
  have hj : j' ≤ j := by
    by_contra hlt
    exact hU_ne (hU (lt_of_not_ge hlt))
  have hpair_ne : (j', i') ≠ (j, i) := fun h ↦ hneIdx (by rw [h])
  have hsum_lt : i'.val + j'.val < i.val + j.val := by
    by_contra hge
    apply hpair_ne
    have h1 : i'.val ≤ i.val := hi
    have h2 : j'.val ≤ j.val := hj
    have hjeq : j' = j := Fin.ext (by omega)
    have hieq : i' = i := Fin.ext (by omega)
    rw [hjeq, hieq]
  exact ⟨hi, hj, hsum_lt⟩

/-- Any permutation of `Fin (n * m)` that visits strictly earlier anti-diagonals first is an
admissible visitation order for `kronColMajor Uᵀ L` (`main.tex:386`). -/
theorem isAdmissibleOrder_of_antiDiag_mono {m n : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    {σ : Equiv.Perm (Fin (n * m))}
    (hmono : ∀ (i' i : Fin m) (j' j : Fin n),
      i'.val + j'.val < i.val + j.val →
        σ.symm (finProdFinEquiv (j', i')) < σ.symm (finProdFinEquiv (j, i))) :
    IsAdmissibleOrder (kronColMajor Uᵀ L) σ := by
  rw [isAdmissibleOrder_iff]
  intro k' k hdep
  obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective k'
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  exact hmono i' i j' j (dependsOn_kronColMajor hL hU hdep).2.2

/-- Strict rank key `(i + j) * (n + 1) + j` ordering `Fin (n * m)` by anti-diagonal `i + j`
(breaking ties by column index `j`). -/
def antiDiagRank (m n : ℕ) (k : Fin (n * m)) : ℕ :=
  let p := finProdFinEquiv.symm k
  (p.2.val + p.1.val) * (n + 1) + p.1.val

/-- `antiDiagRank m n` is injective on `Fin (n * m)`. -/
theorem antiDiagRank_injective (m n : ℕ) : Function.Injective (antiDiagRank m n) := by
  intro k₁ k₂ heq
  obtain ⟨⟨j₁, i₁⟩, rfl⟩ := finProdFinEquiv.surjective k₁
  obtain ⟨⟨j₂, i₂⟩, rfl⟩ := finProdFinEquiv.surjective k₂
  simp only [antiDiagRank, Equiv.symm_apply_apply] at heq
  have hj₁ : j₁.val < n + 1 := Nat.lt_succ_of_lt j₁.isLt
  have hj₂ : j₂.val < n + 1 := Nat.lt_succ_of_lt j₂.isLt
  have hsum : i₁.val + j₁.val = i₂.val + j₂.val := by
    have hdiv := congrArg (· / (n + 1)) heq
    rw [Nat.mul_comm _ (n + 1), Nat.mul_comm _ (n + 1),
      Nat.mul_add_div (Nat.succ_pos n), Nat.mul_add_div (Nat.succ_pos n),
      Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂] at hdiv
    simpa using hdiv
  have hjeq : j₁.val = j₂.val := by
    rw [hsum] at heq
    omega
  have hieq : i₁.val = i₂.val := by omega
  congr 1
  exact Prod.ext (Fin.ext hjeq) (Fin.ext hieq)

/-- Canonical anti-diagonal permutation on `Fin (n * m)` sweeping anti-diagonals `s = 0, 1, ...`
in increasing order. -/
def antiDiagPerm (m n : ℕ) : Equiv.Perm (Fin (n * m)) :=
  Tuple.sort (antiDiagRank m n)

/-- `antiDiagPerm m n` visits every strictly earlier anti-diagonal strictly earlier. -/
theorem antiDiagPerm_mono {m n : ℕ} (i' i : Fin m) (j' j : Fin n)
    (hlt : i'.val + j'.val < i.val + j.val) :
    (antiDiagPerm m n).symm (finProdFinEquiv (j', i')) <
      (antiDiagPerm m n).symm (finProdFinEquiv (j, i)) := by
  have hrank :
      antiDiagRank m n (finProdFinEquiv (j', i')) < antiDiagRank m n (finProdFinEquiv (j, i)) := by
    simp only [antiDiagRank, Equiv.symm_apply_apply]
    have hj' : j'.val < n + 1 := Nat.lt_succ_of_lt j'.isLt
    have hstep : (i'.val + j'.val + 1) * (n + 1) ≤ (i.val + j.val) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hlt
    nlinarith
  by_contra hge
  have hle :
      (antiDiagPerm m n).symm (finProdFinEquiv (j, i)) ≤
        (antiDiagPerm m n).symm (finProdFinEquiv (j', i')) := le_of_not_gt hge
  have hmon := Tuple.monotone_sort (antiDiagRank m n) hle
  simp only [Function.comp_apply, antiDiagPerm, Equiv.apply_symm_apply] at hmon
  omega

/-- The canonical anti-diagonal permutation is admissible for `kronColMajor Uᵀ L`
(`main.tex:386`). -/
theorem isAdmissibleOrder_antiDiagPerm {m n : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular) :
    IsAdmissibleOrder (kronColMajor Uᵀ L) (antiDiagPerm m n) :=
  isAdmissibleOrder_of_antiDiag_mono hL hU fun _ _ _ _ h ↦ antiDiagPerm_mono _ _ _ _ h

/-- Anti-diagonal recurrence characterization of the two-sided rounding trajectory:
any matrix triple `(YAt, Z, E)` satisfying the anti-diagonal recurrence matches the column-major
1D adaptive rounding of `colMajorVec X` under `kronColMajor Uᵀ L`. -/
theorem twoSided_eq_alg1D_of_antiDiag_recurrence {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ)
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) (rnd : ℝ → ℤ)
    {YAt : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin m) (Fin n) ℤ} {E : Matrix (Fin m) (Fin n) ℝ}
    (hYAt : ∀ i j, YAt i j = X i j +
      ∑ a : Fin m × Fin n,
        if a.1.val + a.2.val < i.val + j.val then L i a.1 * E a.1 a.2 * U a.2 j else 0)
    (hZ : ∀ i j, Z i j = rnd (YAt i j))
    (hE : ∀ i j, E i j = (Z i j : ℝ) - YAt i j) :
    colMajorVec YAt = (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).yAtRound ∧
    colMajorVec Z = (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).z ∧
    colMajorVec E = (alg1D (colMajorVec X) (kronColMajor Uᵀ L) rnd).e := by
  have hF : IsUnitLowerTriangular (kronColMajor Uᵀ L) := kronColMajor_isUnitLowerTriangular hL hU
  refine adaptiveRound1D_unique_of_recurrence (colMajorVec X) hF.isLowerTriangular rnd
    ?_ (fun k ↦ ?_) (fun k ↦ ?_)
  · intro k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [colMajorVec_finProdFinEquiv, colMajorVec_finProdFinEquiv, hYAt i j,
      ← Equiv.sum_comp finProdFinEquiv]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [kronColMajor_apply_finProdFinEquiv, transpose_apply, colMajorVec_finProdFinEquiv]
    by_cases h0 : L i i' * U j' j = 0
    · have h0' : U j' j * L i i' = 0 := by rw [mul_comm]; exact h0
      have h0'' : L i i' * E i' j' * U j' j = 0 := by
        calc L i i' * E i' j' * U j' j = (L i i' * U j' j) * E i' j' := by ring
          _ = 0 := by rw [h0, zero_mul]
      simp [h0', h0'']
    · have hLne : L i i' ≠ 0 := left_ne_zero_of_mul h0
      have hUne : U j' j ≠ 0 := right_ne_zero_of_mul h0
      have hi : i' ≤ i := by
        by_contra hlt; exact hLne (hL.apply_of_lt (lt_of_not_ge hlt))
      have hj : j' ≤ j := by
        by_contra hlt; exact hUne (hU.isUpperTriangular (lt_of_not_ge hlt))
      have hiff :
          i'.val + j'.val < i.val + j.val ↔
            finProdFinEquiv (j', i') < finProdFinEquiv (j, i) := by
        rw [finProdFinEquiv_lt_iff]
        dsimp only
        constructor
        · intro hlt
          by_cases hjeq : j' = j
          · exact Or.inr ⟨hjeq, by rw [hjeq] at hlt; exact Fin.lt_def.2 (by omega)⟩
          · exact Or.inl (lt_of_le_of_ne hj hjeq)
        · rintro (hjl | ⟨rfl, hil⟩)
          · have h1 : j'.val < j.val := hjl
            have h2 : i'.val ≤ i.val := hi
            omega
          · have h1 : i'.val < i.val := hil
            omega
      by_cases hlt : i'.val + j'.val < i.val + j.val
      · have hlt' := hiff.1 hlt
        simp only [hlt, hlt', ↓reduceIte]
        ring
      · have hlt' : ¬ finProdFinEquiv (j', i') < finProdFinEquiv (j, i) := mt hiff.2 hlt
        simp only [hlt, hlt', ↓reduceIte]
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [hZ i j]
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [hE i j]

end AntiDiagAdmissibility

end Papers.arxiv_2607_27042
