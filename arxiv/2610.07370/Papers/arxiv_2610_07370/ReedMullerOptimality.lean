module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07370.CodeDefs
public import Papers.arxiv_2610_07370.GeneralFormula
public import Papers.arxiv_2610_07370.SimplexOptimality
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic

import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Optimality of First-Order $q$-ary Reed--Muller Codes for Coverage Depth

Formalizes Section 3's closed-form expectation formula for first-order $q$-ary Reed--Muller codes
and Section 5's quotient-reduction proof of optimality (`thm:reed_muller_optimality`):

* Canonical first-order Reed--Muller generator matrix `rmGeneratorMatrix` with columns $(1, v)$
  for $v \in F^m$, its rank, row linear independence, and equality with
  `TauCeti.reedMullerCode F 1 m` (`rmGeneratorMatrix_generatedBy`).
* Subspace column-count and mass dichotomy for `rmGeneratorMatrix F m` relative to the hyperplane
  $\{w : w_0 = 0\}$ (`subspaceColCount_rmGeneratorMatrix_of_le`,
  `subspaceColCount_rmGeneratorMatrix_of_not_le`, `subspaceMass_rmGeneratorMatrix`) and the
  resulting Section 3 formula via `FlagChain` (`codeCoverageDepth_reedMullerCode_one`).
* Quotient-reduction lower bound step (`reedMuller_lower_bound_step`), sharp zero-column bound
  (`reedMuller_lower_bound_sharp`), and general lower bound (`reedMuller_lower_bound`).
* Quotient equality argument for `rmGeneratorMatrix F m` via
  `coverageDepth_eq_simplex_of_line_subspaceMass_eq` on the quotient by a column line
  (`subspaceDepth_rmGeneratorMatrix_col`, `matrixCoverageDepth_rmGeneratorMatrix_via_quotient`).
* Matrix optimality (`matrixCoverageDepth_rmGeneratorMatrix_le`,
  `matrixCoverageDepth_reedMuller_le`) and optimal coverage depth (`optCoverageDepth_reedMuller`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal
open Finset Matrix TauCeti

section ReedMullerGeneratorMatrix

/-- Canonical generator matrix of the first-order $q$-ary Reed--Muller code in $m$ variables,
whose columns are $(1, v)$ for $v \in F^m$. -/
def rmGeneratorMatrix (F : Type*) [Field F] (m : ℕ) : Matrix (Fin (m + 1)) (Fin m → F) F :=
  Matrix.of fun i v ↦ Fin.cases (fun _ ↦ (1 : F)) (fun j v ↦ v j) i v

/-- Definitional unfolding of `rmGeneratorMatrix`. -/
theorem rmGeneratorMatrix_def (F : Type*) [Field F] (m : ℕ) :
    rmGeneratorMatrix F m =
      Matrix.of fun i v ↦ Fin.cases (fun _ ↦ (1 : F)) (fun j v ↦ v j) i v := by
  unfold rmGeneratorMatrix; rfl

/-- The `0`-th row of `rmGeneratorMatrix F m` is all `1`s. -/
@[simp]
theorem rmGeneratorMatrix_apply_zero (F : Type*) [Field F] (m : ℕ) (v : Fin m → F) :
    rmGeneratorMatrix F m 0 v = 1 := by
  simp [rmGeneratorMatrix_def]

/-- Row `j.succ` of `rmGeneratorMatrix F m` evaluates coordinate `j` of `v`. -/
@[simp]
theorem rmGeneratorMatrix_apply_succ (F : Type*) [Field F] (m : ℕ) (j : Fin m)
    (v : Fin m → F) :
    rmGeneratorMatrix F m j.succ v = v j := by
  simp [rmGeneratorMatrix_def]

/-- Column `v` of `rmGeneratorMatrix F m` is `Fin.cons 1 v`. -/
@[simp]
theorem rmGeneratorMatrix_col (F : Type*) [Field F] (m : ℕ) (v : Fin m → F) :
    (rmGeneratorMatrix F m).col v = Fin.cons (1 : F) v := by
  ext i; cases i using Fin.cases <;> simp

/-- Columns of `rmGeneratorMatrix F m` are pairwise distinct. -/
theorem rmGeneratorMatrix_col_injective (F : Type*) [Field F] (m : ℕ) :
    Function.Injective (rmGeneratorMatrix F m).col := by
  intro v w hvw; ext j; simpa using congrFun hvw j.succ

/-- Every column of `rmGeneratorMatrix F m` is nonzero. -/
theorem rmGeneratorMatrix_col_ne_zero (F : Type*) [Field F] (m : ℕ) (v : Fin m → F) :
    (rmGeneratorMatrix F m).col v ≠ 0 := by
  intro h0; have h := congrFun h0 0; simp at h

/-- `rmGeneratorMatrix F m` has no zero columns. -/
@[simp]
theorem zeroColCount_rmGeneratorMatrix (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    zeroColCount (rmGeneratorMatrix F m) = 0 := by
  classical
  rw [zeroColCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ ↦ rmGeneratorMatrix_col_ne_zero F m v

/-- The rows of `rmGeneratorMatrix F m` are linearly independent over `F`. -/
theorem linearIndependent_rmGeneratorMatrix_row (F : Type*) [Field F] (m : ℕ) :
    LinearIndependent F (rmGeneratorMatrix F m).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 := congrFun hc 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
    Matrix.row_apply, rmGeneratorMatrix_apply_zero, mul_one, rmGeneratorMatrix_apply_succ,
    mul_zero, Finset.sum_const_zero, add_zero] at hc0
  cases i using Fin.cases with
  | zero => exact hc0
  | succ k =>
    have hck := congrFun hc (Pi.single k (1 : F))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_succ,
      Matrix.row_apply, rmGeneratorMatrix_apply_zero, mul_one, rmGeneratorMatrix_apply_succ,
      hc0, zero_add] at hck
    simpa [Pi.single_apply] using hck

/-- `rmGeneratorMatrix F m` has full row rank `m + 1`. -/
@[simp]
theorem rmGeneratorMatrix_rank (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (rmGeneratorMatrix F m).rank = m + 1 := by
  simpa [Fintype.card_fin] using (linearIndependent_rmGeneratorMatrix_row F m).rank_matrix

/-- The row space of `rmGeneratorMatrix F m` equals the first-order Reed--Muller code
`TauCeti.reedMullerCode F 1 m`. -/
theorem rmGeneratorMatrix_generatedBy (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (rmGeneratorMatrix F m).generatedBy = TauCeti.reedMullerCode F 1 m := by
  rw [Matrix.generatedBy_eq_span_rows, TauCeti.reedMullerCode_def]
  congr 1
  have hrow0 : (rmGeneratorMatrix F m).row 0 = TauCeti.monomialFun F 0 := by ext v; simp
  have hrow_succ (j : Fin m) :
      (rmGeneratorMatrix F m).row j.succ = TauCeti.monomialFun F (Pi.single j 1) := by
    ext v
    rw [Matrix.row_apply, rmGeneratorMatrix_apply_succ, TauCeti.monomialFun_apply,
      Finset.prod_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ by simp at h)]
    simp
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  ext g
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero =>
      exact ⟨0, ⟨fun _ ↦ by simp only [Pi.zero_apply]; exact Fintype.card_pos, by simp⟩,
        hrow0.symm⟩
    | succ j =>
      refine ⟨Pi.single j 1, ⟨fun k ↦ ?_, ?_⟩, (hrow_succ j).symm⟩
      · by_cases hkj : k = j <;> simp [hkj] <;> omega
      · rw [← Nat.cast_sum, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
          (fun h ↦ by simp at h)]
        simp
  · rintro ⟨e, ⟨_, hsum⟩, rfl⟩
    have hsumN : ∑ j : Fin m, e j ≤ 1 := by rw [← Nat.cast_sum] at hsum; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsumN with hz | h1
    · have he0 : e = 0 := by
        ext j
        have hj : e j ≤ ∑ k : Fin m, e k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        rw [hz] at hj
        exact Nat.eq_zero_of_le_zero hj
      exact he0 ▸ ⟨0, hrow0⟩
    · obtain ⟨j, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, e j ≠ 0)
      have hj_le : e j ≤ ∑ k : Fin m, e k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have he_single : e = Pi.single j 1 := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp; omega
        · have hpair : e j + e k ≤ ∑ i : Fin m, e i := by
            rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ j)]
            exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)) _
          simp [hkj]; omega
      exact he_single ▸ ⟨j.succ, hrow_succ j⟩

/-- The first-order $q$-ary Reed--Muller code in `m` variables has dimension `m + 1`. -/
theorem finrank_reedMullerCode_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Module.finrank F (TauCeti.reedMullerCode F 1 m) = m + 1 := by
  rw [← rmGeneratorMatrix_generatedBy, Matrix.finrank_generatedBy, rmGeneratorMatrix_rank]

/-- For `1 ≤ m`, the dimension `m + 1` does not exceed the blocklength `|F| ^ m`. -/
theorem add_one_le_card_pow (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    m + 1 ≤ Fintype.card F ^ m := by
  have h2 : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  exact (h2 m hm).trans (Nat.pow_le_pow_left Fintype.one_lt_card m)

/-- Coverage depth of `TauCeti.reedMullerCode F 1 m` equals that of `rmGeneratorMatrix F m`. -/
theorem codeCoverageDepth_reedMullerCode_eq_matrixCoverageDepth (F : Type*) [Field F] [Fintype F]
    (m : ℕ) :
    codeCoverageDepth (TauCeti.reedMullerCode F 1 m) =
      matrixCoverageDepth (rmGeneratorMatrix F m) :=
  codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy
    (rmGeneratorMatrix_generatedBy F m).symm (by simp [Fintype.card_fin])

end ReedMullerGeneratorMatrix

section ReedMullerFormula

/-- Any subspace `V` contained in the hyperplane `{w | w 0 = 0}` contains zero columns of
`rmGeneratorMatrix F m`. -/
theorem subspaceColCount_rmGeneratorMatrix_of_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {V : Submodule F (Fin (m + 1) → F)}
    (hV : V ≤ LinearMap.ker (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F)) :
    subspaceColCount (rmGeneratorMatrix F m) V = 0 := by
  classical
  rw [subspaceColCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro v _ ⟨hv, _⟩
  have hv0 := hV hv
  rw [LinearMap.mem_ker, LinearMap.proj_apply, rmGeneratorMatrix_col, Fin.cons_zero] at hv0
  exact one_ne_zero hv0

/-- Any subspace `V` not contained in `{w | w 0 = 0}` contains `|F| ^ (finrank V - 1)` columns of
`rmGeneratorMatrix F m`. -/
theorem subspaceColCount_rmGeneratorMatrix_of_not_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {V : Submodule F (Fin (m + 1) → F)}
    (hV : ¬ V ≤ LinearMap.ker
      (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F)) :
    subspaceColCount (rmGeneratorMatrix F m) V = Fintype.card F ^ (Module.finrank F V - 1) := by
  classical
  let π₀ : (Fin (m + 1) → F) →ₗ[F] F := LinearMap.proj 0
  let H : Submodule F (Fin (m + 1) → F) := LinearMap.ker π₀
  obtain ⟨u, huV, huH⟩ := IsConcreteLE.not_le_iff_exists.mp hV
  have hu0 : u 0 ≠ 0 := by simpa [H, π₀] using huH
  let v' : Fin (m + 1) → F := (u 0)⁻¹ • u
  have hv'V : v' ∈ V := V.smul_mem _ huV
  have hv'0 : v' 0 = 1 := by simp [v', inv_mul_cancel₀ hu0]
  let f : V →ₗ[F] F := π₀.domRestrict V
  have hrange : LinearMap.range f = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ ⟨c • ⟨v', hv'V⟩, by simp [f, π₀, hv'0]⟩
  have hkerEquiv : LinearMap.ker f ≃ₗ[F] ↥(V ⊓ H) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim_rn := f.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, hkerEquiv.finrank_eq] at hdim_rn
  have hdim_VH : Module.finrank F ↥(V ⊓ H) = Module.finrank F V - 1 := by omega
  let eBij : {v : Fin m → F // (rmGeneratorMatrix F m).col v ∈ V ∧
      (rmGeneratorMatrix F m).col v ≠ 0} ≃ ↥(V ⊓ H) :=
    { toFun := fun ⟨v, hvV, _⟩ ↦ ⟨(rmGeneratorMatrix F m).col v - v', sub_mem hvV hv'V, by
        simp [H, π₀, hv'0]⟩
      invFun := fun w ↦ ⟨fun j ↦ (v' + w.1) j.succ, by
        have hw0 : w.1 0 = 0 := w.2.2
        have hcol : (rmGeneratorMatrix F m).col (fun j ↦ (v' + w.1) j.succ) = v' + w.1 := by
          ext i; cases i using Fin.cases <;> simp [hv'0, hw0]
        exact hcol ▸ add_mem hv'V w.2.1, rmGeneratorMatrix_col_ne_zero F m _⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (by ext j; simp)
      right_inv := fun ⟨w, _, hwH⟩ ↦ Subtype.ext (by
        have hw0 : w 0 = 0 := hwH
        ext i; cases i using Fin.cases <;> simp [hv'0, hw0]) }
  rw [subspaceColCount_def, Nat.card_congr eBij, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := ↥(V ⊓ H)), hdim_VH]

/-- Subspace mass under `colProbDist (rmGeneratorMatrix F m)` vanishes on `V ≤ {w | w 0 = 0}`. -/
theorem subspaceMass_rmGeneratorMatrix_of_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {V : Submodule F (Fin (m + 1) → F)}
    (hV : V ≤ LinearMap.ker (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F)) :
    subspaceMass F (colProbDist (rmGeneratorMatrix F m)) V = 0 := by
  rw [subspaceMass_colProbDist, zeroColCount_rmGeneratorMatrix,
    subspaceColCount_rmGeneratorMatrix_of_le hV, Nat.cast_zero, zero_add, zero_div]

/-- Subspace mass under `colProbDist (rmGeneratorMatrix F m)` outside `{w | w 0 = 0}`. -/
theorem subspaceMass_rmGeneratorMatrix_of_not_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {V : Submodule F (Fin (m + 1) → F)}
    (hV : ¬ V ≤ LinearMap.ker
      (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F)) :
    subspaceMass F (colProbDist (rmGeneratorMatrix F m)) V =
      (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) / (Fintype.card F : ℝ) ^ m := by
  rw [subspaceMass_colProbDist, zeroColCount_rmGeneratorMatrix,
    subspaceColCount_rmGeneratorMatrix_of_not_le hV, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_zero, add_zero, Nat.cast_pow, Nat.cast_pow]

/-- Subspace mass under `colProbDist (rmGeneratorMatrix F m)` is `0` when `V ≤ {w | w 0 = 0}`,
and `|F| ^ (finrank V - 1) / |F| ^ m` otherwise. -/
theorem subspaceMass_rmGeneratorMatrix {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (V : Submodule F (Fin (m + 1) → F))
    [Decidable (V ≤ LinearMap.ker
      (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F))] :
    subspaceMass F (colProbDist (rmGeneratorMatrix F m)) V =
      if V ≤ LinearMap.ker (LinearMap.proj (0 : Fin (m + 1)) : (Fin (m + 1) → F) →ₗ[F] F) then
        0
      else (Fintype.card F : ℝ) ^ (Module.finrank F V - 1) / (Fintype.card F : ℝ) ^ m := by
  split_ifs with hV
  · exact subspaceMass_rmGeneratorMatrix_of_le hV
  · exact subspaceMass_rmGeneratorMatrix_of_not_le hV

private lemma one_add_sum_inv_one_sub_rm {q : ℕ} (hq : 1 < q) (m : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 m, (1 - (q : ℝ) ^ (j - 1) / (q : ℝ) ^ m)⁻¹ =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((q : ℝ) ^ j - 1) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      (1 - (q : ℝ) ^ (j - 1) / (q : ℝ) ^ m)⁻¹ = 1 + 1 / ((q : ℝ) ^ (m + 1 - j) - 1) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    set k := m + 1 - j
    have hm_eq : m = (j - 1) + k := by omega
    have hmul : (q : ℝ) ^ m = (q : ℝ) ^ (j - 1) * (q : ℝ) ^ k := by
      conv_lhs => rw [hm_eq, pow_add]
    have hpowm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by linarith) _
    have hsub1 : (q : ℝ) ^ k - 1 ≠ 0 := by
      have := one_lt_pow₀ hqR (by omega : k ≠ 0); linarith
    have hsub_m : (q : ℝ) ^ m - (q : ℝ) ^ (j - 1) ≠ 0 := by
      have := pow_lt_pow_right₀ hqR (by omega : j - 1 < m); linarith
    field_simp [hpowm_pos.ne', hsub1, hsub_m]
    rw [hmul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show m + 1 - 1 = m from by omega, nsmul_eq_mul, mul_one]
  have hbij : ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((q : ℝ) ^ (m + 1 - j) - 1) =
      ∑ j ∈ Finset.Icc 1 m, 1 / ((q : ℝ) ^ j - 1) :=
    Finset.sum_bij (fun j _ ↦ m + 1 - j)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
        by have := (Finset.mem_Icc.mp hj).1; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_Icc.mp hj₁).2; have := (Finset.mem_Icc.mp hj₂).2; omega)
      (fun j hj ↦ ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
        by have := (Finset.mem_Icc.mp hj).1; omega⟩,
        by have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega⟩)
      fun _ _ ↦ rfl
  rw [hbij]; ring

/-- Coverage depth of `rmGeneratorMatrix F m` via `GeneralFormula` (`thm:general_formula`). -/
theorem matrixCoverageDepth_rmGeneratorMatrix (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    matrixCoverageDepth (rmGeneratorMatrix F m) =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) := by
  let P := colProbDist (rmGeneratorMatrix F m)
  let H : Submodule F (Fin (m + 1) → F) := LinearMap.ker (LinearMap.proj (0 : Fin (m + 1)))
  have hP : SpanningSupport F P :=
    spanningSupport_colProbDist_of_linearIndependent (linearIndependent_rmGeneratorMatrix_row F m)
  rw [matrixCoverageDepth_def, coverageDepth_eq_sum_flagChain hP]
  have hchain : ∀ S : FlagChain F (Fin (m + 1) → F), flagChainProb F P S ≠ 0 →
      (∑ j : Fin (Module.finrank F (Fin (m + 1) → F)),
        (1 - subspaceMass F P (S j.castSucc))⁻¹) =
      1 + ∑ j ∈ Finset.Icc 1 m,
        (1 - (Fintype.card F : ℝ) ^ (j - 1) / (Fintype.card F : ℝ) ^ m)⁻¹ := by
    intro S hS
    have hnotH :
        ∀ j : Fin (Module.finrank F (Fin (m + 1) → F)), 1 ≤ j.1 → ¬ S j.castSucc ≤ H := by
      intro j hj hle
      have hdim0 : 0 < Module.finrank F (Fin (m + 1) → F) := by rw [Module.finrank_fin_fun]; omega
      let i0 : Fin (Module.finrank F (Fin (m + 1) → F)) := ⟨0, hdim0⟩
      rw [flagChainProb_def] at hS
      have hfac := Finset.prod_ne_zero_iff.mp hS i0 (Finset.mem_univ i0)
      have hnum : subspaceMass F P (S i0.succ) - subspaceMass F P (S i0.castSucc) ≠ 0 :=
        fun hz ↦ hfac (by simp [hz])
      have hm_bot : subspaceMass F P (S i0.castSucc) = 0 := by
        rw [show S i0.castSucc = ⊥ from S.zero_apply]
        exact subspaceMass_rmGeneratorMatrix_of_le bot_le
      have hS1_not : ¬ S i0.succ ≤ H := fun h1 ↦ by
        rw [hm_bot, sub_zero] at hnum; exact hnum (subspaceMass_rmGeneratorMatrix_of_le h1)
      exact hS1_not ((S.mono (Fin.le_def.mpr (by simpa [i0] using hj))).trans hle)
    have hcast : ∀ j : Fin (Module.finrank F (Fin (m + 1) → F)),
        (1 - subspaceMass F P (S j.castSucc))⁻¹ = if j.1 = 0 then 1
          else (1 - (Fintype.card F : ℝ) ^ (j.1 - 1) / (Fintype.card F : ℝ) ^ m)⁻¹ := by
      intro j; by_cases hj0 : j.1 = 0
      · have hj_eq : j.castSucc = 0 := Fin.ext hj0
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj0 h, hj_eq, S.zero_apply,
          subspaceMass_rmGeneratorMatrix_of_le bot_le, sub_zero, inv_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
          subspaceMass_rmGeneratorMatrix_of_not_le (hnotH j (Nat.one_le_iff_ne_zero.mpr hj0)),
          finrank_flagChain S j.castSucc, Fin.val_castSucc]
    simp_rw [hcast]
    have hfin : ∑ j : Fin (Module.finrank F (Fin (m + 1) → F)),
        (if j.1 = 0 then (1 : ℝ)
          else (1 - (Fintype.card F : ℝ) ^ (j.1 - 1) / (Fintype.card F : ℝ) ^ m)⁻¹) =
        ∑ j ∈ Finset.range (m + 1), (if j = 0 then (1 : ℝ)
          else (1 - (Fintype.card F : ℝ) ^ (j - 1) / (Fintype.card F : ℝ) ^ m)⁻¹) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Fintype.sum_equiv (finCongr (Module.finrank_fin_fun F)) _ _ fun j ↦ by simp
    rw [hfin, Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; omega),
        by rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; omega⟩) fun _ _ ↦ rfl
  have hsum_eq : ∑ S : FlagChain F (Fin (m + 1) → F), flagChainProb F P S *
      ∑ j : Fin (Module.finrank F (Fin (m + 1) → F)),
        (1 - subspaceMass F P (S j.castSucc))⁻¹ =
      ∑ S : FlagChain F (Fin (m + 1) → F), flagChainProb F P S * (1 + ∑ j ∈ Finset.Icc 1 m,
        (1 - (Fintype.card F : ℝ) ^ (j - 1) / (Fintype.card F : ℝ) ^ m)⁻¹) :=
    Finset.sum_congr rfl fun S _ ↦ by
      by_cases hS : flagChainProb F P S = 0 <;> [simp [hS]; rw [hchain S hS]]
  rw [hsum_eq, ← Finset.sum_mul, sum_flagChainProb_eq_one hP, one_mul,
    one_add_sum_inv_one_sub_rm Fintype.one_lt_card m]

/-- Section 3 Corollary (`codeCoverageDepth` of first-order $q$-ary Reed--Muller code):
$\mathbb{E}[\mathcal{R}_q(1, m)] = m + 1 + \sum_{j = 1}^{m} \frac{1}{q^j - 1}$. -/
theorem codeCoverageDepth_reedMullerCode_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    codeCoverageDepth (TauCeti.reedMullerCode F 1 m) =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) := by
  rw [codeCoverageDepth_reedMullerCode_eq_matrixCoverageDepth,
    matrixCoverageDepth_rmGeneratorMatrix]

end ReedMullerFormula

section ReedMullerOptimality

private lemma simplex_sum_nonneg (q m : ℕ) (hq : 1 < q) :
    0 ≤ ∑ l ∈ Finset.range m, (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l)) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  exact Finset.sum_nonneg fun l hl ↦ div_nonneg
    (by have := one_le_pow₀ hqR.le (n := m); linarith)
    (by have := pow_lt_pow_right₀ hqR (Finset.mem_range.mp hl); linarith)

/-- Algebraic identity equating the quotient-reduced simplex formula to the Reed--Muller sum:
$1 + \frac{q^m}{q^m - 1} \sum_{\ell = 0}^{m - 1} \frac{q^m - 1}{q^m - q^\ell}
  = m + 1 + \sum_{j = 1}^{m} \frac{1}{q^j - 1}$. -/
theorem reedMuller_simplex_formula_eq {q : ℕ} (hq : 1 < q) (m : ℕ) :
    1 + ((q : ℝ) ^ m / ((q : ℝ) ^ m - 1)) *
        (∑ l ∈ Finset.range m, (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l))) =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((q : ℝ) ^ j - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hqm_sub : (q : ℝ) ^ m - 1 ≠ 0 := by have := one_lt_pow₀ hqR hm0; linarith
  rw [Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range m,
      ((q : ℝ) ^ m / ((q : ℝ) ^ m - 1)) * (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l)) =
        1 + 1 / ((q : ℝ) ^ (m - l) - 1) := fun l hl ↦ by
    have hlm : l < m := Finset.mem_range.mp hl
    have hmul : (q : ℝ) ^ m = (q : ℝ) ^ l * (q : ℝ) ^ (m - l) := by
      conv_lhs => rw [← Nat.add_sub_of_le hlm.le, pow_add]
    have hsub_ml : (q : ℝ) ^ (m - l) - 1 ≠ 0 := by
      have := one_lt_pow₀ hqR (by omega : m - l ≠ 0); linarith
    have hsub_m : (q : ℝ) ^ m - (q : ℝ) ^ l ≠ 0 := by
      have := pow_lt_pow_right₀ hqR hlm; linarith
    field_simp [hqm_sub, hsub_ml, hsub_m]
    rw [hmul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  have hbij : ∑ l ∈ Finset.range m, (1 : ℝ) / ((q : ℝ) ^ (m - l) - 1) =
      ∑ j ∈ Finset.Icc 1 m, 1 / ((q : ℝ) ^ j - 1) :=
    Finset.sum_bij (fun l _ ↦ m - l)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hl; omega, by omega⟩)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        have := Finset.mem_range.mp hl₁; have := Finset.mem_range.mp hl₂; omega)
      (fun j hj ↦ ⟨m - j, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).1; omega),
        by have := (Finset.mem_Icc.mp hj).2; omega⟩) fun _ _ ↦ rfl
  rw [hbij]; ring

private lemma zeroColCount_add_one_lt_card_of_rank {F ι : Type*} [Field F] [Fintype ι]
    {m : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1) :
    zeroColCount A + 1 < Fintype.card ι := by
  classical
  by_contra! hle
  have hcard_nz : Fintype.card {j : ι // A.col j ≠ 0} ≤ 1 := by
    have hsplit : Fintype.card {j : ι // A.col j ≠ 0} + zeroColCount A = Fintype.card ι := by
      rw [zeroColCount_def, Nat.card_eq_fintype_card, ← Fintype.card_sum]
      exact Fintype.card_congr
        ((Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ not_not.symm)).trans
          (Equiv.sumCompl fun j : ι ↦ A.col j ≠ 0))
    omega
  have hsub : Subsingleton {j : ι // A.col j ≠ 0} :=
    Fintype.card_le_one_iff_subsingleton.mp hcard_nz
  have hrank_le : A.rank ≤ 1 := by
    rw [A.rank_eq_finrank_span_cols]
    by_cases hne : ∃ j₀ : ι, A.col j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hne
      have hle_span : Submodule.span F (Set.range A.col) ≤ F ∙ A.col j₀ := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
        by_cases hj : A.col j = 0
        · rw [hj]; exact Submodule.zero_mem _
        · have hj_eq : j = j₀ := congrArg Subtype.val
            (Subsingleton.elim (⟨j, hj⟩ : {j : ι // A.col j ≠ 0}) ⟨j₀, hj₀⟩)
          exact hj_eq ▸ Submodule.mem_span_singleton_self _
      exact (Submodule.finrank_mono hle_span).trans_eq (finrank_span_singleton hj₀)
    · push Not at hne
      have h0 : Submodule.span F (Set.range A.col) = ⊥ :=
        Submodule.span_eq_bot.mpr (by rintro _ ⟨j, rfl⟩; exact hne j)
      rw [h0, finrank_bot]; exact Nat.zero_le 1
  omega

/-- Quotient-reduction lower bound step (`thm:reed_muller_optimality`, lines 733--761):
given a first nonzero drawn column `x`, the residual depth from `F ∙ x` is at least
`(n / (n - d_x)) * E[S_m]`, where `d_x = subspaceColCount A (F ∙ x) + zeroColCount A` satisfies
`zeroColCount A + 1 ≤ d_x < n`. -/
theorem reedMuller_lower_bound_step {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card ι = Fintype.card F ^ m)
    {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1)
    {x : Fin (m + 1) → F} (hx0 : x ≠ 0) (hxsupp : x ∈ (colProbDist A).support) :
    1 ≤ subspaceColCount A (F ∙ x) ∧
      subspaceColCount A (F ∙ x) + zeroColCount A < Fintype.card F ^ m ∧
      ((Fintype.card F ^ m : ℝ) /
          ((Fintype.card F ^ m - (subspaceColCount A (F ∙ x) + zeroColCount A) : ℕ) : ℝ)) *
        (∑ l ∈ Finset.range m,
          (((Fintype.card F : ℝ) ^ m - 1) /
            ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ l))) ≤
        subspaceDepth F (colProbDist A) (F ∙ x) := by
  classical
  let P := colProbDist A
  let W : Submodule F (Fin (m + 1) → F) := F ∙ x
  let q := Fintype.card F
  have hP : SpanningSupport F P :=
    (spanningSupport_colProbDist_iff A).mpr (by simpa [Fintype.card_fin] using hrank)
  have hWdim : Module.finrank F W = 1 := finrank_span_singleton hx0
  have hWtop : W ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hWdim; omega
  have hWlt : subspaceMass F P W < 1 :=
    (spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hWtop
  have hm_pos : 1 ≤ subspaceColCount A W := by
    rw [support_colProbDist] at hxsupp
    obtain ⟨j, hj⟩ := hxsupp
    rw [subspaceColCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, hj ▸ Submodule.mem_span_singleton_self _, hj.symm ▸ hx0⟩⟩
  have hmass_W : subspaceMass F P W =
      ((subspaceColCount A W + zeroColCount A : ℕ) : ℝ) / (q ^ m : ℝ) := by
    rw [subspaceMass_colProbDist, hcard, Nat.cast_pow, Nat.cast_add]
  have hqn_pos : (0 : ℝ) < (q ^ m : ℝ) := pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) m
  have hd_lt : subspaceColCount A W + zeroColCount A < q ^ m := by
    rw [hmass_W, div_lt_one hqn_pos] at hWlt; exact_mod_cast hWlt
  refine ⟨hm_pos, hd_lt, ?_⟩
  have hqdim : Module.finrank F ((Fin (m + 1) → F) ⧸ W) = m := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hWdim] at hadd; omega
  have : Finite ((Fin (m + 1) → F) ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  have : Nontrivial ((Fin (m + 1) → F) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hWtop
  let Q_x := (condOutsidePMF F P W hWlt).map W.mkQ
  have hQ_x : SpanningSupport F Q_x := spanningSupport_map_mkQ_condOutsidePMF hP hWlt
  have hdepth_eq : subspaceDepth F P W = (1 - subspaceMass F P W)⁻¹ * coverageDepth F Q_x := by
    rw [subspaceDepth_eq_one_sub_inv_mul_condOutsidePMF hP hWtop,
      subspaceDepth_eq_coverageDepth_map_mkQ hWtop]
  have hsimplex :
      ∑ l ∈ Finset.range m, (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l)) ≤
        coverageDepth F Q_x := by
    simpa [hqdim] using simplex_lower_bound hQ_x
  have hinv_eq : (1 - subspaceMass F P W)⁻¹ =
      ((q ^ m : ℝ) / ((q ^ m - (subspaceColCount A W + zeroColCount A) : ℕ) : ℝ)) := by
    rw [hmass_W, Nat.cast_sub hd_lt.le, Nat.cast_pow, Nat.cast_add]
    have hsub_ne : (q : ℝ) ^ m - ((subspaceColCount A W : ℝ) + (zeroColCount A : ℝ)) ≠ 0 := by
      have : ((subspaceColCount A W + zeroColCount A : ℕ) : ℝ) < (q : ℝ) ^ m := by
        exact_mod_cast hd_lt
      push_cast at this; linarith
    field_simp [hqn_pos.ne', hsub_ne]
  rw [hdepth_eq, hinv_eq]
  exact mul_le_mul_of_nonneg_left hsimplex (div_nonneg hqn_pos.le (Nat.cast_nonneg _))

/-- Sharp Section 5 lower bound keeping `zeroColCount A`:
$\frac{n}{n - z_A} + \frac{n}{n - z_A - 1} \mathbb{E}[S_m] \le \mathbb{E}[A]$. -/
theorem reedMuller_lower_bound_sharp {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card ι = Fintype.card F ^ m)
    {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1) :
    (Fintype.card F ^ m : ℝ) / ((Fintype.card F ^ m - zeroColCount A : ℕ) : ℝ) +
      ((Fintype.card F ^ m : ℝ) / ((Fintype.card F ^ m - zeroColCount A - 1 : ℕ) : ℝ)) *
        (∑ l ∈ Finset.range m,
          (((Fintype.card F : ℝ) ^ m - 1) /
            ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ l))) ≤
      matrixCoverageDepth A := by
  classical
  let P := colProbDist A
  let q := Fintype.card F
  let E_Sm : ℝ := ∑ l ∈ Finset.range m, (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l))
  have hP : SpanningSupport F P :=
    (spanningSupport_colProbDist_iff A).mpr (by simpa [Fintype.card_fin] using hrank)
  have hz_lt : zeroColCount A + 1 < q ^ m := by
    rw [← hcard]; exact zeroColCount_add_one_lt_card_of_rank hm hrank
  have hqn_pos : (0 : ℝ) < (q ^ m : ℝ) := pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) m
  have hp0_eq : (P 0).toReal = (zeroColCount A : ℝ) / (q ^ m : ℝ) := by
    rw [colProbDist_zero_toReal, hcard, Nat.cast_pow]
  have hp0_lt : (P 0).toReal < 1 := by
    rw [← subspaceMass_bot (F := F) P]
    exact (spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP ⊥ bot_ne_top
  have hp0_pos : 0 < 1 - (P 0).toReal := sub_pos.mpr hp0_lt
  have htau : (1 - (P 0).toReal)⁻¹ = (q ^ m : ℝ) / ((q ^ m - zeroColCount A : ℕ) : ℝ) := by
    rw [hp0_eq, Nat.cast_sub (by omega : zeroColCount A ≤ q ^ m), Nat.cast_pow]
    have hsub_ne : (q : ℝ) ^ m - (zeroColCount A : ℝ) ≠ 0 := by
      have : (zeroColCount A : ℝ) < (q : ℝ) ^ m := by
        exact_mod_cast (by omega : zeroColCount A < q ^ m)
      linarith
    field_simp [hqn_pos.ne', hsub_ne]
  have hdecomp : matrixCoverageDepth A = (1 - (P 0).toReal)⁻¹ +
      ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
        ((P x).toReal / (1 - (P 0).toReal)) * subspaceDepth F P (F ∙ x) := by
    rw [matrixCoverageDepth_def, coverageDepth_eq_subspaceDepth_bot,
      subspaceDepth_eq_one_add hP bot_ne_top, subspaceMass_bot, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun x _ ↦ x) (fun x hx ↦ by simpa using hx) (fun _ _ _ _ h ↦ h)
      (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩) fun x _ ↦ ?_
    rw [bot_sup_eq, div_eq_inv_mul, mul_assoc]
  have hweight_sum :
      ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
          (P x).toReal / (1 - (P 0).toReal) = 1 := by
    have htot : ∑ x : Fin (m + 1) → F, (P x).toReal = 1 := by
      simpa [tsum_fintype, ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top P x] using
        congrArg ENNReal.toReal P.tsum_coe
    have hsplit : (P 0).toReal +
        ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0), (P x).toReal = 1 := by
      have hfil : Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0) =
          Finset.univ.erase (0 : Fin (m + 1) → F) := by ext x; simp [Finset.mem_erase]
      rw [hfil, Finset.add_sum_erase Finset.univ (fun x ↦ (P x).toReal) (Finset.mem_univ 0)]
      exact htot
    rw [← Finset.sum_div, show ∑ x ∈ Finset.univ.filter (· ≠ 0), (P x).toReal = 1 - (P 0).toReal
      from by linarith, div_self hp0_pos.ne']
  have hE_nn : 0 ≤ E_Sm := simplex_sum_nonneg q m Fintype.one_lt_card
  have hsum_le : ((q ^ m : ℝ) / ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ)) * E_Sm ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
        ((P x).toReal / (1 - (P 0).toReal)) * subspaceDepth F P (F ∙ x) := by
    calc ((q ^ m : ℝ) / ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ)) * E_Sm
        = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
            ((P x).toReal / (1 - (P 0).toReal)) *
              (((q ^ m : ℝ) / ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ)) * E_Sm) := by
          rw [← Finset.sum_mul, hweight_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x hx ↦ by
          by_cases hPx : P x = 0
          · simp [hPx]
          · obtain ⟨hm1, hd_lt, hle⟩ := reedMuller_lower_bound_step hm hcard hrank
              (Finset.mem_filter.mp hx).2 ((PMF.mem_support_iff P x).mpr hPx)
            have hden_pos :
                (0 : ℝ) < ((q ^ m - (subspaceColCount A (F ∙ x) + zeroColCount A) : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_pos_of_lt hd_lt
            have hden_le :
                ((q ^ m - (subspaceColCount A (F ∙ x) + zeroColCount A) : ℕ) : ℝ) ≤
                  ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega :
                q ^ m - (subspaceColCount A (F ∙ x) + zeroColCount A) ≤
                  q ^ m - zeroColCount A - 1)
            have hsub_le : ((q ^ m : ℝ) / ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ)) * E_Sm ≤
                subspaceDepth F P (F ∙ x) :=
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hqn_pos.le hden_pos hden_le) hE_nn).trans hle
            exact mul_le_mul_of_nonneg_left hsub_le (div_nonneg ENNReal.toReal_nonneg hp0_pos.le)
  rw [hdecomp, htau]
  exact add_le_add le_rfl hsum_le

/-- General Section 5 lower bound for any `m + 1` by `|F| ^ m` full-rank matrix `A`:
$1 + \frac{n}{n - 1} \mathbb{E}[S_m] \le \mathbb{E}[A]$. -/
theorem reedMuller_lower_bound {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card ι = Fintype.card F ^ m)
    {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1) :
    1 + ((Fintype.card F : ℝ) ^ m / ((Fintype.card F : ℝ) ^ m - 1)) *
        (∑ l ∈ Finset.range m,
          (((Fintype.card F : ℝ) ^ m - 1) /
            ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ l))) ≤
      matrixCoverageDepth A := by
  let q := Fintype.card F
  have hz_lt : zeroColCount A + 1 < q ^ m := by
    rw [← hcard]; exact zeroColCount_add_one_lt_card_of_rank hm hrank
  have hqn_pos : (0 : ℝ) < (q ^ m : ℝ) := pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) m
  have htau_ge : (1 : ℝ) ≤ (q ^ m : ℝ) / ((q ^ m - zeroColCount A : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((q ^ m - zeroColCount A : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q ^ m - zeroColCount A)
    rw [one_le_div hpos]; exact_mod_cast (by omega : q ^ m - zeroColCount A ≤ q ^ m)
  have hquot_le : ((q : ℝ) ^ m / ((q : ℝ) ^ m - 1)) ≤
      ((q ^ m : ℝ) / ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ)) := by
    have hpos : (0 : ℝ) < ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < q ^ m - zeroColCount A - 1)
    have hle : ((q ^ m - zeroColCount A - 1 : ℕ) : ℝ) ≤ (q : ℝ) ^ m - 1 := by
      have hsub : ((q ^ m - 1 : ℕ) : ℝ) = (q : ℝ) ^ m - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q ^ m), Nat.cast_one, Nat.cast_pow]
      rw [← hsub]; exact_mod_cast (by omega : q ^ m - zeroColCount A - 1 ≤ q ^ m - 1)
    simpa [Nat.cast_pow] using div_le_div_of_nonneg_left hqn_pos.le hpos hle
  exact (add_le_add htau_ge (mul_le_mul_of_nonneg_right hquot_le
    (simplex_sum_nonneg q m Fintype.one_lt_card))).trans
    (reedMuller_lower_bound_sharp hm hcard hrank)

/-- Closed-form Section 5 lower bound for any `m + 1` by `|F| ^ m` full-rank matrix `A`:
$m + 1 + \sum_{j = 1}^{m} \frac{1}{q^j - 1} \le \mathbb{E}[A]$. -/
theorem reedMuller_lower_bound_closed {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card ι = Fintype.card F ^ m)
    {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1) :
    (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) ≤
      matrixCoverageDepth A := by
  rw [← reedMuller_simplex_formula_eq Fintype.one_lt_card m]
  exact reedMuller_lower_bound hm hcard hrank

/-- Quotient-equality step (`main.tex` lines 777--794) for `rmGeneratorMatrix F m`:
fixing any column `r_{v₀}`, the conditional residual depth from `F ∙ r_{v₀}` attains the
simplex bound via `coverageDepth_eq_simplex_of_line_subspaceMass_eq` on the quotient
`(Fin (m + 1) → F) ⧸ (F ∙ (rmGeneratorMatrix F m).col v₀)`. -/
theorem subspaceDepth_rmGeneratorMatrix_col {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) (v₀ : Fin m → F) :
    subspaceDepth F (colProbDist (rmGeneratorMatrix F m))
        (F ∙ (rmGeneratorMatrix F m).col v₀) =
      ((Fintype.card F : ℝ) ^ m / ((Fintype.card F : ℝ) ^ m - 1)) *
        (∑ l ∈ Finset.range m,
          (((Fintype.card F : ℝ) ^ m - 1) /
            ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ l))) := by
  classical
  let R := rmGeneratorMatrix F m
  let P := colProbDist R
  let q := Fintype.card F
  let W : Submodule F (Fin (m + 1) → F) := F ∙ R.col v₀
  have hP : SpanningSupport F P :=
    spanningSupport_colProbDist_of_linearIndependent (linearIndependent_rmGeneratorMatrix_row F m)
  have hWdim : Module.finrank F W = 1 :=
    finrank_span_singleton (rmGeneratorMatrix_col_ne_zero F m v₀)
  have hWtop : W ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fin_fun] at hWdim; omega
  have hcol_count : subspaceColCount R W = 1 := by
    rw [subspaceColCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨⟨v₀, Submodule.mem_span_singleton_self _, rmGeneratorMatrix_col_ne_zero F m v₀⟩,
      fun ⟨v, hvW, _⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvW
    have hc0 : c = 1 := by simpa [R] using congrFun hc 0
    subst hc0; rw [one_smul] at hc; exact rmGeneratorMatrix_col_injective F m hc.symm
  have hmass_W : subspaceMass F P W = 1 / (q : ℝ) ^ m := by
    rw [subspaceMass_colProbDist, hcol_count, zeroColCount_rmGeneratorMatrix,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_one, Nat.cast_zero, add_zero, Nat.cast_pow]
  have hqR : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card
  have hqm_gt : (1 : ℝ) < (q : ℝ) ^ m := one_lt_pow₀ hqR (by omega)
  have hWlt : subspaceMass F P W < 1 := by rw [hmass_W, div_lt_one (by linarith)]; exact hqm_gt
  have hqdim : Module.finrank F ((Fin (m + 1) → F) ⧸ W) = m := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hWdim] at hadd; omega
  have : Finite ((Fin (m + 1) → F) ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
  have : Nontrivial ((Fin (m + 1) → F) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hWtop
  let Q := (condOutsidePMF F P W hWlt).map W.mkQ
  have hW0 : W.mkQ (R.col v₀) = 0 :=
    (Submodule.mkQ_apply W _).trans
      ((Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_span_singleton_self _))
  let φ : (Fin m → F) →ₗ[F] ((Fin (m + 1) → F) ⧸ W) :=
    { toFun := fun u ↦ W.mkQ (Fin.cons 0 u)
      map_add' := fun u₁ u₂ ↦ by rw [← map_add]; congr 1; ext i; cases i using Fin.cases <;> simp
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext i; cases i using Fin.cases <;> simp }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero W).mp hu)
    have hc0 : c = 0 := by simpa [R] using congrFun hc 0
    subst hc0; rw [zero_smul] at hc; ext j; simpa using (congrFun hc j.succ).symm
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective y
    refine ⟨fun j ↦ (z - z 0 • R.col v₀) j.succ, ?_⟩
    have hcons : Fin.cons (0 : F) (fun j ↦ (z - z 0 • R.col v₀) j.succ) = z - z 0 • R.col v₀ := by
      ext i; cases i using Fin.cases <;> simp [R]
    change W.mkQ (Fin.cons 0 _) = W.mkQ z
    rw [hcons, map_sub, map_smul, hW0, smul_zero, sub_zero]
  have hcol_mkQ (v : Fin m → F) : W.mkQ (R.col v) = φ (v - v₀) := by
    have hdiff : R.col v - R.col v₀ = Fin.cons 0 (v - v₀) := by
      ext i; cases i using Fin.cases <;> simp [R]
    change W.mkQ (R.col v) = W.mkQ (Fin.cons 0 (v - v₀))
    rw [← hdiff, map_sub, hW0, sub_zero]
  have hQ0 : Q 0 = 0 := by
    rw [PMF.map_apply]; refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    by_cases hz : (0 : (Fin (m + 1) → F) ⧸ W) = W.mkQ z
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h,
        condOutsidePMF_apply_mem P W hWlt ((Submodule.Quotient.mk_eq_zero W).mp hz.symm)]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hz
  have hQy : ∀ y : (Fin (m + 1) → F) ⧸ W, y ≠ 0 →
      (Q y).toReal = 1 / ((q : ℝ) ^ m - 1) := fun y hy0 ↦ by
    obtain ⟨u, rfl⟩ := hφ_surj y
    let v : Fin m → F := v₀ + u
    have hmkQ_v : W.mkQ (R.col v) = φ u := by rw [hcol_mkQ, add_sub_cancel_left]
    have hQy_eq : Q (φ u) = condOutsidePMF F P W hWlt (R.col v) := by
      rw [PMF.map_apply]
      refine (tsum_eq_single (R.col v) fun z hz ↦ ?_).trans
        (ite_eq_left_iff.mpr fun h ↦ absurd hmkQ_v.symm h)
      by_cases hzw : φ u = W.mkQ z
      · by_cases hcz : condOutsidePMF F P W hWlt z = 0
        · simp [hzw, hcz]
        · exfalso
          have hzW : z ∉ W := fun hmem ↦ hcz (condOutsidePMF_apply_mem P W hWlt hmem)
          rw [condOutsidePMF_apply_not_mem P W hWlt hzW] at hcz
          have hz_supp : z ∈ P.support :=
            (PMF.mem_support_iff P z).mpr fun h0 ↦ hcz (by simp [h0])
          rw [support_colProbDist] at hz_supp; obtain ⟨v', rfl⟩ := hz_supp
          have hv'_eq : v' - v₀ = v - v₀ :=
            hφ_inj ((hcol_mkQ v').symm.trans (hzw.symm.trans (hmkQ_v.symm.trans (hcol_mkQ v))))
          exact hz (congrArg R.col (by simpa [sub_add_cancel] using congrArg (· + v₀) hv'_eq))
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hzw
    have hvW : R.col v ∉ W := fun hmem ↦
      hy0 (hmkQ_v.symm.trans ((Submodule.Quotient.mk_eq_zero W).mpr hmem))
    have hPv_card : Nat.card {j : Fin m → F // R.col j = R.col v} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨v, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (rmGeneratorMatrix_col_injective F m hj)⟩
    have hPv : (P (R.col v)).toReal = 1 / (q : ℝ) ^ m := by
      rw [colProbDist_toReal, hPv_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_one,
        Nat.cast_pow]
    rw [hQy_eq, condOutsidePMF_toReal_apply_not_mem P W hWlt hvW, hPv, hmass_W]
    field_simp [(show (q : ℝ) ^ m - 1 ≠ 0 by linarith), (show (q : ℝ) ^ m ≠ 0 by linarith)]
  have hQL : ∀ L : Submodule F ((Fin (m + 1) → F) ⧸ W), Module.finrank F L = 1 →
      subspaceMass F Q L = (qBinom q (Module.finrank F ((Fin (m + 1) → F) ⧸ W)) 1 : ℝ)⁻¹ := by
    intro L hL; have : Fintype L := Fintype.ofFinite L
    have hL_card : (Finset.univ.filter fun y : (Fin (m + 1) → F) ⧸ W ↦ y ∈ L).card = q := by
      let s := Finset.univ.filter fun y : (Fin (m + 1) → F) ⧸ W ↦ y ∈ L
      have heq : ↥s ≃ L := ⟨fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩,
        fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      change s.card = q
      rw [← Fintype.card_coe, Fintype.card_congr heq,
        Module.card_eq_pow_finrank (K := F) (V := L), hL, pow_one]
    have hsplit : insert (0 : (Fin (m + 1) → F) ⧸ W)
        (Finset.univ.filter fun y ↦ y ∈ L ∧ y ≠ 0) = Finset.univ.filter (· ∈ L) := by
      ext y; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ L.zero_mem) And.left,
        fun hy ↦ by by_cases h0 : y = 0 <;> simp [h0, hy]⟩
    have hLnz_card :
        (Finset.univ.filter fun y : (Fin (m + 1) → F) ⧸ W ↦ y ∈ L ∧ y ≠ 0).card = q - 1 := by
      have hcard_add := congrArg Finset.card hsplit
      rw [Finset.card_insert_of_notMem (by simp), hL_card] at hcard_add; omega
    have hmass_L : subspaceMass F Q L = ((q - 1 : ℕ) : ℝ) / ((q : ℝ) ^ m - 1) := by
      rw [subspaceMass_eq_sum_filter,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ L)) (· ≠ 0),
        Finset.filter_filter, Finset.filter_filter]
      have hz_sum : ∑ x ∈ Finset.univ.filter (fun y : (Fin (m + 1) → F) ⧸ W ↦ y ∈ L ∧ ¬ y ≠ 0),
          (Q x).toReal = 0 := Finset.sum_eq_zero fun y hy ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hy).2.2, hQ0, ENNReal.toReal_zero]
      rw [hz_sum, add_zero, Finset.sum_congr rfl fun y hy ↦ hQy y (Finset.mem_filter.mp hy).2.2,
        Finset.sum_const, hLnz_card, nsmul_eq_mul, mul_one_div]
    rw [hmass_L, hqdim, qBinom_one_right_eq_div Fintype.one_lt_card, inv_div,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hdepth_Q := coverageDepth_eq_simplex_of_line_subspaceMass_eq hQ0 hQL
  rw [hqdim] at hdepth_Q
  rw [subspaceDepth_eq_one_sub_inv_mul_condOutsidePMF hP hWtop,
    subspaceDepth_eq_coverageDepth_map_mkQ hWtop, hdepth_Q, hmass_W]
  have hinv : (1 - 1 / (q : ℝ) ^ m)⁻¹ = (q : ℝ) ^ m / ((q : ℝ) ^ m - 1) := by
    field_simp [(show (q : ℝ) ^ m - 1 ≠ 0 by linarith), (show (q : ℝ) ^ m ≠ 0 by linarith)]
  rw [hinv]

/-- Quotient-reduction equality proof (`main.tex` lines 777--794) showing that
`rmGeneratorMatrix F m` attains `1 + (n / (n - 1)) * E[S_m]`. -/
theorem matrixCoverageDepth_rmGeneratorMatrix_via_quotient {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    matrixCoverageDepth (rmGeneratorMatrix F m) =
      1 + ((Fintype.card F : ℝ) ^ m / ((Fintype.card F : ℝ) ^ m - 1)) *
        (∑ l ∈ Finset.range m,
          (((Fintype.card F : ℝ) ^ m - 1) /
            ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ l))) := by
  classical
  let R := rmGeneratorMatrix F m
  let P := colProbDist R
  let q := Fintype.card F
  let E_Sm : ℝ := ∑ l ∈ Finset.range m, (((q : ℝ) ^ m - 1) / ((q : ℝ) ^ m - (q : ℝ) ^ l))
  have hP : SpanningSupport F P :=
    spanningSupport_colProbDist_of_linearIndependent (linearIndependent_rmGeneratorMatrix_row F m)
  have hp0 : (P 0).toReal = 0 := by
    rw [colProbDist_zero_toReal, zeroColCount_rmGeneratorMatrix, Nat.cast_zero, zero_div]
  have hsum_nz :
      ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0), (P x).toReal = 1 := by
    have htot : ∑ x : Fin (m + 1) → F, (P x).toReal = 1 := by
      simpa [tsum_fintype, ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top P x] using
        congrArg ENNReal.toReal P.tsum_coe
    have hfil : Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0) =
        Finset.univ.erase (0 : Fin (m + 1) → F) := by ext x; simp [Finset.mem_erase]
    rw [hfil, ← zero_add (∑ x ∈ Finset.univ.erase 0, (P x).toReal), ← hp0,
      Finset.add_sum_erase Finset.univ (fun x ↦ (P x).toReal) (Finset.mem_univ 0), htot]
  rw [matrixCoverageDepth_def, coverageDepth_eq_subspaceDepth_bot,
    subspaceDepth_eq_one_add hP bot_ne_top, subspaceMass_bot, hp0, sub_zero, inv_one, one_mul]
  congr 1
  calc ∑ x with x ∉ (⊥ : Submodule F (Fin (m + 1) → F)),
        (P x).toReal * subspaceDepth F P (⊥ ⊔ F ∙ x)
      = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
          (P x).toReal * subspaceDepth F P (F ∙ x) :=
        Finset.sum_congr (by ext x; simp) fun x _ ↦ by rw [bot_sup_eq]
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → F ↦ x ≠ 0),
          (P x).toReal * (((q : ℝ) ^ m / ((q : ℝ) ^ m - 1)) * E_Sm) :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases hPx : P x = 0
          · simp [hPx]
          · have hsupp : x ∈ P.support := (PMF.mem_support_iff P x).mpr hPx
            rw [support_colProbDist] at hsupp
            obtain ⟨v₀, rfl⟩ := hsupp
            rw [subspaceDepth_rmGeneratorMatrix_col hm v₀]
    _ = ((q : ℝ) ^ m / ((q : ℝ) ^ m - 1)) * E_Sm := by rw [← Finset.sum_mul, hsum_nz, one_mul]

/-- Optimality of `rmGeneratorMatrix F m` against every full-rank `(m + 1) × ι` matrix of
column count `|F| ^ m` (`1 ≤ m`). -/
theorem matrixCoverageDepth_rmGeneratorMatrix_le {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card ι = Fintype.card F ^ m)
    {A : Matrix (Fin (m + 1)) ι F} (hrank : A.rank = m + 1) :
    matrixCoverageDepth (rmGeneratorMatrix F m) ≤ matrixCoverageDepth A := by
  rw [matrixCoverageDepth_rmGeneratorMatrix_via_quotient hm,
    reedMuller_simplex_formula_eq Fintype.one_lt_card m]
  exact reedMuller_lower_bound_closed hm hcard hrank

/-- Theorem `thm:reed_muller_optimality` (`main.tex` lines 712--717): any generator matrix `R` of
the first-order $q$-ary Reed--Muller code (with coordinate equivalence `e`) minimizes coverage
depth among all `(m + 1) × q^m` matrices `A` of rank `m + 1` (`1 ≤ m`). -/
theorem matrixCoverageDepth_reedMuller_le {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m)
    [Nonempty (Fin (Fintype.card F ^ m))] (e : Fin (Fintype.card F ^ m) ≃ (Fin m → F))
    {R A : Matrix (Fin (m + 1)) (Fin (Fintype.card F ^ m)) F}
    (hR : R.generatedBy = TauCeti.reindex (TauCeti.reedMullerCode F 1 m) e)
    (hrankA : A.rank = m + 1) :
    matrixCoverageDepth R ≤ matrixCoverageDepth A := by
  have hrankR : R.rank = m + 1 := by
    rw [← Matrix.finrank_generatedBy, hR, TauCeti.finrank_reindex, finrank_reedMullerCode_one]
  have hR_eq : matrixCoverageDepth R = matrixCoverageDepth (rmGeneratorMatrix F m) := by
    rw [← codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy hR.symm
        (by simpa [Fintype.card_fin] using hrankR),
      codeCoverageDepth_reindex, codeCoverageDepth_reedMullerCode_eq_matrixCoverageDepth]
  rw [hR_eq]
  exact matrixCoverageDepth_rmGeneratorMatrix_le hm (Fintype.card_fin _) hrankA

/-- Variant of `matrixCoverageDepth_reedMuller_le` stated with `C.IsGeneratorMatrix R`. -/
theorem matrixCoverageDepth_reedMuller_le_of_isGeneratorMatrix {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) [Nonempty (Fin (Fintype.card F ^ m))]
    (e : Fin (Fintype.card F ^ m) ≃ (Fin m → F))
    {C : LinearCode F (Fin (Fintype.card F ^ m))}
    (hC : C = TauCeti.reindex (TauCeti.reedMullerCode F 1 m) e)
    {R A : Matrix (Fin (m + 1)) (Fin (Fintype.card F ^ m)) F}
    (hR : C.IsGeneratorMatrix R) (hrankA : A.rank = m + 1) :
    matrixCoverageDepth R ≤ matrixCoverageDepth A :=
  matrixCoverageDepth_reedMuller_le hm e
    (((LinearCode.isGeneratorMatrix_def C R).mp hR).trans hC) hrankA

/-- Optimal coverage depth at first-order Reed--Muller parameters `[q^m, m + 1]_q` (`1 ≤ m`):
$\mathbb{E}_{\mathrm{opt}}[q^m, m + 1]_q = m + 1 + \sum_{j = 1}^{m} \frac{1}{q^j - 1}$. -/
theorem optCoverageDepth_reedMuller {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    optCoverageDepth F (Fintype.card F ^ m) (m + 1) =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) := by
  set n := Fintype.card F ^ m
  have hn : 0 < n := pow_pos Fintype.card_pos m
  have hkn : m + 1 ≤ n := add_one_le_card_pow F hm
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hge :
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) ≤
        optCoverageDepth F n (m + 1) :=
    (le_optCoverageDepth_iff_matrix hn hkn _).mpr fun A hrankA ↦
      reedMuller_lower_bound_closed hm (Fintype.card_fin n) hrankA
  have hcard : Fintype.card (Fin n) = Fintype.card (Fin m → F) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  let e : Fin n ≃ (Fin m → F) := Fintype.equivOfCardEq hcard
  let C : LinearCode F (Fin n) := TauCeti.reindex (TauCeti.reedMullerCode F 1 m) e
  have hCk : Module.finrank F C = m + 1 := by
    rw [TauCeti.finrank_reindex, finrank_reedMullerCode_one]
  have hC_depth : codeCoverageDepth C =
      (m + 1 : ℝ) + ∑ j ∈ Finset.Icc 1 m, 1 / ((Fintype.card F : ℝ) ^ j - 1) := by
    rw [codeCoverageDepth_reindex, codeCoverageDepth_reedMullerCode_one]
  exact le_antisymm ((optCoverageDepth_le hCk).trans_eq hC_depth) hge

end ReedMullerOptimality

end Papers.arxiv_2610_07370
