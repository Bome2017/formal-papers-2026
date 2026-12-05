module

/- Source paper attribution (adapted work):
   Adapted from Tomasz Kania, Grzegorz Lewicki (https://arxiv.org/abs/2604.10771); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2604_10771/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.Duplication

import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite $\ell_1$ Chalmers–Metcalf Extremality and Two-Dimensional Regular Symmetric Spaces

This module establishes:
1. The finite-dimensional $\ell_1$ operator-norm characterization via coordinate basis vectors
   `PiLp.single 1 i 1`, the Chalmers–Metcalf lower bound and extremal sign-alignment equations
   for minimal projections onto subspaces of `PiLp 1 (fun _ : ι ↦ ℝ)`, and their invariance under
   coordinate duplication `duplicatedSubspace W m hm`.
2. Proposition 5.1(i) of Kania–Lewicki (`arXiv:2604.10771`): for every `0 < b < a`, the
   two-dimensional regular symmetric subspace `regSymmTwoDim a b ⊆ PiLp 1 (fun _ : Fin 8 ↦ ℝ)`
   spanned by `(a, a, -a, -a, b, b, -b, -b)` and `(b, -b, b, -b, a, -a, a, -a)` has relative
   projection constant `(a ^ 2 + a * b) / (a ^ 2 + b ^ 2)` and is duplication-stable.

## Main declarations

- `Papers.arxiv_2604_10771.opNorm_piLp_one_le_iff`,
  `Papers.arxiv_2604_10771.opNorm_piLp_one_eq_of_const`: operator norm of bounded linear maps
  out of finite `ℓ_1` spaces via basis columns.
- `Papers.arxiv_2604_10771.chalmersMetcalf_relativeProjectionConstant_eq`,
  `Papers.arxiv_2604_10771.chalmersMetcalf_isMinimalProjection`,
  `Papers.arxiv_2604_10771.chalmersMetcalf_minimalProjection_row_eq`,
  `Papers.arxiv_2604_10771.chalmersMetcalf_duplicated_minimalProjection_row_eq`: Chalmers–Metcalf
  optimality and extremal column constraints on finite `ℓ_1` spaces and their duplicates.
- `Papers.arxiv_2604_10771.regSymmTwoDim`, `Papers.arxiv_2604_10771.regSymmTwoDimProj`,
  `Papers.arxiv_2604_10771.finrank_regSymmTwoDim`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_regSymmTwoDim`,
  `Papers.arxiv_2604_10771.isDuplicationStable_regSymmTwoDim`,
  `Papers.arxiv_2604_10771.exists_regSymmTwoDim`: two-dimensional regular symmetric family in
  `ℓ_1^8(ℝ)` (Proposition 5.1(i)).

## Source correspondence

Corresponds to `main.tex`:
- Proposition 5.1(i) (`\label{prop:regular-input}`, `lines 744–756, 781–783`):
  `regSymmTwoDim`, `finrank_regSymmTwoDim`, `relativeProjectionConstant_regSymmTwoDim`,
  `isDuplicationStable_regSymmTwoDim`, `exists_regSymmTwoDim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Function Module
open scoped BigOperators ENNReal NNReal

/-! ### Finite-dimensional $\ell_1$ operator norm and Chalmers–Metcalf extremality -/

section ChalmersMetcalf

private lemma piLp_one_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : PiLp 1 (fun _ : ι ↦ ℝ)) :
    x = ∑ i : ι, x.ofLp i • PiLp.single 1 i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma norm_piLp_one_single_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖(PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : ι ↦ ℝ))‖ ≤ 1 := by
  rw [PiLp.norm_eq_of_L1]
  simp [PiLp.single_apply, apply_ite abs]

private lemma piLp_ofLp_sum {ι α : Type*} (s : Finset α)
    (f : α → PiLp 1 (fun _ : ι ↦ ℝ)) (j : ι) :
    (∑ x ∈ s, f x).ofLp j = ∑ x ∈ s, (f x).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For a bounded linear operator `P` out of a finite real `ℓ_1` space `PiLp 1 (fun _ : ι ↦ ℝ)`,
`‖P‖ ≤ c` (for `0 ≤ c`) holds if and only if every basis column `P (PiLp.single 1 i 1)` has norm
at most `c`. -/
theorem opNorm_piLp_one_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c) :
    ‖P‖ ≤ c ↔ ∀ i : ι, ‖P (PiLp.single 1 i 1)‖ ≤ c := by
  constructor
  · intro hP i
    calc ‖P (PiLp.single 1 i 1)‖
        ≤ ‖P‖ * ‖(PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : ι ↦ ℝ))‖ := P.le_opNorm _
      _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left (norm_piLp_one_single_le_one i) (norm_nonneg P)
      _ = ‖P‖ := mul_one ‖P‖
      _ ≤ c := hP
  · intro hcol
    refine P.opNorm_le_bound hc fun x ↦ ?_
    conv_lhs => rw [piLp_one_sum_single x]
    rw [map_sum]
    simp_rw [map_smul]
    calc ‖∑ i : ι, x.ofLp i • P (PiLp.single 1 i 1)‖
        ≤ ∑ i : ι, ‖x.ofLp i • P (PiLp.single 1 i 1)‖ := norm_sum_le _ _
      _ = ∑ i : ι, |x.ofLp i| * ‖P (PiLp.single 1 i 1)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : ι, |x.ofLp i| * c := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hcol i) (abs_nonneg _)
      _ = c * ∑ i : ι, ‖x.ofLp i‖ := by
          rw [← Finset.sum_mul, mul_comm]
          simp [Real.norm_eq_abs]
      _ = c * ‖x‖ := by rw [PiLp.norm_eq_of_L1]

/-- If every basis column `P (PiLp.single 1 i 1)` of `P : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E` has norm
`r ≥ 0` on a nonempty finite index type `ι`, then `‖P‖ = r`. -/
theorem opNorm_piLp_one_eq_of_const {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] E) {r : ℝ} (hr : 0 ≤ r)
    (hconst : ∀ i : ι, ‖P (PiLp.single 1 i 1)‖ = r) :
    ‖P‖ = r := by
  refine le_antisymm ((opNorm_piLp_one_le_iff P hr).mpr fun i ↦ (hconst i).le) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← hconst i₀]
  exact (opNorm_piLp_one_le_iff P (norm_nonneg P)).mp le_rfl i₀

/-- **Chalmers–Metcalf trace identity** for finite-dimensional subspaces of `PiLp 1`: if
`E_σ(y)_i = μ i * ∑ j, σ i j * y_j` maps `W` into `W`, then the weighted sign pairing
`∑ i, μ i * ∑ j, σ i j * (Q (PiLp.single 1 i 1)).ofLp j` takes the exact same value for every
continuous linear retraction `Q` onto `W`. -/
private theorem chalmersMetcalf_pairing_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (PiLp 1 (fun _ : ι ↦ ℝ)))
    (μ : ι → ℝ) (σ : ι → ι → ℝ)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) ∈ W)
    (P Q : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W)
    (hP : ∀ y : W, P y = y) (hQ : ∀ y : W, Q y = y) :
    ∑ i : ι, μ i * ∑ j : ι, σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
      ∑ i : ι, μ i * ∑ j : ι, σ i j * (P (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j := by
  let b := Module.finBasis ℝ W
  let T : W → W := fun y ↦
    ⟨WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j),
      hCM_mem y⟩
  have htrace : ∀ R : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W, (∀ y : W, R y = y) →
      ∑ i : ι, μ i * ∑ j : ι, σ i j * (R (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        ∑ k : Fin (Module.finrank ℝ W), b.repr (T (b k)) k := by
    intro R hR
    have hRk : ∀ k : Fin (Module.finrank ℝ W),
        b.repr (T (b k)) k =
          ∑ i : ι, (μ i * ∑ j : ι, σ i j * (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) *
            b.repr (R (PiLp.single 1 i 1)) k := by
      intro k
      have hRT : R ((T (b k) : W) : PiLp 1 (fun _ : ι ↦ ℝ)) = T (b k) := hR (T (b k))
      have hexp : R ((T (b k) : W) : PiLp 1 (fun _ : ι ↦ ℝ)) =
          ∑ i : ι, (μ i * ∑ j : ι, σ i j * (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) •
            R (PiLp.single 1 i 1) := by
        conv_lhs => rw [piLp_one_sum_single ((T (b k) : W) : PiLp 1 (fun _ : ι ↦ ℝ)), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
      have hcoord := congrArg (fun w : W ↦ b.repr w k) (hRT.symm.trans hexp)
      simpa [map_sum, map_smul, smul_eq_mul] using hcoord
    calc ∑ i : ι, μ i * ∑ j : ι, σ i j * (R (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
        = ∑ i : ι, μ i * ∑ j : ι, σ i j *
            ∑ k : Fin (Module.finrank ℝ W),
              b.repr (R (PiLp.single 1 i 1)) k * (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (μ i * ·) ?_
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (σ i j * ·) ?_
          have hrepr : (R (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
              ∑ k : Fin (Module.finrank ℝ W),
                b.repr (R (PiLp.single 1 i 1)) k * (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j := by
            conv_lhs => rw [← b.sum_repr (R (PiLp.single 1 i 1))]
            rw [Submodule.coe_sum, piLp_ofLp_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [SetLike.val_smul, smul_eq_mul]
          exact hrepr
      _ = ∑ k : Fin (Module.finrank ℝ W),
            ∑ i : ι, (μ i * ∑ j : ι, σ i j * (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) *
              b.repr (R (PiLp.single 1 i 1)) k := by
          have hswap : ∀ i : ι,
              (∑ j : ι, ∑ k : Fin (Module.finrank ℝ W),
                μ i * (σ i j * (b.repr (R (PiLp.single 1 i 1)) k *
                  (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j))) =
              ∑ k : Fin (Module.finrank ℝ W), ∑ j : ι,
                μ i * (σ i j * (b.repr (R (PiLp.single 1 i 1)) k *
                  (b k : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j)) :=
            fun _ ↦ Finset.sum_comm
          simp_rw [Finset.mul_sum, hswap]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ k : Fin (Module.finrank ℝ W), b.repr (T (b k)) k :=
          Finset.sum_congr rfl fun k _ ↦ (hRk k).symm
  rw [htrace Q hQ, htrace P hP]

private theorem chalmersMetcalf_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (PiLp 1 (fun _ : ι ↦ ℝ)))
    (P₀ : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W) (hP₀ : ∀ y : W, P₀ y = y)
    {r : ℝ} (μ : ι → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : ι, μ i = 1)
    (σ : ι → ι → ℝ) (hσ_abs : ∀ i j, |σ i j| ≤ 1)
    (hσ_align : ∀ i j,
      σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        |(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j|)
    (hP₀_row : ∀ i, ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) ∈ W)
    (Q : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W) (hQ : ∀ y : W, Q y = y) :
    r ≤ ‖Q‖ := by
  have hP₀_val :
      ∑ i : ι, μ i * ∑ j : ι,
        σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j = r := by
    calc ∑ i : ι, μ i * ∑ j : ι,
          σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
        = ∑ i : ι, μ i * ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (μ i * ·) ?_
          rw [PiLp.norm_eq_of_L1]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hσ_align i j, Real.norm_eq_abs]
      _ = ∑ i : ι, μ i * r := Finset.sum_congr rfl fun i _ ↦ by rw [hP₀_row i]
      _ = r := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  calc r = ∑ i : ι, μ i * ∑ j : ι,
            σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j :=
        hP₀_val.symm
    _ = ∑ i : ι, μ i * ∑ j : ι,
          σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j :=
        (chalmersMetcalf_pairing_eq W μ σ hCM_mem P₀ Q hP₀ hQ).symm
    _ ≤ ∑ i : ι, μ i * ‖(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_pos i).le
        rw [PiLp.norm_eq_of_L1]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        calc σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
            ≤ |σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := le_abs_self _
          _ = |σ i j| * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := abs_mul _ _
          _ ≤ 1 * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| :=
              mul_le_mul_of_nonneg_right (hσ_abs i j) (abs_nonneg _)
          _ = |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := one_mul _
    _ ≤ ∑ i : ι, μ i * ‖Q‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_pos i).le
        exact (opNorm_piLp_one_le_iff Q (norm_nonneg Q)).mp le_rfl i
    _ = ‖Q‖ := by rw [← Finset.sum_mul, hμ_sum, one_mul]

/-- **Chalmers–Metcalf exact relative projection constant** on finite `ℓ_1` spaces. -/
theorem chalmersMetcalf_relativeProjectionConstant_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (PiLp 1 (fun _ : ι ↦ ℝ)))
    (P₀ : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W) (hP₀ : ∀ y : W, P₀ y = y)
    {r : ℝ} (hr : 0 < r) (μ : ι → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : ι, μ i = 1)
    (σ : ι → ι → ℝ) (hσ_abs : ∀ i j, |σ i j| ≤ 1)
    (hσ_align : ∀ i j,
      σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        |(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j|)
    (hP₀_row : ∀ i, ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) ∈ W) :
    W.relativeProjectionConstant = ENNReal.ofReal r := by
  have hP₀_norm : ‖P₀‖ ≤ r := (opNorm_piLp_one_le_iff P₀ hr.le).mpr fun i ↦ (hP₀_row i).le
  refine le_antisymm ?_ ?_
  · refine (W.relativeProjectionConstant_le_of_retraction P₀ hP₀).trans ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hP₀_norm
  · rw [W.le_relativeProjectionConstant_iff]
    intro Q hQ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (chalmersMetcalf_lower_bound W P₀ hP₀ μ hμ_pos hμ_sum σ hσ_abs hσ_align hP₀_row hCM_mem Q hQ)

/-- **Chalmers–Metcalf minimality** of the extremal projection `P₀` on finite `ℓ_1` spaces. -/
theorem chalmersMetcalf_isMinimalProjection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (PiLp 1 (fun _ : ι ↦ ℝ)))
    (P₀ : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W) (hP₀ : ∀ y : W, P₀ y = y)
    {r : ℝ} (hr : 0 < r) (μ : ι → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : ι, μ i = 1)
    (σ : ι → ι → ℝ) (hσ_abs : ∀ i j, |σ i j| ≤ 1)
    (hσ_align : ∀ i j,
      σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        |(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j|)
    (hP₀_row : ∀ i, ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) ∈ W) :
    isMinimalProjection W P₀ := by
  rw [isMinimalProjection_iff_forall_norm_le]
  refine ⟨hP₀, fun Q hQ ↦ ?_⟩
  exact ((opNorm_piLp_one_le_iff P₀ hr.le).mpr fun i ↦ (hP₀_row i).le).trans
    (chalmersMetcalf_lower_bound W P₀ hP₀ μ hμ_pos hμ_sum σ hσ_abs hσ_align hP₀_row hCM_mem Q hQ)

/-- **Chalmers–Metcalf extremal column equations** for every minimal projection `Q` onto `W` in
finite `ℓ_1`. -/
theorem chalmersMetcalf_minimalProjection_row_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Submodule ℝ (PiLp 1 (fun _ : ι ↦ ℝ)))
    (P₀ : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W) (hP₀ : ∀ y : W, P₀ y = y)
    {r : ℝ} (hr : 0 < r) (μ : ι → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : ι, μ i = 1)
    (σ : ι → ι → ℝ) (hσ_abs : ∀ i j, |σ i j| ≤ 1)
    (hσ_align : ∀ i j,
      σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        |(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j|)
    (hP₀_row : ∀ i, ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦ μ i * ∑ j : ι, σ i j * (y : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j) ∈ W)
    {Q : PiLp 1 (fun _ : ι ↦ ℝ) →L[ℝ] W} (hQ : isMinimalProjection W Q) (i : ι) :
    ‖(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r ∧
      ∀ j : ι, σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := by
  have hQ_norm : ‖Q‖ = r := by
    rw [isMinimalProjection_norm_eq_toReal hQ,
      chalmersMetcalf_relativeProjectionConstant_eq W P₀ hP₀ hr μ hμ_pos hμ_sum σ hσ_abs
        hσ_align hP₀_row hCM_mem,
      ENNReal.toReal_ofReal hr.le]
  have hP₀_val :
      ∑ k : ι, μ k * ∑ j : ι,
        σ k j * (P₀ (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j = r := by
    calc ∑ k : ι, μ k * ∑ j : ι,
          σ k j * (P₀ (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
        = ∑ k : ι, μ k * ‖(P₀ (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ congrArg (μ k * ·) ?_
          rw [PiLp.norm_eq_of_L1]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hσ_align k j, Real.norm_eq_abs]
      _ = ∑ k : ι, μ k * r := Finset.sum_congr rfl fun k _ ↦ by rw [hP₀_row k]
      _ = r := by rw [← Finset.sum_mul, hμ_sum, one_mul]
  have hQ_val :
      ∑ k : ι, μ k * ∑ j : ι,
        σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j = r := by
    rw [chalmersMetcalf_pairing_eq W μ σ hCM_mem P₀ Q hP₀ (isMinimalProjection_iff.mp hQ).1,
      hP₀_val]
  have hterm_le : ∀ k : ι,
      μ k * ∑ j : ι, σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j ≤ μ k * r := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ (hμ_pos k).le
    calc ∑ j : ι, σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
        ≤ ∑ j : ι, |(Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
              ≤ |σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := le_abs_self _
            _ = |σ k j| * |(Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := abs_mul _ _
            _ ≤ 1 * |(Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| :=
                mul_le_mul_of_nonneg_right (hσ_abs k j) (abs_nonneg _)
            _ = |(Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := one_mul _
      _ = ‖(Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ := by
          rw [PiLp.norm_eq_of_L1]
          simp [Real.norm_eq_abs]
      _ ≤ ‖Q‖ := (opNorm_piLp_one_le_iff Q (norm_nonneg Q)).mp le_rfl k
      _ = r := hQ_norm
  have hsum_eq :
      ∑ k ∈ Finset.univ, μ k * ∑ j : ι,
        σ k j * (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j =
        ∑ k ∈ Finset.univ, μ k * r := by
    rw [hQ_val, ← Finset.sum_mul, hμ_sum, one_mul]
  have hi_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp hsum_eq i (Finset.mem_univ i)
  have hinner_eq :
      ∑ j : ι, σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j = r :=
    mul_left_cancel₀ (hμ_pos i).ne' hi_eq
  have hnorm_le_r : ‖(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ ≤ r := by
    rw [← hQ_norm]
    exact (opNorm_piLp_one_le_iff Q (norm_nonneg Q)).mp le_rfl i
  have hinner_le_norm :
      ∑ j : ι, σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j ≤
        ∑ j : ι, |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j
        ≤ |σ i j * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := le_abs_self _
      _ = |σ i j| * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := abs_mul _ _
      _ ≤ 1 * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| :=
          mul_le_mul_of_nonneg_right (hσ_abs i j) (abs_nonneg _)
      _ = |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp j| := one_mul _
  have hnorm_eq : ‖(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ))‖ = r := by
    refine le_antisymm hnorm_le_r ?_
    rw [PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs]
    linarith
  refine ⟨hnorm_eq, fun j ↦ ?_⟩
  have hsum_j :
      ∑ l ∈ Finset.univ, σ i l * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l =
        ∑ l ∈ Finset.univ, |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l| := by
    rw [hinner_eq, ← hnorm_eq, PiLp.norm_eq_of_L1]
    simp [Real.norm_eq_abs]
  exact (Finset.sum_eq_sum_iff_of_le fun l _ ↦ by
    calc σ i l * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l
        ≤ |σ i l * (Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l| := le_abs_self _
      _ = |σ i l| * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l| := abs_mul _ _
      _ ≤ 1 * |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l| :=
          mul_le_mul_of_nonneg_right (hσ_abs i l) (abs_nonneg _)
      _ = |(Q (PiLp.single 1 i 1) : PiLp 1 (fun _ : ι ↦ ℝ)).ofLp l| := one_mul _).mp
    hsum_j j (Finset.mem_univ j)

private lemma finBlockLt {N m : ℕ} (j : Fin N) (r : Fin m) : j.1 * m + r.1 < N * m :=
  (Nat.add_lt_add_left r.2 (j.1 * m)).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m j.2)

private lemma duplicationRetraction_piLp_single {N m : ℕ} (hm : 0 < m) (k : Fin (N * m)) :
    duplicationRetraction ℝ N m hm (PiLp.single 1 k 1) =
      PiLp.single 1 ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ 1 := by
  ext j
  rw [duplicationRetraction_apply_ofLp]
  simp only [PiLp.single_apply]
  by_cases hj : j = ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
  · subst hj
    have hr₀ : ⟨k.1 % m, Nat.mod_lt k.1 hm⟩ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨k.1 % m, Nat.mod_lt k.1 hm⟩]
    · have hidx : (⟨(k.1 / m) * m + (⟨k.1 % m, Nat.mod_lt k.1 hm⟩ : Fin m).1,
          finBlockLt ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
            ⟨k.1 % m, Nat.mod_lt k.1 hm⟩⟩ : Fin (N * m)) = k := by
        apply Fin.ext
        change (k.1 / m) * m + k.1 % m = k.1
        rw [mul_comm, Nat.div_add_mod]
      simp [hidx]
    · intro r _ hr
      have hne : (⟨(k.1 / m) * m + r.1,
          finBlockLt ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ r⟩ : Fin (N * m)) ≠ k := by
        intro heq
        apply hr
        apply Fin.ext
        have hval := congrArg Fin.val heq
        change (k.1 / m) * m + r.1 = k.1 at hval
        have hmod := congrArg (· % m) hval
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2] at hmod
        exact hmod
      simp [hne]
    · intro hnot; exact absurd hr₀ hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨j.1 * m + r.1, finBlockLt j r⟩ : Fin (N * m)) ≠ k := by
      intro heq
      apply hj
      apply Fin.ext
      have hval := congrArg Fin.val heq
      change j.1 * m + r.1 = k.1 at hval
      have hdiv := congrArg (· / m) hval
      rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero] at hdiv
      exact hdiv
    simp [hne]

/-- **Chalmers–Metcalf extremal column equations under coordinate duplication**: any minimal
projection `Q` onto `duplicatedSubspace W m hm` satisfies the same block-level norm and sign
alignment equations `(σ ⟨k / m, _⟩ j) * (y k)_j = |(y k)_j|` where `Q e_k = D_m (y k)`. -/
theorem chalmersMetcalf_duplicated_minimalProjection_row_eq {N : ℕ}
    (W : Submodule ℝ (PiLp 1 (fun _ : Fin N ↦ ℝ)))
    (P₀ : PiLp 1 (fun _ : Fin N ↦ ℝ) →L[ℝ] W) (hP₀ : ∀ y : W, P₀ y = y)
    {r : ℝ} (hr : 0 < r) (μ : Fin N → ℝ) (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i : Fin N, μ i = 1)
    (σ : Fin N → Fin N → ℝ) (hσ_abs : ∀ i j, |σ i j| ≤ 1)
    (hσ_align : ∀ i j,
      σ i j * (P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j =
        |(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j|)
    (hP₀_row : ∀ i, ‖(P₀ (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin N ↦ ℝ))‖ = r)
    (hCM_mem : ∀ y : W,
      WithLp.toLp 1 (fun i ↦
        μ i * ∑ j : Fin N, σ i j * (y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j) ∈ W)
    {m : ℕ} (hm : 0 < m)
    {Q : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ) →L[ℝ] duplicatedSubspace W m hm}
    (hQ : isMinimalProjection (duplicatedSubspace W m hm) Q) (k : Fin (N * m)) :
    let y : W := (duplicatedSubspaceEquiv W m hm).symm (Q (PiLp.single 1 k 1))
    ‖(y : PiLp 1 (fun _ : Fin N ↦ ℝ))‖ = r ∧
      ∀ j : Fin N,
        σ ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩ j *
            (y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j =
          |(y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j| := by
  let idx : Fin (N * m) → Fin N := fun t ↦ ⟨t.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr t.2⟩
  let μ' : Fin (N * m) → ℝ := fun t ↦ μ (idx t) / (m : ℝ)
  let σ' : Fin (N * m) → Fin (N * m) → ℝ := fun t s ↦ σ (idx t) (idx s)
  let P₀' := duplicatedProjection W m hm P₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hμ'_pos : ∀ t : Fin (N * m), 0 < μ' t := fun t ↦ div_pos (hμ_pos (idx t)) hm_pos
  have hμ'_sum : ∑ t : Fin (N * m), μ' t = 1 := by
    let e : Fin N × Fin m ≃ Fin (N * m) :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1,
          (Nat.add_lt_add_left p.2.2 (p.1.1 * m)).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m p.1.2)⟩
        invFun := fun t ↦ (idx t, ⟨t.1 % m, Nat.mod_lt t.1 hm⟩)
        left_inv := fun ⟨j, s⟩ ↦ Prod.ext
          (Fin.ext <| by
            change (j.1 * m + s.1) / m = j.1
            rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero])
          (Fin.ext <| by
            change (j.1 * m + s.1) % m = s.1
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2])
        right_inv := fun t ↦ Fin.ext <| by
          change (t.1 / m) * m + t.1 % m = t.1
          rw [mul_comm, Nat.div_add_mod] }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hblock : ∀ j : Fin N, ∑ s : Fin m, μ' (e (j, s)) = μ j := by
      intro j
      have hidx_e : ∀ s : Fin m, idx (e (j, s)) = j := fun s ↦ Fin.ext <| by
        change (j.1 * m + s.1) / m = j.1
        rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt s.2, add_zero]
      simp only [μ', hidx_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_eq_mul_inv, ← mul_assoc]
      rw [mul_right_comm, mul_inv_cancel₀ hm_pos.ne', one_mul]
    simp [hblock, hμ_sum]
  have hP₀'_col : ∀ t : Fin (N * m),
      (P₀' (PiLp.single 1 t 1) : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ)) =
        duplicationIsometry ℝ N m hm (P₀ (PiLp.single 1 (idx t) 1)) := by
    intro t
    rw [coe_duplicatedProjection_apply, duplicationRetraction_piLp_single hm t]
  have hσ'_align : ∀ t s : Fin (N * m),
      σ' t s * (P₀' (PiLp.single 1 t 1) : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ)).ofLp s =
        |(P₀' (PiLp.single 1 t 1) : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ)).ofLp s| := by
    intro t s
    rw [hP₀'_col t, duplicationIsometry_apply_ofLp]
    have hm_inv : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
    calc σ (idx t) (idx s) *
          ((m : ℝ)⁻¹ * (P₀ (PiLp.single 1 (idx t) 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s))
        = (m : ℝ)⁻¹ * (σ (idx t) (idx s) *
            (P₀ (PiLp.single 1 (idx t) 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s)) := by ring
      _ = (m : ℝ)⁻¹ *
            |(P₀ (PiLp.single 1 (idx t) 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s)| := by
          rw [hσ_align (idx t) (idx s)]
      _ = |(m : ℝ)⁻¹ *
            (P₀ (PiLp.single 1 (idx t) 1) : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s)| := by
          rw [abs_mul, abs_of_nonneg hm_inv]
  have hP₀'_row : ∀ t : Fin (N * m),
      ‖(P₀' (PiLp.single 1 t 1) : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ))‖ = r := by
    intro t
    rw [hP₀'_col t, LinearIsometry.norm_map, hP₀_row (idx t)]
  have hCM'_mem : ∀ w : duplicatedSubspace W m hm,
      WithLp.toLp 1 (fun t : Fin (N * m) ↦
        μ' t * ∑ s : Fin (N * m),
          σ' t s * (w : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ)).ofLp s) ∈ duplicatedSubspace W m hm := by
    rintro ⟨_, hw⟩
    rw [mem_duplicatedSubspace_iff] at hw
    obtain ⟨u, huW, rfl⟩ := hw
    let zu : PiLp 1 (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp 1 (fun i : Fin N ↦ μ i * ∑ j : Fin N, σ i j * u.ofLp j)
    rw [mem_duplicatedSubspace_iff]
    refine ⟨zu, hCM_mem ⟨u, huW⟩, ?_⟩
    ext t
    rw [duplicationIsometry_apply_ofLp]
    let e : Fin N × Fin m ≃ Fin (N * m) :=
      { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1,
          (Nat.add_lt_add_left p.2.2 (p.1.1 * m)).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m p.1.2)⟩
        invFun := fun s ↦ (idx s, ⟨s.1 % m, Nat.mod_lt s.1 hm⟩)
        left_inv := fun ⟨j, r⟩ ↦ Prod.ext
          (Fin.ext <| by
            change (j.1 * m + r.1) / m = j.1
            rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero])
          (Fin.ext <| by
            change (j.1 * m + r.1) % m = r.1
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2])
        right_inv := fun s ↦ Fin.ext <| by
          change (s.1 / m) * m + s.1 % m = s.1
          rw [mul_comm, Nat.div_add_mod] }
    have hinner : ∑ s : Fin (N * m), σ' t s * (duplicationIsometry ℝ N m hm u).ofLp s =
        ∑ j : Fin N, σ (idx t) j * u.ofLp j := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx_e : ∀ r : Fin m,
          (⟨(e (j, r)).1 / m, (Nat.div_lt_iff_lt_mul hm).mpr (e (j, r)).2⟩ : Fin N) = j :=
        fun r ↦ Fin.ext <| by
          change (j.1 * m + r.1) / m = j.1
          rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
      simp only [σ', idx, duplicationIsometry_apply_ofLp, hidx_e]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_left_comm (m : ℝ), ← mul_assoc (m : ℝ), mul_inv_cancel₀ hm_pos.ne', one_mul]
    change (m : ℝ)⁻¹ * (μ (idx t) * ∑ j : Fin N, σ (idx t) j * u.ofLp j) =
      (μ (idx t) / (m : ℝ)) * ∑ s : Fin (N * m), σ' t s * (duplicationIsometry ℝ N m hm u).ofLp s
    rw [hinner]
    ring
  obtain ⟨hQ_norm, hQ_sign⟩ :=
    chalmersMetcalf_minimalProjection_row_eq (duplicatedSubspace W m hm) P₀'
      (duplicatedProjection_apply_self hP₀) hr μ' hμ'_pos hμ'_sum σ'
      (fun t s ↦ hσ_abs (idx t) (idx s)) hσ'_align hP₀'_row hCM'_mem hQ k
  dsimp only
  let y : W := (duplicatedSubspaceEquiv W m hm).symm (Q (PiLp.single 1 k 1))
  have hy_eq : (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : Fin (N * m) ↦ ℝ)) =
      duplicationIsometry ℝ N m hm y := by
    have h := congrArg Subtype.val
      ((duplicatedSubspaceEquiv W m hm).apply_symm_apply (Q (PiLp.single 1 k 1)))
    rw [coe_duplicatedSubspaceEquiv_apply] at h
    exact h.symm
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [← (duplicationIsometry ℝ N m hm).norm_map, ← hy_eq]
    exact hQ_norm
  · let s₀ : Fin (N * m) := ⟨j.1 * m + 0, by
      simpa using (Nat.mul_lt_mul_right hm).mpr j.2⟩
    have hidx_s₀ : idx s₀ = j := Fin.ext <| by
      change (j.1 * m + 0) / m = j.1
      rw [add_zero, Nat.mul_div_cancel j.1 hm]
    have hsign_s₀ := hQ_sign s₀
    rw [hy_eq, duplicationIsometry_apply_ofLp] at hsign_s₀
    change σ (idx k) (idx s₀) * ((m : ℝ)⁻¹ * (y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s₀)) =
      |(m : ℝ)⁻¹ * (y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp (idx s₀)| at hsign_s₀
    rw [hidx_s₀, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)] at hsign_s₀
    have hmul : (m : ℝ)⁻¹ * (σ (idx k) j * (y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j) =
        (m : ℝ)⁻¹ * |(y : PiLp 1 (fun _ : Fin N ↦ ℝ)).ofLp j| := by
      linarith
    exact mul_left_cancel₀ (inv_ne_zero hm_pos.ne') hmul

end ChalmersMetcalf

/-! ### Proposition 5.1(i): Two-dimensional regular symmetric spaces in $\ell_1^8(\mathbb{R})$ -/

section TwoDim

/-- First canonical basis vector `w₁ = (a, a, -a, -a, b, b, -b, -b)` of `regSymmTwoDim a b` in
`PiLp 1 (fun _ : Fin 8 ↦ ℝ)`. -/
noncomputable def regSymmTwoDimBasis₁ (a b : ℝ) : PiLp 1 (fun _ : Fin 8 ↦ ℝ) :=
  WithLp.toLp 1 fun i : Fin 8 ↦
    match i.1 with
    | 0 | 1 => a
    | 2 | 3 => -a
    | 4 | 5 => b
    | _ => -b

/-- Second canonical basis vector `w₂ = (b, -b, b, -b, a, -a, a, -a)` of `regSymmTwoDim a b` in
`PiLp 1 (fun _ : Fin 8 ↦ ℝ)`. -/
noncomputable def regSymmTwoDimBasis₂ (a b : ℝ) : PiLp 1 (fun _ : Fin 8 ↦ ℝ) :=
  WithLp.toLp 1 fun i : Fin 8 ↦
    match i.1 with
    | 0 | 2 => b
    | 1 | 3 => -b
    | 4 | 6 => a
    | _ => -a

/-- The two-dimensional regular symmetric subspace `V_{a, b} ⊆ ℓ_1^8(ℝ)` spanned by
`regSymmTwoDimBasis₁ a b` and `regSymmTwoDimBasis₂ a b` (`Proposition 5.1(i)`). -/
noncomputable def regSymmTwoDim (a b : ℝ) : Submodule ℝ (PiLp 1 (fun _ : Fin 8 ↦ ℝ)) :=
  Submodule.span ℝ {regSymmTwoDimBasis₁ a b, regSymmTwoDimBasis₂ a b}

private lemma regSymmTwoDimBasis₁_mem (a b : ℝ) :
    regSymmTwoDimBasis₁ a b ∈ regSymmTwoDim a b :=
  Submodule.subset_span (Set.mem_insert _ _)

private lemma regSymmTwoDimBasis₂_mem (a b : ℝ) :
    regSymmTwoDimBasis₂ a b ∈ regSymmTwoDim a b :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma dot_basis₁_basis₁ (a b : ℝ) :
    ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp i =
      4 * (a ^ 2 + b ^ 2) := by
  rw [Fin.sum_univ_eight]
  simp [regSymmTwoDimBasis₁]
  ring

private lemma dot_basis₂_basis₂ (a b : ℝ) :
    ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i =
      4 * (a ^ 2 + b ^ 2) := by
  rw [Fin.sum_univ_eight]
  simp [regSymmTwoDimBasis₂]
  ring

private lemma dot_basis₁_basis₂ (a b : ℝ) :
    ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i = 0 := by
  rw [Fin.sum_univ_eight]
  simp [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]

/-- The dimension of `regSymmTwoDim a b` is `2` whenever `0 < b` and `b < a`. -/
theorem finrank_regSymmTwoDim {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    Module.finrank ℝ (regSymmTwoDim a b) = 2 := by
  have ha : 0 < a := hb.trans hab
  have hden : 4 * (a ^ 2 + b ^ 2) ≠ 0 := by positivity
  let v : Fin 2 → regSymmTwoDim a b :=
    ![⟨regSymmTwoDimBasis₁ a b, regSymmTwoDimBasis₁_mem a b⟩,
      ⟨regSymmTwoDimBasis₂ a b, regSymmTwoDimBasis₂_mem a b⟩]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0' : c 0 * (4 * (a ^ 2 + b ^ 2)) = 0 := by
      rw [Fin.sum_univ_two] at hc
      have h0 := congrArg (fun u : regSymmTwoDim a b ↦
        ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i *
          (u : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp i) hc
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
        SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
        PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at h0
      have ha1 : ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i *
          (c 0 * (regSymmTwoDimBasis₁ a b).ofLp i + c 1 * (regSymmTwoDimBasis₂ a b).ofLp i) =
          c 0 * ∑ i : Fin 8,
            (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp i +
          c 1 * ∑ i : Fin 8,
            (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [ha1, dot_basis₁_basis₁, dot_basis₁_basis₂] at h0
      linarith
    have h1' : c 1 * (4 * (a ^ 2 + b ^ 2)) = 0 := by
      have hcomm : ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
          (regSymmTwoDimBasis₁ a b).ofLp i = 0 := by
        simpa [mul_comm] using dot_basis₁_basis₂ a b
      rw [Fin.sum_univ_two] at hc
      have h1'' := congrArg (fun u : regSymmTwoDim a b ↦
        ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
          (u : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp i) hc
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Submodule.coe_add,
        SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
        PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at h1''
      have ha2 : ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
          (c 0 * (regSymmTwoDimBasis₁ a b).ofLp i + c 1 * (regSymmTwoDimBasis₂ a b).ofLp i) =
          c 0 * ∑ i : Fin 8,
            (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp i +
          c 1 * ∑ i : Fin 8,
            (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [ha2, hcomm, dot_basis₂_basis₂] at h1''
      linarith
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h0').resolve_right hden
    have hc1 : c 1 = 0 := (mul_eq_zero.mp h1').resolve_right hden
    intro i
    fin_cases i <;> assumption
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨u, hu⟩ _
    rw [regSymmTwoDim, Submodule.mem_span_pair] at hu
    obtain ⟨c₁, c₂, rfl⟩ := hu
    have heq : (⟨c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (regSymmTwoDimBasis₁_mem a b))
          (Submodule.smul_mem _ _ (regSymmTwoDimBasis₂_mem a b))⟩ : regSymmTwoDim a b) =
        c₁ • v 0 + c₂ • v 1 := Subtype.ext rfl
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact finrank_eq_card_basis (Basis.mk hli hsp)

/-- Orthogonal projection `P₀ : ℓ_1^8(ℝ) →L[ℝ] regSymmTwoDim a b` onto `regSymmTwoDim a b`. -/
noncomputable def regSymmTwoDimProj (a b : ℝ) :
    PiLp 1 (fun _ : Fin 8 ↦ ℝ) →L[ℝ] regSymmTwoDim a b :=
  let c := (4 * (a ^ 2 + b ^ 2))⁻¹
  let f : PiLp 1 (fun _ : Fin 8 ↦ ℝ) →ₗ[ℝ] regSymmTwoDim a b :=
    { toFun := fun x ↦
        (c * ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i * x.ofLp i) •
          ⟨regSymmTwoDimBasis₁ a b, regSymmTwoDimBasis₁_mem a b⟩ +
        (c * ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i * x.ofLp i) •
          ⟨regSymmTwoDimBasis₂ a b, regSymmTwoDimBasis₂_mem a b⟩
      map_add' := fun x y ↦ by
        apply Subtype.ext
        simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, add_smul, Submodule.coe_add,
          SetLike.val_smul]
        abel
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_add,
          SetLike.val_smul]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hs : ∀ w : PiLp 1 (fun _ : Fin 8 ↦ ℝ),
            ∑ j : Fin 8, w.ofLp j * (r * x.ofLp j) = r * ∑ j : Fin 8, w.ofLp j * x.ofLp j := by
          intro w
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hs, hs]
        ring }
  f.toContinuousLinearMap

private lemma regSymmTwoDimProj_apply_self {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (y : regSymmTwoDim a b) : regSymmTwoDimProj a b y = y := by
  have ha : 0 < a := hb.trans hab
  have hden : 4 * (a ^ 2 + b ^ 2) ≠ 0 := by positivity
  obtain ⟨u, hu⟩ := y
  rw [regSymmTwoDim, Submodule.mem_span_pair] at hu
  obtain ⟨c₁, c₂, rfl⟩ := hu
  apply Subtype.ext
  change ((4 * (a ^ 2 + b ^ 2))⁻¹ *
      ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i *
        (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i)) •
      regSymmTwoDimBasis₁ a b +
    ((4 * (a ^ 2 + b ^ 2))⁻¹ *
      ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
        (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i)) •
      regSymmTwoDimBasis₂ a b =
    c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b
  have hsum1 : ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i *
      (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i) =
      c₁ * (4 * (a ^ 2 + b ^ 2)) := by
    have ha1 : ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i *
        (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i) =
        c₁ * ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp i +
        c₂ * ∑ i : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ha1, dot_basis₁_basis₁, dot_basis₁_basis₂]
    ring
  have hsum2 : ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
      (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i) =
      c₂ * (4 * (a ^ 2 + b ^ 2)) := by
    have hcomm : ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
        (regSymmTwoDimBasis₁ a b).ofLp i = 0 := by
      simpa [mul_comm] using dot_basis₁_basis₂ a b
    have ha2 : ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i *
        (c₁ * (regSymmTwoDimBasis₁ a b).ofLp i + c₂ * (regSymmTwoDimBasis₂ a b).ofLp i) =
        c₁ * ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp i +
        c₂ * ∑ i : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ha2, hcomm, dot_basis₂_basis₂]
    ring
  rw [hsum1, hsum2, mul_left_comm _ c₁ _, inv_mul_cancel₀ hden, mul_one,
    mul_left_comm _ c₂ _, inv_mul_cancel₀ hden, mul_one]

private lemma regSymmTwoDimProj_single_coord (a b : ℝ) (i j : Fin 8) :
    (regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j =
      ((regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp j +
        (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp j) /
        (4 * (a ^ 2 + b ^ 2)) := by
  change ((4 * (a ^ 2 + b ^ 2))⁻¹ *
      ∑ k : Fin 8, (regSymmTwoDimBasis₁ a b).ofLp k *
        (Pi.single (M := fun _ : Fin 8 ↦ ℝ) i (1 : ℝ) k)) *
      (regSymmTwoDimBasis₁ a b).ofLp j +
    ((4 * (a ^ 2 + b ^ 2))⁻¹ *
      ∑ k : Fin 8, (regSymmTwoDimBasis₂ a b).ofLp k *
        (Pi.single (M := fun _ : Fin 8 ↦ ℝ) i (1 : ℝ) k)) *
      (regSymmTwoDimBasis₂ a b).ofLp j = _
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, div_eq_inv_mul]
  ring

private noncomputable def twoDimRowVec (a b : ℝ) (i : Fin 8) : ℝ × ℝ :=
  ((regSymmTwoDimBasis₁ a b).ofLp i, (regSymmTwoDimBasis₂ a b).ofLp i)

private noncomputable def twoDimSignMat (a b : ℝ) (i j : Fin 8) : ℝ :=
  let u := twoDimRowVec a b i
  let v := twoDimRowVec a b j
  let d := u.1 * v.1 + u.2 * v.2
  let s := Real.sign ((u.1 * u.2) * (u.1 ^ 2 - u.2 ^ 2))
  if d ≠ 0 then Real.sign d
  else if v = (s * u.2, -(s * u.1)) then
    (a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)
  else
    -((a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2))

private lemma twoDim_gamma_abs_lt_one {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    |(a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)| < 1 := by
  have ha : 0 < a := hb.trans hab
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> nlinarith

private lemma twoDimSignMat_abs_le_one {a b : ℝ} (hb : 0 < b) (hab : b < a) (i j : Fin 8) :
    |twoDimSignMat a b i j| ≤ 1 := by
  dsimp only [twoDimSignMat]
  split_ifs with h1 h2
  · rcases Real.sign_apply_eq _ with hs | hs | hs <;> rw [hs] <;> norm_num
  · exact (twoDim_gamma_abs_lt_one hb hab).le
  · rw [abs_neg]
    exact (twoDim_gamma_abs_lt_one hb hab).le

private lemma twoDimSignMat_abs_lt_one_of_dot_eq_zero {a b : ℝ} (hb : 0 < b) (hab : b < a)
    {i j : Fin 8} (hdot : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0) :
    |twoDimSignMat a b i j| < 1 := by
  dsimp only [twoDimSignMat]
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd hdot h0)]
  split_ifs
  · exact twoDim_gamma_abs_lt_one hb hab
  · rw [abs_neg]
    exact twoDim_gamma_abs_lt_one hb hab

private lemma twoDimSignMat_align {a b : ℝ} (i j : Fin 8) :
    twoDimSignMat a b i j *
        (regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j =
      |(regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j| := by
  rw [regSymmTwoDimProj_single_coord]
  have hden : 0 ≤ 4 * (a ^ 2 + b ^ 2) := by positivity
  set d := (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
    (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2
  have hcoord : ((regSymmTwoDimBasis₁ a b).ofLp i * (regSymmTwoDimBasis₁ a b).ofLp j +
      (regSymmTwoDimBasis₂ a b).ofLp i * (regSymmTwoDimBasis₂ a b).ofLp j) /
      (4 * (a ^ 2 + b ^ 2)) = d / (4 * (a ^ 2 + b ^ 2)) := rfl
  rw [hcoord, abs_div, abs_of_nonneg hden]
  dsimp only [twoDimSignMat]
  by_cases hd : d = 0
  · simp [hd]
  · rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hd h0), ← mul_div_assoc]
    have hsign : Real.sign d * d = |d| := by
      rcases lt_trichotomy d 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · exact absurd heq hd
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
    rw [hsign]

private lemma regSymmTwoDimProj_row_norm {a b : ℝ} (hb : 0 < b) (hab : b < a) (i : Fin 8) :
    ‖(regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ))‖ =
      (a ^ 2 + a * b) / (a ^ 2 + b ^ 2) := by
  have ha : 0 < a := hb.trans hab
  have hden : 0 < 4 * (a ^ 2 + b ^ 2) := by positivity
  have hden2 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_eight]
  simp only [Real.norm_eq_abs, regSymmTwoDimProj_single_coord, abs_div, abs_of_pos hden]
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
  have ha1 : |a * a + b * b| = a ^ 2 + b ^ 2 := by rw [abs_of_pos (by positivity)]; ring
  have ha2 : |a * a + -(b * b)| = a ^ 2 - b ^ 2 := by rw [abs_of_pos (by nlinarith)]; ring
  have ha3 : |-(a * a) + b * b| = a ^ 2 - b ^ 2 := by rw [abs_of_neg (by nlinarith)]; ring
  have ha4 : |-(a * a) + -(b * b)| = a ^ 2 + b ^ 2 := by rw [abs_of_neg (by nlinarith)]; ring
  have ha5 : |a * b + b * a| = 2 * a * b := by rw [abs_of_pos (by positivity)]; ring
  have ha6 : |a * b + -(b * a)| = 0 := by rw [show a * b + -(b * a) = 0 by ring, abs_zero]
  have ha7 : |-(a * b) + b * a| = 0 := by rw [show -(a * b) + b * a = 0 by ring, abs_zero]
  have ha8 : |-(a * b) + -(b * a)| = 2 * a * b := by rw [abs_of_neg (by nlinarith)]; ring
  have hb1 : |b * a + a * b| = 2 * a * b := by rw [abs_of_pos (by positivity)]; ring
  have hb2 : |b * a + -(a * b)| = 0 := by rw [show b * a + -(a * b) = 0 by ring, abs_zero]
  have hb3 : |-(b * a) + a * b| = 0 := by rw [show -(b * a) + a * b = 0 by ring, abs_zero]
  have hb4 : |-(b * a) + -(a * b)| = 2 * a * b := by rw [abs_of_neg (by nlinarith)]; ring
  have hb5 : |b * b + a * a| = a ^ 2 + b ^ 2 := by rw [abs_of_pos (by positivity)]; ring
  have hb6 : |b * b + -(a * a)| = a ^ 2 - b ^ 2 := by rw [abs_of_neg (by nlinarith)]; ring
  have hb7 : |-(b * b) + a * a| = a ^ 2 - b ^ 2 := by rw [abs_of_pos (by nlinarith)]; ring
  have hb8 : |-(b * b) + -(a * a)| = a ^ 2 + b ^ 2 := by rw [abs_of_neg (by nlinarith)]; ring
  have hnum : ∀ k : Fin 8,
      |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 0 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 0| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 1 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 1| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 2 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 2| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 3 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 3| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 4 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 4| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 5 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 5| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 6 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 6| +
        |(regSymmTwoDimBasis₁ a b).ofLp k * (regSymmTwoDimBasis₁ a b).ofLp 7 +
          (regSymmTwoDimBasis₂ a b).ofLp k * (regSymmTwoDimBasis₂ a b).ofLp 7| =
        4 * (a ^ 2 + a * b) := by
    intro k
    fin_cases k
    · dsimp only; simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.zero_eta, Fin.isValue]
      norm_num; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]; ring
    · dsimp only; simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.mk_one, Fin.isValue]
      norm_num; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; ring
    · dsimp only
      simp only [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, Fin.reduceFinMk, Fin.isValue]
      norm_num; rw [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]; ring
  rw [hnum i]
  field_simp

private lemma twoDimSignMat_of_pos {a b : ℝ} {i j : Fin 8}
    (h : 0 < (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2) :
    twoDimSignMat a b i j = 1 := by
  dsimp only [twoDimSignMat]
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h.ne' h0), Real.sign_of_pos h]

private lemma twoDimSignMat_of_neg {a b : ℝ} {i j : Fin 8}
    (h : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 < 0) :
    twoDimSignMat a b i j = -1 := by
  dsimp only [twoDimSignMat]
  rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd h.ne h0), Real.sign_of_neg h]

private lemma twoDimSignMat_of_rot_pos {a b : ℝ} {i j : Fin 8}
    (hdot : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0)
    (hs : 0 < ((twoDimRowVec a b i).1 * (twoDimRowVec a b i).2) *
      ((twoDimRowVec a b i).1 ^ 2 - (twoDimRowVec a b i).2 ^ 2))
    (hrot : twoDimRowVec a b j = ((twoDimRowVec a b i).2, -(twoDimRowVec a b i).1)) :
    twoDimSignMat a b i j = (a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2) := by
  dsimp only [twoDimSignMat]
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd hdot h0), Real.sign_of_pos hs, one_mul, one_mul,
    ite_eq_left_iff.mpr (fun h0 ↦ absurd hrot h0)]

private lemma twoDimSignMat_of_neg_rot_pos {a b : ℝ} {i j : Fin 8}
    (hdot : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0)
    (hs : 0 < ((twoDimRowVec a b i).1 * (twoDimRowVec a b i).2) *
      ((twoDimRowVec a b i).1 ^ 2 - (twoDimRowVec a b i).2 ^ 2))
    (hrot : twoDimRowVec a b j ≠ ((twoDimRowVec a b i).2, -(twoDimRowVec a b i).1)) :
    twoDimSignMat a b i j = -((a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)) := by
  dsimp only [twoDimSignMat]
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd hdot h0), Real.sign_of_pos hs, one_mul, one_mul,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hrot)]

private lemma twoDimSignMat_of_rot_neg {a b : ℝ} {i j : Fin 8}
    (hdot : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0)
    (hs : ((twoDimRowVec a b i).1 * (twoDimRowVec a b i).2) *
      ((twoDimRowVec a b i).1 ^ 2 - (twoDimRowVec a b i).2 ^ 2) < 0)
    (hrot : twoDimRowVec a b j = (-(twoDimRowVec a b i).2, (twoDimRowVec a b i).1)) :
    twoDimSignMat a b i j = (a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2) := by
  dsimp only [twoDimSignMat]
  have hrot' : twoDimRowVec a b j =
      (-1 * (twoDimRowVec a b i).2, -(-1 * (twoDimRowVec a b i).1)) := by
    rw [hrot]; ring_nf
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd hdot h0), Real.sign_of_neg hs,
    ite_eq_left_iff.mpr (fun h0 ↦ absurd hrot' h0)]

private lemma twoDimSignMat_of_neg_rot_neg {a b : ℝ} {i j : Fin 8}
    (hdot : (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
      (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0)
    (hs : ((twoDimRowVec a b i).1 * (twoDimRowVec a b i).2) *
      ((twoDimRowVec a b i).1 ^ 2 - (twoDimRowVec a b i).2 ^ 2) < 0)
    (hrot : twoDimRowVec a b j ≠ (-(twoDimRowVec a b i).2, (twoDimRowVec a b i).1)) :
    twoDimSignMat a b i j = -((a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)) := by
  dsimp only [twoDimSignMat]
  have hrot' : twoDimRowVec a b j ≠
      (-1 * (twoDimRowVec a b i).2, -(-1 * (twoDimRowVec a b i).1)) := by
    intro h; apply hrot; rw [h]; ring_nf
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd hdot h0), Real.sign_of_neg hs,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hrot')]

private lemma twoDim_dual_sum_row_eval {a b : ℝ} (hb : 0 < b) (hab : b < a) (i : Fin 8)
    (h0 : twoDimSignMat a b i 0 * (regSymmTwoDimBasis₁ a b).ofLp 0 +
      twoDimSignMat a b i 1 * (regSymmTwoDimBasis₁ a b).ofLp 1 +
      twoDimSignMat a b i 2 * (regSymmTwoDimBasis₁ a b).ofLp 2 +
      twoDimSignMat a b i 3 * (regSymmTwoDimBasis₁ a b).ofLp 3 +
      twoDimSignMat a b i 4 * (regSymmTwoDimBasis₁ a b).ofLp 4 +
      twoDimSignMat a b i 5 * (regSymmTwoDimBasis₁ a b).ofLp 5 +
      twoDimSignMat a b i 6 * (regSymmTwoDimBasis₁ a b).ofLp 6 +
      twoDimSignMat a b i 7 * (regSymmTwoDimBasis₁ a b).ofLp 7 =
      (4 * (a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) * (regSymmTwoDimBasis₁ a b).ofLp i)
    (h1 : twoDimSignMat a b i 0 * (regSymmTwoDimBasis₂ a b).ofLp 0 +
      twoDimSignMat a b i 1 * (regSymmTwoDimBasis₂ a b).ofLp 1 +
      twoDimSignMat a b i 2 * (regSymmTwoDimBasis₂ a b).ofLp 2 +
      twoDimSignMat a b i 3 * (regSymmTwoDimBasis₂ a b).ofLp 3 +
      twoDimSignMat a b i 4 * (regSymmTwoDimBasis₂ a b).ofLp 4 +
      twoDimSignMat a b i 5 * (regSymmTwoDimBasis₂ a b).ofLp 5 +
      twoDimSignMat a b i 6 * (regSymmTwoDimBasis₂ a b).ofLp 6 +
      twoDimSignMat a b i 7 * (regSymmTwoDimBasis₂ a b).ofLp 7 =
      (4 * (a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) * (regSymmTwoDimBasis₂ a b).ofLp i) :
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₁ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₁ a b).ofLp i) ∧
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₂ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₂ a b).ofLp i) := by
  have ha : 0 < a := hb.trans hab
  have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [Fin.sum_univ_eight, Fin.sum_univ_eight, h0, h1]
  constructor <;> (field_simp; ring)

private lemma twoDim_dual_sum_row_of_vals {a b : ℝ} (hb : 0 < b) (hab : b < a) (i : Fin 8)
    {s0 s1 s2 s3 s4 s5 s6 s7 : ℝ}
    (hs0 : twoDimSignMat a b i 0 = s0) (hs1 : twoDimSignMat a b i 1 = s1)
    (hs2 : twoDimSignMat a b i 2 = s2) (hs3 : twoDimSignMat a b i 3 = s3)
    (hs4 : twoDimSignMat a b i 4 = s4) (hs5 : twoDimSignMat a b i 5 = s5)
    (hs6 : twoDimSignMat a b i 6 = s6) (hs7 : twoDimSignMat a b i 7 = s7)
    (h0 : s0 * (regSymmTwoDimBasis₁ a b).ofLp 0 + s1 * (regSymmTwoDimBasis₁ a b).ofLp 1 +
      s2 * (regSymmTwoDimBasis₁ a b).ofLp 2 + s3 * (regSymmTwoDimBasis₁ a b).ofLp 3 +
      s4 * (regSymmTwoDimBasis₁ a b).ofLp 4 + s5 * (regSymmTwoDimBasis₁ a b).ofLp 5 +
      s6 * (regSymmTwoDimBasis₁ a b).ofLp 6 + s7 * (regSymmTwoDimBasis₁ a b).ofLp 7 =
      (4 * (a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) * (regSymmTwoDimBasis₁ a b).ofLp i)
    (h1 : s0 * (regSymmTwoDimBasis₂ a b).ofLp 0 + s1 * (regSymmTwoDimBasis₂ a b).ofLp 1 +
      s2 * (regSymmTwoDimBasis₂ a b).ofLp 2 + s3 * (regSymmTwoDimBasis₂ a b).ofLp 3 +
      s4 * (regSymmTwoDimBasis₂ a b).ofLp 4 + s5 * (regSymmTwoDimBasis₂ a b).ofLp 5 +
      s6 * (regSymmTwoDimBasis₂ a b).ofLp 6 + s7 * (regSymmTwoDimBasis₂ a b).ofLp 7 =
      (4 * (a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) * (regSymmTwoDimBasis₂ a b).ofLp i) :
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₁ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₁ a b).ofLp i) ∧
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₂ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₂ a b).ofLp i) :=
  twoDim_dual_sum_row_eval hb hab i
    (by rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]; exact h0)
    (by rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]; exact h1)

private lemma pos_of_eq_ring {x y : ℝ} (h : x = y) (hy : 0 < y) : 0 < x := h ▸ hy

private lemma neg_of_eq_ring {x y : ℝ} (h : x = -y) (hy : 0 < y) : x < 0 := by linarith

private lemma sign_of_val_pos {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (h : 0 < x₁ * x₂ + y₁ * y₂) : twoDimSignMat a b u v = 1 :=
  twoDimSignMat_of_pos (by rw [hu, hv]; exact h)

private lemma sign_of_val_neg {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (h : x₁ * x₂ + y₁ * y₂ < 0) : twoDimSignMat a b u v = -1 :=
  twoDimSignMat_of_neg (by rw [hu, hv]; exact h)

private lemma sign_of_val_rot_pos {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (horth : x₁ * x₂ + y₁ * y₂ = 0) (hs : 0 < x₁ * y₁ * (x₁ ^ 2 - y₁ ^ 2))
    (hrot : (x₂, y₂) = (y₁, -x₁)) :
    twoDimSignMat a b u v = (a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2) :=
  twoDimSignMat_of_rot_pos (by rw [hu, hv]; exact horth) (by rw [hu]; exact hs)
    (by rw [hu, hv]; exact hrot)

private lemma sign_of_val_neg_rot_pos {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (horth : x₁ * x₂ + y₁ * y₂ = 0) (hs : 0 < x₁ * y₁ * (x₁ ^ 2 - y₁ ^ 2))
    (hrot : (x₂, y₂) ≠ (y₁, -x₁)) :
    twoDimSignMat a b u v = -((a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)) :=
  twoDimSignMat_of_neg_rot_pos (by rw [hu, hv]; exact horth) (by rw [hu]; exact hs)
    (by rw [hu, hv]; exact hrot)

private lemma sign_of_val_rot_neg {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (horth : x₁ * x₂ + y₁ * y₂ = 0) (hs : x₁ * y₁ * (x₁ ^ 2 - y₁ ^ 2) < 0)
    (hrot : (x₂, y₂) = (-y₁, x₁)) :
    twoDimSignMat a b u v = (a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2) :=
  twoDimSignMat_of_rot_neg (by rw [hu, hv]; exact horth) (by rw [hu]; exact hs)
    (by rw [hu, hv]; exact hrot)

private lemma sign_of_val_neg_rot_neg {a b x₁ y₁ x₂ y₂ : ℝ} {u v : Fin 8}
    (hu : twoDimRowVec a b u = (x₁, y₁)) (hv : twoDimRowVec a b v = (x₂, y₂))
    (horth : x₁ * x₂ + y₁ * y₂ = 0) (hs : x₁ * y₁ * (x₁ ^ 2 - y₁ ^ 2) < 0)
    (hrot : (x₂, y₂) ≠ (-y₁, x₁)) :
    twoDimSignMat a b u v = -((a ^ 2 - b ^ 2 - 2 * a * b) / (a ^ 2 + b ^ 2)) :=
  twoDimSignMat_of_neg_rot_neg (by rw [hu, hv]; exact horth) (by rw [hu]; exact hs)
    (by rw [hu, hv]; exact hrot)

private lemma twoDim_dual_sum_row {a b : ℝ} (hb : 0 < b) (hab : b < a) (i : Fin 8) :
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₁ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₁ a b).ofLp i) ∧
    ((1 / 8 : ℝ) * ∑ j : Fin 8, twoDimSignMat a b i j * (regSymmTwoDimBasis₂ a b).ofLp j =
      ((a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))) * (regSymmTwoDimBasis₂ a b).ofLp i) := by
  have ha : 0 < a := hb.trans hab
  have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hba_pos : 0 < b * a := mul_pos hb ha
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb
  have ha2b2_sum : 0 < a ^ 2 + b ^ 2 := add_pos ha2_pos hb2_pos
  have ha2b2_diff : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have h2ab : 0 < a * b + b * a := add_pos hab_pos hba_pos
  have hsign_ab : 0 < a * b * (a ^ 2 - b ^ 2) := mul_pos hab_pos ha2b2_diff
  have hsign_ba : 0 < b * a * (a ^ 2 - b ^ 2) := mul_pos hba_pos ha2b2_diff
  have r0 : twoDimRowVec a b 0 = (a, b) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r1 : twoDimRowVec a b 1 = (a, -b) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r2 : twoDimRowVec a b 2 = (-a, b) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r3 : twoDimRowVec a b 3 = (-a, -b) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r4 : twoDimRowVec a b 4 = (b, a) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r5 : twoDimRowVec a b 5 = (b, -a) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have r6 : twoDimRowVec a b 6 = (-b, a) := by
    simp only [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂, WithLp.ofLp_toLp]; norm_num
  have r7 : twoDimRowVec a b 7 = (-b, -a) := by
    simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]
  have b1 : (regSymmTwoDimBasis₁ a b).ofLp 0 = a ∧ (regSymmTwoDimBasis₁ a b).ofLp 1 = a ∧
      (regSymmTwoDimBasis₁ a b).ofLp 2 = -a ∧ (regSymmTwoDimBasis₁ a b).ofLp 3 = -a ∧
      (regSymmTwoDimBasis₁ a b).ofLp 4 = b ∧ (regSymmTwoDimBasis₁ a b).ofLp 5 = b ∧
      (regSymmTwoDimBasis₁ a b).ofLp 6 = -b ∧ (regSymmTwoDimBasis₁ a b).ofLp 7 = -b :=
    ⟨congrArg Prod.fst r0, congrArg Prod.fst r1, congrArg Prod.fst r2, congrArg Prod.fst r3,
     congrArg Prod.fst r4, congrArg Prod.fst r5, congrArg Prod.fst r6, congrArg Prod.fst r7⟩
  have b2 : (regSymmTwoDimBasis₂ a b).ofLp 0 = b ∧ (regSymmTwoDimBasis₂ a b).ofLp 1 = -b ∧
      (regSymmTwoDimBasis₂ a b).ofLp 2 = b ∧ (regSymmTwoDimBasis₂ a b).ofLp 3 = -b ∧
      (regSymmTwoDimBasis₂ a b).ofLp 4 = a ∧ (regSymmTwoDimBasis₂ a b).ofLp 5 = -a ∧
      (regSymmTwoDimBasis₂ a b).ofLp 6 = a ∧ (regSymmTwoDimBasis₂ a b).ofLp 7 = -a :=
    ⟨congrArg Prod.snd r0, congrArg Prod.snd r1, congrArg Prod.snd r2, congrArg Prod.snd r3,
     congrArg Prod.snd r4, congrArg Prod.snd r5, congrArg Prod.snd r6, congrArg Prod.snd r7⟩
  fin_cases i
  · exact twoDim_dual_sum_row_of_vals hb hab 0
      (sign_of_val_pos r0 r0 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r0 r1 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r0 r2 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r0 r3 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r0 r4 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_rot_pos r0 r5 (by ring) (pos_of_eq_ring (by ring) hsign_ab) (by simp))
      (sign_of_val_neg_rot_pos r0 r6 (by ring) (pos_of_eq_ring (by ring) hsign_ab)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_neg r0 r7 (neg_of_eq_ring (by ring) h2ab))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 1
      (sign_of_val_pos r1 r0 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r1 r1 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r1 r2 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r1 r3 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_rot_neg r1 r4 (by ring) (neg_of_eq_ring (by ring) hsign_ab) (by simp))
      (sign_of_val_pos r1 r5 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg r1 r6 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg_rot_neg r1 r7 (by ring) (neg_of_eq_ring (by ring) hsign_ab)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 2
      (sign_of_val_neg r2 r0 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r2 r1 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r2 r2 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r2 r3 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg_rot_neg r2 r4 (by ring) (neg_of_eq_ring (by ring) hsign_ab)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_neg r2 r5 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_pos r2 r6 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_rot_neg r2 r7 (by ring) (neg_of_eq_ring (by ring) hsign_ab) (by simp))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 3
      (sign_of_val_neg r3 r0 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r3 r1 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r3 r2 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r3 r3 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r3 r4 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg_rot_pos r3 r5 (by ring) (pos_of_eq_ring (by ring) hsign_ab)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_rot_pos r3 r6 (by ring) (pos_of_eq_ring (by ring) hsign_ab) (by simp))
      (sign_of_val_pos r3 r7 (pos_of_eq_ring (by ring) h2ab))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 4
      (sign_of_val_pos r4 r0 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg_rot_neg r4 r1 (by ring) (neg_of_eq_ring (by ring) hsign_ba)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_rot_neg r4 r2 (by ring) (neg_of_eq_ring (by ring) hsign_ba) (by simp))
      (sign_of_val_neg r4 r3 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_pos r4 r4 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r4 r5 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r4 r6 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r4 r7 (neg_of_eq_ring (by ring) ha2b2_sum))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 5
      (sign_of_val_neg_rot_pos r5 r0 (by ring) (pos_of_eq_ring (by ring) hsign_ba)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_pos r5 r1 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg r5 r2 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_rot_pos r5 r3 (by ring) (pos_of_eq_ring (by ring) hsign_ba) (by simp))
      (sign_of_val_neg r5 r4 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r5 r5 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r5 r6 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r5 r7 (pos_of_eq_ring (by ring) ha2b2_diff))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 6
      (sign_of_val_rot_pos r6 r0 (by ring) (pos_of_eq_ring (by ring) hsign_ba) (by simp))
      (sign_of_val_neg r6 r1 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_pos r6 r2 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg_rot_pos r6 r3 (by ring) (pos_of_eq_ring (by ring) hsign_ba)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_pos r6 r4 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r6 r5 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r6 r6 (pos_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_neg r6 r7 (neg_of_eq_ring (by ring) ha2b2_diff))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)
  · exact twoDim_dual_sum_row_of_vals hb hab 7
      (sign_of_val_neg r7 r0 (neg_of_eq_ring (by ring) h2ab))
      (sign_of_val_rot_neg r7 r1 (by ring) (neg_of_eq_ring (by ring) hsign_ba) (by simp))
      (sign_of_val_neg_rot_neg r7 r2 (by ring) (neg_of_eq_ring (by ring) hsign_ba)
        (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp at h1; linarith))
      (sign_of_val_pos r7 r3 (pos_of_eq_ring (by ring) h2ab))
      (sign_of_val_neg r7 r4 (neg_of_eq_ring (by ring) ha2b2_sum))
      (sign_of_val_pos r7 r5 (pos_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_neg r7 r6 (neg_of_eq_ring (by ring) ha2b2_diff))
      (sign_of_val_pos r7 r7 (pos_of_eq_ring (by ring) ha2b2_sum))
      (by simp only [b1]; field_simp; ring)
      (by simp only [b2]; field_simp; ring)

private lemma twoDim_chalmersMetcalf_mem {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (y : regSymmTwoDim a b) :
    WithLp.toLp 1 (fun i : Fin 8 ↦
      (1 / 8 : ℝ) * ∑ j : Fin 8,
        twoDimSignMat a b i j * (y : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j) ∈
      regSymmTwoDim a b := by
  obtain ⟨u, hu⟩ := y
  rw [regSymmTwoDim, Submodule.mem_span_pair] at hu
  obtain ⟨c₁, c₂, rfl⟩ := hu
  let α := (a ^ 2 + a * b) / (2 * (a ^ 2 + b ^ 2))
  have heq : WithLp.toLp 1 (fun i : Fin 8 ↦
      (1 / 8 : ℝ) * ∑ j : Fin 8,
        twoDimSignMat a b i j *
          (c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp j) =
      (c₁ * α) • regSymmTwoDimBasis₁ a b + (c₂ * α) • regSymmTwoDimBasis₂ a b := by
    ext i
    have hrow := twoDim_dual_sum_row hb hab i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : (1 / 8 : ℝ) * ∑ j : Fin 8,
        twoDimSignMat a b i j * (c₁ * (regSymmTwoDimBasis₁ a b).ofLp j) =
        c₁ * ((1 / 8 : ℝ) * ∑ j : Fin 8,
          twoDimSignMat a b i j * (regSymmTwoDimBasis₁ a b).ofLp j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : (1 / 8 : ℝ) * ∑ j : Fin 8,
        twoDimSignMat a b i j * (c₂ * (regSymmTwoDimBasis₂ a b).ofLp j) =
        c₂ * ((1 / 8 : ℝ) * ∑ j : Fin 8,
          twoDimSignMat a b i j * (regSymmTwoDimBasis₂ a b).ofLp j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2, hrow.1, hrow.2]
    dsimp only [α]
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (regSymmTwoDimBasis₁_mem a b))
    (Submodule.smul_mem _ _ (regSymmTwoDimBasis₂_mem a b))

/-- **Exact relative projection constant of `regSymmTwoDim a b` (`Proposition 5.1(i)`).** -/
theorem relativeProjectionConstant_regSymmTwoDim {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (regSymmTwoDim a b).relativeProjectionConstant =
      ENNReal.ofReal ((a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) := by
  have ha : 0 < a := hb.trans hab
  have hr : 0 < (a ^ 2 + a * b) / (a ^ 2 + b ^ 2) := by positivity
  exact chalmersMetcalf_relativeProjectionConstant_eq (regSymmTwoDim a b)
    (regSymmTwoDimProj a b) (regSymmTwoDimProj_apply_self hb hab) hr
    (fun _ ↦ 1 / 8) (fun _ ↦ by norm_num) (by simp)
    (twoDimSignMat a b) (twoDimSignMat_abs_le_one hb hab)
    twoDimSignMat_align (regSymmTwoDimProj_row_norm hb hab) (twoDim_chalmersMetcalf_mem hb hab)

/-- `regSymmTwoDimProj a b` is a minimal projection onto `regSymmTwoDim a b`. -/
theorem isMinimalProjection_regSymmTwoDimProj {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    isMinimalProjection (regSymmTwoDim a b) (regSymmTwoDimProj a b) := by
  have ha : 0 < a := hb.trans hab
  have hr : 0 < (a ^ 2 + a * b) / (a ^ 2 + b ^ 2) := by positivity
  exact chalmersMetcalf_isMinimalProjection (regSymmTwoDim a b)
    (regSymmTwoDimProj a b) (regSymmTwoDimProj_apply_self hb hab) hr
    (fun _ ↦ 1 / 8) (fun _ ↦ by norm_num) (by simp)
    (twoDimSignMat a b) (twoDimSignMat_abs_le_one hb hab)
    twoDimSignMat_align (regSymmTwoDimProj_row_norm hb hab) (twoDim_chalmersMetcalf_mem hb hab)

private lemma twoDim_unique_extremal_vec {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (i : Fin 8) (y : regSymmTwoDim a b)
    (hy_norm : ‖(y : PiLp 1 (fun _ : Fin 8 ↦ ℝ))‖ = (a ^ 2 + a * b) / (a ^ 2 + b ^ 2))
    (hy_sign : ∀ j : Fin 8,
      twoDimSignMat a b i j * (y : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j =
        |(y : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp j|) :
    (y : PiLp 1 (fun _ : Fin 8 ↦ ℝ)) =
      (regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)) := by
  have ha : 0 < a := hb.trans hab
  obtain ⟨u, hu⟩ := y
  rw [regSymmTwoDim, Submodule.mem_span_pair] at hu
  obtain ⟨c₁, c₂, rfl⟩ := hu
  have hzero_coord : ∀ j : Fin 8,
      (twoDimRowVec a b i).1 * (twoDimRowVec a b j).1 +
        (twoDimRowVec a b i).2 * (twoDimRowVec a b j).2 = 0 →
      (c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp j = 0 := by
    intro j hdot
    have hs := hy_sign j
    have hlt := twoDimSignMat_abs_lt_one_of_dot_eq_zero hb hab hdot
    have habs : |twoDimSignMat a b i j| *
        |(c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp j| =
        |(c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp j| := by
      rw [← abs_mul, hs, abs_abs]
    have hmul0 : (1 - |twoDimSignMat a b i j|) *
        |(c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp j| = 0 := by
      linarith
    have habs0 := (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    exact abs_eq_zero.mp habs0
  have hprop : ∃ t : ℝ, c₁ = t * (twoDimRowVec a b i).1 ∧ c₂ = t * (twoDimRowVec a b i).2 := by
    have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    fin_cases i
    · have hz := hzero_coord 5
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * b + -(c₂ * a) = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(c₁ * a + c₂ * b) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 4
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * b + c₂ * a = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(c₁ * a - c₂ * b) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 4
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * b + c₂ * a = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(-c₁ * a + c₂ * b) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 5
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * b + -(c₂ * a) = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(-c₁ * a - c₂ * b) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 1
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * a + -(c₂ * b) = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(c₁ * b + c₂ * a) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 0
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * a + c₂ * b = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(c₁ * b - c₂ * a) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 0
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * a + c₂ * b = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(-c₁ * b + c₂ * a) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
    · have hz := hzero_coord 1
        (by simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; ring)
      have hz' : c₁ * a + -(c₂ * b) = 0 := by
        simpa [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂] using hz
      refine ⟨(-c₁ * b - c₂ * a) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp; nlinarith)
  obtain ⟨t, ht1, ht2⟩ := hprop
  let s := t * (4 * (a ^ 2 + b ^ 2))
  have hs_vec : c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b =
      s • (regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)) := by
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, regSymmTwoDimProj_single_coord]
    rw [ht1, ht2]
    dsimp only [s, twoDimRowVec]
    have hden : 4 * (a ^ 2 + b ^ 2) ≠ 0 := by positivity
    field_simp
  change ‖c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b‖ = _ at hy_norm
  rw [hs_vec, norm_smul, Real.norm_eq_abs, regSymmTwoDimProj_row_norm hb hab i] at hy_norm
  have hr_pos : 0 < (a ^ 2 + a * b) / (a ^ 2 + b ^ 2) := by positivity
  have habs_s : |s| = 1 := mul_right_cancel₀ hr_pos.ne' (by linarith)
  have hdiag : (regSymmTwoDimProj a b (PiLp.single 1 i 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)).ofLp i =
      1 / 4 := by
    rw [regSymmTwoDimProj_single_coord]
    have hden : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    fin_cases i <;>
      (dsimp only; simp [regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; field_simp)
    all_goals ring
  have hdiag_nonneg : 0 ≤
      (c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp i := by
    have hs := hy_sign i
    have hdiag_dot : 0 < (twoDimRowVec a b i).1 * (twoDimRowVec a b i).1 +
        (twoDimRowVec a b i).2 * (twoDimRowVec a b i).2 := by
      fin_cases i <;>
        (simp [twoDimRowVec, regSymmTwoDimBasis₁, regSymmTwoDimBasis₂]; nlinarith)
    have hsign1 : twoDimSignMat a b i i = 1 := by
      dsimp only [twoDimSignMat]
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hdiag_dot.ne' h0), Real.sign_of_pos hdiag_dot]
    rw [hsign1, one_mul] at hs
    change (c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b).ofLp i = _ at hs
    rw [hs]
    exact abs_nonneg _
  rw [hs_vec, PiLp.smul_apply, smul_eq_mul, hdiag] at hdiag_nonneg
  change c₁ • regSymmTwoDimBasis₁ a b + c₂ • regSymmTwoDimBasis₂ a b = _
  rcases (abs_eq zero_le_one).mp habs_s with hs1 | hs1
  · rw [hs_vec, hs1, one_smul]
  · rw [hs1] at hdiag_nonneg
    linarith

/-- **Duplication stability of `regSymmTwoDim a b` (`Proposition 5.1(i)`).** -/
theorem isDuplicationStable_regSymmTwoDim {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    isDuplicationStable (regSymmTwoDim a b) := by
  have ha : 0 < a := hb.trans hab
  have hr : 0 < (a ^ 2 + a * b) / (a ^ 2 + b ^ 2) := by positivity
  rw [isDuplicationStable_iff_forall_existsUnique]
  intro m hm
  refine ⟨duplicatedProjection (regSymmTwoDim a b) m hm (regSymmTwoDimProj a b),
    isMinimalProjection_duplicatedProjection (isMinimalProjection_regSymmTwoDimProj hb hab) m hm,
    fun Q hQ ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  conv_lhs => rw [piLp_one_sum_single x, map_sum]
  conv_rhs => rw [piLp_one_sum_single x, map_sum]
  simp_rw [map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (x.ofLp k • ·) ?_
  apply Subtype.ext
  obtain ⟨hy_norm, hy_sign⟩ :=
    chalmersMetcalf_duplicated_minimalProjection_row_eq (regSymmTwoDim a b)
      (regSymmTwoDimProj a b) (regSymmTwoDimProj_apply_self hb hab) hr
      (fun _ ↦ 1 / 8) (fun _ ↦ by norm_num) (by simp)
      (twoDimSignMat a b) (twoDimSignMat_abs_le_one hb hab)
      twoDimSignMat_align (regSymmTwoDimProj_row_norm hb hab)
      (twoDim_chalmersMetcalf_mem hb hab) hm hQ k
  let idxk : Fin 8 := ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr k.2⟩
  let y : regSymmTwoDim a b := (duplicatedSubspaceEquiv (regSymmTwoDim a b) m hm).symm
    (Q (PiLp.single 1 k 1))
  have hy_vec : (y : PiLp 1 (fun _ : Fin 8 ↦ ℝ)) =
      (regSymmTwoDimProj a b (PiLp.single 1 idxk 1) : PiLp 1 (fun _ : Fin 8 ↦ ℝ)) :=
    twoDim_unique_extremal_vec hb hab idxk y hy_norm hy_sign
  have hQ_col : (Q (PiLp.single 1 k 1) : PiLp 1 (fun _ : Fin (8 * m) ↦ ℝ)) =
      duplicationIsometry ℝ 8 m hm y := by
    have h := congrArg Subtype.val
      ((duplicatedSubspaceEquiv (regSymmTwoDim a b) m hm).apply_symm_apply
        (Q (PiLp.single 1 k 1)))
    rw [coe_duplicatedSubspaceEquiv_apply] at h
    exact h.symm
  rw [hQ_col, hy_vec, coe_duplicatedProjection_apply, duplicationRetraction_piLp_single hm k]

/-- **Proposition 5.1(i)** of Kania–Lewicki (`arXiv:2604.10771`): for every `a > b > 0`, there
exists a two-dimensional regular symmetric subspace `V ⊆ ℓ_1^8(ℝ)` with relative projection constant
`(a ^ 2 + a * b) / (a ^ 2 + b ^ 2)` that is duplication-stable. -/
theorem exists_regSymmTwoDim {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    ∃ V : Submodule ℝ (PiLp 1 (fun _ : Fin 8 ↦ ℝ)),
      Module.finrank ℝ V = 2 ∧
      V.relativeProjectionConstant = ENNReal.ofReal ((a ^ 2 + a * b) / (a ^ 2 + b ^ 2)) ∧
      isDuplicationStable V :=
  ⟨regSymmTwoDim a b, finrank_regSymmTwoDim hb hab,
    relativeProjectionConstant_regSymmTwoDim hb hab, isDuplicationStable_regSymmTwoDim hb hab⟩

end TwoDim

end Papers.arxiv_2604_10771
