module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyang Zhang, Kenneth W. Shum,
   "Formalization of Line Search Methods by Lean", arXiv:2606.25412,
   https://arxiv.org/abs/2606.25412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2606_25412.Foundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Line Search Stopping Criteria, Backtracking, and Steepest Descent Iteration

Formalization of Sections 3.2–3.6 of Yiyang Zhang and Kenneth W. Shum, *Formalization of Line
Search Methods by Lean* (`arXiv:2606.25412`).

Covers the Armijo sufficient-decrease condition and its bridge to `Optimization.SatisfiesArmijo`,
the geometric backtracking step operators, the executable fuel-bounded backtracking search
`backtrackRun` and least-exponent selector `btIndex` / `btAlpha`, the Goldstein and Wolfe
(curvature) conditions and their bridge to `Optimization.SatisfiesWeakWolfe`, the steepest-descent
iteration `nextX` / `xSeq` with guaranteed step decrease, and the non-monotonic Grippo and
Zhang–Hager line search criteria.

## Main declarations

- **Armijo condition** (Section 3.2): `armijo`, `armijo_def`, `armijo_iff`,
  `armijo_iff_satisfiesArmijo_of_hasFDerivAt`, `existsArmijoStep`, `armijoImpliesStrictDecrease`.
- **Backtracking line search** (Section 3.3, Algorithm 1): `backtrackStep`, `backtrackPow`,
  `backtrackRun`, `backtrackRun_finds`, `backtrackRun_ge`, `backtrackRun_minimal`,
  `backtrackingFindsStep`, `btIndex`, `btIndex_spec`, `btIndex_least`, `btAlpha`,
  `btAlphaPos`, `btAlpha_armijo`, `btAlpha_le_init`.
- **Goldstein & Wolfe conditions** (Section 3.4): `goldstein`, `goldstein_def`, `goldstein_iff`,
  `goldsteinImpliesArmijo`, `goldsteinImpliesStrictDecrease`, `curvatureCondition`,
  `curvatureCondition_def`, `curvatureCondition_iff`, `wolfe`, `wolfe_def`, `wolfe_iff`,
  `wolfe_iff_satisfiesWeakWolfe_of_hasFDerivAt`, `wolfeImpliesArmijo`, `wolfeCurvatureIneqMain`.
- **Steepest-descent algorithm** (Section 3.5): `nextX`, `xSeq`, `xSeq_zero`, `xSeq_succ`,
  `oneStepDescent`, `oneStepStrictDescent`, `xSeq_antitone`.
- **Non-monotonic line search conditions** (Section 3.6): `grippo`, `grippo_def`, `grippo_iff`,
  `grippoRefval`, `grippoRefval_zero`, `grippo_zero_iff_armijo`, `qseq`, `cseq`, `zhangHager`,
  `zhangHager_def`, `zhangHager_iff`, `qseqEtaZero`, `cseqEtaZero`, `zhangHagerEtaZero`,
  `cseqConvex`, `qseq_pos`, `cseqConvex_weights_sum_one`.

## Source correspondence

- `linesearch_arxiv.tex` (`arXiv:2606.25412`):
  - Section 3.2 (`lines 336–395`): `armijo`, `existsArmijoStep`, `armijoImpliesStrictDecrease`.
  - Section 3.3 (`lines 398–560`, Algorithm `\ref{alg:backtracking}`): `backtrackStep`,
    `backtrackPow`, `backtrackRun`, `backtrackRun_finds`, `backtrackingFindsStep`, `btIndex`,
    `btIndex_least`, `btAlpha`, `btAlphaPos`.
  - Section 3.4 (`lines 563–650`): `goldstein`, `goldsteinImpliesArmijo`, `curvatureCondition`,
    `wolfe`, `wolfeImpliesArmijo`, `wolfeCurvatureIneqMain`.
  - Section 3.5 (`lines 651–682`): `nextX` (`next_x`), `xSeq` (`x_seq`), `oneStepDescent`.
  - Section 3.6 (`lines 684–778`): `grippo`, `qseq`, `cseq`, `zhangHager`, `qseqEtaZero`,
    `cseqEtaZero`, `zhangHagerEtaZero`, `cseqConvex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25412

section Armijo

variable {n : ℕ}

/-- The Armijo sufficient-decrease condition at point `x` along direction `d` with step size `α`
and parameter `c₁` (`armijo`). -/
def armijo
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ : ℝ) : Prop :=
  f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫

/-- Definitional unfolding of `armijo`. -/
theorem armijo_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ : ℝ) :
    armijo f grad x d α c₁ = (f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫) := rfl

/-- Characterization of `armijo`. -/
@[simp, grind =]
theorem armijo_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ : ℝ) :
    armijo f grad x d α c₁ ↔ f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫ := Iff.rfl

/-- Bridge between vector-space `armijo` and the 1D ray predicate `Optimization.SatisfiesArmijo`
when `f` has Fréchet gradient `grad x` at `x` and `0 < α`. -/
theorem armijo_iff_satisfiesArmijo_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x d : EuclideanSpace ℝ (Fin n)} {α c₁ : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ (grad x)) x) (hα : 0 < α) :
    armijo f grad x d α c₁ ↔
      Optimization.SatisfiesArmijo (fun t : ℝ ↦ f (x + t • d)) c₁ α := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hray : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪grad x, d⟫ 0 := by
    have hfx : HasFDerivAt f (innerSL ℝ (grad x)) (x + (0 : ℝ) • d) := by simpa using hf
    simpa only [Function.comp_def, innerSL_apply_apply] using hfx.comp_hasDerivAt 0 hpath
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hray, armijo_iff]
  simp [hα]

/-- Existence of a positive Armijo step size along a descent direction (`existsArmijoStep`). -/
theorem existsArmijoStep
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hfo : firstOrderApprox f grad) :
    ∃ α > 0, armijo f grad x d α c₁ := by
  obtain ⟨ε, hε, happrox⟩ := hfo x d c₁ hc₁.1 hc₁.2 hdesc
  refine ⟨ε / 2, half_pos hε, ?_⟩
  exact happrox (ε / 2) ⟨half_pos hε, half_lt_self hε⟩

/-- Any positive Armijo step along a descent direction strictly decreases `f`
(`armijoImpliesStrictDecrease`). -/
theorem armijoImpliesStrictDecrease
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ : ℝ)
    (hA : armijo f grad x d α c₁)
    (hdesc : isDescentDirection grad x d)
    (hα : α > 0)
    (hc₁ : c₁ > 0) :
    f (x + α • d) < f x := by
  have hneg : c₁ * α * ⟪grad x, d⟫ < 0 := mul_neg_of_pos_of_neg (mul_pos hc₁ hα) hdesc
  linarith [(armijo_iff f grad x d α c₁).mp hA]

end Armijo

section Backtracking

variable {n : ℕ}

/-- Single geometric backtracking shrinkage step `γ * α` (`backtrackStep`). -/
def backtrackStep (γ α : ℝ) : ℝ := γ * α

/-- Definitional unfolding of `backtrackStep`. -/
theorem backtrackStep_def (γ α : ℝ) : backtrackStep γ α = γ * α := rfl

/-- Evaluation of `backtrackStep`. -/
@[simp, grind =]
theorem backtrackStep_apply (γ α : ℝ) : backtrackStep γ α = γ * α := rfl

/-- Geometric trial step size `γ ^ k * α₀` after `k` backtracking reductions (`backtrackPow`). -/
def backtrackPow (γ α₀ : ℝ) (k : ℕ) : ℝ := (γ ^ k) * α₀

/-- Definitional unfolding of `backtrackPow`. -/
theorem backtrackPow_def (γ α₀ : ℝ) (k : ℕ) : backtrackPow γ α₀ k = (γ ^ k) * α₀ := rfl

/-- At `k = 0`, `backtrackPow γ α₀ 0 = α₀`. -/
@[simp, grind =]
theorem backtrackPow_zero (γ α₀ : ℝ) : backtrackPow γ α₀ 0 = α₀ := by
  simp [backtrackPow_def]

/-- Recurrence relation `backtrackPow γ α₀ (k + 1) = γ * backtrackPow γ α₀ k`. -/
@[simp, grind =]
theorem backtrackPow_succ (γ α₀ : ℝ) (k : ℕ) :
    backtrackPow γ α₀ (k + 1) = γ * backtrackPow γ α₀ k := by
  simp [backtrackPow_def, pow_succ', mul_assoc]

/-- Positivity of `backtrackPow γ α₀ k` when `0 < γ` and `0 < α₀`. -/
theorem backtrackPow_pos {γ α₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α₀) (k : ℕ) :
    0 < backtrackPow γ α₀ k :=
  mul_pos (pow_pos hγ k) hα₀

/-- Monotonic upper bound `backtrackPow γ α₀ k ≤ α₀` when `0 ≤ γ ≤ 1` and `0 ≤ α₀`. -/
theorem backtrackPow_le_init {γ α₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hα₀ : 0 ≤ α₀) (k : ℕ) :
    backtrackPow γ α₀ k ≤ α₀ := by
  calc (γ ^ k) * α₀ ≤ 1 * α₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1) hα₀
    _ = α₀ := one_mul α₀

/-- As `k → ∞`, the geometric trial step size `backtrackPow γ α₀ k` tends to `0` for
`0 ≤ γ < 1`. -/
theorem tendsto_backtrackPow_zero {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (α₀ : ℝ) :
    Tendsto (backtrackPow γ α₀) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const α₀
  rwa [zero_mul] at h

/-- Fuel-bounded executable backtracking search returning the first exponent `j ≥ k` within
`fuel` steps where `test j = true` (`backtrackRun`). -/
def backtrackRun (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, fuel + 1 =>
    if test k then k
    else backtrackRun test (k + 1) fuel

/-- `backtrackRun` never returns an index smaller than its starting exponent `k`. -/
theorem backtrackRun_ge (test : ℕ → Bool) :
    ∀ (fuel k : ℕ), k ≤ backtrackRun test k fuel
  | 0, k => le_rfl
  | fuel + 1, k => by
    simp only [backtrackRun]
    split
    · exact le_rfl
    · exact Nat.le_of_succ_le (backtrackRun_ge test fuel (k + 1))

/-- Every index strictly between `k` and `backtrackRun test k fuel` fails `test`. -/
theorem backtrackRun_minimal (test : ℕ → Bool) :
    ∀ (fuel k j : ℕ), k ≤ j → j < backtrackRun test k fuel → test j = false
  | 0, k, j, hkj, hjlt => by
    simp only [backtrackRun] at hjlt
    omega
  | fuel + 1, k, j, hkj, hjlt => by
    simp only [backtrackRun] at hjlt
    split at hjlt
    · omega
    · next htk =>
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · exact Bool.eq_false_iff.mpr htk
      · exact backtrackRun_minimal test fuel (k + 1) j (Nat.succ_le_of_lt hlt) hjlt

/-- Soundness of `backtrackRun`: if some exponent in `[k, k + fuel)` passes `test`, then
`backtrackRun test k fuel` returns an exponent passing `test` (`backtrackRun_finds`). -/
theorem backtrackRun_finds (test : ℕ → Bool) :
    ∀ (fuel k : ℕ),
      (∃ j, k ≤ j ∧ j < k + fuel ∧ test j = true) →
      test (backtrackRun test k fuel) = true
  | 0, k, ⟨j, hkj, hjlt, _⟩ => by omega
  | fuel + 1, k, ⟨j, hkj, hjlt, htest⟩ => by
    simp only [backtrackRun]
    split
    · next htk => exact htk
    · next htk =>
      apply backtrackRun_finds test fuel (k + 1)
      refine ⟨j, ?_, by omega, htest⟩
      have hne : j ≠ k := by
        intro hjk
        subst hjk
        simp [htk] at htest
      omega

/-- Existence of a geometric backtracking exponent `k : ℕ` satisfying the Armijo condition
(`backtrackingFindsStep`). -/
theorem backtrackingFindsStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    ∃ k : ℕ, armijo f grad x d (backtrackPow γ α₀ k) c₁ := by
  obtain ⟨ε, hε, happrox⟩ := hfo x d c₁ hc₁.1 hc₁.2 hdesc
  have htend := tendsto_backtrackPow_zero hγ.1.le hγ.2 α₀
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  exact ⟨k, happrox (backtrackPow γ α₀ k) ⟨backtrackPow_pos hγ.1 hα₀ k, hk⟩⟩

/-- Least backtracking exponent `k : ℕ` for which `backtrackPow γ α₀ k` satisfies Armijo
(`btIndex`). -/
noncomputable def btIndex
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) : ℕ := by
  classical
  exact Nat.find (backtrackingFindsStep f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)

/-- The step size at `btIndex` satisfies the Armijo condition. -/
theorem btIndex_spec
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    armijo f grad x d
      (backtrackPow γ α₀ (btIndex f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)) c₁ := by
  classical
  exact Nat.find_spec (backtrackingFindsStep f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)

/-- Minimality of `btIndex`: every strictly smaller exponent fails the Armijo condition
(`btIndex_least`). -/
theorem btIndex_least
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    ∀ j < btIndex f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo,
      ¬ armijo f grad x d (backtrackPow γ α₀ j) c₁ := by
  classical
  exact fun _ hj ↦ Nat.find_min (backtrackingFindsStep f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) hj

/-- Backtracking step size `γ ^ (btIndex ...) * α₀` (`btAlpha`). -/
noncomputable def btAlpha
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) : ℝ :=
  backtrackPow γ α₀ (btIndex f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)

/-- Definitional unfolding of `btAlpha`. -/
theorem btAlpha_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    btAlpha f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo =
      backtrackPow γ α₀ (btIndex f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) := rfl

/-- Positivity of the selected backtracking step size (`btAlphaPos`). -/
theorem btAlphaPos
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    btAlpha f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo > 0 :=
  backtrackPow_pos hγ.1 hα₀ _

/-- The selected backtracking step size `btAlpha` satisfies the Armijo condition. -/
theorem btAlpha_armijo
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    armijo f grad x d (btAlpha f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) c₁ :=
  btIndex_spec f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo

/-- The selected backtracking step size `btAlpha` never exceeds the initial step `α₀`. -/
theorem btAlpha_le_init
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hdesc : isDescentDirection grad x d)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hfo : firstOrderApprox f grad) :
    btAlpha f grad x d c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo ≤ α₀ :=
  backtrackPow_le_init hγ.1.le hγ.2.le hα₀.le _

end Backtracking

section GoldsteinAndWolfe

variable {n : ℕ}

/-- The two-sided Goldstein line search condition (`goldstein`). -/
def goldstein
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c : ℝ) : Prop :=
  f (x + α • d) ≤ f x + c * α * ⟪grad x, d⟫ ∧
  f (x + α • d) ≥ f x + (1 - c) * α * ⟪grad x, d⟫

/-- Definitional unfolding of `goldstein`. -/
theorem goldstein_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c : ℝ) :
    goldstein f grad x d α c =
      (f (x + α • d) ≤ f x + c * α * ⟪grad x, d⟫ ∧
       f (x + α • d) ≥ f x + (1 - c) * α * ⟪grad x, d⟫) := rfl

/-- Characterization of `goldstein`. -/
@[simp, grind =]
theorem goldstein_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c : ℝ) :
    goldstein f grad x d α c ↔
      f (x + α • d) ≤ f x + c * α * ⟪grad x, d⟫ ∧
      f (x + α • d) ≥ f x + (1 - c) * α * ⟪grad x, d⟫ := Iff.rfl

/-- The Goldstein condition implies the Armijo condition (`goldsteinImpliesArmijo`). -/
theorem goldsteinImpliesArmijo
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (α c : ℝ)
    (h : goldstein f grad x d α c) :
    armijo f grad x d α c :=
  h.1

/-- Any positive Goldstein step along a descent direction strictly decreases `f`. -/
theorem goldsteinImpliesStrictDecrease
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (α c : ℝ)
    (h : goldstein f grad x d α c)
    (hdesc : isDescentDirection grad x d)
    (hα : α > 0)
    (hc : c > 0) :
    f (x + α • d) < f x :=
  armijoImpliesStrictDecrease x d α c (goldsteinImpliesArmijo x d α c h) hdesc hα hc

/-- The Wolfe directional-derivative curvature condition (`curvatureCondition`). -/
def curvatureCondition
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₂ : ℝ) : Prop :=
  ⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫

/-- Definitional unfolding of `curvatureCondition`. -/
theorem curvatureCondition_def
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₂ : ℝ) :
    curvatureCondition grad x d α c₂ = (⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫) := rfl

/-- Characterization of `curvatureCondition`. -/
@[simp, grind =]
theorem curvatureCondition_iff
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₂ : ℝ) :
    curvatureCondition grad x d α c₂ ↔ ⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫ := Iff.rfl

/-- The weak Wolfe line search conditions: Armijo sufficient decrease together with the
directional curvature condition (`wolfe`). -/
def wolfe
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ : ℝ) : Prop :=
  f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫ ∧
  ⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫

/-- Definitional unfolding of `wolfe`. -/
theorem wolfe_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ : ℝ) :
    wolfe f grad x d α c₁ c₂ =
      (f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫ ∧
       ⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫) := rfl

/-- Characterization of `wolfe`. -/
@[simp, grind =]
theorem wolfe_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ : ℝ) :
    wolfe f grad x d α c₁ c₂ ↔
      f (x + α • d) ≤ f x + c₁ * α * ⟪grad x, d⟫ ∧
      ⟪grad (x + α • d), d⟫ ≥ c₂ * ⟪grad x, d⟫ := Iff.rfl

/-- Bridge between vector-space `wolfe` and `Optimization.SatisfiesWeakWolfe` along the ray
`t ↦ f (x + t • d)` when `f` has Fréchet gradient `grad` at `x` and `x + α • d`, and `0 < α`. -/
theorem wolfe_iff_satisfiesWeakWolfe_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x d : EuclideanSpace ℝ (Fin n)} {α c₁ c₂ : ℝ}
    (hf0 : HasFDerivAt f (innerSL ℝ (grad x)) x)
    (hfα : HasFDerivAt f (innerSL ℝ (grad (x + α • d))) (x + α • d))
    (hα : 0 < α) :
    wolfe f grad x d α c₁ c₂ ↔
      Optimization.SatisfiesWeakWolfe (fun t : ℝ ↦ f (x + t • d)) c₁ c₂ α := by
  have hpath0 : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hpathα : HasDerivAt (fun t : ℝ ↦ x + t • d) d α := by
    simpa using ((hasDerivAt_id α).smul_const d).const_add x
  have hray0 : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪grad x, d⟫ 0 := by
    have hfx : HasFDerivAt f (innerSL ℝ (grad x)) (x + (0 : ℝ) • d) := by simpa using hf0
    simpa only [Function.comp_def, innerSL_apply_apply] using hfx.comp_hasDerivAt 0 hpath0
  have hrayα : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪grad (x + α • d), d⟫ α := by
    simpa only [Function.comp_def, innerSL_apply_apply] using hfα.comp_hasDerivAt α hpathα
  rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt hray0 hrayα, wolfe_iff]
  simp [hα]

/-- The Wolfe condition implies the Armijo condition (`wolfeImpliesArmijo`). -/
theorem wolfeImpliesArmijo
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ : ℝ)
    (h : wolfe f grad x d α c₁ c₂) :
    armijo f grad x d α c₁ :=
  h.1

/-- Gradient-difference curvature lower bound implied by the Wolfe condition
(`wolfeCurvatureIneqMain`). -/
theorem wolfeCurvatureIneqMain
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ : ℝ)
    (h : wolfe f grad x d α c₁ c₂) :
    ⟪grad (x + α • d) - grad x, d⟫ ≥ (c₂ - 1) * ⟪grad x, d⟫ := by
  rw [inner_sub_left]
  linarith [h.2]

end GoldsteinAndWolfe

section DescentAlgorithm

variable {n : ℕ}

/-- Single steepest-descent update with backtracking Armijo step size (`next_x`). -/
noncomputable def nextX
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc : isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) : EuclideanSpace ℝ (Fin n) :=
  x + (btAlpha f grad x (-grad x) c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) • (-grad x)

/-- Definitional unfolding of `nextX`. -/
theorem nextX_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc : isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) :
    nextX f grad x c₁ γ α₀ hc₁ hγ hα₀ hdesc hfo =
      x + (btAlpha f grad x (-grad x) c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) • (-grad x) := rfl

/-- Sequence of steepest-descent iterates generated by `nextX` starting from `x₀` (`x_seq`). -/
noncomputable def xSeq
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 =>
    nextX f grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
      c₁ γ α₀ hc₁ hγ hα₀ (hdesc_all _) hfo

/-- Initial iterate `xSeq ... 0 = x₀`. -/
@[simp]
theorem xSeq_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) :
    xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo 0 = x₀ := rfl

/-- Recursive step `xSeq ... (k + 1) = nextX ... (xSeq ... k)`. -/
@[simp]
theorem xSeq_succ
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) (k : ℕ) :
    xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo (k + 1) =
      nextX f grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
        c₁ γ α₀ hc₁ hγ hα₀ (hdesc_all _) hfo := rfl

/-- One step of backtracking steepest descent strictly decreases the objective value. -/
theorem oneStepStrictDescent
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc : isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) :
    f (nextX f grad x c₁ γ α₀ hc₁ hγ hα₀ hdesc hfo) < f x :=
  armijoImpliesStrictDecrease x (-grad x)
    (btAlpha f grad x (-grad x) c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo) c₁
    (btAlpha_armijo f grad x (-grad x) c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)
    hdesc
    (btAlphaPos f grad x (-grad x) c₁ γ α₀ hdesc hc₁ hγ hα₀ hfo)
    hc₁.1

/-- One step of backtracking steepest descent satisfies `f (nextX ...) ≤ f x` (`oneStepDescent`). -/
theorem oneStepDescent
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc : isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) :
    f (nextX f grad x c₁ γ α₀ hc₁ hγ hα₀ hdesc hfo) ≤ f x :=
  (oneStepStrictDescent f grad x c₁ γ α₀ hc₁ hγ hα₀ hdesc hfo).le

/-- Objective values along the backtracking steepest-descent sequence `xSeq` are monotone
nonincreasing (`Antitone`). -/
theorem xSeq_antitone
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (c₁ γ α₀ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad) :
    Antitone (fun k ↦ f (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)) :=
  antitone_nat_of_succ_le fun k ↦
    oneStepDescent f grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
      c₁ γ α₀ hc₁ hγ hα₀ (hdesc_all _) hfo

end DescentAlgorithm

section NonmonotoneLineSearch

variable {n : ℕ}

/-- Non-monotonic Grippo line search condition with general reference sequence `refval`
(`grippo`). -/
def grippo
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq refval : ℕ → ℝ) (c₁ : ℝ) (k : ℕ) : Prop :=
  f (xSeq (k + 1)) ≤ refval k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫

/-- Definitional unfolding of `grippo`. -/
theorem grippo_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq refval : ℕ → ℝ) (c₁ : ℝ) (k : ℕ) :
    grippo f grad xSeq dSeq αSeq refval c₁ k =
      (f (xSeq (k + 1)) ≤ refval k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫) := rfl

/-- Characterization of `grippo`. -/
@[simp, grind =]
theorem grippo_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq refval : ℕ → ℝ) (c₁ : ℝ) (k : ℕ) :
    grippo f grad xSeq dSeq αSeq refval c₁ k ↔
      f (xSeq (k + 1)) ≤ refval k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫ := Iff.rfl

/-- Concrete sliding-window maximum `max_{0 ≤ j ≤ min k M} f (xSeq (k - j))` for the classical
Grippo non-monotonic line search rule with memory `M`. -/
noncomputable def grippoRefval
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (M k : ℕ) : ℝ :=
  ((Finset.range (min k M + 1)).image (fun j ↦ f (xSeq (k - j)))).sup'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _) id

/-- With memory `M = 0`, the Grippo sliding-window reference value equals `f (xSeq k)`. -/
@[simp]
theorem grippoRefval_zero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    grippoRefval f xSeq 0 k = f (xSeq k) := by
  simp [grippoRefval]

/-- With memory `M = 0` and update `xSeq (k + 1) = xSeq k + αSeq k • dSeq k`, the Grippo
condition with `grippoRefval` coincides with the standard Armijo condition. -/
theorem grippo_zero_iff_armijo
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq : ℕ → ℝ) (c₁ : ℝ) (k : ℕ)
    (hstep : xSeq (k + 1) = xSeq k + αSeq k • dSeq k) :
    grippo f grad xSeq dSeq αSeq (grippoRefval f xSeq 0) c₁ k ↔
      armijo f grad (xSeq k) (dSeq k) (αSeq k) c₁ := by
  rw [grippo_iff, grippoRefval_zero, armijo_iff, hstep]

/-- Weight normalization sequence `Q_0 = 1`, `Q_{k+1} = η * Q_k + 1` in the Zhang–Hager
non-monotonic line search (`qseq`). -/
def qseq (η : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => η * qseq η k + 1

/-- Exponentially weighted reference sequence `C_k` in the Zhang–Hager non-monotonic line search
(`cseq`). -/
noncomputable def cseq
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (η : ℝ) : ℕ → ℝ
  | 0 => f (xSeq 0)
  | k + 1 =>
    (η * qseq η k * cseq f xSeq η k + f (xSeq (k + 1))) / qseq η (k + 1)

/-- Non-monotonic Zhang–Hager line search condition (`zhangHager`). -/
def zhangHager
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq : ℕ → ℝ) (η c₁ : ℝ) (k : ℕ) : Prop :=
  f (xSeq (k + 1)) ≤ cseq f xSeq η k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫

/-- Definitional unfolding of `zhangHager`. -/
theorem zhangHager_def
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq : ℕ → ℝ) (η c₁ : ℝ) (k : ℕ) :
    zhangHager f grad xSeq dSeq αSeq η c₁ k =
      (f (xSeq (k + 1)) ≤ cseq f xSeq η k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫) := rfl

/-- Characterization of `zhangHager`. -/
@[simp, grind =]
theorem zhangHager_iff
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq : ℕ → ℝ) (η c₁ : ℝ) (k : ℕ) :
    zhangHager f grad xSeq dSeq αSeq η c₁ k ↔
      f (xSeq (k + 1)) ≤ cseq f xSeq η k + c₁ * αSeq k * ⟪grad (xSeq k), dSeq k⟫ := Iff.rfl

/-- For `η ≥ 0`, every weight `qseq η k` is strictly positive (`qseq η k ≥ 1 > 0`). -/
theorem qseq_pos {η : ℝ} (hη : 0 ≤ η) (k : ℕ) : 0 < qseq η k := by
  induction k with
  | zero => simp [qseq]
  | succ k ih =>
    simp only [qseq]
    linarith [mul_nonneg hη ih.le]

/-- When `η = 0`, `qseq 0 k = 1` for every `k` (`qseqEtaZero`). -/
theorem qseqEtaZero : ∀ k : ℕ, qseq (0 : ℝ) k = 1
  | 0 => rfl
  | k + 1 => by simp [qseq]

/-- When `η = 0`, `cseq f xSeq 0 k = f (xSeq k)` for every `k` (`cseqEtaZero`). -/
theorem cseqEtaZero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, cseq f xSeq 0 k = f (xSeq k)
  | 0 => rfl
  | k + 1 => by simp [cseq, qseqEtaZero]

/-- When `η = 0` and `xSeq (k + 1) = xSeq k + αSeq k • dSeq k`, the Zhang–Hager condition
reduces to the standard Armijo condition (`zhangHagerEtaZero`). -/
theorem zhangHagerEtaZero
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (αSeq : ℕ → ℝ) (c₁ : ℝ) (k : ℕ)
    (hstep : xSeq (k + 1) = xSeq k + αSeq k • dSeq k) :
    zhangHager f grad xSeq dSeq αSeq 0 c₁ k ↔
      armijo f grad (xSeq k) (dSeq k) (αSeq k) c₁ := by
  rw [zhangHager_iff, cseqEtaZero, armijo_iff, hstep]

/-- Convex-combination decomposition of `cseq f xSeq η (k + 1)` (`cseqConvex`). -/
theorem cseqConvex
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (η : ℝ) (k : ℕ) :
    cseq f xSeq η (k + 1) =
      (η * qseq η k / qseq η (k + 1)) * cseq f xSeq η k +
      (1 / qseq η (k + 1)) * f (xSeq (k + 1)) := by
  simp only [cseq]
  ring

/-- For `η ≥ 0`, the two convex-combination weights in `cseqConvex` sum to `1`. -/
theorem cseqConvex_weights_sum_one {η : ℝ} (hη : 0 ≤ η) (k : ℕ) :
    (η * qseq η k / qseq η (k + 1)) + (1 / qseq η (k + 1)) = 1 := by
  have hpos : qseq η (k + 1) ≠ 0 := (qseq_pos hη (k + 1)).ne'
  rw [← add_div, div_eq_iff hpos, one_mul]
  rfl

end NonmonotoneLineSearch

end Papers.arxiv_2606_25412
