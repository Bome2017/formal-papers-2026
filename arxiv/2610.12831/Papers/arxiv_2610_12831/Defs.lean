module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Restricted Polynomial Progressions in $\mathbb{F}_p^n$

This module formalizes the foundational objects used throughout the formalization of
`arXiv:2610.12831`:

1. **Restricted step alphabets and polynomial progressions**: `stepAlphabetNat`, `stepAlphabet`,
   `restrictedStepSet`, `polyStep`, `HasRestrictedPolyProg`, and `IsValidKTuple`, together with
   pairwise distinctness of points in any nontrivial restricted polynomial progression for
   $p > M^{k-1}$.
2. **The counting distribution $\mu$**: `tupleOfStep`, `progSupport`, and `progDist`, assigning
   mass $\frac{1}{2p}$ to each diagonal tuple $(a, \dots, a)$ and mass $\frac{1}{2p(M-1)}$ to each
   off-diagonal tuple $(a, a+y, \dots, a+y^{k-1})$ with $y \in \{2, \dots, M\}$, and having uniform
   marginals on $\mathbb{F}_p$.
3. **Translation operators and torsion-rank matrices**: `transOp`, `transOpLinear`,
   `rankMatrix` ($A_{\ell,M}(z)$), `infRankMatrix` ($A_{\ell,\infty}(z)$), `minorMatrix`, and
   determinant minor polynomials `minorPoly` in $\mathbb{Z}[X]$.

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`:
  - Section 1.3 (`\eqref{e;MkPk}`): `stepAlphabetNat`, `stepAlphabet`, `restrictedStepSet`,
    `polyStep`, `HasRestrictedPolyProg`, and `Remark \ref{r;conditions}`(b)--(c)
    (`distinct_points_of_restrictedPolyProg`).
  - Section 2--3 (`\label{sec:notation}`, `\eqref{restricted progression in one coordinate}`):
    `transOp`, `transOpLinear`, `tupleOfStep`, `progSupport`.
  - Section 4:
    `rankMatrix`, `infRankMatrix`, `minorMatrix`, `minorPoly`.
  - Section 5 (`\label{l;large exp}`, valid $k$-tuples): `progDist`, `IsValidKTuple`,
    `hasRestrictedPolyProg_iff_exists_isValidKTuple`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Polynomial

namespace Papers.arxiv_2610_12831

/-! ### Restricted Step Alphabets and Polynomial Progressions -/

section Progressions

/-- The natural-number step set $Y = \{0\} \cup \{2, 3, \dots, M\}$. -/
def stepAlphabetNat (M : ℕ) : Finset ℕ :=
  insert 0 (Finset.Icc 2 M)

/-- Unfolding formula for `stepAlphabetNat`. -/
lemma stepAlphabetNat_def (M : ℕ) : stepAlphabetNat M = insert 0 (Finset.Icc 2 M) := by
  simp [stepAlphabetNat]

/-- Membership characterization for `stepAlphabetNat`. -/
@[simp, grind =]
lemma mem_stepAlphabetNat_iff {M y : ℕ} :
    y ∈ stepAlphabetNat M ↔ y = 0 ∨ (2 ≤ y ∧ y ≤ M) := by
  simp [stepAlphabetNat]

/-- Every element of `stepAlphabetNat M` is bounded above by `M`. -/
lemma le_of_mem_stepAlphabetNat {M y : ℕ} (hy : y ∈ stepAlphabetNat M) : y ≤ M := by
  rcases mem_stepAlphabetNat_iff.mp hy with rfl | ⟨_, hle⟩
  · exact Nat.zero_le M
  · exact hle

/-- Zero always belongs to `stepAlphabetNat M`. -/
lemma zero_mem_stepAlphabetNat (M : ℕ) : 0 ∈ stepAlphabetNat M :=
  mem_stepAlphabetNat_iff.mpr (Or.inl rfl)

/-- One never belongs to `stepAlphabetNat M`. -/
lemma one_notMem_stepAlphabetNat (M : ℕ) : 1 ∉ stepAlphabetNat M := by
  simp

/-- The restricted step alphabet $Y = \{0, 2, 3, \dots, M\} \subseteq \mathbb{Z}/p\mathbb{Z}$. -/
def stepAlphabet (p M : ℕ) : Finset (ZMod p) :=
  (stepAlphabetNat M).image (Nat.cast : ℕ → ZMod p)

/-- Unfolding formula for `stepAlphabet`. -/
lemma stepAlphabet_def (p M : ℕ) :
    stepAlphabet p M = (stepAlphabetNat M).image (Nat.cast : ℕ → ZMod p) := by
  simp [stepAlphabet]

/-- Membership characterization for `stepAlphabet`. -/
@[simp, grind =]
lemma mem_stepAlphabet_iff {p M : ℕ} {z : ZMod p} :
    z ∈ stepAlphabet p M ↔ ∃ y ∈ stepAlphabetNat M, (y : ZMod p) = z := by
  simp [stepAlphabet]

/-- Zero always belongs to `stepAlphabet p M`. -/
lemma zero_mem_stepAlphabet (p M : ℕ) : (0 : ZMod p) ∈ stepAlphabet p M :=
  mem_stepAlphabet_iff.mpr ⟨0, zero_mem_stepAlphabetNat M, Nat.cast_zero⟩

/-- When $M < p$ and $1 < p$, $1 \notin Y$ in $\mathbb{Z}/p\mathbb{Z}$. -/
lemma one_notMem_stepAlphabet {p M : ℕ} (hp : 1 < p) (hMp : M < p) :
    (1 : ZMod p) ∉ stepAlphabet p M := by
  rw [mem_stepAlphabet_iff]
  rintro ⟨y, hy, hy1⟩
  have hy_lt : y < p := (le_of_mem_stepAlphabetNat hy).trans_lt hMp
  have : Fact (1 < p) := ⟨hp⟩
  have hv := congrArg ZMod.val hy1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt, ZMod.val_one] at hv
  subst hv
  exact one_notMem_stepAlphabetNat M hy

/-- Injectivity of `Nat.cast : ℕ → ZMod p` on `stepAlphabetNat M` when $M < p$. -/
lemma natCast_injOn_stepAlphabetNat {p M : ℕ} (hMp : M < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (stepAlphabetNat M) := by
  intro a ha b hb hab
  have ha_lt : a < p := (le_of_mem_stepAlphabetNat ha).trans_lt hMp
  have hb_lt : b < p := (le_of_mem_stepAlphabetNat hb).trans_lt hMp
  have h := congrArg ZMod.val hab
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] using h

/-- Product set $Y^n \subseteq (\mathbb{Z}/p\mathbb{Z})^n$ of restricted steps. -/
def restrictedStepSet (p M n : ℕ) : Finset (Fin n → ZMod p) :=
  Fintype.piFinset fun _ ↦ stepAlphabet p M

/-- Unfolding formula for `restrictedStepSet`. -/
lemma restrictedStepSet_def (p M n : ℕ) :
    restrictedStepSet p M n = Fintype.piFinset fun _ ↦ stepAlphabet p M := by
  simp [restrictedStepSet]

/-- Membership characterization for `restrictedStepSet`. -/
@[simp, grind =]
lemma mem_restrictedStepSet_iff {p M n : ℕ} {y : Fin n → ZMod p} :
    y ∈ restrictedStepSet p M n ↔ ∀ i : Fin n, y i ∈ stepAlphabet p M := by
  simp [restrictedStepSet]

/-- The $j$-th polynomial step $P_j(y)$ for $0 \le j < k$, with $P_0(y) = 0$ and
$P_j(y)_i = y_i^j$ for $j \ge 1$. -/
def polyStep {p k n : ℕ} (j : Fin k) (y : Fin n → ZMod p) : Fin n → ZMod p :=
  if j.1 = 0 then 0 else fun i ↦ (y i) ^ j.1

/-- Unfolding formula for `polyStep`. -/
lemma polyStep_def {p k n : ℕ} (j : Fin k) (y : Fin n → ZMod p) :
    polyStep j y = if j.1 = 0 then 0 else fun i ↦ (y i) ^ j.1 := by
  simp [polyStep]

/-- At index $0$, `polyStep` equals $0$. -/
@[simp, grind =]
lemma polyStep_zero {p k n : ℕ} [NeZero k] (y : Fin n → ZMod p) :
    polyStep (0 : Fin k) y = 0 := by
  simp [polyStep]

/-- At positive index $j.1 \neq 0$, `polyStep j y i = (y i) ^ j.1`. -/
@[simp, grind =]
lemma polyStep_apply_of_ne_zero {p k n : ℕ} {j : Fin k} (hj : j.1 ≠ 0)
    (y : Fin n → ZMod p) (i : Fin n) :
    polyStep j y i = (y i) ^ j.1 := by
  simp [polyStep, hj]

/-- At `j.succ`, `polyStep j.succ y i = (y i) ^ (j.1 + 1)`. -/
lemma polyStep_succ {p k n : ℕ} (j : Fin k) (y : Fin n → ZMod p) (i : Fin n) :
    polyStep j.succ y i = (y i) ^ (j.1 + 1) := by
  simp [polyStep]

/-- A set $A \subseteq (\mathbb{Z}/p\mathbb{Z})^n$ contains a nontrivial restricted $k$-term
polynomial progression with step bound $M$ if there exist $x \in (\mathbb{Z}/p\mathbb{Z})^n$ and
$y \in Y^n \setminus \{\vec{0}\}$ such that $x + P_j(y) \in A$ for all $0 \le j < k$. -/
def HasRestrictedPolyProg (k M : ℕ) {p n : ℕ} (A : Finset (Fin n → ZMod p)) : Prop :=
  ∃ x : Fin n → ZMod p, ∃ y ∈ restrictedStepSet p M n, y ≠ 0 ∧
    ∀ j : Fin k, x + polyStep j y ∈ A

/-- Unfolding characterization for `HasRestrictedPolyProg`. -/
lemma hasRestrictedPolyProg_iff (k M : ℕ) {p n : ℕ} (A : Finset (Fin n → ZMod p)) :
    HasRestrictedPolyProg k M A ↔
      ∃ x : Fin n → ZMod p, ∃ y ∈ restrictedStepSet p M n, y ≠ 0 ∧
        ∀ j : Fin k, x + polyStep j y ∈ A := by
  simp [HasRestrictedPolyProg]

/-- If $p > M^{k-1}$ and $y \in Y^n \setminus \{\vec{0}\}$, then the $k$ points
$x + P_0(y), \dots, x + P_{k-1}(y)$ are pairwise distinct. -/
theorem distinct_points_of_restrictedPolyProg {k M p n : ℕ} (hM : 2 ≤ M)
    (hpM : M ^ (k - 1) < p) (x : Fin n → ZMod p) {y : Fin n → ZMod p}
    (hy : y ∈ restrictedStepSet p M n) (hy0 : y ≠ 0) :
    Function.Injective fun j : Fin k ↦ x + polyStep j y := by
  have hy_nz : ∃ i : Fin n, y i ≠ 0 := by
    by_contra! hall
    exact hy0 (funext hall)
  obtain ⟨i, hi⟩ := hy_nz
  obtain ⟨m, hm, hmy⟩ := mem_stepAlphabet_iff.mp (mem_restrictedStepSet_iff.mp hy i)
  have hm2 : 2 ≤ m ∧ m ≤ M := by
    rcases mem_stepAlphabetNat_iff.mp hm with rfl | h2
    · exact absurd hmy.symm (by simpa using hi)
    · exact h2
  intro j₁ j₂ hj
  have hcoord : polyStep j₁ y i = polyStep j₂ y i := by
    have hpt := congrFun hj i
    simp only [Pi.add_apply, add_right_inj] at hpt
    exact hpt
  let valExp (j : Fin k) : ℕ := if j.1 = 0 then 0 else m ^ j.1
  have hval_lt (j : Fin k) : valExp j < p := by
    dsimp only [valExp]
    split_ifs with h0
    · omega
    · have hj_le : j.1 ≤ k - 1 := Nat.le_pred_of_lt j.2
      calc m ^ j.1 ≤ M ^ j.1 := Nat.pow_le_pow_left hm2.2 j.1
        _ ≤ M ^ (k - 1) := Nat.pow_le_pow_right (by omega) hj_le
        _ < p := hpM
  have hcast (j : Fin k) : (valExp j : ZMod p) = polyStep j y i := by
    dsimp only [valExp]
    split_ifs with h0
    · simp [polyStep, h0]
    · simp [polyStep, h0, hmy]
  have hmod : (valExp j₁ : ZMod p) = (valExp j₂ : ZMod p) := by
    rw [hcast, hcast, hcoord]
  have hveq : valExp j₁ = valExp j₂ := by
    have hv := congrArg ZMod.val hmod
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hval_lt j₁),
      Nat.mod_eq_of_lt (hval_lt j₂)] using hv
  ext
  by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
  · omega
  · simp only [valExp, h1, ↓reduceIte, h2] at hveq
    exact absurd hveq.symm (pow_ne_zero _ (by omega))
  · simp only [valExp, h1, ↓reduceIte, h2] at hveq
    exact absurd hveq (pow_ne_zero _ (by omega))
  · simp only [valExp, h1, ↓reduceIte, h2] at hveq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mpr hlt
      omega
    · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mpr hlt
      omega

end Progressions

/-! ### Counting Distribution $\mu$ and Valid $k$-Tuples -/

section CountingDistribution

/-- The local tuple $(a, a+y, \dots, a+y^{k-1})$ indexed by $j \in \mathrm{Fin}\,k$ for base
$a \in \mathbb{Z}/p\mathbb{Z}$ and step $y \in \mathbb{N}$. -/
def tupleOfStep (k : ℕ) {p : ℕ} (a : ZMod p) (y : ℕ) : Fin k → ZMod p :=
  fun j ↦ a + if j.1 = 0 then 0 else (y : ZMod p) ^ j.1

/-- Unfolding formula for `tupleOfStep`. -/
lemma tupleOfStep_def (k : ℕ) {p : ℕ} (a : ZMod p) (y : ℕ) :
    tupleOfStep k a y = fun j ↦ a + if j.1 = 0 then 0 else (y : ZMod p) ^ j.1 := by
  ext j
  simp [tupleOfStep]

/-- Evaluating `tupleOfStep` at $j = 0$ recovers $a$. -/
@[simp, grind =]
lemma tupleOfStep_zero {k p : ℕ} [NeZero k] (a : ZMod p) (y : ℕ) :
    tupleOfStep k a y 0 = a := by
  simp [tupleOfStep]

/-- Evaluating `tupleOfStep` at positive index $j.1 \neq 0$ gives $a + y^{j.1}$. -/
@[simp, grind =]
lemma tupleOfStep_of_ne_zero {k p : ℕ} {j : Fin k} (hj : j.1 ≠ 0) (a : ZMod p) (y : ℕ) :
    tupleOfStep k a y j = a + (y : ZMod p) ^ j.1 := by
  simp [tupleOfStep, hj]

/-- At `y = 0`, `tupleOfStep k a 0` is the constant diagonal tuple `fun _ ↦ a`. -/
@[simp, grind =]
lemma tupleOfStep_step_zero (k p : ℕ) (a : ZMod p) :
    tupleOfStep k a 0 = fun _ ↦ a := by
  ext j
  by_cases hj : j.1 = 0
  · simp [tupleOfStep, hj]
  · simp [tupleOfStep, hj, zero_pow hj]

/-- The support of the local progression distribution: all tuples
$(a, a+y, \dots, a+y^{k-1})$ with $a \in \mathbb{Z}/p\mathbb{Z}$ and $y \in Y$. -/
def progSupport (k M p : ℕ) : Set (Fin k → ZMod p) :=
  {v | ∃ a : ZMod p, ∃ y ∈ stepAlphabetNat M, v = tupleOfStep k a y}

/-- Unfolding characterization for `progSupport`. -/
@[simp, grind =]
lemma mem_progSupport_iff {k M p : ℕ} {v : Fin k → ZMod p} :
    v ∈ progSupport k M p ↔ ∃ a : ZMod p, ∃ y ∈ stepAlphabetNat M, v = tupleOfStep k a y := by
  simp [progSupport]

/-- Diagonal tuples $(a, \dots, a)$ always lie in `progSupport k M p`. -/
lemma const_mem_progSupport (k M p : ℕ) (a : ZMod p) :
    (fun _ : Fin k ↦ a) ∈ progSupport k M p :=
  ⟨a, 0, zero_mem_stepAlphabetNat M, (tupleOfStep_step_zero k p a).symm⟩

/-- For $k \ge 2$ and $M < p$, the pair $(a, y)$ is uniquely recovered from `tupleOfStep k a y`
when $y \in Y$. -/
lemma tupleOfStep_injective {k M p : ℕ} (hk : 2 ≤ k) (hMp : M < p)
    {a₁ a₂ : ZMod p} {y₁ y₂ : ℕ} (hy₁ : y₁ ∈ stepAlphabetNat M) (hy₂ : y₂ ∈ stepAlphabetNat M)
    (h : tupleOfStep k a₁ y₁ = tupleOfStep k a₂ y₂) :
    a₁ = a₂ ∧ y₁ = y₂ := by
  have hk0 : NeZero k := ⟨by omega⟩
  have ha : a₁ = a₂ := by
    have h0 := congrFun h 0
    simpa using h0
  subst ha
  have h1 : (y₁ : ZMod p) = (y₂ : ZMod p) := by
    let j1 : Fin k := ⟨1, hk⟩
    have hj1 : j1.1 ≠ 0 := Nat.one_ne_zero
    have hpt := congrFun h j1
    rw [tupleOfStep_of_ne_zero hj1, tupleOfStep_of_ne_zero hj1] at hpt
    simpa [j1] using add_left_cancel hpt
  exact ⟨rfl, natCast_injOn_stepAlphabetNat hMp hy₁ hy₂ h1⟩

private noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- The uniform probability mass function on $\mathbb{Z}/p\mathbb{Z}$ for $p \ne 0$. -/
noncomputable def uniformZModPMF (p : ℕ) [NeZero p] : PMF (ZMod p) :=
  PMF.ofFintype (fun _ : ZMod p ↦ (p : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p))

/-- Evaluation of `uniformZModPMF` at any element of $\mathbb{Z}/p\mathbb{Z}$. -/
@[simp, grind =]
lemma uniformZModPMF_apply (p : ℕ) [NeZero p] (z : ZMod p) :
    uniformZModPMF p z = (p : ℝ≥0∞)⁻¹ := by
  simp [uniformZModPMF]

private noncomputable def uniformStepPMF (M : ℕ) (hM : 2 ≤ M) : PMF (Finset.Icc 2 M) :=
  PMF.ofFintype (fun _ : Finset.Icc 2 M ↦ ((M - 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc, nsmul_eq_mul]
    have hcard : M + 1 - 2 = M - 1 := by omega
    rw [hcard]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _))

/-- The counting probability distribution $\mu = \frac{1}{2}\mu_{\mathrm{diag}} +
\frac{1}{2}\mu_{\mathrm{off}}$ on $(\mathbb{Z}/p\mathbb{Z})^k$ associated with step bound $M \ge 2$.
-/
noncomputable def progDist (k M p : ℕ) [NeZero p] (hM : 2 ≤ M) : PMF (Fin k → ZMod p) :=
  fairCoinPMF.bind fun isDiag ↦
    (uniformZModPMF p).bind fun a ↦
      if isDiag then PMF.pure (fun _ ↦ a)
      else (uniformStepPMF M hM).map fun y ↦ tupleOfStep k a y.1

/-- Support of `progDist k M p hM`. -/
@[simp]
lemma support_progDist {k M p : ℕ} [NeZero p] (hM : 2 ≤ M) :
    (progDist k M p hM).support = progSupport k M p := by
  classical
  ext v
  simp only [progDist, PMF.support_bind, Set.mem_iUnion, mem_progSupport_iff]
  constructor
  · rintro ⟨isDiag, _, a, _, hv⟩
    cases isDiag
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image,
        uniformStepPMF, PMF.support_ofFintype, Function.mem_support, ne_eq,
        ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and,
        Subtype.exists, Finset.mem_Icc] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      exact ⟨a, y, mem_stepAlphabetNat_iff.mpr (Or.inr hy), rfl⟩
    · simp only [↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hv
      exact ⟨a, 0, zero_mem_stepAlphabetNat M, hv.trans (tupleOfStep_step_zero k p a).symm⟩
  · rintro ⟨a, y, hy, rfl⟩
    have hcoin_true : true ∈ fairCoinPMF.support := by
      simp [fairCoinPMF, PMF.support_ofFintype]
    have hcoin_false : false ∈ fairCoinPMF.support := by
      simp [fairCoinPMF, PMF.support_ofFintype]
    have ha_supp : a ∈ (uniformZModPMF p).support := by
      simp [uniformZModPMF, PMF.support_ofFintype, ENNReal.natCast_ne_top]
    rcases mem_stepAlphabetNat_iff.mp hy with rfl | hy2
    · refine ⟨true, hcoin_true, a, ha_supp, ?_⟩
      simp [tupleOfStep_step_zero]
    · refine ⟨false, hcoin_false, a, ha_supp, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image,
        uniformStepPMF, PMF.support_ofFintype, Function.mem_support, ne_eq,
        ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true, true_and,
        Subtype.exists, Finset.mem_Icc]
      exact ⟨y, hy2, rfl⟩

/-- Every diagonal tuple $(a, \dots, a)$ has mass $\frac{1}{2p}$ under `progDist k M p hM`. -/
lemma progDist_diag_apply {k M p : ℕ} [NeZero p] (hk : 2 ≤ k) (hM : 2 ≤ M) (hMp : M < p)
    (a : ZMod p) :
    progDist k M p hM (fun _ ↦ a) = (2 * (p : ℝ≥0∞))⁻¹ := by
  classical
  have hk0 : NeZero k := ⟨by omega⟩
  rw [progDist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hdiag : ((uniformZModPMF p).bind fun a' ↦
      if true = true then PMF.pure (fun _ : Fin k ↦ a')
      else (uniformStepPMF M hM).map fun y ↦ tupleOfStep k a' y.1) (fun _ ↦ a) =
      (p : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp [uniformZModPMF]
    · intro a' _ ha'
      have hne : (fun _ : Fin k ↦ a) ≠ (fun _ : Fin k ↦ a') := fun h ↦
        ha' (congrFun h 0).symm
      simp [PMF.pure_apply, hne]
    · simp
  have hoff : ((uniformZModPMF p).bind fun a' ↦
      if false = true then PMF.pure (fun _ : Fin k ↦ a')
      else (uniformStepPMF M hM).map fun y ↦ tupleOfStep k a' y.1) (fun _ ↦ a) = 0 := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun a' _ ↦ mul_eq_zero_of_right _ ?_
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with heq
    · have heq' : tupleOfStep k a 0 = tupleOfStep k a' y.1 := by
        simpa [tupleOfStep_step_zero] using heq
      have h2 := (tupleOfStep_injective hk hMp (zero_mem_stepAlphabetNat M)
        (mem_stepAlphabetNat_iff.mpr (Or.inr (Finset.mem_Icc.mp y.2))) heq').2
      have := Finset.mem_Icc.mp y.2
      omega
    · rfl
  rw [hdiag, hoff, mul_zero, add_zero]
  change (2 : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ = (2 * (p : ℝ≥0∞))⁻¹
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]

/-- Every off-diagonal tuple `tupleOfStep k a y` ($2 \le y \le M$) has mass $\frac{1}{2p(M-1)}$
under `progDist k M p hM`. -/
lemma progDist_offDiag_apply {k M p : ℕ} [NeZero p] (hk : 2 ≤ k) (hM : 2 ≤ M) (hMp : M < p)
    (a : ZMod p) {y : ℕ} (hy : y ∈ Finset.Icc 2 M) :
    progDist k M p hM (tupleOfStep k a y) = (2 * (p : ℝ≥0∞) * ((M - 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  classical
  have hy_mem : y ∈ stepAlphabetNat M := mem_stepAlphabetNat_iff.mpr (Or.inr (Finset.mem_Icc.mp hy))
  rw [progDist, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hdiag : ((uniformZModPMF p).bind fun a' ↦
      if true = true then PMF.pure (fun _ : Fin k ↦ a')
      else (uniformStepPMF M hM).map fun y' ↦ tupleOfStep k a' y'.1)
      (tupleOfStep k a y) = 0 := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun a' _ ↦ mul_eq_zero_of_right _ ?_
    simp only [↓reduceIte, PMF.pure_apply]
    split_ifs with heq
    · have heq' : tupleOfStep k a y = tupleOfStep k a' 0 := by
        simpa [tupleOfStep_step_zero] using heq
      have h2 := (tupleOfStep_injective hk hMp hy_mem (zero_mem_stepAlphabetNat M) heq').2
      have := Finset.mem_Icc.mp hy
      omega
    · rfl
  have hoff : ((uniformZModPMF p).bind fun a' ↦
      if false = true then PMF.pure (fun _ : Fin k ↦ a')
      else (uniformStepPMF M hM).map fun y' ↦ tupleOfStep k a' y'.1)
      (tupleOfStep k a y) = (p : ℝ≥0∞)⁻¹ * ((M - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp only [uniformZModPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
        PMF.map_apply, tsum_fintype]
      congr 1
      rw [Finset.sum_eq_single ⟨y, hy⟩]
      · simp [uniformStepPMF]
      · intro y' _ hy'
        split_ifs with heq
        · have h2 := (tupleOfStep_injective hk hMp hy_mem
            (mem_stepAlphabetNat_iff.mpr (Or.inr (Finset.mem_Icc.mp y'.2))) heq).2
          exact absurd (Subtype.ext h2.symm) hy'
        · rfl
      · simp
    · intro a' _ ha'
      refine mul_eq_zero_of_right _ ?_
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      split_ifs with heq
      · have h1 := (tupleOfStep_injective hk hMp hy_mem
          (mem_stepAlphabetNat_iff.mpr (Or.inr (Finset.mem_Icc.mp y'.2))) heq).1
        exact absurd h1.symm ha'
      · rfl
    · simp
  rw [hdiag, hoff, mul_zero, zero_add]
  change (2 : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞)⁻¹ * ((M - 1 : ℕ) : ℝ≥0∞)⁻¹) =
    (2 * (p : ℝ≥0∞) * ((M - 1 : ℕ) : ℝ≥0∞))⁻¹
  rw [← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc]

/-- Every atom in the support of `progDist k M p hM` has probability at least
$\frac{1}{2p(M-1)}$. -/
lemma atom_ge_of_mem_support_progDist {k M p : ℕ} [NeZero p] (hk : 2 ≤ k) (hM : 2 ≤ M)
    (hMp : M < p) {v : Fin k → ZMod p} (hv : v ∈ (progDist k M p hM).support) :
    1 / (2 * (p : ℝ) * ((M : ℝ) - 1)) ≤ (progDist k M p hM v).toReal := by
  rw [support_progDist hM, mem_progSupport_iff] at hv
  obtain ⟨a, y, hy, rfl⟩ := hv
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hm1_ge : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM
    linarith
  rcases mem_stepAlphabetNat_iff.mp hy with rfl | hy2
  · rw [tupleOfStep_step_zero, progDist_diag_apply hk hM hMp a, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, one_div,
      inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  · rw [progDist_offDiag_apply hk hM hMp a (Finset.mem_Icc.mpr hy2), ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one, one_div]

/-- Every $j$-th coordinate marginal of `progDist k M p hM` assigns equal mass $1/p$ to every
element of $\mathbb{Z}/p\mathbb{Z}$. -/
lemma map_eval_progDist_apply {k M p : ℕ} [NeZero p] (hM : 2 ≤ M) (j : Fin k) (z : ZMod p) :
    ((progDist k M p hM).map (fun v ↦ v j)) z = (p : ℝ≥0∞)⁻¹ := by
  classical
  have hshift (c : ZMod p) :
      (∑ a : ZMod p, (p : ℝ≥0∞)⁻¹ * (if z = a + c then (1 : ℝ≥0∞) else 0)) = (p : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single (z - c)]
    · simp
    · intro a _ ha
      split_ifs with heq
      · exact absurd (eq_sub_of_add_eq heq.symm) ha
      · exact mul_zero _
    · simp
  rw [progDist, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  have hdiag : (((uniformZModPMF p).bind fun a ↦
      if true = true then PMF.pure (fun _ : Fin k ↦ a)
      else (uniformStepPMF M hM).map fun y ↦ tupleOfStep k a y.1).map (fun v ↦ v j)) z =
      (p : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
    simp [uniformZModPMF, PMF.pure_map, PMF.pure_apply, mul_ite]
  have hoff : (((uniformZModPMF p).bind fun a ↦
      if false = true then PMF.pure (fun _ : Fin k ↦ a)
      else (uniformStepPMF M hM).map fun y ↦ tupleOfStep k a y.1).map (fun v ↦ v j)) z =
      (p : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_bind, PMF.bind_apply, tsum_fintype]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, tupleOfStep_def,
      uniformZModPMF, PMF.ofFintype_apply, PMF.map_apply, tsum_fintype, Finset.mul_sum,
      mul_ite, mul_zero]
    rw [Finset.sum_comm]
    calc
      ∑ y : Finset.Icc 2 M, ∑ a : ZMod p,
          (if z = a + if j.1 = 0 then 0 else (y.1 : ZMod p) ^ j.1 then
            (p : ℝ≥0∞)⁻¹ * uniformStepPMF M hM y else 0)
          = ∑ y : Finset.Icc 2 M, uniformStepPMF M hM y *
              ∑ a : ZMod p, (p : ℝ≥0∞)⁻¹ *
                if z = a + if j.1 = 0 then 0 else (y.1 : ZMod p) ^ j.1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ y : Finset.Icc 2 M, uniformStepPMF M hM y * (p : ℝ≥0∞)⁻¹ := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [hshift]
      _ = (p : ℝ≥0∞)⁻¹ := by
            have hsum : (∑ y : Finset.Icc 2 M, uniformStepPMF M hM y) = 1 := by
              rw [← tsum_fintype (L := .unconditional _)]
              exact (uniformStepPMF M hM).tsum_coe
            rw [← Finset.sum_mul, hsum, one_mul]
  rw [hdiag, hoff]
  change (2 : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)⁻¹ = (p : ℝ≥0∞)⁻¹
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Every $j$-th coordinate marginal of `progDist k M p hM` equals `uniformZModPMF p`. -/
@[simp]
lemma map_eval_progDist {k M p : ℕ} [NeZero p] (hM : 2 ≤ M) (j : Fin k) :
    (progDist k M p hM).map (fun v ↦ v j) = uniformZModPMF p := by
  ext z
  rw [map_eval_progDist_apply hM j z, uniformZModPMF_apply]

/-- A tuple $(x_0, \dots, x_{k-1}) \in ((\mathbb{Z}/p\mathbb{Z})^n)^k$ is a valid $k$-tuple in
$A$ if every $x_j \in A$, the points $x_0, \dots, x_{k-1}$ are not all equal, and every coordinate
$i \in \mathrm{Fin}\,n$ yields a tuple $(x_{0,i}, \dots, x_{k-1,i})$ in `progSupport k M p`. -/
def IsValidKTuple (k M : ℕ) {p n : ℕ} (A : Finset (Fin n → ZMod p))
    (x : Fin k → Fin n → ZMod p) : Prop :=
  (∀ j : Fin k, x j ∈ A) ∧ (∃ j₁ j₂ : Fin k, x j₁ ≠ x j₂) ∧
    (∀ i : Fin n, (fun j : Fin k ↦ x j i) ∈ progSupport k M p)

/-- Unfolding characterization for `IsValidKTuple`. -/
lemma isValidKTuple_iff (k M : ℕ) {p n : ℕ} (A : Finset (Fin n → ZMod p))
    (x : Fin k → Fin n → ZMod p) :
    IsValidKTuple k M A x ↔
      (∀ j : Fin k, x j ∈ A) ∧ (∃ j₁ j₂ : Fin k, x j₁ ≠ x j₂) ∧
        (∀ i : Fin n, (fun j : Fin k ↦ x j i) ∈ progSupport k M p) := by
  simp [IsValidKTuple]

/-- Equivalence between containing a nontrivial restricted $k$-term polynomial progression and
containing a valid $k$-tuple for $k \ge 2$. -/
lemma hasRestrictedPolyProg_iff_exists_isValidKTuple {k M p n : ℕ} (hk : 2 ≤ k)
    (A : Finset (Fin n → ZMod p)) :
    HasRestrictedPolyProg k M A ↔ ∃ x : Fin k → Fin n → ZMod p, IsValidKTuple k M A x := by
  have hk0 : NeZero k := ⟨by omega⟩
  constructor
  · rintro ⟨x₀, y, hy_set, hy0, hxA⟩
    refine ⟨fun j ↦ x₀ + polyStep j y, hxA, ?_, ?_⟩
    · refine ⟨0, ⟨1, hk⟩, fun heq ↦ hy0 ?_⟩
      ext i
      have hj1 : (⟨1, hk⟩ : Fin k).1 ≠ 0 := Nat.one_ne_zero
      have h1 := congrFun heq i
      simp only [polyStep_zero, Pi.add_apply, Pi.zero_apply, add_zero,
        polyStep_apply_of_ne_zero hj1, pow_one] at h1
      simpa using left_eq_add.mp h1
    · intro i
      obtain ⟨m, hm, hmy⟩ := mem_stepAlphabet_iff.mp (mem_restrictedStepSet_iff.mp hy_set i)
      refine ⟨x₀ i, m, hm, ?_⟩
      ext j
      by_cases hj : j.1 = 0
      · simp [tupleOfStep, polyStep, hj]
      · simp [tupleOfStep, polyStep, hj, hmy]
  · rintro ⟨x, hxA, ⟨j₁, j₂, hne⟩, hsupp⟩
    choose a y hy_mem hxy using hsupp
    refine ⟨x 0, fun i ↦ (y i : ZMod p), mem_restrictedStepSet_iff.mpr fun i ↦
      mem_stepAlphabet_iff.mpr ⟨y i, hy_mem i, rfl⟩, ?_, fun j ↦ ?_⟩
    · intro hy0
      apply hne
      ext i
      have hyi0 : (y i : ZMod p) = 0 := congrFun hy0 i
      have hval (j : Fin k) : tupleOfStep k (a i) (y i) j = a i := by
        by_cases hj : j.1 = 0
        · simp [tupleOfStep, hj]
        · simp [tupleOfStep, hj, hyi0, zero_pow hj]
      have hpt1 : x j₁ i = a i := (congrFun (hxy i) j₁).trans (hval j₁)
      have hpt2 : x j₂ i = a i := (congrFun (hxy i) j₂).trans (hval j₂)
      rw [hpt1, hpt2]
    · have hpt : x 0 + polyStep j (fun i ↦ (y i : ZMod p)) = x j := by
        ext i
        have ha0 : a i = x 0 i := by
          have h0 := congrFun (hxy i) 0
          simpa using h0.symm
        have hcoord := congrFun (hxy i) j
        by_cases hj : j.1 = 0
        · have hj0 : j = 0 := Fin.ext hj
          subst hj0
          simp
        · rw [Pi.add_apply, polyStep_apply_of_ne_zero hj, ← ha0]
          rw [tupleOfStep_of_ne_zero hj] at hcoord
          exact hcoord.symm
      rw [hpt]
      exact hxA j

end CountingDistribution

/-! ### Translation Operators and Torsion-Rank Matrices -/

section RankMatrices

/-- The translation operator $Tf(x) = f(x + 1)$ on functions $\alpha \to R$. -/
def transOp {α R : Type*} [Add α] [One α] (f : α → R) (x : α) : R :=
  f (x + 1)

/-- Pointwise evaluation of `transOp`. -/
@[simp, grind =]
lemma transOp_apply {α R : Type*} [Add α] [One α] (f : α → R) (x : α) :
    transOp f x = f (x + 1) := by
  simp [transOp]

/-- The $R$-linear translation operator $T : (\mathbb{Z}/p\mathbb{Z} \to R) \to_{\ell[R]}
(\mathbb{Z}/p\mathbb{Z} \to R)$. -/
def transOpLinear (p : ℕ) (R : Type*) [Semiring R] :
    (ZMod p → R) →ₗ[R] (ZMod p → R) where
  toFun := transOp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `transOpLinear`. -/
@[simp, grind =]
lemma transOpLinear_apply (p : ℕ) (R : Type*) [Semiring R] (f : ZMod p → R) (x : ZMod p) :
    transOpLinear p R f x = f (x + 1) := by
  change transOp f x = f (x + 1)
  simp

/-- Iterated translation $(T^m f)(x) = f(x + m)$ on $\mathbb{Z}/p\mathbb{Z} \to R$. -/
@[simp]
lemma transOpLinear_pow_apply {p : ℕ} {R : Type*} [Semiring R] (m : ℕ)
    (f : ZMod p → R) (x : ZMod p) :
    ((transOpLinear p R ^ m) f) x = f (x + m) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, transOpLinear_apply, ih, Nat.cast_succ]
    congr 1
    ring

/-- The $(M-1) \times \ell$ matrix
$A_{\ell,M}(z) = (z^{y^j} - 1)_{2 \le y \le M,\ 1 \le j \le \ell}$ over a ring $R$, with rows
indexed by $r \in \mathrm{Fin}(M - 1)$ corresponding to $y = r + 2$ and columns indexed by
$j \in \mathrm{Fin}\,\ell$ corresponding to exponent $j + 1$. -/
def rankMatrix (ℓ M : ℕ) {R : Type*} [Ring R] (z : R) : Matrix (Fin (M - 1)) (Fin ℓ) R :=
  Matrix.of fun r j ↦ z ^ ((r.1 + 2) ^ (j.1 + 1)) - 1

/-- Entry evaluation of `rankMatrix`. -/
@[simp, grind =]
lemma rankMatrix_apply (ℓ M : ℕ) {R : Type*} [Ring R] (z : R)
    (r : Fin (M - 1)) (j : Fin ℓ) :
    rankMatrix ℓ M z r j = z ^ ((r.1 + 2) ^ (j.1 + 1)) - 1 := by
  simp [rankMatrix]

/-- Mapping a ring homomorphism over `rankMatrix` agrees with evaluating at the image. -/
lemma rankMatrix_map {ℓ M : ℕ} {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (z : R) :
    (rankMatrix ℓ M z).map φ = rankMatrix ℓ M (φ z) := by
  ext r j
  simp

/-- The finite-column, infinite-row matrix
$A_{\ell,\infty}(z) = (z^{y^j} - 1)_{y \ge 2,\ 1 \le j \le \ell}$, with rows indexed by
$r \in \mathbb{N}$ via $y = r + 2$. -/
def infRankMatrix (ℓ : ℕ) {R : Type*} [Ring R] (z : R) : Matrix ℕ (Fin ℓ) R :=
  Matrix.of fun r j ↦ z ^ ((r + 2) ^ (j.1 + 1)) - 1

/-- Entry evaluation of `infRankMatrix`. -/
@[simp, grind =]
lemma infRankMatrix_apply (ℓ : ℕ) {R : Type*} [Ring R] (z : R) (r : ℕ) (j : Fin ℓ) :
    infRankMatrix ℓ z r j = z ^ ((r + 2) ^ (j.1 + 1)) - 1 := by
  simp [infRankMatrix]

/-- Square $\ell \times \ell$ submatrix $M_S(z) = (z^{y_r^j} - 1)_{1 \le r, j \le \ell}$ for row
choices $y : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
def minorMatrix (ℓ : ℕ) (y : Fin ℓ → ℕ) {R : Type*} [Ring R] (z : R) :
    Matrix (Fin ℓ) (Fin ℓ) R :=
  Matrix.of fun r j ↦ z ^ ((y r) ^ (j.1 + 1)) - 1

/-- Entry evaluation of `minorMatrix`. -/
@[simp, grind =]
lemma minorMatrix_apply (ℓ : ℕ) (y : Fin ℓ → ℕ) {R : Type*} [Ring R] (z : R)
    (r j : Fin ℓ) :
    minorMatrix ℓ y z r j = z ^ ((y r) ^ (j.1 + 1)) - 1 := by
  simp [minorMatrix]

/-- The determinant minor polynomial $\Delta(M_y(X)) \in \mathbb{Z}[X]$ for row sequence
$y : \mathrm{Fin}\,\ell \to \mathbb{N}$. -/
noncomputable def minorPoly (ℓ : ℕ) (y : Fin ℓ → ℕ) : ℤ[X] :=
  (minorMatrix ℓ y (Polynomial.X : ℤ[X])).det

/-- Unfolding formula for `minorPoly`. -/
lemma minorPoly_def (ℓ : ℕ) (y : Fin ℓ → ℕ) :
    minorPoly ℓ y = (minorMatrix ℓ y (Polynomial.X : ℤ[X])).det := by
  simp [minorPoly]

/-- Evaluating `minorPoly ℓ y` at $z \in R$ via `Int.castRingHom R` yields the determinant of
`minorMatrix ℓ y z`. -/
@[simp]
lemma minorPoly_eval₂ {ℓ : ℕ} {y : Fin ℓ → ℕ} {R : Type*} [CommRing R] (z : R) :
    (minorPoly ℓ y).eval₂ (Int.castRingHom R) z = (minorMatrix ℓ y z).det := by
  rw [minorPoly_def]
  change Polynomial.eval₂RingHom (Int.castRingHom R) z
    (minorMatrix ℓ y (Polynomial.X : ℤ[X])).det = (minorMatrix ℓ y z).det
  rw [RingHom.map_det]
  congr 1
  ext r j
  simp

/-- Any $\ell \times \ell$ row-submatrix of `rankMatrix ℓ M z` equals `minorMatrix` at
$y_r = r + 2$. -/
lemma rankMatrix_submatrix_eq_minorMatrix {ℓ M : ℕ} {R : Type*} [Ring R] (z : R)
    (r : Fin ℓ → Fin (M - 1)) :
    (rankMatrix ℓ M z).submatrix r id = minorMatrix ℓ (fun i ↦ (r i).1 + 2) z := by
  ext i j
  simp

end RankMatrices

end Papers.arxiv_2610_12831
