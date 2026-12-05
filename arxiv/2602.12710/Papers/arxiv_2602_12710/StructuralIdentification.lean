module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurtulus Kidik and Dietmar Bauer, "On the
   relation between Global VAR Models and Matrix Time Series Models with Multiple Terms",
   arXiv:2602.12710 (v1), https://arxiv.org/abs/2602.12710. Original paper copyright (c) 2026
   Kurtulus Kidik and Dietmar Bauer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2602_12710.GlobalVAR
public import Papers.arxiv_2602_12710.MatrixAutoregression

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GVAR Structural Identification, Overidentification, and Alternating Estimation

This module formalizes Section 4 (lines 428–466) of `arXiv:2602.12710v1`: structural
identification equations relating reduced-form lag estimates to $\mathcal{G}_0$, sample and
population star-variable residual orthogonality, exact restriction minus parameter counts
$N[(N - 2)p M^2 - N + 1]$ and sharp positivity conditions, simplex regional weight
admissibility, and the alternating weighted least-squares regressor decomposition with monotone
objective descent, proved under standard Lean axioms.

## Main declarations

* **Structural identification, star-residual orthogonality, and overidentification counts**:
  `Papers.arxiv_2602_12710.structuralResidual`,
  `Papers.arxiv_2602_12710.structuralResidual_eq_zero_iff_eq_reducedFormLagMatrix`,
  `Papers.arxiv_2602_12710.starResidualMoment`,
  `Papers.arxiv_2602_12710.starResidualMoment_eq_mul_sum_starVarHom`,
  `Papers.arxiv_2602_12710.popStarResidualMoment`,
  `Papers.arxiv_2602_12710.popStarResidualMoment_eq_zero_of_uncorrelated`,
  `Papers.arxiv_2602_12710.gvarIdentEquationCount`,
  `Papers.arxiv_2602_12710.gvarUnconstrainedParamCount`,
  `Papers.arxiv_2602_12710.gvarIdentEquationCount_sub_unconstrained_factored`,
  `Papers.arxiv_2602_12710.gvarOveridentDegree_pos_iff`,
  `Papers.arxiv_2602_12710.IsSimplexRegionalWeight`.
* **Alternating optimization decomposition and monotone descent**:
  `Papers.arxiv_2602_12710.altFilteredRegressor`,
  `Papers.arxiv_2602_12710.satisfiesRegionalGVAR_starVarHom_iff_altFilteredRegressor`,
  `Papers.arxiv_2602_12710.regionalGVARResidual`, `Papers.arxiv_2602_12710.lsqObj`,
  `Papers.arxiv_2602_12710.IsAltParamStep`, `Papers.arxiv_2602_12710.IsAltWeightStep`,
  `Papers.arxiv_2602_12710.antitone_lsqObj_iterates`.

## Source correspondence

Corresponds to Kidik and Bauer, `arXiv:2602.12710v1`, `main.tex`,
Section 4 (lines 428–466).

## Formalization Notes

None. For the overidentification count $N[(N - 2)p M^2 - N + 1]$ in Section 4 (lines 443–446),
the authors write `"which is in general positive for N > 2"`: for every $N > 2$, $p \ge 1$, and
$M \ge 2$ it is strictly positive, whereas on the scalar-variable boundary $M = 1$ with $p = 1$ it
equals $-N < 0$ (and at $M = 1, p = 2, N = 3$ it equals $0$); `gvarOveridentDegree_pos_iff` gives
the exact necessary and sufficient condition.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ProbabilityTheory

namespace Papers.arxiv_2602_12710

/-! ### 1. Structural Identification, Moment Orthogonality, and Overidentification Count -/

section StructuralIdentification

/-- Structural identification residual
$\hat{V}_j = \hat{\mathcal{G}}_0 \hat{\mathcal{A}}_j -
(\hat{\mathcal{A}}_{j,\varobslash} + \hat{\mathcal{B}}_{j,\varobslash} W)$ matching reduced-form
estimates $\hat{\mathcal{A}}_j$ against structural $\mathrm{GVAR}$ parameters. -/
def structuralResidual {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [Ring R]
    (Bhat0 : n → Matrix m s R) (Ahat : Matrix (n × m) (n × m) R)
    (AhatReg : n → Matrix m m R) (BhatReg : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) : Matrix (n × m) (n × m) R :=
  structuralG0 Bhat0 W * Ahat - structuralLagMatrix AhatReg BhatReg W

/-- Definitional expansion of `structuralResidual`. -/
theorem structuralResidual_def {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [Ring R]
    (Bhat0 : n → Matrix m s R) (Ahat : Matrix (n × m) (n × m) R)
    (AhatReg : n → Matrix m m R) (BhatReg : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) :
    structuralResidual Bhat0 Ahat AhatReg BhatReg W =
      structuralG0 Bhat0 W * Ahat - structuralLagMatrix AhatReg BhatReg W :=
  rfl

/-- Rewriting the structural identification equation
$\hat{\mathcal{G}}_0 \hat{\mathcal{A}}_j =
\hat{\mathcal{A}}_{j,\varobslash} + \hat{\mathcal{B}}_{j,\varobslash} W + \hat{V}_j$. -/
theorem mul_eq_structuralLagMatrix_add_structuralResidual {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [Ring R]
    (Bhat0 : n → Matrix m s R) (Ahat : Matrix (n × m) (n × m) R)
    (AhatReg : n → Matrix m m R) (BhatReg : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) :
    structuralG0 Bhat0 W * Ahat =
      structuralLagMatrix AhatReg BhatReg W +
        structuralResidual Bhat0 Ahat AhatReg BhatReg W := by
  rw [structuralResidual_def, add_sub_cancel]

/-- On the true reduced-form lag matrix
`reducedFormLagMatrix B₀ A_j B_j W`, `structuralResidual` vanishes whenever
`IsUnit (structuralG0 B₀ W)`. -/
@[simp, grind =]
theorem structuralResidual_reducedFormLagMatrix_eq_zero {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (B₀ : n → Matrix m s R) (A_j : n → Matrix m m R) (B_j : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (hG0 : IsUnit (structuralG0 B₀ W)) :
    structuralResidual B₀ (reducedFormLagMatrix B₀ A_j B_j W) A_j B_j W = 0 := by
  have hdet : IsUnit (structuralG0 B₀ W).det := (Matrix.isUnit_iff_isUnit_det _).mp hG0
  rw [structuralResidual_def, reducedFormLagMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]

/-- When `IsUnit (structuralG0 Bhat0 W)`, `structuralResidual Bhat0 Ahat AhatReg BhatReg W = 0`
holds if and only if `Ahat = reducedFormLagMatrix Bhat0 AhatReg BhatReg W`. -/
theorem structuralResidual_eq_zero_iff_eq_reducedFormLagMatrix {n m s R : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype s] [CommRing R]
    (Bhat0 : n → Matrix m s R) (Ahat : Matrix (n × m) (n × m) R)
    (AhatReg : n → Matrix m m R) (BhatReg : n → Matrix m s R)
    (W : Matrix (n × s) (n × m) R) (hG0 : IsUnit (structuralG0 Bhat0 W)) :
    structuralResidual Bhat0 Ahat AhatReg BhatReg W = 0 ↔
      Ahat = reducedFormLagMatrix Bhat0 AhatReg BhatReg W := by
  have hdet : IsUnit (structuralG0 Bhat0 W).det := (Matrix.isUnit_iff_isUnit_det _).mp hG0
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h]
    exact structuralResidual_reducedFormLagMatrix_eq_zero Bhat0 AhatReg BhatReg W hG0⟩
  have hmul : structuralG0 Bhat0 W * Ahat = structuralLagMatrix AhatReg BhatReg W :=
    sub_eq_zero.mp h
  calc
    Ahat = (structuralG0 Bhat0 W)⁻¹ * (structuralG0 Bhat0 W * Ahat) := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = reducedFormLagMatrix Bhat0 AhatReg BhatReg W := by
      rw [hmul, reducedFormLagMatrix_def]

/-! #### Star-Variable Residual Orthogonality -/

/-- Sample regional star-variable residual cross-moment matrix
$\sum_{j \neq i} \omega_{i,j} B_0^{(i)} \sum_{t \in S} Y_{t,:,j} \hat{U}_{t,:,i}^\top$ over a
finite observation window `S : Finset ℤ` (such as `Finset.Icc ((p : ℤ) + 1) T`). -/
def starResidualMoment {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Semiring R]
    (S : Finset ℤ) (ω : n → n → R) (B₀ : n → Matrix m m R)
    (Y Uhat : ℤ → Matrix m n R) (i : n) : Matrix m m R :=
  ∑ j ∈ Finset.univ.erase i,
    ω i j • (B₀ i * ∑ t ∈ S, vecMulVec (regionCol Y t j) (regionCol Uhat t i))

/-- Definitional expansion of `starResidualMoment`. -/
theorem starResidualMoment_def {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Semiring R] (S : Finset ℤ) (ω : n → n → R) (B₀ : n → Matrix m m R)
    (Y Uhat : ℤ → Matrix m n R) (i : n) :
    starResidualMoment S ω B₀ Y Uhat i =
      ∑ j ∈ Finset.univ.erase i,
        ω i j • (B₀ i * ∑ t ∈ S, vecMulVec (regionCol Y t j) (regionCol Uhat t i)) :=
  rfl

/-- Under `IsZeroDiagWeight ω` over a commutative semiring, `starResidualMoment` equals
$B_0^{(i)} \sum_{t \in S} Y_{t,:,i}^* \hat{U}_{t,:,i}^\top$ formed from the contemporaneous star
variable `starVarHom ω 1 Y`. -/
theorem starResidualMoment_eq_mul_sum_starVarHom {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommSemiring R]
    (S : Finset ℤ) {ω : n → n → R} (hω : IsZeroDiagWeight ω)
    (B₀ : n → Matrix m m R) (Y Uhat : ℤ → Matrix m n R) (i : n) :
    starResidualMoment S ω B₀ Y Uhat i =
      B₀ i * ∑ t ∈ S, vecMulVec (regionCol (starVarHom ω 1 Y) t i) (regionCol Uhat t i) := by
  rw [starResidualMoment_def]
  have hsmul :
      (∑ j ∈ Finset.univ.erase i,
          ω i j • (B₀ i * ∑ t ∈ S, vecMulVec (regionCol Y t j) (regionCol Uhat t i))) =
        B₀ i * ∑ j ∈ Finset.univ.erase i,
          ω i j • ∑ t ∈ S, vecMulVec (regionCol Y t j) (regionCol Uhat t i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_smul (B₀ i) (ω i j) _).symm
  rw [hsmul]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ext v₁ v₂
  rw [Matrix.sum_apply, vecMulVec_apply, regionCol_apply, regionCol_apply,
    congr_fun (starVarHom_one_col ω Y t i) v₁, Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), isZeroDiagWeight_iff ω |>.mp hω i,
    mul_zero, zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, vecMulVec_apply, regionCol_apply, smul_eq_mul]
  ring

/-- Sample orthogonality implication: if the sample cross-moment between `starVarHom ω 1 Y` and
`Uhat` over `Finset.Icc ((p : ℤ) + 1) T` vanishes in region `i`, then `starResidualMoment` vanishes
in region `i`. -/
theorem starResidualMoment_Icc_eq_zero_of_orthog {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommSemiring R]
    {p : ℕ} {T : ℤ} {ω : n → n → R} (hω : IsZeroDiagWeight ω)
    (B₀ : n → Matrix m m R) (Y Uhat : ℤ → Matrix m n R) (i : n)
    (horth : ∑ t ∈ Finset.Icc ((p : ℤ) + 1) T,
      vecMulVec (regionCol (starVarHom ω (1 : Matrix m m R) Y) t i) (regionCol Uhat t i) = 0) :
    starResidualMoment (Finset.Icc ((p : ℤ) + 1) T) ω B₀ Y Uhat i = 0 := by
  rw [starResidualMoment_eq_mul_sum_starVarHom _ hω, horth, Matrix.mul_zero]

/-- Population regional star-variable residual cross-moment matrix
$\sum_{j \neq i} \omega_{i,j} B_0^{(i)} \mathbb{E}[Y_{t,:,j} U_{t,:,i}^\top]$ at time `t` on a
measure space `(Ω, μ)`. -/
noncomputable def popStarResidualMoment {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) (ω : n → n → ℝ) (B₀ : n → Matrix m m ℝ)
    (Y U : ℤ → Ω → Matrix m n ℝ) (t : ℤ) (i : n) : Matrix m m ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    ω i j • (B₀ i * Matrix.of fun v₁ v₂ ↦ ∫ ω', Y t ω' v₁ j * U t ω' v₂ i ∂μ)

/-- Definitional expansion of `popStarResidualMoment`. -/
theorem popStarResidualMoment_def {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) (ω : n → n → ℝ) (B₀ : n → Matrix m m ℝ)
    (Y U : ℤ → Ω → Matrix m n ℝ) (t : ℤ) (i : n) :
    popStarResidualMoment μ ω B₀ Y U t i =
      ∑ j ∈ Finset.univ.erase i,
        ω i j • (B₀ i * Matrix.of fun v₁ v₂ ↦ ∫ ω', Y t ω' v₁ j * U t ω' v₂ i ∂μ) :=
  rfl

/-- Population algebraic identity: under `IsZeroDiagWeight ω` and pairwise product integrability of
`Y t` with `U t · · i`, `popStarResidualMoment` equals
$B_0^{(i)} \mathbb{E}[Y_{t,:,i}^* U_{t,:,i}^\top]$. -/
theorem popStarResidualMoment_eq_mul_starVarHom {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) {ω : n → n → ℝ} (hω : IsZeroDiagWeight ω)
    (B₀ : n → Matrix m m ℝ) (Y U : ℤ → Ω → Matrix m n ℝ) (t : ℤ) (i : n)
    (hint : ∀ (j : n) (v₁ v₂ : m), Integrable (fun ω' ↦ Y t ω' v₁ j * U t ω' v₂ i) μ) :
    popStarResidualMoment μ ω B₀ Y U t i =
      B₀ i * Matrix.of fun v₁ v₂ ↦
        ∫ ω', starVarHom ω 1 (fun s ↦ Y s ω') t v₁ i * U t ω' v₂ i ∂μ := by
  rw [popStarResidualMoment_def]
  have hsmul :
      (∑ j ∈ Finset.univ.erase i,
          ω i j • (B₀ i * Matrix.of fun v₁ v₂ ↦ ∫ ω', Y t ω' v₁ j * U t ω' v₂ i ∂μ)) =
        B₀ i * ∑ j ∈ Finset.univ.erase i,
          ω i j • Matrix.of fun v₁ v₂ ↦ ∫ ω', Y t ω' v₁ j * U t ω' v₂ i ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_smul (B₀ i) (ω i j) _).symm
  rw [hsmul]
  congr 1
  ext v₁ v₂
  rw [Matrix.sum_apply, Matrix.of_apply]
  have hfun : (fun ω' ↦ starVarHom ω 1 (fun s ↦ Y s ω') t v₁ i * U t ω' v₂ i) =
      fun ω' ↦ ∑ j ∈ Finset.univ.erase i, ω i j * (Y t ω' v₁ j * U t ω' v₂ i) := by
    ext ω'
    rw [congr_fun (starVarHom_one_col ω (fun s ↦ Y s ω') t i) v₁, Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), isZeroDiagWeight_iff ω |>.mp hω i,
      mul_zero, zero_add, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hint_fn : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω' ↦ ω i j * (Y t ω' v₁ j * U t ω' v₂ i)) μ :=
    fun j _ ↦ (hint j v₁ v₂).const_mul (ω i j)
  have hsum_int : ∀ (s : Finset n) (g : n → Ω → ℝ),
      (∀ j ∈ s, Integrable (g j) μ) →
      Integrable (fun ω' ↦ ∑ j ∈ s, g j ω') μ ∧
        (∫ ω', ∑ j ∈ s, g j ω' ∂μ) = ∑ j ∈ s, ∫ ω', g j ω' ∂μ := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have ha_int : Integrable (g a) μ := hg a (Finset.mem_insert_self a s)
        have hs_int : ∀ j ∈ s, Integrable (g j) μ := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
        obtain ⟨hsum_int', hsum_eq⟩ := ih hs_int
        have hsum_ins : (fun ω' ↦ ∑ j ∈ insert a s, g j ω') =
            fun ω' ↦ g a ω' + ∑ j ∈ s, g j ω' := by
          ext ω'; exact Finset.sum_insert ha
        refine ⟨hsum_ins ▸ ha_int.add hsum_int', ?_⟩
        simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hsum_int', hsum_eq]
  rw [(hsum_int (Finset.univ.erase i)
    (fun j ω' ↦ ω i j * (Y t ω' v₁ j * U t ω' v₂ i)) hint_fn).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, integral_const_mul]

/-- Population star-variable residual orthogonality: if `Y t` and `U t · · i` belong to $L^2(\mu)$
and the contemporaneous star variable `starVarHom ω 1 Y t · i` has zero expected product with the
regional structural innovation `U t · i`, then `popStarResidualMoment` vanishes. -/
theorem popStarResidualMoment_eq_zero_of_uncorrelated {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (μ : Measure Ω) {ω : n → n → ℝ} (hω : IsZeroDiagWeight ω)
    (B₀ : n → Matrix m m ℝ) (Y U : ℤ → Ω → Matrix m n ℝ) (t : ℤ) (i : n)
    (hY : ∀ (j : n) (v : m), MemLp (fun ω' ↦ Y t ω' v j) 2 μ)
    (hU : ∀ v : m, MemLp (fun ω' ↦ U t ω' v i) 2 μ)
    (horth : ∀ v₁ v₂ : m,
      ∫ ω', starVarHom ω (1 : Matrix m m ℝ) (fun s ↦ Y s ω') t v₁ i * U t ω' v₂ i ∂μ = 0) :
    popStarResidualMoment μ ω B₀ Y U t i = 0 := by
  rw [popStarResidualMoment_eq_mul_starVarHom μ hω B₀ Y U t i
    fun j v₁ v₂ ↦ (hY j v₁).integrable_mul (hU v₂)]
  have hzero : (Matrix.of fun v₁ v₂ : m ↦
      ∫ ω', starVarHom ω (1 : Matrix m m ℝ) (fun s ↦ Y s ω') t v₁ i * U t ω' v₂ i ∂μ) = 0 := by
    ext v₁ v₂
    exact horth v₁ v₂
  rw [hzero, Matrix.mul_zero]

/-! #### Exact Restriction and Parameter Counting Identity -/

/-- Total scalar equation count $p(MN)^2 + N M^2$ combining the $p$ reduced-form-to-structural
matrix equations (`p * (M * N) ^ 2`) and the $N$ regional star-variable residual orthogonality
blocks (`N * M ^ 2`). -/
def gvarIdentEquationCount (p M N : ℕ) : ℕ :=
  p * (M * N) ^ 2 + N * M ^ 2

/-- Definitional expansion of `gvarIdentEquationCount`. -/
theorem gvarIdentEquationCount_def (p M N : ℕ) :
    gvarIdentEquationCount p M N = p * (M * N) ^ 2 + N * M ^ 2 :=
  rfl

/-- Total unconstrained structural parameter count $2 p N M^2 + N M^2 + N(N - 1)$ for
$(A_j^{(i)}, B_j^{(i)})_{j=1}^p$, $B_0^{(i)}$, and off-diagonal weights $(w_{i,j})_{j \neq i}$. -/
def gvarUnconstrainedParamCount (p M N : ℕ) : ℕ :=
  2 * p * N * M ^ 2 + N * M ^ 2 + N * (N - 1)

/-- Definitional expansion of `gvarUnconstrainedParamCount`. -/
theorem gvarUnconstrainedParamCount_def (p M N : ℕ) :
    gvarUnconstrainedParamCount p M N = 2 * p * N * M ^ 2 + N * M ^ 2 + N * (N - 1) :=
  rfl

/-- Row-sum-normalized structural parameter count $2 p N M^2 + N M^2 + N(N - 2)$ when the $N$
simplex row-sum constraints $\sum_{j \neq i} w_{i,j} = 1$ are imposed ($2 \le N$). -/
def gvarNormalizedParamCount (p M N : ℕ) : ℕ :=
  2 * p * N * M ^ 2 + N * M ^ 2 + N * (N - 2)

/-- Definitional expansion of `gvarNormalizedParamCount`. -/
theorem gvarNormalizedParamCount_def (p M N : ℕ) :
    gvarNormalizedParamCount p M N = 2 * p * N * M ^ 2 + N * M ^ 2 + N * (N - 2) :=
  rfl

/-- Exact integer difference between the number of identifying restrictions and unconstrained
parameters for $1 \le N$: equals $(N - 2) p N M^2 - N(N - 1)$. -/
theorem gvarIdentEquationCount_sub_unconstrained {p M N : ℕ} (hN : 1 ≤ N) :
    (gvarIdentEquationCount p M N : ℤ) - (gvarUnconstrainedParamCount p M N : ℤ) =
      ((N : ℤ) - 2) * p * N * M ^ 2 - N * (N - 1) := by
  rw [gvarIdentEquationCount_def, gvarUnconstrainedParamCount_def]
  push_cast [Nat.cast_sub hN]
  ring

/-- Factored form $(N - 2) p N M^2 - N(N - 1) = N [ (N - 2) p M^2 - N + 1 ]$ of the
overidentification degree. -/
private theorem gvarOveridentDegree_factored (p M N : ℕ) :
    ((N : ℤ) - 2) * p * N * M ^ 2 - N * (N - 1) =
      (N : ℤ) * (((N : ℤ) - 2) * p * M ^ 2 - N + 1) := by
  ring

/-- Combined restriction minus unconstrained parameter identity for $1 \le N$. -/
theorem gvarIdentEquationCount_sub_unconstrained_factored {p M N : ℕ} (hN : 1 ≤ N) :
    (gvarIdentEquationCount p M N : ℤ) - (gvarUnconstrainedParamCount p M N : ℤ) =
      (N : ℤ) * (((N : ℤ) - 2) * p * M ^ 2 - N + 1) :=
  (gvarIdentEquationCount_sub_unconstrained hN).trans (gvarOveridentDegree_factored p M N)

/-- Under the row-sum normalization $\sum_{j \neq i} w_{i,j} = 1$ ($2 \le N$), the restriction
minus parameter difference increases by $N$ to $N(N - 2)(p M^2 - 1)$. -/
theorem gvarIdentEquationCount_sub_normalized {p M N : ℕ} (hN : 2 ≤ N) :
    (gvarIdentEquationCount p M N : ℤ) - (gvarNormalizedParamCount p M N : ℤ) =
      (N : ℤ) * ((N : ℤ) - 2) * ((p : ℤ) * M ^ 2 - 1) := by
  rw [gvarIdentEquationCount_def, gvarNormalizedParamCount_def]
  push_cast [Nat.cast_sub hN]
  ring

/-- Exact necessary and sufficient condition for strict overidentification
$N[(N - 2)p M^2 - N + 1] > 0$ when $N > 2$: holds if and only if $2 \le p M^2$ and
$(p, M, N) \neq (2, 1, 3)$. -/
theorem gvarOveridentDegree_pos_iff {p M N : ℕ} (hN : 2 < N) :
    0 < (N : ℤ) * (((N : ℤ) - 2) * p * M ^ 2 - N + 1) ↔
      2 ≤ p * M ^ 2 ∧ ¬ (p = 2 ∧ M = 1 ∧ N = 3) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
  rw [mul_pos_iff_of_pos_left hNpos]
  have hrew : ((N : ℤ) - 2) * p * M ^ 2 - N + 1 =
      ((N : ℤ) - 2) * ((p : ℤ) * M ^ 2 - 1) - 1 := by ring
  rw [hrew]
  refine ⟨fun hpos ↦ ?_, fun ⟨hpm, hnot⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · by_contra hlt
      have hle1 : (p : ℤ) * M ^ 2 ≤ 1 := by exact_mod_cast (by omega : p * M ^ 2 ≤ 1)
      have hN2 : (0 : ℤ) ≤ (N : ℤ) - 2 := by omega
      have hnonpos : ((N : ℤ) - 2) * ((p : ℤ) * M ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hN2 (by linarith)
      linarith
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num at hpos
  · by_cases hpm2 : p * M ^ 2 = 2
    · have hM1 : M = 1 := by
        rcases M with _ | _ | M'
        · simp at hpm2
        · rfl
        · rcases p with _ | p'
          · simp at hpm2
          · have h4 : 4 ≤ (p' + 1) * (M' + 2) ^ 2 := by
              have : 4 ≤ (M' + 2) * (M' + 2) := by
                calc
                  4 = 2 * 2 := by norm_num
                  _ ≤ (M' + 2) * (M' + 2) := Nat.mul_le_mul (by omega) (by omega)
              rw [sq]
              exact le_trans this (Nat.le_mul_of_pos_left _ (Nat.succ_pos p'))
            rw [Nat.add_assoc, show 1 + 1 = 2 from rfl] at hpm2
            omega
      have hp2 : p = 2 := by subst hM1; simpa using hpm2
      have hNne3 : N ≠ 3 := fun h3 ↦ hnot ⟨hp2, hM1, h3⟩
      have hN4 : (4 : ℤ) ≤ (N : ℤ) := by exact_mod_cast (by omega : 4 ≤ N)
      subst hM1 hp2
      calc
        (0 : ℤ) < (4 - 2) * 1 - 1 := by norm_num
        _ ≤ ((N : ℤ) - 2) * ((↑(2 : ℕ) : ℤ) * (↑(1 : ℕ) : ℤ) ^ 2 - 1) - 1 := by
          norm_num; omega
    · have hpm3 : (3 : ℤ) ≤ (p : ℤ) * M ^ 2 := by exact_mod_cast (by omega : 3 ≤ p * M ^ 2)
      have hN3 : (1 : ℤ) ≤ (N : ℤ) - 2 := by omega
      nlinarith

/-- For every multi-variable matrix time series ($M \ge 2$) with positive lag order ($p \ge 1$) and
more than two regions ($N > 2$), the unconstrained GVAR identification system is strictly
overidentified: $N[(N - 2)p M^2 - N + 1] > 0$. -/
theorem gvarOveridentDegree_pos_of_two_le_vars {p M N : ℕ}
    (hN : 2 < N) (hp : 1 ≤ p) (hM : 2 ≤ M) :
    0 < (N : ℤ) * (((N : ℤ) - 2) * p * M ^ 2 - N + 1) := by
  rw [gvarOveridentDegree_pos_iff hN]
  exact ⟨by nlinarith, fun h ↦ by omega⟩

/-- On the scalar-variable boundary $M = 1$ with $p = 1$, $N[(N - 2)p M^2 - N + 1] = -N$. -/
theorem gvarIdentEquationCount_sub_unconstrained_one_one {N : ℕ} (hN : 1 ≤ N) :
    (gvarIdentEquationCount 1 1 N : ℤ) - (gvarUnconstrainedParamCount 1 1 N : ℤ) = -(N : ℤ) := by
  rw [gvarIdentEquationCount_sub_unconstrained_factored hN]
  push_cast
  ring

/-- Admissibility predicate for simplex regional weights: zero diagonal ($w_{i,i} = 0$), entrywise
nonnegativity ($w_{i,j} \ge 0$), and unit off-diagonal row sums ($\sum_{j \neq i} w_{i,j} = 1$). -/
def IsSimplexRegionalWeight {n : Type*} [Fintype n] [DecidableEq n] (ω : n → n → ℝ) : Prop :=
  (∀ i : n, ω i i = 0) ∧
    (∀ i j : n, 0 ≤ ω i j) ∧
    (∀ i : n, ∑ j ∈ Finset.univ.erase i, ω i j = 1)

/-- Definitional expansion of `IsSimplexRegionalWeight`. -/
theorem isSimplexRegionalWeight_def {n : Type*} [Fintype n] [DecidableEq n] (ω : n → n → ℝ) :
    IsSimplexRegionalWeight ω =
      ((∀ i : n, ω i i = 0) ∧
        (∀ i j : n, 0 ≤ ω i j) ∧
        (∀ i : n, ∑ j ∈ Finset.univ.erase i, ω i j = 1)) :=
  rfl

/-- Logical characterization of `IsSimplexRegionalWeight`. -/
@[simp, grind =]
theorem isSimplexRegionalWeight_iff {n : Type*} [Fintype n] [DecidableEq n] (ω : n → n → ℝ) :
    IsSimplexRegionalWeight ω ↔
      (∀ i : n, ω i i = 0) ∧
        (∀ i j : n, 0 ≤ ω i j) ∧
        (∀ i : n, ∑ j ∈ Finset.univ.erase i, ω i j = 1) :=
  Iff.rfl

/-- Every simplex regional weight satisfies `IsZeroDiagWeight`. -/
theorem IsSimplexRegionalWeight.isZeroDiagWeight {n : Type*} [Fintype n] [DecidableEq n]
    {ω : n → n → ℝ} (hω : IsSimplexRegionalWeight ω) : IsZeroDiagWeight ω :=
  isZeroDiagWeight_iff ω |>.mpr hω.1

/-- Equal-neighbor weights `equalNeighborWeight N` satisfy `IsSimplexRegionalWeight` whenever
`1 < N`. -/
theorem isSimplexRegionalWeight_equalNeighborWeight {N : ℕ} (hN : 1 < N) :
    IsSimplexRegionalWeight (equalNeighborWeight N) := by
  refine ⟨equalNeighborWeight_self N, equalNeighborWeight_nonneg, fun i ↦ ?_⟩
  have hsum := sum_equalNeighborWeight hN i
  rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), equalNeighborWeight_self, zero_add] at hsum

end StructuralIdentification

/-! ### 2. Alternating Optimization Regressor Decomposition and Monotone Descent -/

section AlternatingOptimization

/-- Filtered regional regressor
$\tilde{Y}_{t,:,j}^{(i)} = \sum_{l=0}^q B_l^{(i)} Y_{t-l,:,j}$ used in the second step of the
alternating GVAR weight-and-coefficient estimation routine. -/
def altFilteredRegressor {m n R : Type*} [Fintype m] [Semiring R] {q : ℕ}
    (B_i : Fin (q + 1) → Matrix m m R) (Y : ℤ → Matrix m n R) (t : ℤ) (j : n) : m → R :=
  ∑ l : Fin (q + 1), B_i l *ᵥ regionCol Y (t - (l : ℕ)) j

/-- Definitional expansion of `altFilteredRegressor`. -/
theorem altFilteredRegressor_def {m n R : Type*} [Fintype m] [Semiring R] {q : ℕ}
    (B_i : Fin (q + 1) → Matrix m m R) (Y : ℤ → Matrix m n R) (t : ℤ) (j : n) :
    altFilteredRegressor B_i Y t j =
      ∑ l : Fin (q + 1), B_i l *ᵥ regionCol Y (t - (l : ℕ)) j :=
  rfl

/-- Coordinatewise evaluation of `altFilteredRegressor`. -/
@[simp, grind =]
theorem altFilteredRegressor_apply {m n R : Type*} [Fintype m] [Semiring R] {q : ℕ}
    (B_i : Fin (q + 1) → Matrix m m R) (Y : ℤ → Matrix m n R) (t : ℤ) (j : n) (v : m) :
    altFilteredRegressor B_i Y t j v =
      ∑ l : Fin (q + 1), (B_i l *ᵥ regionCol Y (t - (l : ℕ)) j) v := by
  simp [altFilteredRegressor_def]

/-- Under `IsZeroDiagWeight ω` over a commutative semiring, the star-variable distributed lag
$\sum_{l=0}^q B_l^{(i)} Y_{t-l,:,i}^*$ rewrites as the weighted regional regressor sum
$\sum_{j \neq i} \omega_{i,j} \tilde{Y}_{t,:,j}^{(i)}$. -/
theorem sum_starVarHom_eq_sum_altFilteredRegressor {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommSemiring R] {q : ℕ}
    (B : Fin (q + 1) → n → Matrix m m R) {ω : n → n → R} (hω : IsZeroDiagWeight ω)
    (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    (∑ l : Fin (q + 1), B l i *ᵥ regionCol (starVarHom ω 1 Y) (t - (l : ℕ)) i) =
      ∑ j ∈ Finset.univ.erase i, ω i j • altFilteredRegressor (fun l ↦ B l i) Y t j := by
  ext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, altFilteredRegressor_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcol : regionCol (starVarHom ω 1 Y) (t - (l : ℕ)) i =
      ∑ j ∈ Finset.univ.erase i, ω i j • regionCol Y (t - (l : ℕ)) j := by
    ext w
    rw [regionCol_apply, congr_fun (starVarHom_one_col ω Y (t - (l : ℕ)) i) w, Matrix.mulVec,
      dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      isZeroDiagWeight_iff ω |>.mp hω i, mul_zero, zero_add, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Pi.smul_apply, regionCol_apply, smul_eq_mul, mul_comm]
  rw [hcol]
  have hlin : (B l i *ᵥ ∑ j ∈ Finset.univ.erase i, ω i j • regionCol Y (t - (l : ℕ)) j) v =
      ∑ j ∈ Finset.univ.erase i, ω i j * (B l i *ᵥ regionCol Y (t - (l : ℕ)) j) v := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  exact hlin

/-- **Alternating optimization regressor identity**: under `IsZeroDiagWeight ω` over a commutative
ring, `SatisfiesRegionalGVAR A B Y (starVarHom ω 1 Y) U` holds if and only if for every $t \in
\mathbb{Z}$ and region $i \in n$,
$Y_{t,:,i} - \sum_{j=1}^p A_j^{(i)} Y_{t-j,:,i} =
\sum_{j \neq i} \omega_{i,j} \tilde{Y}_{t,:,j}^{(i)} + U_{t,:,i}$. -/
theorem satisfiesRegionalGVAR_starVarHom_iff_altFilteredRegressor {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] {p q : ℕ}
    (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m m R)
    {ω : n → n → R} (hω : IsZeroDiagWeight ω)
    (Y U : ℤ → Matrix m n R) :
    SatisfiesRegionalGVAR A B Y (starVarHom ω 1 Y) U ↔
      ∀ (t : ℤ) (i : n),
        regionCol Y t i - ∑ j : Fin p, A j i *ᵥ regionCol Y (t - ((j : ℕ) + 1 : ℤ)) i =
          (∑ j ∈ Finset.univ.erase i, ω i j • altFilteredRegressor (fun l ↦ B l i) Y t j) +
            regionCol U t i := by
  rw [satisfiesRegionalGVAR_iff]
  refine forall_congr' fun t ↦ forall_congr' fun i ↦ ?_
  have hcolY : (fun v ↦ Y t v i) = regionCol Y t i := by ext v; simp
  have hcolU : (fun v ↦ U t v i) = regionCol U t i := by ext v; simp
  have hsumA : (∑ j : Fin p, A j i *ᵥ fun v ↦ Y (t - ((j : ℕ) + 1 : ℤ)) v i) =
      ∑ j : Fin p, A j i *ᵥ regionCol Y (t - ((j : ℕ) + 1 : ℤ)) i := rfl
  have hsumB : (∑ l : Fin (q + 1), B l i *ᵥ fun w ↦ starVarHom ω 1 Y (t - (l : ℕ)) w i) =
      ∑ j ∈ Finset.univ.erase i, ω i j • altFilteredRegressor (fun l ↦ B l i) Y t j :=
    sum_starVarHom_eq_sum_altFilteredRegressor B hω Y t i
  rw [hcolY, hcolU, hsumA, hsumB, sub_eq_iff_eq_add]
  exact ⟨fun h ↦ h.trans (by abel), fun h ↦ h.trans (by abel)⟩

/-- Empirical regional GVAR residual vector at time `t` in region `i` for candidate parameters
`(A, B, ω)`. -/
def regionalGVARResidual {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R] {p q : ℕ}
    (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m m R)
    (ω : n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) : m → R :=
  regionCol Y t i -
    (∑ j : Fin p, A j i *ᵥ regionCol Y (t - ((j : ℕ) + 1 : ℤ)) i) -
    (∑ l : Fin (q + 1), B l i *ᵥ regionCol (starVarHom ω 1 Y) (t - (l : ℕ)) i)

/-- Definitional expansion of `regionalGVARResidual`. -/
theorem regionalGVARResidual_def {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [CommRing R] {p q : ℕ}
    (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m m R)
    (ω : n → n → R) (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionalGVARResidual A B ω Y t i =
      regionCol Y t i -
        (∑ j : Fin p, A j i *ᵥ regionCol Y (t - ((j : ℕ) + 1 : ℤ)) i) -
        (∑ l : Fin (q + 1), B l i *ᵥ regionCol (starVarHom ω 1 Y) (t - (l : ℕ)) i) :=
  rfl

/-- Under `IsZeroDiagWeight ω`, `regionalGVARResidual` equals the linear regression residual of
$Y_{t,:,i} - \sum_j A_j^{(i)} Y_{t-j,:,i}$ on $\tilde{Y}_{t,:,j}^{(i)}$ with weights $\omega_{i,j}$.
-/
theorem regionalGVARResidual_eq_sub_altFilteredRegressor {m n R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [CommRing R] {p q : ℕ}
    (A : Fin p → n → Matrix m m R) (B : Fin (q + 1) → n → Matrix m m R)
    {ω : n → n → R} (hω : IsZeroDiagWeight ω) (Y : ℤ → Matrix m n R) (t : ℤ) (i : n) :
    regionalGVARResidual A B ω Y t i =
      (regionCol Y t i - ∑ j : Fin p, A j i *ᵥ regionCol Y (t - ((j : ℕ) + 1 : ℤ)) i) -
        ∑ j ∈ Finset.univ.erase i, ω i j • altFilteredRegressor (fun l ↦ B l i) Y t j := by
  rw [regionalGVARResidual_def, sum_starVarHom_eq_sum_altFilteredRegressor B hω Y t i]

/-- Joint empirical weighted least-squares objective
$\sum_{i \in n} \sum_{t \in S} r_{t,i}^\top P_i r_{t,i}$ across sample times `S : Finset ℤ` and
regional weighting matrices `P : n → Matrix m m ℝ` (e.g. $P_i = I_M$ or $P_i = \Omega_i^{-1}$). -/
def lsqObj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (A : Fin p → n → Matrix m m ℝ) (B : Fin (q + 1) → n → Matrix m m ℝ)
    (ω : n → n → ℝ) : ℝ :=
  ∑ i : n, ∑ t ∈ S,
    regionalGVARResidual A B ω Y t i ⬝ᵥ (P i *ᵥ regionalGVARResidual A B ω Y t i)

/-- Definitional expansion of `lsqObj`. -/
theorem lsqObj_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (A : Fin p → n → Matrix m m ℝ) (B : Fin (q + 1) → n → Matrix m m ℝ)
    (ω : n → n → ℝ) :
    lsqObj S P Y A B ω =
      ∑ i : n, ∑ t ∈ S,
        regionalGVARResidual A B ω Y t i ⬝ᵥ (P i *ᵥ regionalGVARResidual A B ω Y t i) :=
  rfl

/-- `lsqObj` is nonnegative whenever every regional weighting matrix `P i` is positive semidefinite.
-/
theorem lsqObj_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) {P : n → Matrix m m ℝ} (hP : ∀ i : n, (P i).PosSemidef)
    (Y : ℤ → Matrix m n ℝ)
    (A : Fin p → n → Matrix m m ℝ) (B : Fin (q + 1) → n → Matrix m m ℝ)
    (ω : n → n → ℝ) :
    0 ≤ lsqObj S P Y A B ω := by
  rw [lsqObj_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ by
    simpa only [star_trivial] using
      (hP i).dotProduct_mulVec_nonneg (regionalGVARResidual A B ω Y t i)

/-- Step 1 of alternating least squares: `(A', B')` minimizes `lsqObj` over an admissible parameter
set `AdmAB` given fixed regional weights `ω`. -/
def IsAltParamStep {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (AdmAB : Set ((Fin p → n → Matrix m m ℝ) × (Fin (q + 1) → n → Matrix m m ℝ)))
    (ω : n → n → ℝ)
    (A' : Fin p → n → Matrix m m ℝ) (B' : Fin (q + 1) → n → Matrix m m ℝ) : Prop :=
  (A', B') ∈ AdmAB ∧
    ∀ AB ∈ AdmAB, lsqObj S P Y A' B' ω ≤ lsqObj S P Y AB.1 AB.2 ω

/-- Definitional expansion of `IsAltParamStep`. -/
theorem isAltParamStep_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (AdmAB : Set ((Fin p → n → Matrix m m ℝ) × (Fin (q + 1) → n → Matrix m m ℝ)))
    (ω : n → n → ℝ)
    (A' : Fin p → n → Matrix m m ℝ) (B' : Fin (q + 1) → n → Matrix m m ℝ) :
    IsAltParamStep S P Y AdmAB ω A' B' =
      ((A', B') ∈ AdmAB ∧
        ∀ AB ∈ AdmAB, lsqObj S P Y A' B' ω ≤ lsqObj S P Y AB.1 AB.2 ω) :=
  rfl

/-- Step 2 of alternating least squares: `ω'` minimizes `lsqObj` over an admissible weight set
`AdmW` (such as `IsZeroDiagWeight` or `IsSimplexRegionalWeight`) given fixed `(A, B)`. -/
def IsAltWeightStep {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (AdmW : Set (n → n → ℝ))
    (A : Fin p → n → Matrix m m ℝ) (B : Fin (q + 1) → n → Matrix m m ℝ)
    (ω' : n → n → ℝ) : Prop :=
  ω' ∈ AdmW ∧ ∀ ω ∈ AdmW, lsqObj S P Y A B ω' ≤ lsqObj S P Y A B ω

/-- Definitional expansion of `IsAltWeightStep`. -/
theorem isAltWeightStep_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    (S : Finset ℤ) (P : n → Matrix m m ℝ) (Y : ℤ → Matrix m n ℝ)
    (AdmW : Set (n → n → ℝ))
    (A : Fin p → n → Matrix m m ℝ) (B : Fin (q + 1) → n → Matrix m m ℝ)
    (ω' : n → n → ℝ) :
    IsAltWeightStep S P Y AdmW A B ω' =
      (ω' ∈ AdmW ∧ ∀ ω ∈ AdmW, lsqObj S P Y A B ω' ≤ lsqObj S P Y A B ω) :=
  rfl

/-- Each full two-step alternating optimization update `(A, B, ω) ↦ (A', B', ω')` weakly decreases
the joint weighted least-squares objective `lsqObj`. -/
theorem lsqObj_le_of_altSteps {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    {S : Finset ℤ} {P : n → Matrix m m ℝ} {Y : ℤ → Matrix m n ℝ}
    {AdmAB : Set ((Fin p → n → Matrix m m ℝ) × (Fin (q + 1) → n → Matrix m m ℝ))}
    {AdmW : Set (n → n → ℝ)}
    {A A' : Fin p → n → Matrix m m ℝ} {B B' : Fin (q + 1) → n → Matrix m m ℝ}
    {ω ω' : n → n → ℝ}
    (hAB_mem : (A, B) ∈ AdmAB) (hω_mem : ω ∈ AdmW)
    (hStep1 : IsAltParamStep S P Y AdmAB ω A' B')
    (hStep2 : IsAltWeightStep S P Y AdmW A' B' ω') :
    lsqObj S P Y A' B' ω' ≤ lsqObj S P Y A B ω :=
  (hStep2.2 ω hω_mem).trans (hStep1.2 (A, B) hAB_mem)

/-- Any iterate sequence `(A_k, B_k, ω_k)_{k ∈ ℕ}` produced by alternating `IsAltParamStep` and
`IsAltWeightStep` has monotone non-increasing (`Antitone`) joint least-squares objective values. -/
theorem antitone_lsqObj_iterates {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] {p q : ℕ}
    {S : Finset ℤ} {P : n → Matrix m m ℝ} {Y : ℤ → Matrix m n ℝ}
    {AdmAB : Set ((Fin p → n → Matrix m m ℝ) × (Fin (q + 1) → n → Matrix m m ℝ))}
    {AdmW : Set (n → n → ℝ)}
    (Aseq : ℕ → Fin p → n → Matrix m m ℝ)
    (Bseq : ℕ → Fin (q + 1) → n → Matrix m m ℝ)
    (ωseq : ℕ → n → n → ℝ)
    (hAB0 : (Aseq 0, Bseq 0) ∈ AdmAB)
    (hω0 : ωseq 0 ∈ AdmW)
    (hStep1 : ∀ k : ℕ, IsAltParamStep S P Y AdmAB (ωseq k) (Aseq (k + 1)) (Bseq (k + 1)))
    (hStep2 : ∀ k : ℕ, IsAltWeightStep S P Y AdmW (Aseq (k + 1)) (Bseq (k + 1)) (ωseq (k + 1))) :
    Antitone (fun k ↦ lsqObj S P Y (Aseq k) (Bseq k) (ωseq k)) := by
  have hmemAB : ∀ k : ℕ, (Aseq k, Bseq k) ∈ AdmAB := fun k ↦ by
    cases k with
    | zero => exact hAB0
    | succ k => exact (hStep1 k).1
  have hmemW : ∀ k : ℕ, ωseq k ∈ AdmW := fun k ↦ by
    cases k with
    | zero => exact hω0
    | succ k => exact (hStep2 k).1
  exact antitone_nat_of_succ_le fun k ↦
    lsqObj_le_of_altSteps (hmemAB k) (hmemW k) (hStep1 k) (hStep2 k)

end AlternatingOptimization

end Papers.arxiv_2602_12710
