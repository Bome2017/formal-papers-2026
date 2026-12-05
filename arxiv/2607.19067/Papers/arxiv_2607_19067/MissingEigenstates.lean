module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.LerchZeta
public import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
public import Papers.arxiv_2607_19067.Dilation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Absence of Critical-Line BBM Eigenstates and Scope of the de Branges Remark

This module formalizes the candidate Bender--Brody--Müller (BBM) Hurwitz-zeta eigenfunctions
`ψ_z(x) = -ζ(z, x + 1)`, proves their Hurwitz shift-difference reduction `(Δ ψ_z)(x) = x^{-z}` on
`(1, ∞)` and formal dilation eigenvalue relation with `E = i(2z - 1)`, establishes that `ψ_z`
defines no state in the metric completion `H̃_{η₀}` for `Re z ≤ 1 / 2` (in contrast to `Re z > 1`,
where `ψ_z` does define a completed state), deduces the realization-independent obstruction across
all self-adjoint extensions of the BBM core in `H̃_{η₀}`, and proves that the immediate de Branges
candidate `E(z) = ξ(1 / 2 + i z)` satisfies `E^\# = E` and therefore fails the strict
Hermite--Biehler inequality (`arXiv:2607.19067v1`).

## Main declarations

* `Papers.«arxiv-2607.19067».hurwitzZetaReal`, `Papers.«arxiv-2607.19067».bbmEigenfunction`,
  `Papers.«arxiv-2607.19067».bbmEigenvalue`: real-parameter Hurwitz zeta continuation `ζ(z, x)`,
  candidate eigenfunction `ψ_z(x) = -ζ(z, x + 1)`, and spectral parameter `i(2z - 1)`.
* `Papers.«arxiv-2607.19067».bbmEigenfunction_zero_eq_zero_iff`,
  `Papers.«arxiv-2607.19067».shiftDiffFun_bbmEigenfunction_of_gt_one`,
  `Papers.«arxiv-2607.19067».dilationDiffFun_shiftDiffFun_bbmEigenfunction_of_gt_one`: boundary
  quantization condition `ψ_z(0) = 0 ↔ ζ(z) = 0`, Hurwitz shift identity `(Δ ψ_z)(x) = x^{-z}` for
  `x > 1`, and formal dilation eigenvalue equation on `(1, ∞)`.
* `Papers.«arxiv-2607.19067».DefinesCompletedState`,
  `Papers.«arxiv-2607.19067».integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one_iff`,
  `Papers.«arxiv-2607.19067».exists_definesCompletedState_bbmEigenfunction_of_one_lt_re`,
  `Papers.«arxiv-2607.19067».not_exists_definesCompletedState_bbmEigenfunction`,
  `Papers.«arxiv-2607.19067».not_exists_tendsto_core_bbmEigenfunction`: representation of
  completed states via `Δ̄`, sharp `(1, ∞)` square-integrability threshold `Re z > 1 / 2`,
  positive completed-state existence on `Re z > 1`, and absence of `ψ_z` (including distributional
  limits of `η₀`-convergent core sequences) on the critical line `Re z = 1 / 2`.
* `Papers.«arxiv-2607.19067».selfAdjointBbmRealizations`,
  `Papers.«arxiv-2607.19067».freeBbmRealization_mem_selfAdjointBbmRealizations`,
  `Papers.«arxiv-2607.19067».forall_operator_not_exists_bbmEigenstate`,
  `Papers.«arxiv-2607.19067».no_selfAdjointBbmRealization_has_bbmEigenstate`:
  realization-independent exclusion of critical-line BBM eigenstates across all self-adjoint
  realizations in `H̃_{η₀}`.
* `Papers.«arxiv-2607.19067».hermiteBiehlerConj`,
  `Papers.«arxiv-2607.19067».IsStrictHermiteBiehler`,
  `Papers.«arxiv-2607.19067».isStrictHermiteBiehler_add_I`,
  `Papers.«arxiv-2607.19067».deBrangesXiCandidate`,
  `Papers.«arxiv-2607.19067».hermiteBiehlerConj_deBrangesXiCandidate`,
  `Papers.«arxiv-2607.19067».not_isStrictHermiteBiehler_deBrangesXiCandidate`: Hermite--Biehler
  involution, strict Hermite--Biehler class, symmetry `E^\# = E` of `E(z) = ξ(1 / 2 + i z)`, and
  failure of the strict Hermite--Biehler inequality.

## Source correspondence

* Candidate eigenfunctions, boundary condition, and Hurwitz shift identity (`main.tex` L60,
  L238--243, `eq:hurwitz`; `supp.tex` Section 7 L413, L421--424): `hurwitzZetaReal`,
  `hurwitzZetaReal_sub_add_one`, `bbmEigenfunction`, `bbmEigenvalue`,
  `bbmEigenvalue_critical_line`, `bbmEigenfunction_zero`, `bbmEigenfunction_zero_eq_zero_iff`,
  `shiftDiffFun_bbmEigenfunction_of_gt_one`, `shiftDiffFun_bbmEigenfunction_of_le_one`,
  `dilationDiffFun_shiftDiffFun_bbmEigenfunction_of_gt_one`.
* Theorem S14 (`supp.tex` `thm:S-eigenstates`, L415--426; `main.tex` L244):
  `DefinesCompletedState`, `exists_definesCompletedState_iff_memLp`,
  `integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one_iff`,
  `not_integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one`,
  `not_memLp_shiftDiffFun_bbmEigenfunction_of_re_le_half`,
  `not_memLp_shiftDiffFun_bbmEigenfunction`,
  `not_exists_definesCompletedState_bbmEigenfunction_of_re_le_half`,
  `not_exists_definesCompletedState_bbmEigenfunction`,
  `not_exists_tendsto_core_bbmEigenfunction_of_re_le_half`,
  `not_exists_tendsto_core_bbmEigenfunction`.
* Corollary S15 (`supp.tex` `cor:S-kill`, L428--431; `main.tex` L244--245):
  `selfAdjointBbmRealizations`, `freeBbmRealization_mem_selfAdjointBbmRealizations`,
  `forall_operator_not_exists_bbmEigenstate`, `no_selfAdjointBbmRealization_has_bbmEigenstate`,
  `bbmBoundary_iff_and_no_selfAdjointBbmRealization_eigenstate`.
* Scope of the de Branges remark (`main.tex` L246--248; `supp.tex` Section 8 L445--456):
  `hermiteBiehlerConj`, `IsStrictHermiteBiehler`, `isStrictHermiteBiehler_add_I`,
  `deBrangesXiCandidate`, `deBrangesXiCandidate_eq_riemannBigXi`,
  `differentiable_deBrangesXiCandidate`, `hermiteBiehlerConj_deBrangesXiCandidate_apply`,
  `hermiteBiehlerConj_deBrangesXiCandidate`,
  `not_norm_hermiteBiehlerConj_lt_deBrangesXiCandidate`,
  `not_isStrictHermiteBiehler_deBrangesXiCandidate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace Distributions ENNReal Topology ContDiff LinearPMap

/-! ### 1. BBM candidate eigenfunctions `ψ_z(x) = -ζ(z, x + 1)` and Hurwitz shift identity -/

/-- Meromorphically continued Hurwitz zeta function `ζ(z, x)` for complex exponent `z : ℂ` and
real shift parameter `x : ℝ` (specialized from the Lerch zeta continuation at `α = 0`). -/
def hurwitzZetaReal (z : ℂ) (x : ℝ) : ℂ := lerchZeta 0 x z

theorem hurwitzZetaReal_def : hurwitzZetaReal = fun z x ↦ lerchZeta 0 x z := (rfl)

@[simp] theorem hurwitzZetaReal_apply (z : ℂ) (x : ℝ) : hurwitzZetaReal z x = lerchZeta 0 x z :=
  (rfl)

/-- For `x > 0` and `Re z > 1`, the Dirichlet series `∑_{n ≥ 0} (n + x)^{-z}` converges to
`hurwitzZetaReal z x`. -/
theorem hasSum_hurwitzZetaReal_of_one_lt_re {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + x : ℝ) : ℂ) ^ z) (hurwitzZetaReal z x) := by
  simpa [hurwitzZetaReal_apply] using hasSum_lerchZeta_of_one_lt_re 0 hx hz

/-- Series representation `ζ(z, x) = ∑'_{n : ℕ} 1 / (n + x)^z` for `x > 0` and `Re z > 1`. -/
theorem hurwitzZetaReal_eq_tsum_of_one_lt_re {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 1 < z.re) :
    hurwitzZetaReal z x = ∑' n : ℕ, 1 / (((n : ℝ) + x : ℝ) : ℂ) ^ z :=
  (hasSum_hurwitzZetaReal_of_one_lt_re hx hz).tsum_eq.symm

/-- At shift parameter `x = 1`, `hurwitzZetaReal z 1` coincides with the Riemann zeta function
`ζ(z)`. -/
theorem hurwitzZetaReal_one (z : ℂ) : hurwitzZetaReal z 1 = riemannZeta z := by
  rw [hurwitzZetaReal_apply, lerchZeta_zero_one_eq_riemannZeta]

/-- Meromorphic Hurwitz shift recurrence `ζ(z, x) - ζ(z, x + 1) = x^{-z}` for all `x > 0` and
`z ∈ ℂ`. -/
theorem hurwitzZetaReal_sub_add_one {x : ℝ} (hx : 0 < x) (z : ℂ) :
    hurwitzZetaReal z x - hurwitzZetaReal z (x + 1) = (x : ℂ) ^ (-z) := by
  rw [hurwitzZetaReal_apply, hurwitzZetaReal_apply,
    lerchZeta_beta_add_one_of_int ⟨0, Int.cast_zero.symm⟩ hx z]; ring

/-- The Bender--Brody--Müller candidate eigenfunction `ψ_z(x) = -ζ(z, x + 1)`. -/
def bbmEigenfunction (z : ℂ) (x : ℝ) : ℂ := -hurwitzZetaReal z (x + 1)

theorem bbmEigenfunction_def : bbmEigenfunction = fun z x ↦ -hurwitzZetaReal z (x + 1) := (rfl)

@[simp] theorem bbmEigenfunction_apply (z : ℂ) (x : ℝ) :
    bbmEigenfunction z x = -lerchZeta 0 (x + 1) z := (rfl)

/-- The formal Bender--Brody--Müller eigenvalue `E(z) = i(2z - 1)` associated to `ψ_z`. -/
def bbmEigenvalue (z : ℂ) : ℂ := Complex.I * (2 * z - 1)

theorem bbmEigenvalue_def : bbmEigenvalue = fun z : ℂ ↦ Complex.I * (2 * z - 1) := (rfl)

@[simp] theorem bbmEigenvalue_apply (z : ℂ) : bbmEigenvalue z = Complex.I * (2 * z - 1) := (rfl)

/-- On the critical line `z = 1 / 2 + i γ` (`γ ∈ ℝ`), the BBM eigenvalue equals `-2 γ`. -/
theorem bbmEigenvalue_critical_line (γ : ℝ) :
    bbmEigenvalue ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = ((-2 * γ : ℝ) : ℂ) := by
  rw [bbmEigenvalue_apply]; push_cast
  calc
    Complex.I * (2 * (1 / 2 + Complex.I * (γ : ℂ)) - 1) =
        2 * (Complex.I * Complex.I) * (γ : ℂ) := by ring
    _ = -2 * (γ : ℂ) := by rw [Complex.I_mul_I]; ring

/-- At the boundary `x = 0`, `ψ_z(0) = -ζ(z)`. -/
theorem bbmEigenfunction_zero (z : ℂ) : bbmEigenfunction z 0 = -riemannZeta z := by
  rw [bbmEigenfunction_apply, zero_add, lerchZeta_zero_one_eq_riemannZeta]

/-- The BBM Dirichlet boundary quantization condition `ψ_z(0) = 0` is equivalent to `ζ(z) = 0`. -/
theorem bbmEigenfunction_zero_eq_zero_iff (z : ℂ) :
    bbmEigenfunction z 0 = 0 ↔ riemannZeta z = 0 := by
  rw [bbmEigenfunction_zero, neg_eq_zero]

/-- Hurwitz shift-difference identity: for `x > 1`, `(Δ ψ_z)(x) = x^{-z}`. -/
theorem shiftDiffFun_bbmEigenfunction_of_gt_one (z : ℂ) {x : ℝ} (hx : 1 < x) :
    shiftDiffFun (bbmEigenfunction z) x = (x : ℂ) ^ (-z) := by
  have hsub := hurwitzZetaReal_sub_add_one (zero_lt_one.trans hx) z
  rw [hurwitzZetaReal_apply, hurwitzZetaReal_apply] at hsub
  rw [shiftDiffFun_of_gt_one _ hx, bbmEigenfunction_apply, bbmEigenfunction_apply,
    sub_add_cancel, ← hsub]; ring

/-- On `(-∞, 1]` (in particular on `(0, 1]`), `(Δ ψ_z)(x) = -ζ(z, x + 1)`. -/
theorem shiftDiffFun_bbmEigenfunction_of_le_one (z : ℂ) {x : ℝ} (hx : x ≤ 1) :
    shiftDiffFun (bbmEigenfunction z) x = -hurwitzZetaReal z (x + 1) := by
  rw [shiftDiffFun_of_le_one _ hx, bbmEigenfunction_apply, hurwitzZetaReal_apply]

/-- Pointwise on `(1, ∞)`, the formal dilation operator `D = -i(2x ∂_x + 1)` acts on `Δ ψ_z` with
eigenvalue `i(2z - 1)`. -/
theorem dilationDiffFun_shiftDiffFun_bbmEigenfunction_of_gt_one (z : ℂ) {x : ℝ} (hx : 1 < x) :
    dilationDiffFun (shiftDiffFun (bbmEigenfunction z)) x =
      bbmEigenvalue z * shiftDiffFun (bbmEigenfunction z) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hev : shiftDiffFun (bbmEigenfunction z) =ᶠ[𝓝 x] fun y : ℝ ↦ (y : ℂ) ^ (-z) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact shiftDiffFun_bbmEigenfunction_of_gt_one z hy
  have hx_re : 0 < ((x : ℂ)).re := by simpa using hx0
  have hderiv_id : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).congr_deriv (by simp)
  have hderiv_pow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-z)) ((-z) * (x : ℂ) ^ (-z - 1)) x :=
    (((hasDerivAt_id (x : ℂ)).cpow_const (Or.inl hx_re)).scomp x hderiv_id).congr_deriv (by simp)
  have hd : deriv (shiftDiffFun (bbmEigenfunction z)) x = (-z) * (x : ℂ) ^ (-z - 1) :=
    hev.deriv_eq.trans hderiv_pow.deriv
  have hmul : (x : ℂ) * (x : ℂ) ^ (-z - 1) = (x : ℂ) ^ (-z) := by
    have h1 := Complex.cpow_add (-z - 1) 1 (Complex.ofReal_ne_zero.mpr hx0.ne')
    rw [sub_add_cancel, Complex.cpow_one] at h1
    simpa [mul_comm] using h1.symm
  rw [dilationDiffFun_apply, hd, shiftDiffFun_bbmEigenfunction_of_gt_one z hx,
    bbmEigenvalue_apply]
  calc
    -Complex.I * (2 * (x : ℂ) * (-z * (x : ℂ) ^ (-z - 1)) + (x : ℂ) ^ (-z)) =
        -Complex.I * (-2 * z * ((x : ℂ) * (x : ℂ) ^ (-z - 1)) + (x : ℂ) ^ (-z)) := by ring
    _ = -Complex.I * (-2 * z * (x : ℂ) ^ (-z) + (x : ℂ) ^ (-z)) := by rw [hmul]
    _ = Complex.I * (2 * z - 1) * (x : ℂ) ^ (-z) := by ring

/-! ### 2. Absence of critical-line BBM eigenstates from `H̃_{η₀}` -/

/-- A function `ψ : ℝ → ℂ` on `(0, ∞)` defines the completed state `Ψ ∈ H̃_{η₀}` if the unitary
shift-difference coordinate `Δ̄ Ψ ∈ L²(ℝ₊)` agrees almost everywhere on `(0, ∞)` with the
pointwise shift difference `Δ ψ`. -/
def DefinesCompletedState (ψ : ℝ → ℂ) (Ψ : BbmCompletion) : Prop :=
  (completedShiftDiff Ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] shiftDiffFun ψ

theorem definesCompletedState_def (ψ : ℝ → ℂ) (Ψ : BbmCompletion) :
    DefinesCompletedState ψ Ψ =
      ((completedShiftDiff Ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] shiftDiffFun ψ) := (rfl)

@[simp, grind =] theorem definesCompletedState_iff {ψ : ℝ → ℂ} {Ψ : BbmCompletion} :
    DefinesCompletedState ψ Ψ ↔
      (completedShiftDiff Ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] shiftDiffFun ψ := Iff.rfl

/-- Every smooth compactly supported core vector `c ∈ BbmCore` defines its canonical image
`(c : BbmCompletion)` in `H̃_{η₀}`. -/
theorem definesCompletedState_coe (c : BbmCore) :
    DefinesCompletedState (c.toTestDomain : ℝ → ℂ) (c : BbmCompletion) := by
  rw [definesCompletedState_iff, completedShiftDiff_coe, ← testDomainToL2_testShiftDiff]
  exact (coeFn_testDomainToL2 (testShiftDiff c.toTestDomain)).trans
    (Eventually.of_forall fun x ↦ testShiftDiff_apply c.toTestDomain x)

/-- A pointwise function `ψ : ℝ → ℂ` defines at most one completed state in `H̃_{η₀}`. -/
theorem definesCompletedState_unique {ψ : ℝ → ℂ} {Ψ₁ Ψ₂ : BbmCompletion}
    (h₁ : DefinesCompletedState ψ Ψ₁) (h₂ : DefinesCompletedState ψ Ψ₂) : Ψ₁ = Ψ₂ :=
  completedShiftDiff.injective (Lp.ext_iff.mpr (h₁.trans h₂.symm))

/-- A function `ψ : ℝ → ℂ` defines an element of the metric completion `H̃_{η₀}` if and only if
its pointwise shift difference `Δ ψ` belongs to `L²(ℝ₊)`. -/
theorem exists_definesCompletedState_iff_memLp {ψ : ℝ → ℂ} :
    (∃ Ψ : BbmCompletion, DefinesCompletedState ψ Ψ) ↔
      MemLp (shiftDiffFun ψ) 2 halfLineMeasure := by
  refine ⟨fun ⟨Ψ, hΨ⟩ ↦ (Lp.memLp (completedShiftDiff Ψ)).ae_eq hΨ, fun hmem ↦ ?_⟩
  refine ⟨completedShiftDiff.symm (hmem.toLp (shiftDiffFun ψ)), ?_⟩
  rw [definesCompletedState_iff, completedShiftDiff.apply_symm_apply]
  exact MemLp.coeFn_toLp hmem

/-- For `x > 1`, `‖(Δ ψ_z)(x)‖ = x^{-Re z}`. -/
theorem norm_shiftDiffFun_bbmEigenfunction_of_gt_one (z : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖shiftDiffFun (bbmEigenfunction z) x‖ = x ^ (-z.re) := by
  rw [shiftDiffFun_bbmEigenfunction_of_gt_one z hx,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx), Complex.neg_re]

/-- On the critical line `Re z = 1 / 2`, `‖(Δ ψ_z)(x)‖ = x^{-1 / 2}` for all `x > 1`. -/
theorem norm_shiftDiffFun_bbmEigenfunction_of_re_eq_half {z : ℂ} (hz : z.re = 1 / 2) {x : ℝ}
    (hx : 1 < x) : ‖shiftDiffFun (bbmEigenfunction z) x‖ = x ^ (-(1 / 2 : ℝ)) := by
  rw [norm_shiftDiffFun_bbmEigenfunction_of_gt_one z hx, hz]

private theorem norm_sq_shiftDiffFun_bbmEigenfunction_of_gt_one (z : ℂ) {x : ℝ} (hx : 1 < x) :
    ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2 = x ^ (-2 * z.re) := by
  rw [norm_shiftDiffFun_bbmEigenfunction_of_gt_one z hx, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_lt_one.trans hx).le]
  congr 1; ring

/-- Sharpness characterization on `(1, ∞)`: `x ↦ ‖(Δ ψ_z)(x)‖²` is Lebesgue-integrable on `(1, ∞)`
if and only if `Re z > 1 / 2`. -/
theorem integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one_iff {z : ℂ} :
    IntegrableOn (fun x : ℝ ↦ ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2) (Set.Ioi 1) volume ↔
      1 / 2 < z.re := by
  have hcongr : EqOn (fun x : ℝ ↦ ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2)
      (fun x : ℝ ↦ x ^ (-2 * z.re)) (Set.Ioi 1) :=
    fun x hx ↦ norm_sq_shiftDiffFun_bbmEigenfunction_of_gt_one z hx
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi, integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In the half-plane `Re z > 1`, `ψ_z` has square-integrable shift difference on `(0, ∞)` and
therefore defines a genuine completed state in `H̃_{η₀}`. -/
theorem exists_definesCompletedState_bbmEigenfunction_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    ∃ Ψ : BbmCompletion, DefinesCompletedState (bbmEigenfunction z) Ψ := by
  rw [exists_definesCompletedState_iff_memLp]
  have hsum_bound : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-z.re)) := by
    have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-z.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  have hcont_Icc : ContinuousOn (fun x : ℝ ↦ -hurwitzZetaReal z (x + 1)) (Set.Icc 0 1) := by
    have hcont_sum : ContinuousOn
        (fun x : ℝ ↦ ∑' n : ℕ, (1 : ℂ) / (((n : ℝ) + (x + 1) : ℝ) : ℂ) ^ z) (Set.Icc 0 1) := by
      refine continuousOn_tsum (fun n ↦ ?_) hsum_bound (fun n x hx ↦ ?_)
      · refine ContinuousOn.div continuousOn_const ?_ (fun x hx ↦ ?_)
        · refine ContinuousOn.cpow ?_ continuousOn_const (fun y hy ↦ Or.inl ?_)
          · exact Complex.continuous_ofReal.continuousOn.comp
              (continuousOn_const.add (continuousOn_id.add continuousOn_const)) (mapsTo_univ _ _)
          · exact Complex.ofReal_re _ ▸ by linarith [hy.1, Nat.cast_nonneg (α := ℝ) n]
        · exact (Complex.cpow_eq_zero_iff _ _).not.mpr fun ⟨h0, _⟩ ↦
            by linarith [Complex.ofReal_eq_zero.mp h0, hx.1, Nat.cast_nonneg (α := ℝ) n]
      · have hpos : 0 < (n : ℝ) + (x + 1) := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
          one_div, ← Real.rpow_neg hpos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hx.1]) (by linarith)
    refine ContinuousOn.neg (hcont_sum.congr fun x hx ↦ ?_)
    exact hurwitzZetaReal_eq_tsum_of_one_lt_re (by linarith [hx.1]) hz
  have hcont_Ioi : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-z)) (Set.Ioi 1) :=
    ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
      fun x hx ↦ Or.inl (by simpa using zero_lt_one.trans hx)
  have hmeas_Ioc : AEStronglyMeasurable (shiftDiffFun (bbmEigenfunction z))
      (volume.restrict (Set.Ioc 0 1)) :=
    (hcont_Icc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.congr
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun x hx ↦ (shiftDiffFun_bbmEigenfunction_of_le_one z hx.2).symm))
  have hmeas_Ioi : AEStronglyMeasurable (shiftDiffFun (bbmEigenfunction z))
      (volume.restrict (Set.Ioi 1)) :=
    (hcont_Ioi.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x hx ↦ (shiftDiffFun_bbmEigenfunction_of_gt_one z hx).symm))
  have hmeas : AEStronglyMeasurable (shiftDiffFun (bbmEigenfunction z)) halfLineMeasure := by
    rw [halfLineMeasure_def, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact aestronglyMeasurable_union_iff.mpr ⟨hmeas_Ioc, hmeas_Ioi⟩
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  rw [halfLineMeasure_def, ← IntegrableOn, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_
    (integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one_iff.mpr (by linarith))
  have hsq_cont : ContinuousOn (fun x : ℝ ↦ ‖-hurwitzZetaReal z (x + 1)‖ ^ 2) (Set.Icc 0 1) :=
    (continuous_norm.continuousOn.comp hcont_Icc (mapsTo_univ _ _)).pow 2
  refine (hsq_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioc
  rw [shiftDiffFun_bbmEigenfunction_of_le_one z hx.2]

/-- For `Re z ≤ 1 / 2`, `x ↦ ‖(Δ ψ_z)(x)‖²` is not Lebesgue-integrable on `(1, ∞)`. -/
theorem not_integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one {z : ℂ}
    (hz : z.re ≤ 1 / 2) :
    ¬ IntegrableOn (fun x : ℝ ↦ ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2)
      (Set.Ioi 1) volume := by
  rw [integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one_iff]; linarith

/-- For `Re z ≤ 1 / 2`, the shift difference `Δ ψ_z` does not belong to `L²(ℝ₊)`. -/
theorem not_memLp_shiftDiffFun_bbmEigenfunction_of_re_le_half {z : ℂ} (hz : z.re ≤ 1 / 2) :
    ¬ MemLp (shiftDiffFun (bbmEigenfunction z)) 2 halfLineMeasure := by
  intro hmem
  have hint0 : IntegrableOn (fun x : ℝ ↦ ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2)
      (Set.Ioi 0) volume := by
    rw [IntegrableOn, ← halfLineMeasure_def]; exact hmem.norm.integrable_sq
  exact not_integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one hz
    (hint0.mono_set (Set.Ioi_subset_Ioi zero_le_one))

/-- On the critical line `Re z = 1 / 2`, the shift difference `Δ ψ_z` does not belong to
`L²(ℝ₊)`. -/
theorem not_memLp_shiftDiffFun_bbmEigenfunction {z : ℂ} (hz : z.re = 1 / 2) :
    ¬ MemLp (shiftDiffFun (bbmEigenfunction z)) 2 halfLineMeasure :=
  not_memLp_shiftDiffFun_bbmEigenfunction_of_re_le_half hz.le

/-- For `Re z ≤ 1 / 2`, `ψ_z` does not define an element of the metric completion `H̃_{η₀}`. -/
theorem not_exists_definesCompletedState_bbmEigenfunction_of_re_le_half {z : ℂ}
    (hz : z.re ≤ 1 / 2) :
    ¬ ∃ Ψ : BbmCompletion, DefinesCompletedState (bbmEigenfunction z) Ψ := by
  rw [exists_definesCompletedState_iff_memLp]
  exact not_memLp_shiftDiffFun_bbmEigenfunction_of_re_le_half hz

/-- On the critical line `Re z = 1 / 2`, the candidate eigenfunction `ψ_z` does not define an
element of the metric completion `H̃_{η₀}`. -/
theorem not_exists_definesCompletedState_bbmEigenfunction {z : ℂ} (hz : z.re = 1 / 2) :
    ¬ ∃ Ψ : BbmCompletion, DefinesCompletedState (bbmEigenfunction z) Ψ :=
  not_exists_definesCompletedState_bbmEigenfunction_of_re_le_half hz.le

private def realTestToTestDomain (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ Set.Ioi 1) : TestDomain where
  toFun x := (g x : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp hg
  hasCompactSupport' := IsCompact.of_isClosed_subset hgc (isClosed_tsupport _)
    (closure_minimal (fun _ hx ↦ subset_tsupport g (Complex.ofReal_ne_zero.mp hx))
      (isClosed_tsupport g))
  tsupport_subset' := by
    rw [coe_posHalfLineOpens]
    exact (closure_minimal (fun _ hx ↦ subset_tsupport g (Complex.ofReal_ne_zero.mp hx))
      (isClosed_tsupport g)).trans (hsub.trans (Set.Ioi_subset_Ioi zero_le_one))

private theorem tsupport_realTestToTestDomain_subset (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ Set.Ioi 1) :
    tsupport (realTestToTestDomain g hg hgc hsub : ℝ → ℂ) ⊆ Set.Ioi 1 :=
  (closure_minimal (fun _ hx ↦ subset_tsupport g (Complex.ofReal_ne_zero.mp hx))
    (isClosed_tsupport g)).trans hsub

private theorem locallyIntegrableOn_Ioi_one_of_halfLineL2 (u : HalfLineL2) :
    LocallyIntegrableOn (u : ℝ → ℂ) (Set.Ioi 1) volume := by
  have hmem : MemLp (u : ℝ → ℂ) 2 (volume.restrict (Set.Ioi 1)) := by
    have hrest : halfLineMeasure.restrict (Set.Ioi 1) = volume.restrict (Set.Ioi 1) := by
      rw [halfLineMeasure_def, Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi,
        max_eq_left zero_le_one]
    exact hrest ▸ (Lp.memLp u).restrict (Set.Ioi 1)
  intro x hx
  have hx1 : 1 < x := hx
  let K : Set ℝ := Set.Icc ((1 + x) / 2) (x + 1)
  have hK_sub : K ⊆ Set.Ioi 1 := fun y hy ↦ Set.mem_Ioi.mpr (by linarith [hy.1])
  refine ⟨K, nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [IntegrableOn, ← Measure.restrict_restrict_of_subset hK_sub]
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : IsFiniteMeasure ((volume.restrict (Set.Ioi 1)).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Icc]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) isCompact_Icc.measure_lt_top⟩
  exact (hmem.restrict K).integrable one_le_two

/-- For any smooth compactly supported test function `f ∈ C_c^∞(0, ∞)` with `tsupport f ⊆ (1, ∞)`,
the product `(Δ ψ_z) · f` is Lebesgue-integrable on `(1, ∞)`. -/
theorem integrableOn_shiftDiffFun_bbmEigenfunction_mul_of_tsupport_subset_Ioi_one (z : ℂ)
    {f : TestDomain} (hf : tsupport (f : ℝ → ℂ) ⊆ Set.Ioi 1) :
    IntegrableOn (fun x : ℝ ↦ shiftDiffFun (bbmEigenfunction z) x * f x) (Set.Ioi 1) volume := by
  let F : ℝ → ℂ := fun x ↦ if 1 < x then (x : ℂ) ^ (-z) * f x else 0
  have hF_zero : ∀ x : ℝ, x ∉ tsupport (f : ℝ → ℂ) → F x = 0 := fun x hx ↦ by
    simp [F, image_eq_zero_of_notMem_tsupport hx]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : 1 < x
    · have hpow_at : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (-z)) x :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simpa using zero_lt_one.trans hx))
      refine (hpow_at.mul f.continuous.continuousAt).congr ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [F, Set.mem_Ioi.mp hy]
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport (f : ℝ → ℂ)).isOpen_compl.mem_nhds
        (fun hmem ↦ hx (hf hmem))] with y hy
      exact (hF_zero y hy).symm
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset f.hasCompactSupport (isClosed_tsupport F)
      (closure_minimal (fun x hx ↦ by_contra fun hnot ↦ hx (hF_zero x hnot))
        (isClosed_tsupport (f : ℝ → ℂ))))
  refine hF_int.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx1 : 1 < x := hx
  simp [F, hx1, shiftDiffFun_bbmEigenfunction_of_gt_one z hx1]

/-- For `Re z ≤ 1 / 2`, no `η₀`-convergent sequence in `BbmCore` can have shift differences
converging weakly against smooth compactly supported test functions on `(1, ∞)` to `Δ ψ_z`. -/
theorem not_exists_tendsto_core_bbmEigenfunction_of_re_le_half {z : ℂ} (hz : z.re ≤ 1 / 2) :
    ¬ ∃ (Ψ : BbmCompletion) (c : ℕ → BbmCore),
      Tendsto (fun n ↦ (c n : BbmCompletion)) atTop (𝓝 Ψ) ∧
      ∀ f : TestDomain, tsupport (f : ℝ → ℂ) ⊆ Set.Ioi 1 →
        Tendsto (fun n ↦ ∫ x in Set.Ioi 1, shiftDiffFun (c n).toTestDomain x * f x) atTop
          (𝓝 (∫ x in Set.Ioi 1, shiftDiffFun (bbmEigenfunction z) x * f x)) := by
  rintro ⟨Ψ, c, hconv, hweak⟩
  let u : HalfLineL2 := completedShiftDiff Ψ
  have hu_conv : Tendsto (fun n ↦ completedShiftDiff (c n : BbmCompletion)) atTop (𝓝 u) :=
    (completedShiftDiff.continuous.tendsto Ψ).comp hconv
  have hpow_cont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (-z)) (Set.Ioi 1) :=
    ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const
      fun x hx ↦ Or.inl (by simpa using zero_lt_one.trans hx)
  have hdiff_loc : LocallyIntegrableOn (fun x : ℝ ↦ (u : ℝ → ℂ) x - (x : ℂ) ^ (-z))
      (Set.Ioi 1) volume :=
    (locallyIntegrableOn_Ioi_one_of_halfLineL2 u).sub
      (hpow_cont.locallyIntegrableOn measurableSet_Ioi)
  have hzero_int : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioi 1 →
      ∫ x, g x • ((u : ℝ → ℂ) x - (x : ℂ) ^ (-z)) ∂volume = 0 := by
    intro g hg hgc hsub
    let φ : TestDomain := realTestToTestDomain g hg hgc hsub
    have hφ_sub : tsupport (φ : ℝ → ℂ) ⊆ Set.Ioi 1 :=
      tsupport_realTestToTestDomain_subset g hg hgc hsub
    have hφ_out : ∀ x : ℝ, x ≤ 1 → g x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ not_lt.mpr hx (hsub hmem)
    have hint_φv : ∀ v : HalfLineL2,
        IntegrableOn (fun x ↦ star (φ x) * (v : ℝ → ℂ) x) (Set.Ioi 0) volume := fun v ↦ by
      rw [IntegrableOn, ← halfLineMeasure_def]
      refine (L2.integrable_inner (testDomainToL2 φ) v).congr ?_
      filter_upwards [coeFn_testDomainToL2 φ] with x hx
      rw [hx, RCLike.inner_apply', RCLike.star_def]
    have hinner_eq : ∀ v : HalfLineL2,
        ⟪testDomainToL2 φ, v⟫_ℂ = ∫ x in Set.Ioi 1, (v : ℝ → ℂ) x * φ x := fun v ↦ by
      rw [inner_left_testDomainToL2, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      have h0_Ioc : ∀ x ∈ Set.Ioc (0 : ℝ) 1, star (φ x) * (v : ℝ → ℂ) x = 0 := fun x hx ↦ by
        change star (g x : ℂ) * (v : ℝ → ℂ) x = 0; simp [hφ_out x hx.2]
      rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hint_φv v).mono_set Set.Ioc_subset_Ioi_self)
        ((hint_φv v).mono_set (Set.Ioi_subset_Ioi zero_le_one)),
        setIntegral_eq_zero_of_forall_eq_zero h0_Ioc, zero_add]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      change star (g x : ℂ) * (v : ℝ → ℂ) x = (v : ℝ → ℂ) x * (g x : ℂ)
      rw [RCLike.star_def, Complex.conj_ofReal, mul_comm]
    have hterm_n : ∀ n : ℕ, ⟪testDomainToL2 φ, completedShiftDiff (c n : BbmCompletion)⟫_ℂ =
        ∫ x in Set.Ioi 1, shiftDiffFun (c n).toTestDomain x * φ x := fun n ↦ by
      rw [hinner_eq, completedShiftDiff_coe, ← testDomainToL2_testShiftDiff]
      have hae0 : (testDomainToL2 (testShiftDiff (c n).toTestDomain) : ℝ → ℂ) =ᵐ[
          volume.restrict (Set.Ioi 0)] (testShiftDiff (c n).toTestDomain : ℝ → ℂ) := by
        rw [← halfLineMeasure_def]; exact coeFn_testDomainToL2 (testShiftDiff (c n).toTestDomain)
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioi_subset_Ioi zero_le_one) hae0] with x hx
      rw [hx, testShiftDiff_apply]
    have hlim1 : Tendsto (fun n ↦ ∫ x in Set.Ioi 1, shiftDiffFun (c n).toTestDomain x * φ x)
        atTop (𝓝 (∫ x in Set.Ioi 1, (u : ℝ → ℂ) x * φ x)) := by
      simp_rw [← hterm_n, ← hinner_eq u]
      exact (continuous_const.inner continuous_id).tendsto u |>.comp hu_conv
    have heq_Ioi : ∫ x in Set.Ioi 1, g x • (u : ℝ → ℂ) x =
        ∫ x in Set.Ioi 1, g x • (x : ℂ) ^ (-z) := by
      have h1 : ∫ x in Set.Ioi 1, g x • (u : ℝ → ℂ) x =
          ∫ x in Set.Ioi 1, (u : ℝ → ℂ) x * φ x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          change (g x : ℂ) * (u : ℝ → ℂ) x = (u : ℝ → ℂ) x * (g x : ℂ); rw [mul_comm]
      have h2 : ∫ x in Set.Ioi 1, g x • (x : ℂ) ^ (-z) =
          ∫ x in Set.Ioi 1, shiftDiffFun (bbmEigenfunction z) x * φ x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
          rw [shiftDiffFun_bbmEigenfunction_of_gt_one z hx]
          change (g x : ℂ) * (x : ℂ) ^ (-z) = (x : ℂ) ^ (-z) * (g x : ℂ); rw [mul_comm]
      rw [h1, h2]; exact tendsto_nhds_unique hlim1 (hweak φ hφ_sub)
    have hint1 : IntegrableOn (fun x ↦ g x • (u : ℝ → ℂ) x) (Set.Ioi 1) volume :=
      ((hint_φv u).mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun
        (fun x _ ↦ by
          change star (g x : ℂ) * (u : ℝ → ℂ) x = g x • (u : ℝ → ℂ) x
          rw [RCLike.star_def, Complex.conj_ofReal, Complex.real_smul]) measurableSet_Ioi
    have hint2 : IntegrableOn (fun x ↦ g x • (x : ℂ) ^ (-z)) (Set.Ioi 1) volume :=
      (integrableOn_shiftDiffFun_bbmEigenfunction_mul_of_tsupport_subset_Ioi_one z
        hφ_sub).congr_fun (fun x hx ↦ by
          dsimp only
          rw [shiftDiffFun_bbmEigenfunction_of_gt_one z hx]
          change (x : ℂ) ^ (-z) * (g x : ℂ) = (g x : ℂ) * (x : ℂ) ^ (-z)
          rw [mul_comm]) measurableSet_Ioi
    have hind : (fun x : ℝ ↦ g x • ((u : ℝ → ℂ) x - (x : ℂ) ^ (-z))) =
        (Set.Ioi (1 : ℝ)).indicator (fun x ↦ g x • ((u : ℝ → ℂ) x - (x : ℂ) ^ (-z))) := by
      ext x
      by_cases hx : 1 < x
      · simp [hx]
      · simp [hx, hφ_out x (not_lt.mp hx)]
    rw [hind, integral_indicator measurableSet_Ioi,
      setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ smul_sub (g x) _ _),
      integral_sub hint1 hint2, heq_Ioi, sub_self]
  have hae_eq : ∀ᵐ x ∂volume, x ∈ Set.Ioi (1 : ℝ) → (u : ℝ → ℂ) x - (x : ℂ) ^ (-z) = 0 :=
    isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc hzero_int
  have hint_u_sq : IntegrableOn (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ ^ 2) (Set.Ioi 1) volume := by
    have hint0 : IntegrableOn (fun x : ℝ ↦ ‖(u : ℝ → ℂ) x‖ ^ 2) (Set.Ioi 0) volume := by
      rw [IntegrableOn, ← halfLineMeasure_def]; exact (Lp.memLp u).norm.integrable_sq
    exact hint0.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hint_bbm_sq : IntegrableOn (fun x : ℝ ↦ ‖shiftDiffFun (bbmEigenfunction z) x‖ ^ 2)
      (Set.Ioi 1) volume := by
    refine hint_u_sq.congr ((ae_restrict_iff' measurableSet_Ioi).mpr ?_)
    filter_upwards [hae_eq] with x hx hx1
    rw [sub_eq_zero.mp (hx hx1), shiftDiffFun_bbmEigenfunction_of_gt_one z hx1]
  exact not_integrableOn_norm_sq_shiftDiffFun_bbmEigenfunction_Ioi_one hz hint_bbm_sq

/-- On the critical line `Re z = 1 / 2`, no `η₀`-convergent sequence in `BbmCore` can have shift
differences converging weakly against smooth compactly supported test functions on `(1, ∞)` to
`Δ ψ_z`. -/
theorem not_exists_tendsto_core_bbmEigenfunction {z : ℂ} (hz : z.re = 1 / 2) :
    ¬ ∃ (Ψ : BbmCompletion) (c : ℕ → BbmCore),
      Tendsto (fun n ↦ (c n : BbmCompletion)) atTop (𝓝 Ψ) ∧
      ∀ f : TestDomain, tsupport (f : ℝ → ℂ) ⊆ Set.Ioi 1 →
        Tendsto (fun n ↦ ∫ x in Set.Ioi 1, shiftDiffFun (c n).toTestDomain x * f x) atTop
          (𝓝 (∫ x in Set.Ioi 1, shiftDiffFun (bbmEigenfunction z) x * f x)) :=
  not_exists_tendsto_core_bbmEigenfunction_of_re_le_half hz.le

/-! ### 3. Realization-independent obstruction across all self-adjoint BBM extensions -/

/-- The family of all self-adjoint realizations on `H̃_{η₀}` extending the formal BBM symmetric
core operator `Δ̄⁻¹ T Δ̄`. -/
def selfAdjointBbmRealizations : Set (BbmCompletion →ₗ.[ℂ] BbmCompletion) :=
  {H | formalBbmCoreOp ≤ H ∧ IsSelfAdjoint H}

theorem selfAdjointBbmRealizations_def :
    selfAdjointBbmRealizations = {H | formalBbmCoreOp ≤ H ∧ IsSelfAdjoint H} := (rfl)

@[simp, grind =] theorem mem_selfAdjointBbmRealizations_iff
    {H : BbmCompletion →ₗ.[ℂ] BbmCompletion} :
    H ∈ selfAdjointBbmRealizations ↔ formalBbmCoreOp ≤ H ∧ IsSelfAdjoint H := Iff.rfl

/-- The free transported realization `H̃_BBM = Δ̄⁻¹ D̄ Δ̄` belongs to
`selfAdjointBbmRealizations`. -/
theorem freeBbmRealization_mem_selfAdjointBbmRealizations :
    freeBbmRealization ∈ selfAdjointBbmRealizations :=
  ⟨formalBbmCoreOp_le_freeBbmRealization, isSelfAdjoint_freeBbmRealization⟩

/-- The set `selfAdjointBbmRealizations` of self-adjoint realizations of the BBM formal expression
in `H̃_{η₀}` is nonempty. -/
theorem nonempty_selfAdjointBbmRealizations : selfAdjointBbmRealizations.Nonempty :=
  ⟨freeBbmRealization, freeBbmRealization_mem_selfAdjointBbmRealizations⟩

/-- For `Re z = 1 / 2` and every unbounded linear operator `H` on `H̃_{η₀}`, no domain vector
`Ψ ∈ Dom(H)` can represent `ψ_z` as an eigenstate with eigenvalue `i(2z - 1)`. -/
theorem forall_operator_not_exists_bbmEigenstate (H : BbmCompletion →ₗ.[ℂ] BbmCompletion)
    {z : ℂ} (hz : z.re = 1 / 2) :
    ¬ ∃ Ψ : H.domain, DefinesCompletedState (bbmEigenfunction z) (Ψ : BbmCompletion) ∧
      H Ψ = bbmEigenvalue z • (Ψ : BbmCompletion) := by
  rintro ⟨Ψ, hΨ, _⟩
  exact not_exists_definesCompletedState_bbmEigenfunction hz ⟨(Ψ : BbmCompletion), hΨ⟩

/-- Realization-independent obstruction: for every self-adjoint extension
`H ∈ selfAdjointBbmRealizations` of the formal BBM core in `H̃_{η₀}` and every `z` on the critical
line `Re z = 1 / 2`, `H` has no eigenstate in `H̃_{η₀}` represented by `ψ_z`. -/
theorem no_selfAdjointBbmRealization_has_bbmEigenstate (H : selfAdjointBbmRealizations)
    {z : ℂ} (hz : z.re = 1 / 2) :
    ¬ ∃ Ψ : H.1.domain, DefinesCompletedState (bbmEigenfunction z) (Ψ : BbmCompletion) ∧
      H.1 Ψ = bbmEigenvalue z • (Ψ : BbmCompletion) :=
  forall_operator_not_exists_bbmEigenstate H.1 hz

/-- On the critical line `z = 1 / 2 + i γ` (`γ ∈ ℝ`), although the formal boundary condition
`ψ_z(0) = 0` is equivalent to `ζ(1 / 2 + i γ) = 0`, no self-adjoint realization
`H ∈ selfAdjointBbmRealizations` admits a completed state `Ψ ∈ Dom(H)` representing `ψ_z` with
ordinate eigenvalue `-2 γ`. -/
theorem bbmBoundary_iff_and_no_selfAdjointBbmRealization_eigenstate
    (H : selfAdjointBbmRealizations) (γ : ℝ) :
    (bbmEigenfunction ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) 0 = 0 ↔
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) = 0) ∧
    ¬ ∃ Ψ : H.1.domain,
      DefinesCompletedState (bbmEigenfunction ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)))
        (Ψ : BbmCompletion) ∧
      H.1 Ψ = ((-2 * γ : ℝ) : ℂ) • (Ψ : BbmCompletion) := by
  refine ⟨bbmEigenfunction_zero_eq_zero_iff _, ?_⟩
  have hz : ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)).re = 1 / 2 := by simp
  rw [← bbmEigenvalue_critical_line γ]
  exact no_selfAdjointBbmRealization_has_bbmEigenstate H hz

/-! ### 4. Scope of the de Branges remark (`E(z) = ξ(1 / 2 + i z)`) -/

/-- The Hermite--Biehler conjugate `E^\#(z) = conj(E(conj z))` of a complex function
`E : ℂ → ℂ`. -/
def hermiteBiehlerConj (E : ℂ → ℂ) (z : ℂ) : ℂ := starRingEnd ℂ (E (starRingEnd ℂ z))

theorem hermiteBiehlerConj_def (E : ℂ → ℂ) :
    hermiteBiehlerConj E = fun z : ℂ ↦ starRingEnd ℂ (E (starRingEnd ℂ z)) := (rfl)

@[simp] theorem hermiteBiehlerConj_apply (E : ℂ → ℂ) (z : ℂ) :
    hermiteBiehlerConj E z = starRingEnd ℂ (E (starRingEnd ℂ z)) := (rfl)

/-- Hermite--Biehler conjugation `E ↦ E^\#` is an involution. -/
@[simp] theorem hermiteBiehlerConj_hermiteBiehlerConj (E : ℂ → ℂ) :
    hermiteBiehlerConj (hermiteBiehlerConj E) = E := by ext z; simp

/-- An entire function `E : ℂ → ℂ` satisfies the strict Hermite--Biehler condition if
`‖E^\#(z)‖ < ‖E(z)‖` for every `z` in the open upper half-plane `Im z > 0`. -/
def IsStrictHermiteBiehler (E : ℂ → ℂ) : Prop :=
  Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖hermiteBiehlerConj E z‖ < ‖E z‖

theorem isStrictHermiteBiehler_def (E : ℂ → ℂ) :
    IsStrictHermiteBiehler E =
      (Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖hermiteBiehlerConj E z‖ < ‖E z‖) := (rfl)

@[simp, grind =] theorem isStrictHermiteBiehler_iff {E : ℂ → ℂ} :
    IsStrictHermiteBiehler E ↔
      Differentiable ℂ E ∧ ∀ z : ℂ, 0 < z.im → ‖hermiteBiehlerConj E z‖ < ‖E z‖ := Iff.rfl

/-- Non-vacuity witness: the linear polynomial `z ↦ z + i` belongs to the strict Hermite--Biehler
class. -/
theorem isStrictHermiteBiehler_add_I : IsStrictHermiteBiehler (fun z : ℂ ↦ z + Complex.I) := by
  rw [isStrictHermiteBiehler_iff]
  refine ⟨differentiable_id.add (differentiable_const Complex.I), fun z hz ↦ ?_⟩
  have hconj : hermiteBiehlerConj (fun w : ℂ ↦ w + Complex.I) z = z - Complex.I := by
    simp [sub_eq_add_neg]
  rw [hconj, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im,
    Complex.add_re, add_zero, Complex.add_im]
  nlinarith

/-- The immediate de Branges candidate entire function `E(z) = ξ(1 / 2 + i z)`. -/
def deBrangesXiCandidate (z : ℂ) : ℂ := riemannXi ((1 / 2 : ℂ) + Complex.I * z)

theorem deBrangesXiCandidate_def :
    deBrangesXiCandidate = fun z : ℂ ↦ riemannXi ((1 / 2 : ℂ) + Complex.I * z) := (rfl)

@[simp] theorem deBrangesXiCandidate_apply (z : ℂ) :
    deBrangesXiCandidate z = riemannXi ((1 / 2 : ℂ) + Complex.I * z) := (rfl)

/-- `deBrangesXiCandidate` coincides with Landau's completed Riemann function `Ξ(z)`. -/
theorem deBrangesXiCandidate_eq_riemannBigXi (z : ℂ) :
    deBrangesXiCandidate z = riemannBigXi z := by
  rw [deBrangesXiCandidate_apply, riemannBigXi_def, mul_comm Complex.I z]

/-- The candidate function `E(z) = ξ(1 / 2 + i z)` is entire on `ℂ`. -/
theorem differentiable_deBrangesXiCandidate : Differentiable ℂ deBrangesXiCandidate := by
  rw [funext deBrangesXiCandidate_eq_riemannBigXi]; exact differentiable_riemannBigXi

/-- Schwarz reflection step: `E^\#(z) = ξ(1 / 2 - i z)` for `E(z) = ξ(1 / 2 + i z)`. -/
theorem hermiteBiehlerConj_deBrangesXiCandidate_apply (z : ℂ) :
    hermiteBiehlerConj deBrangesXiCandidate z = riemannXi ((1 / 2 : ℂ) - Complex.I * z) := by
  rw [hermiteBiehlerConj_apply, deBrangesXiCandidate_apply, ← riemannXi_conj]
  congr 1; simp [sub_eq_add_neg, map_ofNat]

/-- Functional-equation symmetry `E^\# = E` for `E(z) = ξ(1 / 2 + i z)`. -/
theorem hermiteBiehlerConj_deBrangesXiCandidate :
    hermiteBiehlerConj deBrangesXiCandidate = deBrangesXiCandidate := by
  ext z
  rw [hermiteBiehlerConj_deBrangesXiCandidate_apply,
    ← riemannXi_one_sub ((1 / 2 : ℂ) - Complex.I * z), deBrangesXiCandidate_apply]
  congr 1; ring

/-- Pointwise failure of the strict Hermite--Biehler norm inequality `‖E^\#(z)‖ < ‖E(z)‖` for
`E(z) = ξ(1 / 2 + i z)`. -/
theorem not_norm_hermiteBiehlerConj_lt_deBrangesXiCandidate {z : ℂ} :
    ¬ (‖hermiteBiehlerConj deBrangesXiCandidate z‖ < ‖deBrangesXiCandidate z‖) := by
  rw [hermiteBiehlerConj_deBrangesXiCandidate]; exact lt_irrefl _

/-- The immediate candidate `E(z) = ξ(1 / 2 + i z)` does not belong to the strict
Hermite--Biehler class. -/
theorem not_isStrictHermiteBiehler_deBrangesXiCandidate :
    ¬ IsStrictHermiteBiehler deBrangesXiCandidate := by
  rw [isStrictHermiteBiehler_iff, not_and]; intro _ h
  exact not_norm_hermiteBiehlerConj_lt_deBrangesXiCandidate (h Complex.I (by simp))

end Papers.arxiv_2607_19067
