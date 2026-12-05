module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano G. Sabiu, "Exact topology of
   conservative multiplicative cascades: An ultrametric transfer-operator genus",
   arXiv:2608.24897 (v1), https://arxiv.org/abs/2608.24897. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_24897.Model

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Exact Multifractal Spectrum of Multinomial Cascades

Formalizes Section II.B and the Sierpinski monofractal benchmark of
Figure 1 of `arXiv:2608.24897v1` under standard Lean axioms:

1. **Moment sum and mass exponent**: `momentSum p q = ∑_{p_i > 0} p_i ^ q` and
   `massExponent b p q = -log_b (momentSum p q)` (`τ(q)`), filtering strictly positive weights so
   negative and zero moment orders `q ≤ 0` handle zero-weight cascades cleanly.
2. **Generalized dimensions**: `infoDimension b p` (`D_1`), `genDimension b p q` (`D_q`), special
   values `D_0 = log_b m` (`D_0 = d` when all `n = b ^ d` weights are positive) and
   `D_2 = -log_b(∑_i p_i ^ 2)`, plus L'Hôpital slope convergence and continuity across `q = 1`.
3. **Singularity exponent, Legendre spectrum, and concavity**: `singularityExp b p q` (`α(q)`),
   exact derivative `dτ/dq = α(q)`, `singularitySpectrum b p q = q * α(q) - τ(q)` (`f(α)`),
   Chhabra–Jensen escort measure representation `f(α(q)) = -∑_i μ_i(q) log_b μ_i(q)`, antitone
   singularity exponent `α'(q) ≤ 0`, and global concavity of `τ(q)`.
4. **Singularity-spectrum width**: `maxPosWeight`, `minPosWeight`, and
   `spectrumWidth b p = log_b(p_max / p_min)` (`Δα`), nonnegativity, monofractal characterization
   `Δα = 0`, and asymptotic endpoint limits `q → ±∞` of `α(q)`.
5. **Chhabra–Jensen multinomial partition identity**: on every tree realization `ω` and at every
   depth `j`, the partition sum `cascadePartitionZ p q j ω` equals `(momentSum p q) ^ j`
   identically, so `-log_b Z_q(b ^ (-j)) / j = τ(q)` with zero finite-level error.

## Main declarations

- `Papers.arxiv_2608_24897.posWeightFinset`,
  `Papers.arxiv_2608_24897.momentSum`,
  `Papers.arxiv_2608_24897.massExponent`: positive-weight support, moment sum, and `τ(q)`.
- `Papers.arxiv_2608_24897.infoDimension`,
  `Papers.arxiv_2608_24897.genDimension`,
  `Papers.arxiv_2608_24897.tendsto_genDimension_one`,
  `Papers.arxiv_2608_24897.continuous_genDimension`: Shannon information dimension `D_1`,
  generalized dimensions `D_q`, and continuity across `q = 1`.
- `Papers.arxiv_2608_24897.singularityExp`,
  `Papers.arxiv_2608_24897.hasDerivAt_massExponent`,
  `Papers.arxiv_2608_24897.singularitySpectrum`,
  `Papers.arxiv_2608_24897.escortWeight`,
  `Papers.arxiv_2608_24897.singularitySpectrum_eq_shannon_escort`,
  `Papers.arxiv_2608_24897.concaveOn_massExponent`: `α(q) = dτ/dq`, `f(α)`, escort Shannon
  representation, and concavity of `τ(q)`.
- `Papers.arxiv_2608_24897.maxPosWeight`,
  `Papers.arxiv_2608_24897.minPosWeight`,
  `Papers.arxiv_2608_24897.spectrumWidth`,
  `Papers.arxiv_2608_24897.spectrumWidth_eq_zero_iff`,
  `Papers.arxiv_2608_24897.tendsto_singularityExp_atTop`,
  `Papers.arxiv_2608_24897.tendsto_singularityExp_atBot`: width `Δα`, monofractal criterion,
  and asymptotic `α_min` / `α_max` endpoints.
- `Papers.arxiv_2608_24897.cascadePartitionZ`,
  `Papers.arxiv_2608_24897.cascadePartitionZ_eq_pow`,
  `Papers.arxiv_2608_24897.logb_cascadePartitionZ_div`: realization-wise exact Chhabra–Jensen
  multinomial partition identity.

## Source correspondence

- `paper1_letter.tex` (, lines 178–202, and
  , lines 119–128):
  - Eq. `\eqref{eq:tau}`: `momentSum`, `massExponent`, `infoDimension`, `genDimension`,
    `genDimension_zero`, `genDimension_zero_of_pos`, `genDimension_two`,
    `tendsto_genDimension_one`, `continuous_genDimension`.
  - Eq. `\eqref{eq:falpha}`: `singularityExp`, `hasDerivAt_massExponent`, `deriv_massExponent`,
    `singularitySpectrum`, `escortWeight`, `singularitySpectrum_eq_shannon_escort`,
    `antitone_singularityExp`, `concaveOn_massExponent`.
  - Eq. `\eqref{eq:width}`: `maxPosWeight`, `minPosWeight`, `spectrumWidth`,
    `spectrumWidth_nonneg`, `spectrumWidth_eq_zero_iff`, `tendsto_singularityExp_atTop`,
    `tendsto_singularityExp_atBot`, `sierpinskiWeights`, `spectrumWidth_sierpinskiWeights`.
  - Chhabra–Jensen partition identity (`Z_q(b^{-n}) = (∑_i p_i^q)^n`, lines 198–201):
    `cascadePartitionZ`, `cascadePartitionZ_eq_pow`, `logb_cascadePartitionZ_div`,
    `inv_pow_rpow_massExponent_eq_cascadePartitionZ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_24897

noncomputable section

open PaperLib
open Filter ProbabilityTheory Real
open scoped BigOperators Topology

section MomentAndMassExponent

variable {β : Type*} [Fintype β]

/-- Finite set of branch indices carrying strictly positive weight `0 < p i`. -/
def posWeightFinset (p : β → ℝ) : Finset β :=
  Finset.univ.filter (fun i ↦ 0 < p i)

theorem posWeightFinset_def (p : β → ℝ) :
    posWeightFinset p = Finset.univ.filter (fun i ↦ 0 < p i) := rfl

@[simp]
theorem mem_posWeightFinset {p : β → ℝ} {i : β} :
    i ∈ posWeightFinset p ↔ 0 < p i := by
  simp [posWeightFinset]

theorem posWeightFinset_nonempty_iff {p : β → ℝ} :
    (posWeightFinset p).Nonempty ↔ ∃ i, 0 < p i := by
  simp [Finset.Nonempty]

theorem posWeightFinset_eq_univ {p : β → ℝ} (hp : ∀ i, 0 < p i) :
    posWeightFinset p = Finset.univ := by
  ext i
  simp [hp i]

/-- Nonnegative weights summing to `1` admit at least one strictly positive branch weight. -/
theorem exists_pos_of_sum_eq_one {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) : ∃ i, 0 < p i := by
  by_contra! h
  have hzero : ∀ i : β, p i = 0 := fun i ↦ le_antisymm (h i) (hp0 i)
  simp [hzero] at hp1

/-- Order-`q` moment sum `∑_{p_i > 0} p_i ^ q` restricted to strictly positive branch weights. -/
def momentSum (p : β → ℝ) (q : ℝ) : ℝ :=
  ∑ i ∈ posWeightFinset p, p i ^ q

theorem momentSum_def (p : β → ℝ) (q : ℝ) :
    momentSum p q = ∑ i ∈ posWeightFinset p, p i ^ q := rfl

/-- When all weights are strictly positive, `momentSum p q` sums over the entire alphabet `β`. -/
theorem momentSum_eq_sum {p : β → ℝ} (hp : ∀ i, 0 < p i) (q : ℝ) :
    momentSum p q = ∑ i : β, p i ^ q := by
  rw [momentSum_def, posWeightFinset_eq_univ hp]

/-- For `0 < q` and nonnegative weights, zero weights contribute `0 ^ q = 0` so `momentSum p q`
equals the unrestricted sum over `β`. -/
theorem momentSum_eq_sum_of_pos {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) {q : ℝ} (hq : 0 < q) :
    momentSum p q = ∑ i : β, p i ^ q := by
  rw [momentSum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_posWeightFinset, not_lt] at hi
  rw [le_antisymm hi (hp0 i), Real.zero_rpow hq.ne']

theorem momentSum_nonneg (p : β → ℝ) (q : ℝ) : 0 ≤ momentSum p q :=
  Finset.sum_nonneg fun _ hi ↦ Real.rpow_nonneg (mem_posWeightFinset.mp hi).le q

/-- If at least one branch weight is strictly positive, `momentSum p q` is strictly positive for
every real order `q`. -/
theorem momentSum_pos {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) : 0 < momentSum p q := by
  rcases hp with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun _ hi ↦ Real.rpow_nonneg (mem_posWeightFinset.mp hi).le q)
    ⟨i₀, mem_posWeightFinset.mpr hi₀, Real.rpow_pos_of_pos hi₀ q⟩

@[simp]
theorem momentSum_zero (p : β → ℝ) : momentSum p 0 = (posWeightFinset p).card := by
  simp [momentSum_def]

theorem momentSum_one {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    momentSum p 1 = ∑ i : β, p i := by
  rw [momentSum_eq_sum_of_pos hp0 zero_lt_one]
  simp

theorem momentSum_one_eq_one {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : β, p i = 1) :
    momentSum p 1 = 1 := by
  rw [momentSum_one hp0, hp1]

theorem momentSum_two {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    momentSum p 2 = ∑ i : β, p i ^ 2 := by
  rw [momentSum_eq_sum_of_pos hp0 zero_lt_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.rpow_two (p i)

/-- Multifractal mass exponent `τ(q) = -log_b(∑_{p_i > 0} p_i ^ q)` in base `b`. -/
def massExponent (b : ℝ) (p : β → ℝ) (q : ℝ) : ℝ :=
  -Real.logb b (momentSum p q)

theorem massExponent_def (b : ℝ) (p : β → ℝ) (q : ℝ) :
    massExponent b p q = -Real.logb b (momentSum p q) := rfl

/-- Mass conservation `∑_i p_i = 1` implies `τ(1) = 0`. -/
theorem massExponent_one (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : β, p i = 1) :
    massExponent b p 1 = 0 := by
  rw [massExponent_def, momentSum_one_eq_one hp0 hp1, Real.logb_one, neg_zero]

/-- At `q = 0`, `τ(0) = -log_b m` where `m` is the number of strictly positive weights. -/
@[simp]
theorem massExponent_zero (b : ℝ) (p : β → ℝ) :
    massExponent b p 0 = -Real.logb b (posWeightFinset p).card := by
  rw [massExponent_def, momentSum_zero]

end MomentAndMassExponent

section GeneralizedDimensions

variable {β : Type*} [Fintype β]

/-- Shannon information dimension `D_1 = -(ln b)⁻¹ ∑_i p_i ln p_i = -∑_i p_i log_b p_i`. -/
def infoDimension (b : ℝ) (p : β → ℝ) : ℝ :=
  -(Real.log b)⁻¹ * ∑ i : β, p i * Real.log (p i)

theorem infoDimension_def (b : ℝ) (p : β → ℝ) :
    infoDimension b p = -(Real.log b)⁻¹ * ∑ i : β, p i * Real.log (p i) := rfl

/-- Base-`b` logarithm form `D_1 = -∑_i p_i log_b p_i` of the information dimension. -/
theorem infoDimension_eq_neg_sum_logb (b : ℝ) (p : β → ℝ) :
    infoDimension b p = -∑ i : β, p i * Real.logb b (p i) := by
  rw [infoDimension_def, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.log_div_log]
  ring

theorem infoDimension_eq_sum_posWeightFinset (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    infoDimension b p =
      -(Real.log b)⁻¹ * ∑ i ∈ posWeightFinset p, p i * Real.log (p i) := by
  rw [infoDimension_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_posWeightFinset, not_lt] at hi
  simp [le_antisymm hi (hp0 i)]

/-- Nonnegativity of `D_1` for any probability weight vector in base `b > 1`. -/
theorem infoDimension_nonneg {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) : 0 ≤ infoDimension b p := by
  rw [infoDimension_def, neg_mul, neg_nonneg]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.log_pos hb).le) ?_
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hle : p i ≤ 1 := by
    rw [← hp1]
    exact Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ i)
  exact mul_nonpos_of_nonneg_of_nonpos (hp0 i) (Real.log_nonpos (hp0 i) hle)

/-- Rényi / Hentschel–Procaccia generalized dimension `D_q = τ(q) / (q - 1)` for `q ≠ 1`,
continuously extended by `D_1 = infoDimension b p` at `q = 1`. -/
def genDimension (b : ℝ) (p : β → ℝ) (q : ℝ) : ℝ :=
  if q = 1 then infoDimension b p else massExponent b p q / (q - 1)

theorem genDimension_def (b : ℝ) (p : β → ℝ) (q : ℝ) :
    genDimension b p q =
      if q = 1 then infoDimension b p else massExponent b p q / (q - 1) := rfl

@[simp]
theorem genDimension_one (b : ℝ) (p : β → ℝ) :
    genDimension b p 1 = infoDimension b p := by
  simp [genDimension_def]

theorem genDimension_ne_one (b : ℝ) (p : β → ℝ) {q : ℝ} (hq : q ≠ 1) :
    genDimension b p q = massExponent b p q / (q - 1) := by
  rw [genDimension_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

/-- Box-counting / support dimension `D_0 = log_b m` where `m` is the number of positive weights. -/
theorem genDimension_zero (b : ℝ) (p : β → ℝ) :
    genDimension b p 0 = Real.logb b (posWeightFinset p).card := by
  rw [genDimension_ne_one b p zero_ne_one, massExponent_zero]
  ring

/-- When all `n = b ^ d` branch weights are strictly positive (`1 < b`), the support dimension
equals the ambient lattice dimension `D_0 = d`. -/
theorem genDimension_zero_of_pos {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∀ i, 0 < p i)
    {d : ℕ} (hcard : (Fintype.card β : ℝ) = b ^ d) :
    genDimension b p 0 = d := by
  rw [genDimension_zero, posWeightFinset_eq_univ hp, Finset.card_univ, hcard, Real.logb_pow,
    Real.logb_self_eq_one hb, mul_one]

/-- Correlation dimension `D_2 = -log_b(∑_i p_i ^ 2)` for nonnegative weights. -/
theorem genDimension_two (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    genDimension b p 2 = -Real.logb b (∑ i : β, p i ^ 2) := by
  have h2 : (2 : ℝ) ≠ 1 := by norm_num
  rw [genDimension_ne_one b p h2, massExponent_def, momentSum_two hp0]
  ring

end GeneralizedDimensions

section SingularitySpectrumAndEscort

variable {β : Type*} [Fintype β]

/-- Singularity (Hölder) exponent
`α(q) = -(ln b · ∑_{p_i > 0} p_i ^ q)⁻¹ ∑_{p_i > 0} p_i ^ q ln p_i`. -/
def singularityExp (b : ℝ) (p : β → ℝ) (q : ℝ) : ℝ :=
  -((Real.log b * momentSum p q)⁻¹ *
    ∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i))

theorem singularityExp_def (b : ℝ) (p : β → ℝ) (q : ℝ) :
    singularityExp b p q =
      -((Real.log b * momentSum p q)⁻¹ *
        ∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i)) := rfl

/-- Exact derivative of the moment sum `q ↦ ∑_{p_i > 0} p_i ^ q`. -/
theorem hasDerivAt_momentSum (p : β → ℝ) (q : ℝ) :
    HasDerivAt (momentSum p) (∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i)) q := by
  rw [show momentSum p = fun x ↦ ∑ i ∈ posWeightFinset p, p i ^ x from rfl]
  refine HasDerivAt.fun_sum fun i hi ↦ ?_
  have hpi : 0 < p i := mem_posWeightFinset.mp hi
  simpa [id, one_mul, mul_comm] using (hasDerivAt_id q).const_rpow hpi

/-- Exact derivative `dτ/dq = α(q)` of the mass exponent `massExponent b p`. -/
theorem hasDerivAt_massExponent (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) :
    HasDerivAt (massExponent b p) (singularityExp b p q) q := by
  have hpos : 0 < momentSum p q := momentSum_pos hp q
  have hlog : HasDerivAt (fun x ↦ Real.log (momentSum p x))
      ((∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i)) / momentSum p q) q :=
    (hasDerivAt_momentSum p q).log hpos.ne'
  have hfn : massExponent b p = fun x ↦ -(Real.log b)⁻¹ * Real.log (momentSum p x) := by
    ext x
    rw [massExponent_def, ← Real.log_div_log]
    ring
  rw [hfn]
  convert hlog.const_mul (-(Real.log b)⁻¹) using 1
  rw [singularityExp_def, mul_inv, div_eq_mul_inv]
  ring

/-- Pointwise `deriv` form of `dτ/dq = α(q)`. -/
theorem deriv_massExponent (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) :
    deriv (massExponent b p) q = singularityExp b p q :=
  (hasDerivAt_massExponent b hp q).deriv

/-- At `q = 1`, the singularity exponent `α(1)` coincides with the information dimension `D_1`. -/
theorem singularityExp_one (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) : singularityExp b p 1 = infoDimension b p := by
  rw [singularityExp_def, momentSum_one_eq_one hp0 hp1, mul_one,
    infoDimension_eq_sum_posWeightFinset b hp0, neg_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_one]

/-- L'Hôpital / derivative limit `lim_{q → 1} τ(q) / (q - 1) = D_1`. -/
theorem tendsto_genDimension_one (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) :
    Tendsto (fun q ↦ massExponent b p q / (q - 1)) (𝓝[≠] 1) (𝓝 (infoDimension b p)) := by
  have hp : ∃ i, 0 < p i := exists_pos_of_sum_eq_one hp0 hp1
  have hd : HasDerivAt (massExponent b p) (infoDimension b p) 1 := by
    rw [← singularityExp_one b hp0 hp1]
    exact hasDerivAt_massExponent b hp 1
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  refine hslope.congr' (Eventually.of_forall fun q ↦ ?_)
  simp [slope_def_field, massExponent_one b hp0 hp1]

/-- The generalized dimension curve `q ↦ D_q` is continuous across all real orders `q ∈ ℝ`,
including the removable singularity at `q = 1`. -/
theorem continuous_genDimension (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) : Continuous (genDimension b p) := by
  have hp : ∃ i, 0 < p i := exists_pos_of_sum_eq_one hp0 hp1
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q = 1
  · subst hq
    rw [continuousAt_iff_punctured_nhds, genDimension_one]
    exact (tendsto_genDimension_one b hp0 hp1).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦
        (genDimension_ne_one b p hx).symm))
  · have hcont : ContinuousAt (fun x ↦ massExponent b p x / (x - 1)) q :=
      (hasDerivAt_massExponent b hp q).continuousAt.div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hq)
    refine hcont.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨{1}ᶜ, ?_, fun x hx ↦ ?_⟩)
    · exact isOpen_compl_singleton.mem_nhds hq
    · exact (genDimension_ne_one b p hx).symm

/-- Legendre multifractal singularity spectrum `f(α(q)) = q α(q) - τ(q)`. -/
def singularitySpectrum (b : ℝ) (p : β → ℝ) (q : ℝ) : ℝ :=
  q * singularityExp b p q - massExponent b p q

theorem singularitySpectrum_def (b : ℝ) (p : β → ℝ) (q : ℝ) :
    singularitySpectrum b p q = q * singularityExp b p q - massExponent b p q := rfl

/-- At `q = 1`, `f(α(1)) = D_1`. -/
theorem singularitySpectrum_one (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : β, p i = 1) : singularitySpectrum b p 1 = infoDimension b p := by
  rw [singularitySpectrum_def, one_mul, singularityExp_one b hp0 hp1,
    massExponent_one b hp0 hp1, sub_zero]

/-- Chhabra–Jensen tilted escort probability weights `μ_i(q) = p_i ^ q / ∑_{p_k > 0} p_k ^ q`
for `p_i > 0`, and `0` otherwise. -/
def escortWeight (p : β → ℝ) (q : ℝ) (i : β) : ℝ :=
  if 0 < p i then p i ^ q / momentSum p q else 0

theorem escortWeight_def (p : β → ℝ) (q : ℝ) (i : β) :
    escortWeight p q i = if 0 < p i then p i ^ q / momentSum p q else 0 := rfl

theorem escortWeight_of_pos {p : β → ℝ} {i : β} (hi : 0 < p i) (q : ℝ) :
    escortWeight p q i = p i ^ q / momentSum p q := by
  rw [escortWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

theorem escortWeight_of_nonpos {p : β → ℝ} {i : β} (hi : p i ≤ 0) (q : ℝ) :
    escortWeight p q i = 0 := by
  rw [escortWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hi)]

theorem escortWeight_nonneg (p : β → ℝ) (q : ℝ) (i : β) : 0 ≤ escortWeight p q i := by
  rw [escortWeight_def]
  split_ifs with hi
  · exact div_nonneg (Real.rpow_nonneg hi.le q) (momentSum_nonneg p q)
  · exact le_rfl

/-- Escort weights `μ_i(q)` form a normalized probability distribution whenever at least one
branch weight is positive. -/
theorem sum_escortWeight_eq_one {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) :
    ∑ i : β, escortWeight p q i = 1 := by
  have hpos : 0 < momentSum p q := momentSum_pos hp q
  have hsub : ∑ i : β, escortWeight p q i = ∑ i ∈ posWeightFinset p, p i ^ q / momentSum p q := by
    rw [← Finset.sum_subset (Finset.subset_univ (posWeightFinset p)) fun i _ hi ↦
      escortWeight_of_nonpos (not_lt.mp ( hi ∘ mem_posWeightFinset.mpr )) q]
    exact Finset.sum_congr rfl fun i hi ↦ escortWeight_of_pos (mem_posWeightFinset.mp hi) q
  rw [hsub, ← Finset.sum_div, ← momentSum_def, div_self hpos.ne']

/-- Chhabra–Jensen numerator formula `α(q) = -∑_i μ_i(q) log_b p_i` for the singularity
exponent. -/
theorem singularityExp_eq_neg_sum_escort (b : ℝ) (p : β → ℝ) (q : ℝ) :
    singularityExp b p q = -∑ i : β, escortWeight p q i * Real.logb b (p i) := by
  rw [singularityExp_def]
  congr 1
  have hsub : ∑ i : β, escortWeight p q i * Real.logb b (p i) =
      ∑ i ∈ posWeightFinset p, (p i ^ q / momentSum p q) * Real.logb b (p i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (posWeightFinset p)) fun i _ hi ↦ by
      rw [escortWeight_of_nonpos (not_lt.mp (hi ∘ mem_posWeightFinset.mpr)) q, zero_mul]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [escortWeight_of_pos (mem_posWeightFinset.mp hi) q]
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.log_div_log, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Chhabra–Jensen Shannon entropy representation `f(α(q)) = -∑_i μ_i(q) log_b μ_i(q)` of the
singularity spectrum via the tilted escort weights `μ_i(q)`. -/
theorem singularitySpectrum_eq_shannon_escort (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) :
    singularitySpectrum b p q =
      -∑ i : β, escortWeight p q i * Real.logb b (escortWeight p q i) := by
  have hM : 0 < momentSum p q := momentSum_pos hp q
  have hsum : ∑ i : β, escortWeight p q i * Real.logb b (escortWeight p q i) =
      ∑ i ∈ posWeightFinset p,
        escortWeight p q i * (q * Real.logb b (p i) - Real.logb b (momentSum p q)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (posWeightFinset p)) fun i _ hi ↦ by
      rw [escortWeight_of_nonpos (not_lt.mp (hi ∘ mem_posWeightFinset.mpr)) q, zero_mul]]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    have hpos_i : 0 < p i ^ q := Real.rpow_pos_of_pos hpi q
    rw [escortWeight_of_pos hpi, Real.logb_div hpos_i.ne' hM.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hpi]
  have hsplit : ∑ i ∈ posWeightFinset p,
        escortWeight p q i * (q * Real.logb b (p i) - Real.logb b (momentSum p q)) =
      q * (∑ i : β, escortWeight p q i * Real.logb b (p i)) -
        Real.logb b (momentSum p q) * ∑ i : β, escortWeight p q i := by
    have h1 : ∑ i ∈ posWeightFinset p, escortWeight p q i * Real.logb b (p i) =
        ∑ i : β, escortWeight p q i * Real.logb b (p i) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mem_posWeightFinset, not_lt] at hi
      rw [escortWeight_of_nonpos hi, zero_mul]
    have h2 : ∑ i ∈ posWeightFinset p, escortWeight p q i = ∑ i : β, escortWeight p q i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mem_posWeightFinset, not_lt] at hi
      exact escortWeight_of_nonpos hi q
    calc
      ∑ i ∈ posWeightFinset p,
          escortWeight p q i * (q * Real.logb b (p i) - Real.logb b (momentSum p q))
        = q * ∑ i ∈ posWeightFinset p, escortWeight p q i * Real.logb b (p i) -
            Real.logb b (momentSum p q) * ∑ i ∈ posWeightFinset p, escortWeight p q i := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = q * (∑ i : β, escortWeight p q i * Real.logb b (p i)) -
            Real.logb b (momentSum p q) * ∑ i : β, escortWeight p q i := by
          rw [h1, h2]
  rw [hsum, hsplit, sum_escortWeight_eq_one hp q, mul_one, singularitySpectrum_def,
    singularityExp_eq_neg_sum_escort, massExponent_def]
  ring

/-- Equivalently, `f(α(q))` is the base-`b` Shannon information dimension of the escort measure. -/
theorem singularitySpectrum_eq_infoDimension_escort (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i)
    (q : ℝ) : singularitySpectrum b p q = infoDimension b (escortWeight p q) := by
  rw [singularitySpectrum_eq_shannon_escort b hp q, infoDimension_eq_neg_sum_logb]

/-- Exact derivative of the singularity exponent `q ↦ α(q)`. -/
theorem hasDerivAt_singularityExp (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) (q : ℝ) :
    HasDerivAt (singularityExp b p)
      (-(Real.log b)⁻¹ *
        (((∑ i ∈ posWeightFinset p, p i ^ q * (Real.log (p i)) ^ 2) * momentSum p q -
          (∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i)) ^ 2) /
          (momentSum p q) ^ 2)) q := by
  have hM : 0 < momentSum p q := momentSum_pos hp q
  have hdN : HasDerivAt (fun x : ℝ ↦ ∑ i ∈ posWeightFinset p, p i ^ x * Real.log (p i))
      (∑ i ∈ posWeightFinset p, p i ^ q * (Real.log (p i)) ^ 2) q := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    have hpow : HasDerivAt (fun x : ℝ ↦ p i ^ x) (p i ^ q * Real.log (p i)) q := by
      simpa [id, one_mul, mul_comm] using (hasDerivAt_id q).const_rpow hpi
    simpa [mul_assoc, sq] using hpow.mul_const (Real.log (p i))
  have hdQ := hdN.div (hasDerivAt_momentSum p q) hM.ne'
  convert hdQ.const_mul (-(Real.log b)⁻¹) using 1
  · ext x
    rw [Pi.div_apply, singularityExp_def, mul_inv, div_eq_mul_inv]
    ring
  · ring

/-- Nonpositivity `α'(q) ≤ 0` of the derivative of `α(q)` for base `b > 1`. -/
theorem deriv_singularityExp_nonpos {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∃ i, 0 < p i)
    (q : ℝ) : deriv (singularityExp b p) q ≤ 0 := by
  rw [(hasDerivAt_singularityExp b hp q).deriv, neg_mul, neg_nonpos]
  refine mul_nonneg (inv_nonneg.mpr (Real.log_pos hb).le) ?_
  refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (posWeightFinset p)
    (fun i ↦ p i ^ (q / 2)) (fun i ↦ p i ^ (q / 2) * Real.log (p i))
  have hfg : ∑ i ∈ posWeightFinset p, p i ^ (q / 2) * (p i ^ (q / 2) * Real.log (p i)) =
      ∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    rw [← mul_assoc, ← Real.rpow_add hpi, add_halves]
  have hf2 : ∑ i ∈ posWeightFinset p, (p i ^ (q / 2)) ^ 2 = momentSum p q := by
    rw [momentSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    rw [sq, ← Real.rpow_add hpi, add_halves]
  have hg2 : ∑ i ∈ posWeightFinset p, (p i ^ (q / 2) * Real.log (p i)) ^ 2 =
      ∑ i ∈ posWeightFinset p, p i ^ q * (Real.log (p i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    rw [mul_pow, sq (p i ^ (q / 2)), ← Real.rpow_add hpi, add_halves]
  rw [hfg, hf2, hg2] at hcs
  linarith

/-- The singularity exponent `q ↦ α(q)` is antitone on `ℝ` for base `b > 1`. -/
theorem antitone_singularityExp {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    Antitone (singularityExp b p) :=
  antitone_of_deriv_nonpos
    (fun q ↦ (hasDerivAt_singularityExp b hp q).differentiableAt)
    (deriv_singularityExp_nonpos hb hp)

/-- Global concavity of the multifractal mass exponent `q ↦ τ(q)` on `ℝ` for base `b > 1`. -/
theorem concaveOn_massExponent {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    ConcaveOn ℝ Set.univ (massExponent b p) := by
  have hdiff : Differentiable ℝ (massExponent b p) :=
    fun q ↦ (hasDerivAt_massExponent b hp q).differentiableAt
  refine AntitoneOn.concaveOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  rw [interior_univ]
  intro x _ y _ hxy
  rw [deriv_massExponent b hp x, deriv_massExponent b hp y]
  exact antitone_singularityExp hb hp hxy

end SingularitySpectrumAndEscort

section SpectrumWidth

variable {β : Type*} [Fintype β]

/-- Largest strictly positive branch weight `p_max = max_{p_i > 0} p_i` (or `0` if none exist). -/
def maxPosWeight (p : β → ℝ) : ℝ :=
  if h : (posWeightFinset p).Nonempty then (posWeightFinset p).sup' h p else 0

theorem maxPosWeight_def (p : β → ℝ) :
    maxPosWeight p =
      if h : (posWeightFinset p).Nonempty then (posWeightFinset p).sup' h p else 0 := rfl

/-- Smallest strictly positive branch weight `p_min = min_{p_i > 0} p_i` (or `0` if none exist). -/
def minPosWeight (p : β → ℝ) : ℝ :=
  if h : (posWeightFinset p).Nonempty then (posWeightFinset p).inf' h p else 0

theorem minPosWeight_def (p : β → ℝ) :
    minPosWeight p =
      if h : (posWeightFinset p).Nonempty then (posWeightFinset p).inf' h p else 0 := rfl

theorem maxPosWeight_eq_sup' {p : β → ℝ} (h : (posWeightFinset p).Nonempty) :
    maxPosWeight p = (posWeightFinset p).sup' h p := by
  rw [maxPosWeight_def]
  split_ifs
  rfl

theorem minPosWeight_eq_inf' {p : β → ℝ} (h : (posWeightFinset p).Nonempty) :
    minPosWeight p = (posWeightFinset p).inf' h p := by
  rw [minPosWeight_def]
  split_ifs
  rfl

theorem exists_eq_maxPosWeight {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    ∃ i, 0 < p i ∧ p i = maxPosWeight p := by
  have hS : (posWeightFinset p).Nonempty := posWeightFinset_nonempty_iff.mpr hp
  rcases Finset.exists_mem_eq_sup' hS p with ⟨i, hi, hEq⟩
  exact ⟨i, mem_posWeightFinset.mp hi, (maxPosWeight_eq_sup' hS).trans hEq |>.symm⟩

theorem exists_eq_minPosWeight {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    ∃ i, 0 < p i ∧ p i = minPosWeight p := by
  have hS : (posWeightFinset p).Nonempty := posWeightFinset_nonempty_iff.mpr hp
  rcases Finset.exists_mem_eq_inf' hS p with ⟨i, hi, hEq⟩
  exact ⟨i, mem_posWeightFinset.mp hi, (minPosWeight_eq_inf' hS).trans hEq |>.symm⟩

theorem le_maxPosWeight {p : β → ℝ} {i : β} (hi : 0 < p i) : p i ≤ maxPosWeight p := by
  have hmem : i ∈ posWeightFinset p := mem_posWeightFinset.mpr hi
  rw [maxPosWeight_eq_sup' ⟨i, hmem⟩]
  exact Finset.le_sup' p hmem

theorem minPosWeight_le {p : β → ℝ} {i : β} (hi : 0 < p i) : minPosWeight p ≤ p i := by
  have hmem : i ∈ posWeightFinset p := mem_posWeightFinset.mpr hi
  rw [minPosWeight_eq_inf' ⟨i, hmem⟩]
  exact Finset.inf'_le p hmem

theorem maxPosWeight_pos {p : β → ℝ} (hp : ∃ i, 0 < p i) : 0 < maxPosWeight p := by
  rcases hp with ⟨i, hi⟩
  exact hi.trans_le (le_maxPosWeight hi)

theorem minPosWeight_pos {p : β → ℝ} (hp : ∃ i, 0 < p i) : 0 < minPosWeight p := by
  rcases exists_eq_minPosWeight hp with ⟨i, hi, hEq⟩
  exact hEq ▸ hi

theorem minPosWeight_le_maxPosWeight (p : β → ℝ) : minPosWeight p ≤ maxPosWeight p := by
  by_cases h : (posWeightFinset p).Nonempty
  · rcases h with ⟨i, hi⟩
    have hpi : 0 < p i := mem_posWeightFinset.mp hi
    exact (minPosWeight_le hpi).trans (le_maxPosWeight hpi)
  · rw [minPosWeight_def, maxPosWeight_def]
    split_ifs
    exact le_rfl

/-- Width of the singularity spectrum `Δα = log_b(p_max / p_min)`. -/
def spectrumWidth (b : ℝ) (p : β → ℝ) : ℝ :=
  Real.logb b (maxPosWeight p / minPosWeight p)

theorem spectrumWidth_def (b : ℝ) (p : β → ℝ) :
    spectrumWidth b p = Real.logb b (maxPosWeight p / minPosWeight p) := rfl

/-- Nonnegativity `0 ≤ Δα` of the singularity-spectrum width for base `b > 1`. -/
theorem spectrumWidth_nonneg {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    0 ≤ spectrumWidth b p := by
  rw [spectrumWidth_def]
  exact Real.logb_nonneg hb
    ((one_le_div (minPosWeight_pos hp)).mpr (minPosWeight_le_maxPosWeight p))

/-- Monofractal characterization: for `1 < b` and at least one positive weight, `Δα = 0` holds if
and only if all strictly positive weights are equal (capturing monofractals with zero weights). -/
theorem spectrumWidth_eq_zero_iff {b : ℝ} (hb : 1 < b) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    spectrumWidth b p = 0 ↔ ∀ i j, 0 < p i → 0 < p j → p i = p j := by
  have hmax : 0 < maxPosWeight p := maxPosWeight_pos hp
  have hmin : 0 < minPosWeight p := minPosWeight_pos hp
  have hdiv : 0 < maxPosWeight p / minPosWeight p := div_pos hmax hmin
  rw [spectrumWidth_def]
  constructor
  · intro h0 i j hi hj
    have h1 : maxPosWeight p / minPosWeight p = 1 :=
      Real.eq_one_of_pos_of_logb_eq_zero hb hdiv h0
    have hEq : maxPosWeight p = minPosWeight p := (div_eq_one_iff_eq hmin.ne').mp h1
    have hi_eq : p i = minPosWeight p :=
      le_antisymm ((le_maxPosWeight hi).trans_eq hEq) (minPosWeight_le hi)
    have hj_eq : p j = minPosWeight p :=
      le_antisymm ((le_maxPosWeight hj).trans_eq hEq) (minPosWeight_le hj)
    exact hi_eq.trans hj_eq.symm
  · intro hall
    rcases exists_eq_maxPosWeight hp with ⟨i, hi, hiEq⟩
    rcases exists_eq_minPosWeight hp with ⟨j, hj, hjEq⟩
    have hEq : maxPosWeight p = minPosWeight p := hiEq.symm.trans ((hall i j hi hj).trans hjEq)
    rw [hEq, div_self hmin.ne', Real.logb_one]

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- As `q → +∞`, the singularity exponent `α(q)` converges to its minimum `-log_b p_max`. -/
theorem tendsto_singularityExp_atTop (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    Tendsto (singularityExp b p) atTop (𝓝 (-Real.logb b (maxPosWeight p))) := by
  classical
  set M := maxPosWeight p
  have hM : 0 < M := maxPosWeight_pos hp
  let Smax := (posWeightFinset p).filter (fun i ↦ p i = M)
  let Slt := (posWeightFinset p).filter (fun i ↦ p i ≠ M)
  have hSmax_ne : Smax.Nonempty := by
    rcases exists_eq_maxPosWeight hp with ⟨i, hi, hiEq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_posWeightFinset.mpr hi, hiEq⟩⟩
  have hcard_pos : (0 : ℝ) < Smax.card := Nat.cast_pos.mpr hSmax_ne.card_pos
  have hden_tend : Tendsto (fun q : ℝ ↦ ∑ i ∈ posWeightFinset p, (p i / M) ^ q)
      atTop (𝓝 (Smax.card : ℝ)) := by
    have hsplit : ∀ q : ℝ, ∑ i ∈ posWeightFinset p, (p i / M) ^ q =
        (∑ i ∈ Smax, (p i / M) ^ q) + ∑ i ∈ Slt, (p i / M) ^ q := fun q ↦
      (Finset.sum_filter_add_sum_filter_not (posWeightFinset p) (fun i ↦ p i = M) _).symm
    simp_rw [hsplit]
    have h1 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Smax, (p i / M) ^ q) atTop (𝓝 (Smax.card : ℝ)) := by
      have hconst : ∀ q : ℝ, ∑ i ∈ Smax, (p i / M) ^ q = (Smax.card : ℝ) := by
        intro q
        trans ∑ _i ∈ Smax, (1 : ℝ)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2, div_self hM.ne', Real.one_rpow]
        · simp
      simp_rw [hconst]
      exact tendsto_const_nhds
    have h2 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Slt, (p i / M) ^ q) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Slt fun i hi ↦ by
        have hpi : 0 < p i := mem_posWeightFinset.mp (Finset.mem_filter.mp hi).1
        have hne : p i ≠ M := (Finset.mem_filter.mp hi).2
        have hlt : p i < M := lt_of_le_of_ne (le_maxPosWeight hpi) hne
        exact tendsto_rpow_atTop_of_base_lt_one (p i / M)
          (by linarith [div_pos hpi hM]) ((div_lt_one hM).mpr hlt)
    simpa using h1.add h2
  have hnum_tend : Tendsto (fun q : ℝ ↦ ∑ i ∈ posWeightFinset p, (p i / M) ^ q * Real.log (p i))
      atTop (𝓝 ((Smax.card : ℝ) * Real.log M)) := by
    have hsplit : ∀ q : ℝ, ∑ i ∈ posWeightFinset p, (p i / M) ^ q * Real.log (p i) =
        (∑ i ∈ Smax, (p i / M) ^ q * Real.log (p i)) +
          ∑ i ∈ Slt, (p i / M) ^ q * Real.log (p i) := fun q ↦
      (Finset.sum_filter_add_sum_filter_not (posWeightFinset p) (fun i ↦ p i = M) _).symm
    simp_rw [hsplit]
    have h1 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Smax, (p i / M) ^ q * Real.log (p i))
        atTop (𝓝 ((Smax.card : ℝ) * Real.log M)) := by
      have hconst : ∀ q : ℝ, ∑ i ∈ Smax, (p i / M) ^ q * Real.log (p i) =
          (Smax.card : ℝ) * Real.log M := by
        intro q
        trans ∑ _i ∈ Smax, Real.log M
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2, div_self hM.ne', Real.one_rpow, one_mul]
        · simp
      simp_rw [hconst]
      exact tendsto_const_nhds
    have h2 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Slt, (p i / M) ^ q * Real.log (p i)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Slt fun i hi ↦ by
        have hpi : 0 < p i := mem_posWeightFinset.mp (Finset.mem_filter.mp hi).1
        have hne : p i ≠ M := (Finset.mem_filter.mp hi).2
        have hlt : p i < M := lt_of_le_of_ne (le_maxPosWeight hpi) hne
        have hr := tendsto_rpow_atTop_of_base_lt_one (p i / M)
          (by linarith [div_pos hpi hM]) ((div_lt_one hM).mpr hlt)
        simpa using hr.mul_const (Real.log (p i))
    simpa using h1.add h2
  have hrew : singularityExp b p = fun q ↦
      -(Real.log b)⁻¹ *
        ((∑ i ∈ posWeightFinset p, (p i / M) ^ q * Real.log (p i)) /
          ∑ i ∈ posWeightFinset p, (p i / M) ^ q) := by
    ext q
    have hMq : M ^ q ≠ 0 := (Real.rpow_pos_of_pos hM q).ne'
    have hnum_eq : ∑ i ∈ posWeightFinset p, (p i / M) ^ q * Real.log (p i) =
        (M ^ q)⁻¹ * ∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (mem_posWeightFinset.mp hi).le hM.le, div_eq_mul_inv]
      ring
    have hden_eq : ∑ i ∈ posWeightFinset p, (p i / M) ^ q = (M ^ q)⁻¹ * momentSum p q := by
      rw [momentSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (mem_posWeightFinset.mp hi).le hM.le, div_eq_mul_inv, mul_comm]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (inv_ne_zero hMq), singularityExp_def, mul_inv,
      div_eq_mul_inv]
    ring
  rw [hrew]
  have hlim := (hnum_tend.div hden_tend hcard_pos.ne').const_mul (-(Real.log b)⁻¹)
  convert hlim using 2
  rw [mul_div_cancel_left₀ _ hcard_pos.ne', ← Real.log_div_log]
  ring

/-- As `q → -∞`, the singularity exponent `α(q)` converges to its maximum `-log_b p_min`. -/
theorem tendsto_singularityExp_atBot (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    Tendsto (singularityExp b p) atBot (𝓝 (-Real.logb b (minPosWeight p))) := by
  classical
  set m := minPosWeight p
  have hm : 0 < m := minPosWeight_pos hp
  let Smin := (posWeightFinset p).filter (fun i ↦ p i = m)
  let Sgt := (posWeightFinset p).filter (fun i ↦ p i ≠ m)
  have hSmin_ne : Smin.Nonempty := by
    rcases exists_eq_minPosWeight hp with ⟨i, hi, hiEq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_posWeightFinset.mpr hi, hiEq⟩⟩
  have hcard_pos : (0 : ℝ) < Smin.card := Nat.cast_pos.mpr hSmin_ne.card_pos
  have hden_tend : Tendsto (fun q : ℝ ↦ ∑ i ∈ posWeightFinset p, (p i / m) ^ q)
      atBot (𝓝 (Smin.card : ℝ)) := by
    have hsplit : ∀ q : ℝ, ∑ i ∈ posWeightFinset p, (p i / m) ^ q =
        (∑ i ∈ Smin, (p i / m) ^ q) + ∑ i ∈ Sgt, (p i / m) ^ q := fun q ↦
      (Finset.sum_filter_add_sum_filter_not (posWeightFinset p) (fun i ↦ p i = m) _).symm
    simp_rw [hsplit]
    have h1 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Smin, (p i / m) ^ q) atBot (𝓝 (Smin.card : ℝ)) := by
      have hconst : ∀ q : ℝ, ∑ i ∈ Smin, (p i / m) ^ q = (Smin.card : ℝ) := by
        intro q
        trans ∑ _i ∈ Smin, (1 : ℝ)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2, div_self hm.ne', Real.one_rpow]
        · simp
      simp_rw [hconst]
      exact tendsto_const_nhds
    have h2 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Sgt, (p i / m) ^ q) atBot (𝓝 0) :=
      tendsto_finset_sum_zero Sgt fun i hi ↦ by
        have hpi : 0 < p i := mem_posWeightFinset.mp (Finset.mem_filter.mp hi).1
        have hne : p i ≠ m := (Finset.mem_filter.mp hi).2
        have hgt : m < p i := lt_of_le_of_ne (minPosWeight_le hpi) hne.symm
        exact tendsto_rpow_atBot_of_base_gt_one (p i / m) ((one_lt_div hm).mpr hgt)
    simpa using h1.add h2
  have hnum_tend : Tendsto (fun q : ℝ ↦ ∑ i ∈ posWeightFinset p, (p i / m) ^ q * Real.log (p i))
      atBot (𝓝 ((Smin.card : ℝ) * Real.log m)) := by
    have hsplit : ∀ q : ℝ, ∑ i ∈ posWeightFinset p, (p i / m) ^ q * Real.log (p i) =
        (∑ i ∈ Smin, (p i / m) ^ q * Real.log (p i)) +
          ∑ i ∈ Sgt, (p i / m) ^ q * Real.log (p i) := fun q ↦
      (Finset.sum_filter_add_sum_filter_not (posWeightFinset p) (fun i ↦ p i = m) _).symm
    simp_rw [hsplit]
    have h1 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Smin, (p i / m) ^ q * Real.log (p i))
        atBot (𝓝 ((Smin.card : ℝ) * Real.log m)) := by
      have hconst : ∀ q : ℝ, ∑ i ∈ Smin, (p i / m) ^ q * Real.log (p i) =
          (Smin.card : ℝ) * Real.log m := by
        intro q
        trans ∑ _i ∈ Smin, Real.log m
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2, div_self hm.ne', Real.one_rpow, one_mul]
        · simp
      simp_rw [hconst]
      exact tendsto_const_nhds
    have h2 : Tendsto (fun q : ℝ ↦ ∑ i ∈ Sgt, (p i / m) ^ q * Real.log (p i)) atBot (𝓝 0) :=
      tendsto_finset_sum_zero Sgt fun i hi ↦ by
        have hpi : 0 < p i := mem_posWeightFinset.mp (Finset.mem_filter.mp hi).1
        have hne : p i ≠ m := (Finset.mem_filter.mp hi).2
        have hgt : m < p i := lt_of_le_of_ne (minPosWeight_le hpi) hne.symm
        have hr := tendsto_rpow_atBot_of_base_gt_one (p i / m) ((one_lt_div hm).mpr hgt)
        simpa using hr.mul_const (Real.log (p i))
    simpa using h1.add h2
  have hrew : singularityExp b p = fun q ↦
      -(Real.log b)⁻¹ *
        ((∑ i ∈ posWeightFinset p, (p i / m) ^ q * Real.log (p i)) /
          ∑ i ∈ posWeightFinset p, (p i / m) ^ q) := by
    ext q
    have hmq : m ^ q ≠ 0 := (Real.rpow_pos_of_pos hm q).ne'
    have hnum_eq : ∑ i ∈ posWeightFinset p, (p i / m) ^ q * Real.log (p i) =
        (m ^ q)⁻¹ * ∑ i ∈ posWeightFinset p, p i ^ q * Real.log (p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (mem_posWeightFinset.mp hi).le hm.le, div_eq_mul_inv]
      ring
    have hden_eq : ∑ i ∈ posWeightFinset p, (p i / m) ^ q = (m ^ q)⁻¹ * momentSum p q := by
      rw [momentSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (mem_posWeightFinset.mp hi).le hm.le, div_eq_mul_inv, mul_comm]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (inv_ne_zero hmq), singularityExp_def, mul_inv,
      div_eq_mul_inv]
    ring
  rw [hrew]
  have hlim := (hnum_tend.div hden_tend hcard_pos.ne').const_mul (-(Real.log b)⁻¹)
  convert hlim using 2
  rw [mul_div_cancel_left₀ _ hcard_pos.ne', ← Real.log_div_log]
  ring

/-- The difference between the asymptotic endpoints `α_max = -log_b p_min` and
`α_min = -log_b p_max` equals `spectrumWidth b p`. -/
theorem endpoint_diff_eq_spectrumWidth (b : ℝ) {p : β → ℝ} (hp : ∃ i, 0 < p i) :
    (-Real.logb b (minPosWeight p)) - (-Real.logb b (maxPosWeight p)) = spectrumWidth b p := by
  have hmax : maxPosWeight p ≠ 0 := (maxPosWeight_pos hp).ne'
  have hmin : minPosWeight p ≠ 0 := (minPosWeight_pos hp).ne'
  rw [spectrumWidth_def, Real.logb_div hmax hmin]
  ring

end SpectrumWidth

section ChhabraJensenPartition

variable {β : Type*} [Fintype β]

/-- Level-`j` Chhabra–Jensen partition function `Z_q(b ^ (-j))` summing `M_u(ω) ^ q` over all
strictly positive cell masses `M_u(ω) > 0` in realization `ω`. -/
def cascadePartitionZ (p : β → ℝ) (q : ℝ) (j : ℕ) (ω : List β → Equiv.Perm β) : ℝ :=
  ∑ u : Fin j → β,
    if 0 < ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω then
      (ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω) ^ q
    else 0

theorem cascadePartitionZ_def (p : β → ℝ) (q : ℝ) (j : ℕ) (ω : List β → Equiv.Perm β) :
    cascadePartitionZ p q j ω =
      ∑ u : Fin j → β,
        if 0 < ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω then
          (ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω) ^ q
        else 0 := rfl

@[simp]
theorem cascadePartitionZ_zero (p : β → ℝ) (q : ℝ) (ω : List β → Equiv.Perm β) :
    cascadePartitionZ p q 0 ω = 1 := by
  simp [cascadePartitionZ_def]

/-- For `0 < q` and nonnegative weights, zero-mass cells contribute `0 ^ q = 0` so
`cascadePartitionZ` equals the unrestricted sum `∑_u M_u(ω) ^ q`. -/
theorem cascadePartitionZ_eq_sum_of_pos {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) {q : ℝ} (hq : 0 < q)
    (j : ℕ) (ω : List β → Equiv.Perm β) :
    cascadePartitionZ p q j ω =
      ∑ u : Fin j → β, (ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω) ^ q := by
  rw [cascadePartitionZ_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hw0 : 0 ≤ ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) j u ω :=
    ProbabilityTheory.cascadeWordWeight_nonneg (W := cascadePermWeight p)
      (fun b σ ↦ hp0 (σ b)) j u ω
  split_ifs with hw
  · rfl
  · rw [le_antisymm (not_lt.mp hw) hw0, Real.zero_rpow hq.ne']

private lemma ite_pos_mul_rpow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℝ) :
    (if 0 < x * y then (x * y) ^ q else 0) =
      (if 0 < x then x ^ q else 0) * (if 0 < y then y ^ q else 0) := by
  by_cases hx' : 0 < x <;> by_cases hy' : 0 < y
  · have hxy : 0 < x * y := mul_pos hx' hy'
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h,
      ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
      ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
    exact Real.mul_rpow hx hy
  · have hy0 : y = 0 := le_antisymm (not_lt.mp hy') hy
    simp [hy0]
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx') hx
    simp [hx0]
  · have hx0 : x = 0 := le_antisymm (not_lt.mp hx') hx
    simp [hx0]

/-- Realization-by-realization Chhabra–Jensen exactness: for nonnegative conservative weights `p`,
every realization `ω`, every depth `j`, and every real order `q`, the partition sum satisfies
`Z_q(b ^ (-j)) = (∑_{p_i > 0} p_i ^ q) ^ j` identically. -/
theorem cascadePartitionZ_eq_pow {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) (q : ℝ) (j : ℕ)
    (ω : List β → Equiv.Perm β) :
    cascadePartitionZ p q j ω = (momentSum p q) ^ j := by
  classical
  induction j generalizing ω with
  | zero => simp
  | succ j ih =>
    rw [cascadePartitionZ_def, ← (Fin.consEquiv (fun _ : Fin (j + 1) ↦ β)).sum_comp,
      Fintype.sum_prod_type]
    have hstep : ∀ a : β,
        (∑ v : Fin j → β,
          if 0 < ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) (j + 1)
              (Fin.consEquiv (fun _ : Fin (j + 1) ↦ β) (a, v)) ω then
            (ProbabilityTheory.cascadeWordWeight (cascadePermWeight p) (j + 1)
              (Fin.consEquiv (fun _ : Fin (j + 1) ↦ β) (a, v)) ω) ^ q
          else 0) =
        (if 0 < p (ω [] a) then p (ω [] a) ^ q else 0) * (momentSum p q) ^ j := by
      intro a
      rw [← ih (ProbabilityTheory.subtreeShift [a] ω), cascadePartitionZ_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [ProbabilityTheory.cascadeWordWeight_succ]
      have hcons0 : Fin.consEquiv (fun _ : Fin (j + 1) ↦ β) (a, v) 0 = a := by simp
      have hconssucc :
          (fun r : Fin j ↦ (Fin.consEquiv (fun _ : Fin (j + 1) ↦ β) (a, v)) r.succ) = v :=
        funext fun r ↦ by simp
      rw [hcons0, hconssucc, cascadePermWeight_apply]
      exact ite_pos_mul_rpow (hp0 (ω [] a))
        (ProbabilityTheory.cascadeWordWeight_nonneg (W := cascadePermWeight p)
          (fun b σ ↦ hp0 (σ b)) j v _) q
    simp_rw [hstep, ← Finset.sum_mul]
    have hperm : (∑ a : β, if 0 < p (ω [] a) then p (ω [] a) ^ q else 0) = momentSum p q := by
      rw [Equiv.sum_comp (ω []) (fun i ↦ if 0 < p i then p i ^ q else 0), momentSum_def,
        ← Finset.sum_subset (Finset.subset_univ (posWeightFinset p)) fun i _ hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (mem_posWeightFinset.mpr h) hi]
      exact Finset.sum_congr rfl fun i hi ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_posWeightFinset.mp hi) h
    rw [hperm, pow_succ']

/-- Strict positivity of `cascadePartitionZ` whenever weights are nonnegative with at least one
positive weight. -/
theorem cascadePartitionZ_pos {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∃ i, 0 < p i)
    (q : ℝ) (j : ℕ) (ω : List β → Equiv.Perm β) :
    0 < cascadePartitionZ p q j ω := by
  rw [cascadePartitionZ_eq_pow hp0]
  exact pow_pos (momentSum_pos hp q) j

/-- Exact finite-level Chhabra–Jensen recovery `-log_b Z_q(b ^ (-j)) / j = τ(q)` at every level
`j ≥ 1` on every realization `ω`. -/
theorem logb_cascadePartitionZ_div (b : ℝ) {p : β → ℝ} (hp0 : ∀ i, 0 ≤ p i) (q : ℝ)
    {j : ℕ} (hj : 1 ≤ j) (ω : List β → Equiv.Perm β) :
    -Real.logb b (cascadePartitionZ p q j ω) / (j : ℝ) = massExponent b p q := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  rw [cascadePartitionZ_eq_pow hp0, Real.logb_pow, massExponent_def]
  field_simp [hj0]

/-- Exact box-size power law `(b ^ (-j)) ^ τ(q) = Z_q(b ^ (-j))` at every level `j` and on every
realization `ω` for base `b > 1`. -/
theorem inv_pow_rpow_massExponent_eq_cascadePartitionZ {b : ℝ} (hb : 1 < b) {p : β → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : ∃ i, 0 < p i) (q : ℝ) (j : ℕ) (ω : List β → Equiv.Perm β) :
    ((b ^ j)⁻¹) ^ massExponent b p q = cascadePartitionZ p q j ω := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hM : 0 < momentSum p q := momentSum_pos hp q
  rw [cascadePartitionZ_eq_pow hp0, massExponent_def, Real.inv_rpow (pow_nonneg hb0.le j),
    ← Real.rpow_natCast b j, ← Real.rpow_mul hb0.le, ← Real.rpow_neg hb0.le,
    show -((j : ℝ) * -Real.logb b (momentSum p q)) =
      Real.logb b (momentSum p q) * (j : ℝ) by ring,
    Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb.ne' hM, Real.rpow_natCast]

end ChhabraJensenPartition

section SierpinskiBenchmark

/-- Sierpinski monofractal 4-branch weight vector `[1/3, 1/3, 1/3, 0]`. -/
def sierpinskiWeights : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]

theorem sierpinskiWeights_def : sierpinskiWeights = ![1 / 3, 1 / 3, 1 / 3, 0] := rfl

theorem sierpinskiWeights_nonneg (i : Fin 4) : 0 ≤ sierpinskiWeights i := by
  fin_cases i <;> norm_num [sierpinskiWeights]

theorem sum_sierpinskiWeights_eq_one : ∑ i : Fin 4, sierpinskiWeights i = 1 := by
  simp [Fin.sum_univ_four, sierpinskiWeights]
  norm_num

theorem exists_pos_sierpinskiWeights : ∃ i : Fin 4, 0 < sierpinskiWeights i :=
  exists_pos_of_sum_eq_one sierpinskiWeights_nonneg sum_sierpinskiWeights_eq_one

/-- The Sierpinski cascade `[1/3, 1/3, 1/3, 0]` is a monofractal with vanishing singularity
width `Δα = 0` for every base `b > 1`. -/
theorem spectrumWidth_sierpinskiWeights {b : ℝ} (hb : 1 < b) :
    spectrumWidth b sierpinskiWeights = 0 := by
  rw [spectrumWidth_eq_zero_iff hb exists_pos_sierpinskiWeights]
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> simp [sierpinskiWeights] at hi hj ⊢

/-- For the Sierpinski monofractal `[1/3, 1/3, 1/3, 0]`, every generalized dimension `D_q`
equals the fractal dimension `log_b 3`. -/
theorem genDimension_sierpinskiWeights (b : ℝ) (q : ℝ) :
    genDimension b sierpinskiWeights q = Real.logb b 3 := by
  have hpos : posWeightFinset sierpinskiWeights = ({0, 1, 2} : Finset (Fin 4)) := by
    ext i
    fin_cases i <;> norm_num [sierpinskiWeights]
  by_cases hq : q = 1
  · subst hq
    rw [genDimension_one, infoDimension_eq_neg_sum_logb, Fin.sum_univ_four]
    simp only [sierpinskiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, zero_mul, add_zero]
    have hlog3 : Real.logb b (1 / 3 : ℝ) = -Real.logb b 3 := by
      rw [one_div, Real.logb_inv]
    rw [hlog3]
    ring
  · rw [genDimension_ne_one b sierpinskiWeights hq, massExponent_def, momentSum_def, hpos]
    have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), sierpinskiWeights i ^ q =
        (3 : ℝ) ^ (1 - q) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, sierpinskiWeights,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons]
      have h3 : (1 / 3 : ℝ) ^ q = (3 : ℝ) ^ (-q) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
      have hadd : (3 : ℝ) ^ (-q) + (3 ^ (-q) + 3 ^ (-q)) = (3 : ℝ) ^ (1 : ℝ) * 3 ^ (-q) := by
        rw [Real.rpow_one]
        ring
      rw [h3, hadd, ← Real.rpow_add (by norm_num)]
      congr 1
    rw [hsum, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hq1]
    ring

end SierpinskiBenchmark

end

end Papers.arxiv_2608_24897
