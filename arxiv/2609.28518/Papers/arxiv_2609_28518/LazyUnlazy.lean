module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_28518.Curvature

/-!
# Lazy-Chain Unlazying and Structural, Distance, and Transition-Bound Comparison

For a transition kernel $P$ on a countable or finite state space and $\delta \in (0, 1)$, a Markov
chain is $\delta$-lazy (`IsLazyChain`) when $P(x, \{x\}) \ge \delta$ at every state $x$. Removing
the $\delta$-holding component produces the unlazied Markov kernel
$Q = (1 - \delta)^{-1}(P - \delta I)$ (`unlazyKernel`), which forms an exact two-sided inverse to
$\delta$-lazy damping $Q \mapsto \delta I + (1 - \delta) Q$ (`ProbabilityTheory.Kernel.lazyKernel`).

This module establishes the round-trip identities between `lazyKernel` and `unlazyKernel` together
with the structural, directed-distance, and transition-bound comparisons between a $\delta$-lazy
Markov chain $P$ and its unlazied counterpart $Q$ (as well as the forward `lazyKernel`
counterparts): preservation of the Markov property, row-stochasticity of transition matrices,
counting-measure irreducibility, invariant measures, unique stationary distribution, directed step
distances, symmetric support, directed diameter, return-path asymmetry bound, and directed graph
Lipschitz seminorm, together with exact $(1 - \delta)$-rescaling and logarithmic bounds for the
inverse minimum off-diagonal transition probability $\Delta$.

## Main declarations

* `Papers.arxiv_2609_28518.IsLazyChain`,
  `Papers.arxiv_2609_28518.isLazyChain_lazyKernel`,
  `Papers.arxiv_2609_28518.unlazyKernel`,
  `Papers.arxiv_2609_28518.lazyKernel_unlazyKernel`,
  `Papers.arxiv_2609_28518.unlazyKernel_lazyKernel`:
  $\delta$-laziness predicate, countable unlazied kernel $Q = (1 - \delta)^{-1}(P - \delta I)$,
  singleton evaluation formulas, and exact round-trip identities with
  `ProbabilityTheory.Kernel.lazyKernel`.
* `Papers.arxiv_2609_28518.isMarkovKernel_unlazyKernel`,
  `Papers.arxiv_2609_28518.isIrreducible_unlazyKernel`,
  `Papers.arxiv_2609_28518.invariant_unlazyKernel_iff`,
  `Papers.arxiv_2609_28518.stationaryDist_unlazyKernel`,
  `Papers.arxiv_2609_28518.stationaryDist_lazyKernel`,
  `Papers.arxiv_2609_28518.isStochasticMatrix_toMatrix_unlazyKernel`:
  Markov closure, irreducibility, stationarity equivalence, and row-stochasticity of the real
  transition matrix.
* `Papers.arxiv_2609_28518.directedDist_unlazyKernel`,
  `Papers.arxiv_2609_28518.directedDist_lazyKernel`,
  `Papers.arxiv_2609_28518.directedDiam_unlazyKernel`,
  `Papers.arxiv_2609_28518.directedDiam_lazyKernel`,
  `Papers.arxiv_2609_28518.returnPathBound_unlazyKernel`,
  `Papers.arxiv_2609_28518.returnPathBound_lazyKernel`,
  `Papers.arxiv_2609_28518.graphLipNorm_unlazyKernel`,
  `Papers.arxiv_2609_28518.graphLipNorm_lazyKernel`:
  invariance of directed step distances, diameter, return-path asymmetry bound, and graph Lipschitz
  seminorm.
* `Papers.arxiv_2609_28518.invMinOffDiag_unlazyKernel`,
  `Papers.arxiv_2609_28518.invMinOffDiag_unlazyKernel_le`,
  `Papers.arxiv_2609_28518.invMinOffDiag_lazyKernel`,
  `Papers.arxiv_2609_28518.one_add_log_invMinOffDiag_unlazyKernel_le`,
  `Papers.arxiv_2609_28518.one_add_log_invMinOffDiag_lazyKernel_le`:
  exact scaling and logarithmic bounds for $\Delta$.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 1.1
  (`\label{subsec:framework}`, lines 222–237):
  * $\delta$-lazy Markov chains: `IsLazyChain`, `isLazyChain_def`, `isLazyChain_iff`,
    `isLazyChain_lazyKernel`.
* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 2.4
  (`\label{subsec:discrete}`, lines 804–895):
  * Unlazied kernel $Q = (1 - \delta)^{-1}(P - \delta I)$ and $P = \delta I + (1 - \delta) Q$:
    `unlazyKernel`, `unlazyKernel_real_singleton_self`, `unlazyKernel_real_singleton_of_ne`,
    `lazyKernel_unlazyKernel`, `unlazyKernel_lazyKernel`, `toMatrix_lazyKernel_map_toReal`,
    `toMatrix_map_toReal_eq_add_unlazyKernel`.
  * `\label{lem:lazy-comparison}` (1): `isMarkovKernel_unlazyKernel`,
    `isIrreducible_unlazyKernel`, `invariant_unlazyKernel_iff`, `stationaryDist_unlazyKernel`,
    `isStochasticMatrix_toMatrix_unlazyKernel`.
  * `\label{lem:lazy-comparison}` (2): `directedDist_unlazyKernel`, `directedDiam_unlazyKernel`,
    `returnPathBound_unlazyKernel`, `graphLipNorm_unlazyKernel`.
  * `\label{lem:lazy-comparison}` (3): `invMinOffDiag_unlazyKernel`,
    `invMinOffDiag_unlazyKernel_le`, `one_add_log_invMinOffDiag_unlazyKernel_le`.
* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 3.2
  (lines 1260–1274):
  * Forward $\delta$-lazy scaling identities: `stationaryDist_lazyKernel`,
    `directedDist_lazyKernel`, `directedDiam_lazyKernel`, `returnPathBound_lazyKernel`,
    `graphLipNorm_lazyKernel`, `invMinOffDiag_lazyKernel`,
    `one_add_log_invMinOffDiag_lazyKernel_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

/-! ### 1. $\delta$-lazy chains and the unlazied kernel $Q = (1 - \delta)^{-1}(P - \delta I)$ -/

section IsLazyChain

variable {X : Type*} [MeasurableSpace X]

/-- Predicate asserting that a transition kernel `κ` is `δ`-lazy: every state `x : X` has one-step
real holding probability `(κ x).real {x} ≥ δ`. -/
def IsLazyChain (κ : Kernel X X) (δ : ℝ) : Prop :=
  ∀ x : X, δ ≤ (κ x).real {x}

/-- Definitional unfolding of `IsLazyChain`. -/
lemma isLazyChain_def (κ : Kernel X X) (δ : ℝ) :
    IsLazyChain κ δ = ∀ x : X, δ ≤ (κ x).real {x} := by rfl

@[simp, grind =]
lemma isLazyChain_iff (κ : Kernel X X) (δ : ℝ) :
    IsLazyChain κ δ ↔ ∀ x : X, δ ≤ (κ x).real {x} := by rfl

/-- Real diagonal singleton probability of `κ.lazyKernel δ` for `δ ∈ [0, 1]`. -/
theorem lazyKernel_real_singleton_self (κ : Kernel X X) [IsFiniteKernel κ] {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (x : X) :
    (κ.lazyKernel δ x).real {x} = δ + (1 - δ) * (κ x).real {x} := by
  rw [Measure.real_def, lazyKernel_apply_singleton_self,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (κ x) {x})),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁), Measure.real_def]

/-- Real off-diagonal singleton probability of `κ.lazyKernel δ` for `δ ≤ 1` and `x ≠ y`. -/
theorem lazyKernel_real_singleton_of_ne [MeasurableSingletonClass X] (κ : Kernel X X)
    {δ : ℝ} (hδ₁ : δ ≤ 1) {x y : X} (hxy : x ≠ y) :
    (κ.lazyKernel δ x).real {y} = (1 - δ) * (κ x).real {y} := by
  rw [Measure.real_def, lazyKernel_apply_singleton_of_ne κ δ hxy, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁), Measure.real_def]

/-- Real transition matrix decomposition of `η.lazyKernel δ` (`0 ≤ δ ≤ 1`):
`((η.lazyKernel δ).toMatrix.map NNReal.toReal) = δ • 1 + (1 - δ) • (η.toMatrix.map NNReal.toReal)`.
-/
theorem toMatrix_lazyKernel_map_toReal [MeasurableSingletonClass X] [DecidableEq X]
    (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (η.lazyKernel δ).toMatrix.map NNReal.toReal =
      δ • (1 : Matrix X X ℝ) + (1 - δ) • (η.toMatrix.map NNReal.toReal) := by
  ext x y
  have hfun (ξ : Kernel X X) : (ξ.toMatrix.map NNReal.toReal) x y = (ξ x).real {y} := by
    rw [Matrix.map_apply, toMatrix_apply, Measure.real_def]; rfl
  rw [hfun, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hfun, smul_eq_mul, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [lazyKernel_real_singleton_self η hδ₀ hδ₁ x, Matrix.one_apply_eq, mul_one]
  · rw [lazyKernel_real_singleton_of_ne η hδ₁ hxy, Matrix.one_apply_ne hxy, mul_zero, zero_add]

/-- Every `δ`-lazy kernel `κ.lazyKernel δ` of a finite kernel `κ` with `0 ≤ δ` satisfies
`IsLazyChain (κ.lazyKernel δ) δ`. -/
theorem isLazyChain_lazyKernel (κ : Kernel X X) [IsFiniteKernel κ] {δ : ℝ} (hδ₀ : 0 ≤ δ) :
    IsLazyChain (κ.lazyKernel δ) δ := fun x ↦ by
  have hle := ENNReal.toReal_mono (measure_ne_top (κ.lazyKernel δ x) {x})
    (ofReal_le_lazyKernel_apply_singleton_self κ δ x)
  rwa [ENNReal.toReal_ofReal hδ₀, ← Measure.real_def] at hle

/-- Monotonicity of `IsLazyChain` in the laziness parameter: if `δ₁ ≤ δ₂` and
`IsLazyChain κ δ₂`, then `IsLazyChain κ δ₁`. -/
theorem IsLazyChain.mono {κ : Kernel X X} {δ₁ δ₂ : ℝ} (h : IsLazyChain κ δ₂) (hle : δ₁ ≤ δ₂) :
    IsLazyChain κ δ₁ :=
  fun x ↦ hle.trans (h x)

private lemma dirac_real_singleton_self (x : X) : (Measure.dirac x).real {x} = 1 := by
  rw [Measure.real_def, Measure.dirac_apply_of_mem (Set.mem_singleton x), ENNReal.toReal_one]

private lemma dirac_real_singleton_of_ne [MeasurableSingletonClass X] {x y : X} (hxy : x ≠ y) :
    (Measure.dirac x).real {y} = 0 := by
  rw [Measure.real_def, Measure.dirac_apply' x (measurableSet_singleton y),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hxy), ENNReal.toReal_zero]

end IsLazyChain

section UnlazyKernel

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Unlazied transition kernel $Q = (1 - \delta)^{-1}(P - \delta I)$ associated with a kernel `κ`
and parameter `δ : ℝ` on a countable measurable space with measurable singletons: when
`0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ`, `unlazyKernel κ δ` assigns atomic weight
`ENNReal.ofReal (((κ x).real {x} - δ) / (1 - δ))` to `y = x` and
`ENNReal.ofReal ((κ x).real {y} / (1 - δ))` to `y ≠ x`; otherwise it falls back to `κ`. -/
def unlazyKernel (κ : Kernel X X) (δ : ℝ) : Kernel X X := by
  classical
  exact if 0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ then
    Kernel.ofFunOfCountable fun x ↦
      Measure.sum fun y : X ↦
        ENNReal.ofReal (((κ x).real {y} - δ * (Measure.dirac x).real {y}) / (1 - δ)) •
          Measure.dirac y
  else
    κ

/-- Definitional unfolding of `unlazyKernel`. -/
lemma unlazyKernel_def (κ : Kernel X X) (δ : ℝ)
    [inst : Decidable (0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ)] :
    unlazyKernel κ δ =
      if 0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ then
        Kernel.ofFunOfCountable fun x ↦
          Measure.sum fun y : X ↦
            ENNReal.ofReal (((κ x).real {y} - δ * (Measure.dirac x).real {y}) / (1 - δ)) •
              Measure.dirac y
      else
        κ := by
  unfold unlazyKernel
  let G : Decidable (0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ) → Kernel X X := fun d ↦
    @ite _ (0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ) d
      (Kernel.ofFunOfCountable fun x ↦
        Measure.sum fun y : X ↦
          ENNReal.ofReal (((κ x).real {y} - δ * (Measure.dirac x).real {y}) / (1 - δ)) •
            Measure.dirac y)
      κ
  exact congrArg G (Subsingleton.elim _ inst)

/-- Pointwise measure formula for `unlazyKernel κ δ` under `0 < δ`, `δ < 1`, and
`IsLazyChain κ δ`. -/
theorem unlazyKernel_apply_of_isLazyChain {κ : Kernel X X} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (x : X) :
    unlazyKernel κ δ x =
      Measure.sum fun y : X ↦
        ENNReal.ofReal (((κ x).real {y} - δ * (Measure.dirac x).real {y}) / (1 - δ)) •
          Measure.dirac y := by
  classical
  rw [unlazyKernel_def, ite_eq_left ⟨hδ₀, hδ₁, hlazy⟩]
  rfl

/-- Fallback identity for `unlazyKernel κ δ` when `¬ (0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ)`. -/
theorem unlazyKernel_of_not {κ : Kernel X X} {δ : ℝ}
    (h : ¬ (0 < δ ∧ δ < 1 ∧ IsLazyChain κ δ)) :
    unlazyKernel κ δ = κ := by
  classical
  rw [unlazyKernel_def, ite_eq_right h]

/-- Diagonal `ℝ≥0∞` singleton evaluation of `unlazyKernel κ δ` when `0 < δ < 1` and
`IsLazyChain κ δ`. -/
theorem unlazyKernel_apply_singleton_self {κ : Kernel X X} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (x : X) :
    unlazyKernel κ δ x {x} = ENNReal.ofReal (((κ x).real {x} - δ) / (1 - δ)) := by
  rw [unlazyKernel_apply_of_isLazyChain hδ₀ hδ₁ hlazy x,
    Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single x]
  · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton x),
      mul_one, dirac_real_singleton_self, mul_one]
  · intro y hyx
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' y (measurableSet_singleton x),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyx), mul_zero]

/-- Off-diagonal `ℝ≥0∞` singleton evaluation of `unlazyKernel κ δ` when `0 < δ < 1`,
`IsLazyChain κ δ`, and `x ≠ y`. -/
theorem unlazyKernel_apply_singleton_of_ne {κ : Kernel X X} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) {x y : X} (hxy : x ≠ y) :
    unlazyKernel κ δ x {y} = ENNReal.ofReal ((κ x).real {y} / (1 - δ)) := by
  rw [unlazyKernel_apply_of_isLazyChain hδ₀ hδ₁ hlazy x,
    Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton y),
      mul_one, dirac_real_singleton_of_ne hxy, mul_zero, sub_zero]
  · intro z hzy
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' z (measurableSet_singleton y),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hzy), mul_zero]

/-- Diagonal real singleton evaluation of `unlazyKernel κ δ`:
`(unlazyKernel κ δ x).real {x} = ((κ x).real {x} - δ) / (1 - δ)`. -/
theorem unlazyKernel_real_singleton_self {κ : Kernel X X} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (x : X) :
    (unlazyKernel κ δ x).real {x} = ((κ x).real {x} - δ) / (1 - δ) := by
  rw [Measure.real_def, unlazyKernel_apply_singleton_self hδ₀ hδ₁ hlazy x,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (hlazy x)) (sub_nonneg.mpr hδ₁.le))]

/-- Off-diagonal real singleton evaluation of `unlazyKernel κ δ` for `x ≠ y`:
`(unlazyKernel κ δ x).real {y} = (κ x).real {y} / (1 - δ)`. -/
theorem unlazyKernel_real_singleton_of_ne {κ : Kernel X X} {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) {x y : X} (hxy : x ≠ y) :
    (unlazyKernel κ δ x).real {y} = (κ x).real {y} / (1 - δ) := by
  rw [Measure.real_def, unlazyKernel_apply_singleton_of_ne hδ₀ hδ₁ hlazy hxy,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg (sub_nonneg.mpr hδ₁.le))]

/-- Fundamental right-inverse identity: for any finite `δ`-lazy kernel `κ` (`0 < δ < 1`),
re-applying `lazyKernel δ` to `unlazyKernel κ δ` recovers `κ` (`δ I + (1 - δ) Q = P`). -/
theorem lazyKernel_unlazyKernel {κ : Kernel X X} [IsFiniteKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    (unlazyKernel κ δ).lazyKernel δ = κ := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  ext x : 1
  rw [Measure.ext_iff_singleton]
  intro y
  by_cases hxy : x = y
  · subst hxy
    rw [lazyKernel_apply_singleton_self, unlazyKernel_apply_singleton_self hδ₀ hδ₁ hlazy x,
      ← ENNReal.ofReal_mul h1δ.le, mul_div_cancel₀ _ h1δ.ne',
      ← ENNReal.ofReal_add hδ₀.le (sub_nonneg.mpr (hlazy x)), add_sub_cancel,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {x})]
  · rw [lazyKernel_apply_singleton_of_ne _ δ hxy,
      unlazyKernel_apply_singleton_of_ne hδ₀ hδ₁ hlazy hxy,
      ← ENNReal.ofReal_mul h1δ.le, mul_div_cancel₀ _ h1δ.ne',
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ x) {y})]

/-- Fundamental left-inverse identity: for any finite kernel `η` and `0 < δ < 1`, unlazying
`η.lazyKernel δ` recovers `η`. -/
theorem unlazyKernel_lazyKernel (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    unlazyKernel (η.lazyKernel δ) δ = η := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hlazy : IsLazyChain (η.lazyKernel δ) δ := isLazyChain_lazyKernel η hδ₀.le
  ext x : 1
  rw [Measure.ext_iff_singleton]
  intro y
  by_cases hxy : x = y
  · subst hxy
    rw [unlazyKernel_apply_singleton_self hδ₀ hδ₁ hlazy x,
      lazyKernel_real_singleton_self η hδ₀.le hδ₁.le x, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h1δ.ne', Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top (η x) {x})]
  · rw [unlazyKernel_apply_singleton_of_ne hδ₀ hδ₁ hlazy hxy,
      lazyKernel_real_singleton_of_ne η hδ₁.le hxy, mul_div_cancel_left₀ _ h1δ.ne',
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (η x) {y})]

/-- Unlazying the standard `(1 / 2)`-lazy kernel recovers the original kernel. -/
theorem unlazyKernel_stdLazyKernel (η : Kernel X X) [IsFiniteKernel η] :
    unlazyKernel η.stdLazyKernel (1 / 2) = η :=
  unlazyKernel_lazyKernel η (by norm_num) (by norm_num)

/-! ### 2. Markov property, irreducibility, and stationarity of the unlazied kernel -/

/-- Markov closure of `unlazyKernel κ δ`: if `κ` is a `δ`-lazy Markov kernel with `0 < δ < 1`,
then `unlazyKernel κ δ` is a Markov kernel. -/
theorem isMarkovKernel_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    IsMarkovKernel (unlazyKernel κ δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have huniv : ((unlazyKernel κ δ).lazyKernel δ x) Set.univ = 1 := by
    rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy, measure_univ]
  rw [lazyKernel_apply_set, Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one] at huniv
  have hone : (1 : ℝ≥0∞) = ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) * 1 := by
    rw [mul_one, ← ENNReal.ofReal_add hδ₀.le h1δ.le, add_sub_cancel, ENNReal.ofReal_one]
  have heq : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) * (unlazyKernel κ δ x) Set.univ =
      ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) * 1 := huniv.trans hone
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr h1δ).ne' ENNReal.ofReal_ne_top).mp
    ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp heq)

/-- Reachability equivalence for `unlazyKernel κ δ`: for `0 < δ < 1` and `IsLazyChain κ δ`,
state `x` reaches `y` under `unlazyKernel κ δ` if and only if `x` reaches `y` under `κ`. -/
theorem reaches_unlazyKernel_iff {κ : Kernel X X} [IsFiniteKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (x y : X) :
    (unlazyKernel κ δ).Reaches x y ↔ κ.Reaches x y := by
  rw [← reaches_lazyKernel_iff (unlazyKernel κ δ) hδ₁ x y,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Counting-measure irreducibility transfers from a `δ`-lazy finite kernel `κ` (`0 < δ < 1`) to
its unlazied kernel `unlazyKernel κ δ`. -/
theorem isIrreducible_unlazyKernel {κ : Kernel X X} [IsFiniteKernel κ]
    [IsIrreducible Measure.count κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    IsIrreducible Measure.count (unlazyKernel κ δ) := by
  rw [← isIrreducible_count_lazyKernel_iff (unlazyKernel κ δ) hδ₁,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]
  infer_instance

/-- Invariance equivalence for `unlazyKernel κ δ`: any `σ`-finite measure `π` (in particular any
probability or finite measure) is `(unlazyKernel κ δ)`-invariant if and only if it is
`κ`-invariant. -/
theorem invariant_unlazyKernel_iff {κ : Kernel X X} [IsFiniteKernel κ]
    {π : Measure X} [SigmaFinite π] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    (unlazyKernel κ δ).Invariant π ↔ κ.Invariant π := by
  rw [← invariant_lazyKernel_iff_of_sigmaFinite hδ₀.le hδ₁,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Reversibility equivalence for `unlazyKernel κ δ`: `unlazyKernel κ δ` is `π`-reversible if and
only if `κ` is `π`-reversible. -/
theorem isReversible_unlazyKernel_iff {κ : Kernel X X} [IsFiniteKernel κ]
    (π : Measure X) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    (unlazyKernel κ δ).IsReversible π ↔ κ.IsReversible π := by
  rw [← isReversible_lazyKernel_iff_of_countable (μ := π) hδ₁,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Real transition matrix decomposition of a `δ`-lazy kernel `κ` (`0 < δ < 1`):
`P = δ • 1 + (1 - δ) • Q` for `Q = (unlazyKernel κ δ).toMatrix.map NNReal.toReal`. -/
theorem toMatrix_map_toReal_eq_add_unlazyKernel [DecidableEq X] {κ : Kernel X X}
    [IsMarkovKernel κ] {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    κ.toMatrix.map NNReal.toReal =
      δ • (1 : Matrix X X ℝ) + (1 - δ) • ((unlazyKernel κ δ).toMatrix.map NNReal.toReal) := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have h := toMatrix_lazyKernel_map_toReal (unlazyKernel κ δ) hδ₀.le hδ₁.le
  rwa [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h

end UnlazyKernel

section StationaryDistAndMatrixLazy

variable {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Real transition matrix of any finite-state Markov kernel `κ` is row-stochastic. -/
theorem isStochasticMatrix_toMatrix (κ : Kernel X X) [IsMarkovKernel κ] :
    IsStochasticMatrix (κ.toMatrix.map NNReal.toReal) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.map_apply]
    exact NNReal.coe_nonneg _
  · have hfun : ∀ y : X, (κ.toMatrix.map NNReal.toReal) x y = (κ x).real {y} := fun y ↦ by
      rw [Matrix.map_apply, toMatrix_apply, Measure.real_def]; rfl
    simp_rw [hfun]
    rw [MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Row-stochasticity of the real transition matrix of `unlazyKernel κ δ` (`0 < δ < 1`). -/
theorem isStochasticMatrix_toMatrix_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    IsStochasticMatrix ((unlazyKernel κ δ).toMatrix.map NNReal.toReal) := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  exact isStochasticMatrix_toMatrix (unlazyKernel κ δ)

/-- Forward stationary-distribution invariance under `lazyKernel δ` (`0 ≤ δ < 1`). -/
theorem stationaryDist_lazyKernel [Nonempty X] (η : Kernel X X) [IsMarkovKernel η]
    [IsIrreducible Measure.count η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    @stationaryDist X _ _ _ _ (η.lazyKernel δ)
      (isMarkovKernel_lazyKernel hδ₀ hδ₁.le) (isIrreducible_count_lazyKernel η hδ₁) =
      stationaryDist η := by
  let _ := isMarkovKernel_lazyKernel (κ := η) hδ₀ hδ₁.le
  let _ := isIrreducible_count_lazyKernel η hδ₁
  exact (eq_stationaryDist_of_invariant ((invariant_stationaryDist η).lazyKernel hδ₀ hδ₁.le)).symm

/-- Stationary-distribution invariance under `unlazyKernel δ` (`0 < δ < 1`): the unique stationary
distribution of `unlazyKernel κ δ` coincides with `stationaryDist κ`. -/
theorem stationaryDist_unlazyKernel [Nonempty X] {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    @stationaryDist X _ _ _ _ (unlazyKernel κ δ)
      (isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy)
      (isIrreducible_unlazyKernel hδ₀ hδ₁ hlazy) =
      stationaryDist κ := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  let _ := isIrreducible_unlazyKernel hδ₀ hδ₁ hlazy
  exact (eq_stationaryDist_of_invariant
    ((invariant_unlazyKernel_iff hδ₀ hδ₁ hlazy).mpr (invariant_stationaryDist κ))).symm

end StationaryDistAndMatrixLazy

/-! ### 3. Directed step distance, diameter, return-path bound, and Lipschitz seminorm -/

section DirectedDistLazy

variable {X : Type*} [MeasurableSpace X]

/-- Forward invariance of directed step distances under `lazyKernel δ` for `δ < 1`. -/
theorem directedDist_lazyKernel (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ}
    (hδ₁ : δ < 1) (x y : X) :
    directedDist (η.lazyKernel δ) x y = directedDist η x y := by
  have h1δ_ne : ENNReal.ofReal (1 - δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ₁)).ne'
  let S₁ : Set ℕ := {k : ℕ | 0 < ((η.lazyKernel δ ^ k) x).real {y}}
  let S₂ : Set ℕ := {j : ℕ | 0 < ((η ^ j) x).real {y}}
  have hsub : S₂ ⊆ S₁ := fun j hj ↦ by
    rw [Set.mem_ofPred_eq, pow_real_singleton_pos_iff] at hj ⊢
    rw [lazyKernel_pow_apply_set]
    have hpos : 0 < ENNReal.ofReal (1 - δ) ^ j * (η ^ j) x {y} :=
      ENNReal.mul_pos (pow_ne_zero j h1δ_ne) hj.ne'
    have hterm : ENNReal.ofReal (1 - δ) ^ j * (η ^ j) x {y} =
        (j.choose j : ℝ≥0∞) * ENNReal.ofReal δ ^ (j - j) * ENNReal.ofReal (1 - δ) ^ j *
          (η ^ j) x {y} := by simp
    exact hpos.trans_le (hterm ▸ Finset.single_le_sum
      (f := fun i ↦ (j.choose i : ℝ≥0∞) * ENNReal.ofReal δ ^ (j - i) *
        ENNReal.ofReal (1 - δ) ^ i * (η ^ i) x {y})
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  have hdown : ∀ k ∈ S₁, ∃ j ≤ k, j ∈ S₂ := fun k hk ↦ by
    rw [Set.mem_ofPred_eq, pow_real_singleton_pos_iff, lazyKernel_pow_apply_set] at hk
    by_contra! hzero
    refine hk.ne' (Finset.sum_eq_zero fun j hj ↦ ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h0 : (η ^ j) x {y} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt fun hp ↦
      hzero j hjk ((pow_real_singleton_pos_iff η j x y).mpr hp))
    rw [h0, mul_zero]
  rw [directedDist_def, directedDist_def]
  change sInf S₁ = sInf S₂
  by_cases hne₂ : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := hne₂.mono hsub
    refine le_antisymm (Nat.sInf_le (hsub (Nat.sInf_mem hne₂))) ?_
    obtain ⟨j, hjk, hj₂⟩ := hdown (sInf S₁) (Nat.sInf_mem hne₁)
    exact (Nat.sInf_le hj₂).trans hjk
  · have hne₁ : ¬ S₁.Nonempty := fun ⟨k, hk⟩ ↦
      let ⟨j, _, hj⟩ := hdown k hk; hne₂ ⟨j, hj⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- Symmetry of one-step transition support is preserved and reflected by `lazyKernel δ`
(`δ < 1`). -/
theorem hasSymmSupport_lazyKernel_iff [MeasurableSingletonClass X] (η : Kernel X X)
    {δ : ℝ} (hδ₁ : δ < 1) :
    HasSymmSupport (η.lazyKernel δ) ↔ HasSymmSupport η := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hpos_iff : ∀ u v : X, u ≠ v →
      (0 < (η.lazyKernel δ u).real {v} ↔ 0 < (η u).real {v}) := fun u v huv ↦ by
    rw [lazyKernel_real_singleton_of_ne η hδ₁.le huv, mul_pos_iff_of_pos_left h1δ]
  simp only [hasSymmSupport_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; exact Iff.rfl
    · rw [← hpos_iff x y hxy, ← hpos_iff y x (Ne.symm hxy)]; exact h x y
  · by_cases hxy : x = y
    · subst hxy; exact Iff.rfl
    · rw [hpos_iff x y hxy, hpos_iff y x (Ne.symm hxy)]; exact h x y

end DirectedDistLazy

section DirectedDistUnlazy

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Invariance of directed step distances under `unlazyKernel δ`:
`directedDist (unlazyKernel κ δ) x y = directedDist κ x y` for every `x, y : X`. -/
theorem directedDist_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (x y : X) :
    directedDist (unlazyKernel κ δ) x y = directedDist κ x y := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  rw [← directedDist_lazyKernel (unlazyKernel κ δ) hδ₁ x y,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Equivalence of symmetric transition support between `unlazyKernel κ δ` and `κ`. -/
theorem hasSymmSupport_unlazyKernel_iff {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    HasSymmSupport (unlazyKernel κ δ) ↔ HasSymmSupport κ := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  rw [← hasSymmSupport_lazyKernel_iff (unlazyKernel κ δ) hδ₁,
    lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy]

end DirectedDistUnlazy

section DirectedDiamAndReturnLazy

variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Forward invariance of directed diameter under `lazyKernel δ` (`δ < 1`). -/
theorem directedDiam_lazyKernel (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ} (hδ₁ : δ < 1) :
    directedDiam (η.lazyKernel δ) = directedDiam η := by
  simp_rw [directedDiam_def, directedDist_lazyKernel η hδ₁]

/-- Forward invariance of the return-path asymmetry bound $k_{(\mathcal{X}, P)}$ under
`lazyKernel δ` (`δ < 1`). -/
theorem returnPathBound_lazyKernel (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ} (hδ₁ : δ < 1) :
    returnPathBound (η.lazyKernel δ) = returnPathBound η := by
  simp_rw [returnPathBound_def, directedDist_lazyKernel η hδ₁]

/-- Forward invariance of the directed graph Lipschitz seminorm under `lazyKernel δ` (`δ < 1`). -/
theorem graphLipNorm_lazyKernel (η : Kernel X X) [IsFiniteKernel η] {δ : ℝ} (hδ₁ : δ < 1)
    (f : X → ℝ) :
    graphLipNorm (η.lazyKernel δ) f = graphLipNorm η f := by
  simp_rw [graphLipNorm_def, directedDist_lazyKernel η hδ₁]

end DirectedDiamAndReturnLazy

section DirectedDiamAndReturnUnlazy

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Invariance of directed diameter under `unlazyKernel δ`:
`directedDiam (unlazyKernel κ δ) = directedDiam κ`. -/
theorem directedDiam_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    directedDiam (unlazyKernel κ δ) = directedDiam κ := by
  simp_rw [directedDiam_def, directedDist_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Invariance of the return-path asymmetry bound under `unlazyKernel δ`:
$k_{(\mathcal{X}, Q)} = k_{(\mathcal{X}, P)}$. -/
theorem returnPathBound_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    returnPathBound (unlazyKernel κ δ) = returnPathBound κ := by
  simp_rw [returnPathBound_def, directedDist_unlazyKernel hδ₀ hδ₁ hlazy]

/-- Invariance of the directed graph Lipschitz seminorm under `unlazyKernel δ`. -/
theorem graphLipNorm_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) (f : X → ℝ) :
    graphLipNorm (unlazyKernel κ δ) f = graphLipNorm κ f := by
  simp_rw [graphLipNorm_def, directedDist_unlazyKernel hδ₀ hδ₁ hlazy]

end DirectedDiamAndReturnUnlazy

/-! ### 4. Inverse minimum off-diagonal entry $\Delta(Q) = (1 - \delta)\,\Delta(P) \le \Delta(P)$ -/

section InvMinOffDiagLazy

variable {X : Type*} [Fintype X] [Nontrivial X] [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Forward scaling of `invMinOffDiag` under `lazyKernel δ` on a nontrivial finite irreducible
Markov chain: $\Delta(\delta I + (1 - \delta) \eta) = \Delta(\eta) / (1 - \delta)$ for
`0 ≤ δ < 1`. -/
theorem invMinOffDiag_lazyKernel (η : Kernel X X) [IsMarkovKernel η]
    [IsIrreducible Measure.count η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    invMinOffDiag (η.lazyKernel δ) = invMinOffDiag η / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have h1δ_le : 1 - δ ≤ 1 := by linarith
  refine le_antisymm ?_ ?_
  · have hC : 1 ≤ invMinOffDiag η / (1 - δ) :=
      (one_le_div h1δ).mpr (h1δ_le.trans (one_le_invMinOffDiag η))
    refine invMinOffDiag_le_of_forall hC fun x y hxy hpos ↦ ?_
    rw [lazyKernel_real_singleton_of_ne η hδ₁.le hxy] at hpos ⊢
    have hpos_η : 0 < (η x).real {y} := (mul_pos_iff_of_pos_left h1δ).mp hpos
    rw [mul_inv, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (inv_le_invMinOffDiag hxy hpos_η) h1δ.le
  · rw [div_le_iff₀ h1δ, mul_comm]
    obtain ⟨x₀, y₀, hxy₀, _⟩ := exists_directedDist_eq_returnPathBound η
    obtain ⟨hne₀, hpos₀⟩ := (directedDist_eq_one_iff η x₀ y₀).mp hxy₀
    have hle_one : (η x₀).real {y₀} ≤ 1 :=
      (measureReal_mono (Set.subset_univ {y₀})).trans_eq probReal_univ
    have hpos_lazy : 0 < (η.lazyKernel δ x₀).real {y₀} := by
      rw [lazyKernel_real_singleton_of_ne η hδ₁.le hne₀]
      exact mul_pos h1δ hpos₀
    have hle_lazy : (η.lazyKernel δ x₀).real {y₀} ≤ 1 - δ := by
      rw [lazyKernel_real_singleton_of_ne η hδ₁.le hne₀]
      nlinarith
    have hC : 1 ≤ (1 - δ) * invMinOffDiag (η.lazyKernel δ) := by
      have hinv := inv_le_invMinOffDiag hne₀ hpos_lazy
      have h1 : (1 - δ)⁻¹ ≤ ((η.lazyKernel δ x₀).real {y₀})⁻¹ :=
        (inv_le_inv₀ h1δ hpos_lazy).mpr hle_lazy
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hinv) h1δ.le
      rwa [mul_inv_cancel₀ h1δ.ne'] at hmul
    refine invMinOffDiag_le_of_forall hC fun x y hxy hpos ↦ ?_
    have hpos_l : 0 < (η.lazyKernel δ x).real {y} := by
      rw [lazyKernel_real_singleton_of_ne η hδ₁.le hxy]
      exact mul_pos h1δ hpos
    have hinv := inv_le_invMinOffDiag hxy hpos_l
    rw [lazyKernel_real_singleton_of_ne η hδ₁.le hxy, mul_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv h1δ.le
    rwa [← mul_assoc, mul_inv_cancel₀ h1δ.ne', one_mul] at hmul

/-- Logarithmic upper bound for `invMinOffDiag` of a `δ`-lazy kernel (`0 ≤ δ < 1`):
$1 + \log \Delta(\eta_{\mathrm{lazy}, \delta}) \le
(1 + \log(1 / (1 - \delta)))\,(1 + \log \Delta(\eta))$. -/
theorem one_add_log_invMinOffDiag_lazyKernel_le (η : Kernel X X) [IsMarkovKernel η]
    [IsIrreducible Measure.count η] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    1 + Real.log (invMinOffDiag (η.lazyKernel δ)) ≤
      (1 + Real.log (1 / (1 - δ))) * (1 + Real.log (invMinOffDiag η)) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hΔ : 1 ≤ invMinOffDiag η := one_le_invMinOffDiag η
  have hlogΔ : 0 ≤ Real.log (invMinOffDiag η) := Real.log_nonneg hΔ
  have hdiv_ge : 1 ≤ 1 / (1 - δ) := (one_le_div h1δ).mpr (by linarith)
  have hlog_div : 0 ≤ Real.log (1 / (1 - δ)) := Real.log_nonneg hdiv_ge
  rw [invMinOffDiag_lazyKernel η hδ₀ hδ₁,
    show invMinOffDiag η / (1 - δ) = (1 / (1 - δ)) * invMinOffDiag η by ring,
    Real.log_mul (by positivity) (by linarith)]
  nlinarith [mul_nonneg hlog_div hlogΔ]

/-- Scaling of `invMinOffDiag` under `unlazyKernel δ` (`0 < δ < 1`):
$\Delta(Q) = (1 - \delta)\,\Delta(P)$. -/
theorem invMinOffDiag_unlazyKernel {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    invMinOffDiag (unlazyKernel κ δ) = (1 - δ) * invMinOffDiag κ := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  let _ := isIrreducible_unlazyKernel hδ₀ hδ₁ hlazy
  have h := invMinOffDiag_lazyKernel (unlazyKernel κ δ) hδ₀.le hδ₁
  rw [lazyKernel_unlazyKernel hδ₀ hδ₁ hlazy] at h
  rw [h, mul_div_cancel₀ _ (sub_pos.mpr hδ₁).ne']

/-- Contraction bound $\Delta(Q) \le \Delta(P)$ for the unlazied kernel `Q = unlazyKernel κ δ`. -/
theorem invMinOffDiag_unlazyKernel_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    invMinOffDiag (unlazyKernel κ δ) ≤ invMinOffDiag κ := by
  rw [invMinOffDiag_unlazyKernel hδ₀ hδ₁ hlazy]
  nlinarith [one_le_invMinOffDiag κ]

/-- Logarithmic contraction bound $1 + \log \Delta(Q) \le 1 + \log \Delta(P)$ for the unlazied
kernel `Q = unlazyKernel κ δ`. -/
theorem one_add_log_invMinOffDiag_unlazyKernel_le {κ : Kernel X X} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hlazy : IsLazyChain κ δ) :
    1 + Real.log (invMinOffDiag (unlazyKernel κ δ)) ≤ 1 + Real.log (invMinOffDiag κ) := by
  let _ := isMarkovKernel_unlazyKernel hδ₀ hδ₁ hlazy
  have hQ_pos : 0 < invMinOffDiag (unlazyKernel κ δ) :=
    lt_of_lt_of_le zero_lt_one (one_le_invMinOffDiag (unlazyKernel κ δ))
  exact add_le_add_right
    (Real.log_le_log hQ_pos (invMinOffDiag_unlazyKernel_le hδ₀ hδ₁ hlazy)) 1

end InvMinOffDiagLazy

end Papers.arxiv_2609_28518

end
