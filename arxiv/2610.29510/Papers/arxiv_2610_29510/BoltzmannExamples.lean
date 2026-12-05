module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2610_29510.AsymptoticEfficiency
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.RatioMatchingExamples
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.Gradient

/-!
# Pseudolikelihood Efficiency for Boltzmann Machines via the Flip Operator

Formalizes the pseudolikelihood generator `pseudoLikFlipH` for the coordinate-flip operator on
`{±1}^p` and its asymptotic efficiency application to `p`-spin Boltzmann machines (`p ≤ 3`) from
Section 5.2 and Appendix C.2 of Nagai and Yano (2026), "A unified approach for estimation of
unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.pseudoLikFlipH`,
  `Papers.arxiv_2610_29510.pseudoLikFlipH_isNegDef`,
  `Papers.arxiv_2610_29510.pseudoLikFlipH_concaveOn`,
  `Papers.arxiv_2610_29510.pseudoLikFlip_steinOp_eq`: pseudolikelihood generator for the
  coordinate-flip operator on `{±1}^p` and its explicit Stein operator.
- `Papers.arxiv_2610_29510.BoltzmannIndex`, `Papers.arxiv_2610_29510.boltzmannDim`,
  `Papers.arxiv_2610_29510.boltzmannDim_eq`, `Papers.arxiv_2610_29510.boltzmannEnergy`,
  `Papers.arxiv_2610_29510.boltzmannDensity`,
  `Papers.arxiv_2610_29510.boltzmann_isParametricDensityModel`: the `p`-spin Boltzmann machine
  model with parameter dimension `d = (p^2 + p) / 2`.
- `Papers.arxiv_2610_29510.boltzmann_fisherScore_eq`,
  `Papers.arxiv_2610_29510.boltzmann_fisherInfo_posDef`,
  `Papers.arxiv_2610_29510.boltzmann_fisherInfo_isUnit`: Fisher score and positive-definite
  Fisher information matrix of the Boltzmann machine.
- `Papers.arxiv_2610_29510.boltzmann_steinScore_exists`,
  `Papers.arxiv_2610_29510.boltzmann_asymptoticEfficiency`,
  `Papers.arxiv_2610_29510.boltzmann_tendstoInDistribution`: Stein score span, asymptotic
  variance equality `AVar[θ̂] = AVar[θ̂_MLE]`, and asymptotic normality for `p ≤ 3`.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 5.2 and Appendix C.2: `pseudoLikFlipH`, `boltzmannDensity`,
    `boltzmann_steinScore_exists`, `boltzmann_asymptoticEfficiency`, and
    `boltzmann_tendstoInDistribution`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_29510

section Helpers

private lemma integrable_count_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Integrable f Measure.count :=
  Integrable.of_finite

private lemma integral_count_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂Measure.count = ∑ x : α, f x := by
  rw [integral_fintype (integrable_count_finite f)]; simp

private lemma memLp_of_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure α) [IsFiniteMeasure μ] (f : α → E) :
    MemLp f 2 μ := by
  have := Fintype.ofFinite α
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x : α, ‖f x‖)
    (Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun z _ ↦ norm_nonneg (f z)) (Finset.mem_univ x))

private lemma ae_eq_count_iff {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} : (f =ᵐ[Measure.count] g) ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  by_contra hne
  have h1 : Measure.count ({x} : Set α) ≤ Measure.count {y | f y ≠ g y} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp h, Measure.count_singleton] at h1; exact absurd h1 (by simp)

private lemma piLp_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Helpers

section BoltzmannMachine

private lemma hasDerivAt_pseudoLikCoord {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ((1 + s) * Real.log (1 + s) - s * Real.log s) / 2)
      (Real.log ((1 + t) / t) / 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
      ((0 + 1) * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * (0 + 1))) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).fun_mul
      ((Real.hasDerivAt_log (by positivity : (1 + t) ≠ 0)).comp t
        ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)))
  have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht.ne')
  refine ((h1.fun_sub h2).div_const 2).congr_deriv ?_
  rw [Real.log_div (by positivity) ht.ne']; field_simp [ht.ne']; ring

private lemma hasDerivAt_pseudoLikCoord_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / s) / 2) (-1 / (2 * t * (1 + t))) t := by
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s⁻¹ + 1)) (-(t ^ 2)⁻¹ / (t⁻¹ + 1)) t :=
    ((hasDerivAt_inv ht.ne').add_const 1).log (by positivity)
  have hev : (fun s : ℝ ↦ Real.log ((1 + s) / s) / 2) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Real.log (s⁻¹ + 1) / 2 :=
    eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by
      have hs0 : s ≠ 0 := hs.ne'
      field_simp [hs0]
  refine (hlog.div_const 2).congr_of_eventuallyEq hev |>.congr_deriv ?_; field_simp [ht.ne']

/-- Pseudolikelihood generator on `{±1}^p`
(Proposition `\ref{prp:AsymptoticEfficiencyExampleRatioMatching}`). -/
def pseudoLikFlipH {p : ℕ} (x : Fin p → Bool) (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sumCoordH (fun s : ℝ ↦ ((1 + s) * Real.log (1 + s) - s * Real.log s) / 2) x y

theorem pseudoLikFlipH_def {p : ℕ} (x : Fin p → Bool) (y : EuclideanSpace ℝ (Fin p)) :
    pseudoLikFlipH x y =
      ∑ j : Fin p, ((1 + y j) * Real.log (1 + y j) - y j * Real.log (y j)) / 2 := rfl

theorem pseudoLikFlipH_isNegDef (p : ℕ) :
    IsNegDef (pseudoLikFlipH (p := p)) (posOrthant p) :=
  isNegDef_of_sumCoord pseudoLikFlipH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_pseudoLikCoord) (fun _ ↦ hasDerivAt_pseudoLikCoord_deriv)
    fun s hs ↦ by
      rw [show (-1 : ℝ) / (2 * s * (1 + s)) = -(1 / (2 * s * (1 + s))) by ring, neg_lt_zero]
      positivity

theorem pseudoLikFlipH_concaveOn {p : ℕ} (x : Fin p → Bool) :
    ConcaveOn ℝ (posOrthant p) (pseudoLikFlipH x) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ ((1 + s) * Real.log (1 + s) - s * Real.log s) / 2)
      (Set.Ioi 0) :=
    (((continuousOn_const.add continuousOn_id).mul (Real.continuousOn_log.comp
      (continuousOn_const.add continuousOn_id)
      fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ (add_pos one_pos hs.out).ne')).sub
      (continuousOn_id.mul (Real.continuousOn_log.mono
        fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ hs.out.ne'))).div_const 2
  exact concaveOn_of_sumCoord pseudoLikFlipH (fun _ _ _ ↦ rfl) hcont
    (fun _ ↦ hasDerivAt_pseudoLikCoord) (fun _ ↦ hasDerivAt_pseudoLikCoord_deriv)
    (fun s hs ↦ by
      rw [show (-1 : ℝ) / (2 * s * (1 + s)) = -(1 / (2 * s * (1 + s))) by ring, neg_nonpos]
      positivity) x

private lemma differentiableAt_pseudoLikFlipH {p : ℕ} (x : Fin p → Bool)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p) :
    DifferentiableAt ℝ (pseudoLikFlipH x) y :=
  differentiableAt_of_sumCoord pseudoLikFlipH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_pseudoLikCoord) x hy

private lemma differentiableAt_yGrad_pseudoLikFlipH {p : ℕ} (x : Fin p → Bool)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p) :
    DifferentiableAt ℝ (yGrad (pseudoLikFlipH (p := p)) x) y := by
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun w ↦
    ∑ j : Fin p, (Real.log ((1 + w j) / w j) / 2) • EuclideanSpace.single j (1 : ℝ)
  have hev : yGrad (pseudoLikFlipH (p := p)) x =ᶠ[𝓝 y] G := by
    filter_upwards [(isOpen_posOrthant p).mem_nhds hy] with w hw
    ext j; rw [yGrad_of_sumCoord pseudoLikFlipH (fun _ _ _ ↦ rfl)
      (fun _ ↦ hasDerivAt_pseudoLikCoord) x hw]; simp [G, piLp_sum_apply, EuclideanSpace.single]
  have hG : DifferentiableAt ℝ G y := DifferentiableAt.fun_sum fun j _ ↦
    ((hasDerivAt_pseudoLikCoord_deriv (hy j)).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).differentiableAt.smul_const _
  exact hG.congr_of_eventuallyEq hev

/-- Explicit Stein operator formula for `pseudoLikFlipH` on `{±1}^p`. -/
theorem pseudoLikFlip_steinOp_eq {p d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hq : ∀ z, 0 < q θ z)
    (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    steinOp flipL flipLStar pseudoLikFlipH q θ f x =
      ∑ j : Fin p, ratioMatchingW (q θ) j x * (f (flipCoord j x) - f x) := by
  rw [flip_steinOp_eq_of_sumCoord pseudoLikFlipH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_pseudoLikCoord) (fun _ ↦ hasDerivAt_pseudoLikCoord_deriv) hq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ratioMatchingW_def]
  set a := q θ x; set b := q θ (flipCoord j x)
  have ha : a ≠ 0 := (hq x).ne'; have hb : b ≠ 0 := (hq (flipCoord j x)).ne'
  have hab : a + b ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
  rw [show 1 + a / b = (a + b) / b by field_simp; ring,
    show 1 + b / a = (a + b) / a by field_simp]
  field_simp; ring

private lemma flip_steinOp_sum {p d : ℕ} {ι : Type*} (s : Finset ι)
    (q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (f : ι → (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    steinOp flipL flipLStar pseudoLikFlipH q θ (fun z ↦ ∑ i ∈ s, f i z) x =
      ∑ i ∈ s, steinOp flipL flipLStar pseudoLikFlipH q θ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using steinOp_const (flip_isLinearOp p) (flipLStar_isLinearOp p) trivial 0 x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [steinOp_add (flip_isLinearOp p) (flipLStar_isLinearOp p)
      trivial trivial trivial trivial x, ih]

/-- Parameter index type for the `p`-spin Boltzmann machine. -/
abbrev BoltzmannIndex (p : ℕ) : Type := Fin p ⊕ {jk : Fin p × Fin p // jk.1 < jk.2}

/-- Parameter dimension `d = (p^2 + p) / 2` of the `p`-spin Boltzmann machine. -/
def boltzmannDim (p : ℕ) : ℕ := Fintype.card (BoltzmannIndex p)

private lemma card_lt_pairs (p : ℕ) :
    2 * Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2} + p = p * p := by
  induction p with
  | zero => simp
  | succ n ih =>
    let e : {jk : Fin (n + 1) × Fin (n + 1) // jk.1 < jk.2} ≃
        Fin n ⊕ {jk : Fin n × Fin n // jk.1 < jk.2} :=
      { toFun := fun ⟨⟨j, k⟩, hjk⟩ ↦
          if hj0 : (j : ℕ) = 0 then Sum.inl ⟨k.1 - 1, by omega⟩
          else Sum.inr ⟨⟨⟨j.1 - 1, by omega⟩, ⟨k.1 - 1, by omega⟩⟩, by
            change j.1 - 1 < k.1 - 1; change j.1 < k.1 at hjk; omega⟩
        invFun := Sum.elim (fun k ↦ ⟨⟨0, k.succ⟩, Fin.succ_pos k⟩)
          (fun ⟨⟨j', k'⟩, hjk⟩ ↦ ⟨⟨j'.succ, k'.succ⟩, Fin.succ_lt_succ_iff.mpr hjk⟩)
        left_inv := fun ⟨⟨j, k⟩, hjk⟩ ↦ by
          dsimp only; split_ifs with hj0
          · simp only [Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
              Fin.val_succ]
            change j.1 < k.1 at hjk; omega
          · simp only [Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ]
            change j.1 < k.1 at hjk; omega
        right_inv := Sum.rec (fun k ↦ by simp)
          (fun ⟨⟨j', k'⟩, hjk⟩ ↦ by
            dsimp only; split_ifs with hj0
            · exact absurd hj0 (Nat.succ_ne_zero j')
            · simp) }
    have hcard := Fintype.card_congr e; rw [Fintype.card_sum, Fintype.card_fin] at hcard
    have hmul : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    omega

theorem boltzmannDim_eq (p : ℕ) : boltzmannDim p = (p ^ 2 + p) / 2 := by
  rw [boltzmannDim, Fintype.card_sum, Fintype.card_fin]
  have h := card_lt_pairs p
  have h2 : 2 * (p + Fintype.card {jk : Fin p × Fin p // jk.1 < jk.2}) = p ^ 2 + p := by
    ring_nf at h ⊢; omega
  omega

/-- Canonical equivalence between `BoltzmannIndex p` and `Fin (boltzmannDim p)`. -/
def boltzmannEquiv (p : ℕ) : BoltzmannIndex p ≃ Fin (boltzmannDim p) :=
  Fintype.equivFin (BoltzmannIndex p)

/-- Sufficient statistics `x_j` and `x_j x_k` (`j < k`) of the Boltzmann machine. -/
def boltzmannBasis {p : ℕ} (α : BoltzmannIndex p) (x : Fin p → Bool) : ℝ :=
  Sum.elim (fun j ↦ spinVal (x j)) (fun jk ↦ spinVal (x jk.1.1) * spinVal (x jk.1.2)) α

@[simp] theorem boltzmannBasis_inl {p : ℕ} (j : Fin p) (x : Fin p → Bool) :
    boltzmannBasis (Sum.inl j) x = spinVal (x j) := rfl

@[simp] theorem boltzmannBasis_inr {p : ℕ} (jk : {jk : Fin p × Fin p // jk.1 < jk.2})
    (x : Fin p → Bool) :
    boltzmannBasis (Sum.inr jk) x = spinVal (x jk.1.1) * spinVal (x jk.1.2) := rfl

/-- Energy function `∑_{j=1}^p x_j η_j + ∑_{j<k} x_j x_k η_{jk}` of the Boltzmann machine. -/
def boltzmannEnergy {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (x : Fin p → Bool) : ℝ :=
  ∑ α : BoltzmannIndex p, θ (boltzmannEquiv p α) * boltzmannBasis α x

/-- Unnormalized density `exp(boltzmannEnergy θ x)` of the Boltzmann machine. -/
def boltzmannUnnorm {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (x : Fin p → Bool) : ℝ :=
  Real.exp (boltzmannEnergy θ x)

/-- Partition function `Z(θ) = ∑_{x ∈ {±1}^p} boltzmannUnnorm θ x`. -/
def boltzmannPartition {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) : ℝ :=
  ∑ x : Fin p → Bool, boltzmannUnnorm θ x

/-- Normalized Boltzmann machine probability mass function `p_θ(x) = exp(E_θ(x)) / Z(θ)`. -/
def boltzmannDensity {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (x : Fin p → Bool) : ℝ :=
  boltzmannUnnorm θ x / boltzmannPartition θ

theorem boltzmannDensity_def {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (x : Fin p → Bool) :
    boltzmannDensity θ x = boltzmannUnnorm θ x / boltzmannPartition θ := rfl

theorem boltzmannPartition_pos {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    0 < boltzmannPartition θ :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem boltzmannDensity_pos {p : ℕ} (θ : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (x : Fin p → Bool) : 0 < boltzmannDensity θ x :=
  div_pos (Real.exp_pos _) (boltzmannPartition_pos θ)

private def quadDiff {p : ℕ} (g : (Fin p → Bool) → ℝ) (j k : Fin p) : ℝ :=
  let x₀ : Fin p → Bool := fun _ ↦ false
  g (flipCoord k (flipCoord j x₀)) - g (flipCoord j x₀) - g (flipCoord k x₀) + g x₀

private lemma quadDiff_linear {p : ℕ} {j k : Fin p} (hjk : j ≠ k) (a : Fin p) :
    quadDiff (fun z : Fin p → Bool ↦ spinVal (z a)) j k = 0 := by
  simp only [quadDiff, flipCoord_def]
  by_cases haj : a = j <;> by_cases hak : a = k <;> simp [haj, hak, hjk, hjk.symm]

private lemma quadDiff_quad {p : ℕ} {j k : Fin p} (hjk : j < k)
    {a b : Fin p} (hab : a < b) :
    quadDiff (fun z : Fin p → Bool ↦ spinVal (z a) * spinVal (z b)) j k =
      if (a, b) = (j, k) then 4 else 0 := by
  simp only [quadDiff, flipCoord_def]
  have h2 : j ≠ k := hjk.ne
  by_cases haj : a = j <;> by_cases hak : a = k <;>
    by_cases hbj : b = j <;> by_cases hbk : b = k <;>
    simp [haj, hak, hbj, hbk, h2, h2.symm] <;> try omega
  norm_num

private lemma boltzmannEnergy_eq_const_imp_zero {p : ℕ}
    {δ : EuclideanSpace ℝ (Fin (boltzmannDim p))} {c : ℝ}
    (hconst : ∀ x : Fin p → Bool, boltzmannEnergy δ x = c) : δ = 0 := by
  let x₀ : Fin p → Bool := fun _ ↦ false
  have hquad : ∀ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
      δ (boltzmannEquiv p (Sum.inr jk)) = 0 := fun ⟨⟨j, k⟩, hjk⟩ ↦ by
    have hdiff : quadDiff (boltzmannEnergy δ) j k = 0 := by simp only [quadDiff, hconst]; ring
    have h1 : (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) *
          spinVal (flipCoord k (flipCoord j x₀) a)) -
        (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (flipCoord j x₀ a)) -
        (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (flipCoord k x₀ a)) +
        (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (x₀ a)) = 0 := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun a _ ↦ by
        have hq := quadDiff_linear hjk.ne a; dsimp only [quadDiff] at hq
        linear_combination δ (boltzmannEquiv p (Sum.inl a)) * hq
    have h2 : (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
          δ (boltzmannEquiv p (Sum.inr ab)) *
            (spinVal (flipCoord k (flipCoord j x₀) ab.1.1) *
             spinVal (flipCoord k (flipCoord j x₀) ab.1.2))) -
        (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
          δ (boltzmannEquiv p (Sum.inr ab)) *
            (spinVal (flipCoord j x₀ ab.1.1) * spinVal (flipCoord j x₀ ab.1.2))) -
        (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
          δ (boltzmannEquiv p (Sum.inr ab)) *
            (spinVal (flipCoord k x₀ ab.1.1) * spinVal (flipCoord k x₀ ab.1.2))) +
        (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
          δ (boltzmannEquiv p (Sum.inr ab)) * (spinVal (x₀ ab.1.1) * spinVal (x₀ ab.1.2))) =
        4 * δ (boltzmannEquiv p (Sum.inr ⟨⟨j, k⟩, hjk⟩)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single ⟨⟨j, k⟩, hjk⟩]
      · have hq : quadDiff (fun z ↦ spinVal (z j) * spinVal (z k)) j k = 4 := by
          simpa using quadDiff_quad hjk hjk
        dsimp only [quadDiff] at hq
        linear_combination δ (boltzmannEquiv p (Sum.inr ⟨⟨j, k⟩, hjk⟩)) * hq
      · intro ⟨⟨a, b⟩, hab⟩ _ hne
        have hp : (a, b) ≠ (j, k) := fun h ↦ hne (Subtype.ext h)
        have hq : quadDiff (fun z ↦ spinVal (z a) * spinVal (z b)) j k = 0 := by
          simpa [hp] using quadDiff_quad hjk hab
        dsimp only [quadDiff] at hq
        linear_combination δ (boltzmannEquiv p (Sum.inr ⟨⟨a, b⟩, hab⟩)) * hq
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hsplit : (∑ α : BoltzmannIndex p, δ (boltzmannEquiv p α) *
          boltzmannBasis α (flipCoord k (flipCoord j x₀))) -
        (∑ α : BoltzmannIndex p, δ (boltzmannEquiv p α) * boltzmannBasis α (flipCoord j x₀)) -
        (∑ α : BoltzmannIndex p, δ (boltzmannEquiv p α) * boltzmannBasis α (flipCoord k x₀)) +
        (∑ α : BoltzmannIndex p, δ (boltzmannEquiv p α) * boltzmannBasis α x₀) =
        ((∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) *
            spinVal (flipCoord k (flipCoord j x₀) a)) -
          (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (flipCoord j x₀ a)) -
          (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (flipCoord k x₀ a)) +
          (∑ a : Fin p, δ (boltzmannEquiv p (Sum.inl a)) * spinVal (x₀ a))) +
        ((∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
            δ (boltzmannEquiv p (Sum.inr ab)) *
              (spinVal (flipCoord k (flipCoord j x₀) ab.1.1) *
               spinVal (flipCoord k (flipCoord j x₀) ab.1.2))) -
          (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
            δ (boltzmannEquiv p (Sum.inr ab)) *
              (spinVal (flipCoord j x₀ ab.1.1) * spinVal (flipCoord j x₀ ab.1.2))) -
          (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
            δ (boltzmannEquiv p (Sum.inr ab)) *
              (spinVal (flipCoord k x₀ ab.1.1) * spinVal (flipCoord k x₀ ab.1.2))) +
          (∑ ab : {jk : Fin p × Fin p // jk.1 < jk.2},
            δ (boltzmannEquiv p (Sum.inr ab)) *
              (spinVal (x₀ ab.1.1) * spinVal (x₀ ab.1.2)))) := by
      simp only [Fintype.sum_sum_type, boltzmannBasis_inl, boltzmannBasis_inr]; ring
    dsimp only [quadDiff, boltzmannEnergy] at hdiff
    have h4 : 4 * δ (boltzmannEquiv p (Sum.inr ⟨⟨j, k⟩, hjk⟩)) = 0 := by
      calc 4 * δ (boltzmannEquiv p (Sum.inr ⟨⟨j, k⟩, hjk⟩))
          = _ := h2.symm
        _ = 0 + _ := (zero_add _).symm
        _ = _ := by rw [← h1]
        _ = _ := hsplit.symm
        _ = 0 := hdiff
    linarith
  have hlin : ∀ j : Fin p, δ (boltzmannEquiv p (Sum.inl j)) = 0 := fun j ↦ by
    have hdiff : boltzmannEnergy δ (flipCoord j x₀) - boltzmannEnergy δ x₀ = 0 := by
      rw [hconst, hconst, sub_self]
    have hsum : boltzmannEnergy δ (flipCoord j x₀) - boltzmannEnergy δ x₀ =
        2 * δ (boltzmannEquiv p (Sum.inl j)) := by
      simp only [boltzmannEnergy, Fintype.sum_sum_type, hquad, zero_mul, Finset.sum_const_zero,
        add_zero, boltzmannBasis_inl, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j]
      · simp [x₀]; ring
      · intro a _ haj; simp [x₀, flipCoord_apply_ne haj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    linarith
  ext i; obtain ⟨α, rfl⟩ := (boltzmannEquiv p).surjective i
  rcases α with j | jk <;> [exact hlin j; exact hquad jk]

/-- The Boltzmann machine family is a valid parametric density model on `({±1}^p, Measure.count)`.
-/
theorem boltzmann_isParametricDensityModel (p : ℕ) :
    IsParametricDensityModel Measure.count Set.univ (boltzmannDensity (p := p)) := by
  refine ⟨fun θ _ ↦ Measurable.of_discrete, fun θ _ x ↦ boltzmannDensity_pos θ x,
    fun θ _ ↦ ?_, fun θ₁ _ θ₂ _ ↦ ⟨fun hae ↦ ?_, fun h ↦ by subst h; rfl⟩⟩
  · rw [integral_count_eq_sum]; simp_rw [boltzmannDensity_def, ← Finset.sum_div]
    exact div_self (boltzmannPartition_pos θ).ne'
  · rw [ae_eq_count_iff] at hae
    have hexp : ∀ x : Fin p → Bool,
        Real.exp (boltzmannEnergy (θ₁ - θ₂) x) =
          boltzmannPartition θ₁ / boltzmannPartition θ₂ := fun x ↦ by
      have hx := congrFun hae x
      simp only [boltzmannDensity_def, boltzmannUnnorm] at hx
      have hsub : boltzmannEnergy (θ₁ - θ₂) x = boltzmannEnergy θ₁ x - boltzmannEnergy θ₂ x := by
        simp only [boltzmannEnergy, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, Real.exp_sub]
      have hZ1 := (boltzmannPartition_pos θ₁).ne'; have hZ2 := (boltzmannPartition_pos θ₂).ne'
      have he2 := (Real.exp_pos (boltzmannEnergy θ₂ x)).ne'
      rw [div_eq_div_iff hZ1 hZ2] at hx; rw [div_eq_div_iff he2 hZ2]; linarith
    exact sub_eq_zero.mp (boltzmannEnergy_eq_const_imp_zero (c := Real.log
      (boltzmannPartition θ₁ / boltzmannPartition θ₂)) fun x ↦ by rw [← hexp x, Real.log_exp])

private lemma hasFDerivAt_boltzmannEnergy {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (x : Fin p → Bool) :
    HasFDerivAt (fun ϑ ↦ boltzmannEnergy ϑ x)
      (∑ α : BoltzmannIndex p,
        boltzmannBasis α x • EuclideanSpace.proj (𝕜 := ℝ) (boltzmannEquiv p α)) θ := by
  convert HasFDerivAt.sum (u := Finset.univ) fun α _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (boltzmannEquiv p α)).hasFDerivAt.const_mul
      (boltzmannBasis α x))
  simp [boltzmannEnergy, mul_comm]

private lemma partialDeriv_boltzmannEnergy {p : ℕ} (a : Fin (boltzmannDim p))
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (x : Fin p → Bool) :
    partialDeriv a (fun ϑ ↦ boltzmannEnergy ϑ x) θ =
      boltzmannBasis ((boltzmannEquiv p).symm a) x := by
  rw [partialDeriv_def, (hasFDerivAt_boltzmannEnergy θ x).fderiv, sum_apply]
  simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((boltzmannEquiv p).symm a)]
  · simp [EuclideanSpace.single]
  · intro α _ hne
    have hne' : boltzmannEquiv p α ≠ a := fun h ↦ hne (by subst h; simp)
    simp [EuclideanSpace.single, hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma differentiableAt_boltzmannPartition {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    DifferentiableAt ℝ (boltzmannPartition (p := p)) θ :=
  DifferentiableAt.fun_sum fun x _ ↦ (hasFDerivAt_boltzmannEnergy θ x).differentiableAt.exp

private lemma partialDeriv_boltzmannPartition {p : ℕ} (a : Fin (boltzmannDim p))
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    partialDeriv a (boltzmannPartition (p := p)) θ =
      ∑ x : Fin p → Bool, boltzmannUnnorm θ x * boltzmannBasis ((boltzmannEquiv p).symm a) x := by
  have hfd := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin p → Bool))) fun x _ ↦
    (hasFDerivAt_boltzmannEnergy θ x).differentiableAt.exp.hasFDerivAt
  have hsum : (∑ x : Fin p → Bool, fun ϑ ↦ Real.exp (boltzmannEnergy ϑ x)) =
      boltzmannPartition := by ext ϑ; simp [boltzmannPartition, boltzmannUnnorm]
  rw [hsum] at hfd
  rw [partialDeriv_def, hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(hasFDerivAt_boltzmannEnergy θ x).exp.fderiv, smul_apply, smul_eq_mul, sum_apply]
  simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ((boltzmannEquiv p).symm a)]
  · simp [boltzmannUnnorm, EuclideanSpace.single, mul_comm]
  · intro α _ hne
    have hne' : boltzmannEquiv p α ≠ a := fun h ↦ hne (by subst h; simp)
    simp [EuclideanSpace.single, hne']
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem differentiableAt_boltzmannDensity {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (x : Fin p → Bool) :
    DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ x) θ :=
  (hasFDerivAt_boltzmannEnergy θ x).differentiableAt.exp.fun_mul
    ((differentiableAt_boltzmannPartition θ).inv (boltzmannPartition_pos θ).ne')

/-- Closed-form Fisher score of the Boltzmann machine:
`∂_{θ_a} log p_θ(x) = φ_a(x) - E_θ[φ_a(X)]`. -/
theorem boltzmann_fisherScore_eq {p : ℕ} (a : Fin (boltzmannDim p))
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (x : Fin p → Bool) :
    partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θ =
      boltzmannBasis ((boltzmannEquiv p).symm a) x -
        densityExpect Measure.count (boltzmannDensity θ)
          (boltzmannBasis ((boltzmannEquiv p).symm a)) := by
  have heq : (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) =
      fun ϑ ↦ boltzmannEnergy ϑ x - Real.log (boltzmannPartition ϑ) := funext fun ϑ ↦ by
    rw [boltzmannDensity_def, boltzmannUnnorm, Real.log_div (Real.exp_pos _).ne'
      (boltzmannPartition_pos ϑ).ne', Real.log_exp]
  have h1 : DifferentiableAt ℝ (fun ϑ ↦ boltzmannEnergy ϑ x) θ :=
    (hasFDerivAt_boltzmannEnergy θ x).differentiableAt
  have hfdLog0 := (Real.hasDerivAt_log (boltzmannPartition_pos θ).ne').hasFDerivAt.comp θ
    (differentiableAt_boltzmannPartition θ).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fun ϑ ↦ Real.log (boltzmannPartition ϑ)) θ :=
    hfdLog0.differentiableAt
  rw [heq, partialDeriv_sub h1 h2, partialDeriv_boltzmannEnergy, partialDeriv_def]
  have hfdLog : fderiv ℝ (fun ϑ ↦ Real.log (boltzmannPartition ϑ)) θ =
      (boltzmannPartition θ)⁻¹ • fderiv ℝ boltzmannPartition θ := by
    ext v
    have hcv := congrArg (fun L : EuclideanSpace ℝ (Fin (boltzmannDim p)) →L[ℝ] ℝ ↦ L v)
      hfdLog0.fderiv
    change (fderiv ℝ (fun ϑ ↦ Real.log (boltzmannPartition ϑ)) θ) v = _ at hcv
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm] using hcv
  rw [hfdLog, smul_apply, smul_eq_mul, ← partialDeriv_def, partialDeriv_boltzmannPartition,
    densityExpect_def, integral_count_eq_sum]
  simp_rw [boltzmannDensity_def, div_mul_eq_mul_div, ← Finset.sum_div]; ring

private lemma boltzmann_linear_combination_zero {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) (v : Fin (boltzmannDim p) → ℝ)
    (hv : ∀ x : Fin p → Bool, ∑ a : Fin (boltzmannDim p),
      v a * partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar = 0) :
    v = 0 := by
  let δ : EuclideanSpace ℝ (Fin (boltzmannDim p)) := (WithLp.equiv 2 _).symm v
  let c : ℝ := ∑ a : Fin (boltzmannDim p),
    v a * densityExpect Measure.count (boltzmannDensity θStar)
      (boltzmannBasis ((boltzmannEquiv p).symm a))
  have hconst : ∀ x : Fin p → Bool, boltzmannEnergy δ x = c := fun x ↦ by
    have h0 := hv x
    simp_rw [boltzmann_fisherScore_eq, mul_sub, Finset.sum_sub_distrib] at h0
    have he : boltzmannEnergy δ x = ∑ a : Fin (boltzmannDim p),
        v a * boltzmannBasis ((boltzmannEquiv p).symm a) x := by
      simp only [boltzmannEnergy, δ]
      exact Fintype.sum_bijective (boltzmannEquiv p) (boltzmannEquiv p).bijective _ _ fun α ↦ by
        simp
    linarith
  have hδ0 := boltzmannEnergy_eq_const_imp_zero hconst
  ext a; exact congrArg (fun u : EuclideanSpace ℝ (Fin (boltzmannDim p)) ↦ u a) hδ0

theorem boltzmann_fisherInfo_posDef {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    (fisherInfoMatrix Measure.count (boltzmannDensity (p := p)) θStar).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext i j; simp [fisherInfoMatrix_apply, mul_comm]
  · let f : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ := fun a x ↦
      partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar
    have hquad : star v ⬝ᵥ
        (fisherInfoMatrix Measure.count (boltzmannDensity (p := p)) θStar *ᵥ v) =
        ∑ x : Fin p → Bool, boltzmannDensity θStar x *
          (∑ a : Fin (boltzmannDim p), v a * f a x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, fisherInfoMatrix_apply,
        densityExpect_def, integral_count_eq_sum]
      calc ∑ a, v a * ∑ b, (∑ x, boltzmannDensity θStar x * (f a x * f b x)) * v b
          = ∑ a, ∑ b, ∑ x, boltzmannDensity θStar x * ((v a * f a x) * (v b * f b x)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ a, ∑ x, ∑ b, boltzmannDensity θStar x * ((v a * f a x) * (v b * f b x)) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ x, ∑ a, ∑ b, boltzmannDensity θStar x * ((v a * f a x) * (v b * f b x)) :=
            Finset.sum_comm
        _ = ∑ x, boltzmannDensity θStar x * (∑ a, v a * f a x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hquad]
    have hnonneg : 0 ≤ ∑ x : Fin p → Bool, boltzmannDensity θStar x *
        (∑ a : Fin (boltzmannDim p), v a * f a x) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (boltzmannDensity_pos θStar x).le (sq_nonneg _)
    refine lt_of_le_of_ne hnonneg (fun hzero ↦ hv ?_)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      mul_nonneg (boltzmannDensity_pos θStar x).le (sq_nonneg _))).mp hzero.symm
    exact boltzmann_linear_combination_zero θStar v fun x ↦
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left
        (boltzmannDensity_pos θStar x).ne')

theorem boltzmann_fisherInfo_isUnit {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    IsUnit (fisherInfoMatrix Measure.count (boltzmannDensity (p := p)) θStar) :=
  (boltzmann_fisherInfo_posDef θStar).isUnit

private lemma inv_one_add_exp_two_mul_spin (b : Bool) (u : ℝ) :
    1 / (1 + Real.exp (2 * spinVal b * u)) =
      (1 - spinVal b * ((Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u)))) / 2 := by
  have hpos : Real.exp u + Real.exp (-u) ≠ 0 := (add_pos (Real.exp_pos u) (Real.exp_pos (-u))).ne'
  have ep1 : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have ep2 : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
  cases b
  · rw [spinVal_false, show 2 * (-1 : ℝ) * u = -u - u by ring, Real.exp_sub]; field_simp; ring
  · rw [spinVal_true, show 2 * (1 : ℝ) * u = u - (-u) by ring, Real.exp_sub]; field_simp; ring

private def twoSpinSpan (p : ℕ) : Submodule ℝ ((Fin p → Bool) → ℝ) :=
  Submodule.span ℝ (({fun _ ↦ (1 : ℝ)} ∪ {f | ∃ j : Fin p, f = fun x ↦ spinVal (x j)}) ∪
    {f | ∃ j k : Fin p, f = fun x ↦ spinVal (x j) * spinVal (x k)})

private lemma const_mem_twoSpinSpan (p : ℕ) (c : ℝ) :
    (fun _ : Fin p → Bool ↦ c) ∈ twoSpinSpan p := by
  have h1 : (fun _ : Fin p → Bool ↦ (1 : ℝ)) ∈ twoSpinSpan p :=
    Submodule.subset_span (Or.inl (Or.inl rfl))
  have heq : (fun _ : Fin p → Bool ↦ c) = c • (fun _ ↦ (1 : ℝ)) := by ext; simp
  rw [heq]; exact (twoSpinSpan p).smul_mem c h1

private lemma spin_mem_twoSpinSpan {p : ℕ} (j : Fin p) :
    (fun x : Fin p → Bool ↦ spinVal (x j)) ∈ twoSpinSpan p :=
  Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))

private lemma spin_mul_mem_twoSpinSpan {p : ℕ} (j k : Fin p) :
    (fun x : Fin p → Bool ↦ spinVal (x j) * spinVal (x k)) ∈ twoSpinSpan p :=
  Submodule.subset_span (Or.inr ⟨j, k, rfl⟩)

private lemma exists_affine_of_card_le_one {p : ℕ} (u : Finset (Fin p)) (hu : u.card ≤ 1)
    (F : (Fin p → Bool) → ℝ) (hdep : ∀ x y, (∀ k ∈ u, x k = y k) → F x = F y) :
    (∃ a₀ : ℝ, F = fun _ ↦ a₀) ∨
    (∃ (k : Fin p) (a₀ a₁ : ℝ), F = fun x ↦ a₀ + a₁ * spinVal (x k)) := by
  let x₀ : Fin p → Bool := fun _ ↦ false
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0
    exact Or.inl ⟨F x₀, funext fun x ↦ hdep x x₀ fun k hk ↦ absurd hk (Finset.notMem_empty k)⟩
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h1
    let a₀ := (F (Function.update x₀ k true) + F (Function.update x₀ k false)) / 2
    let a₁ := (F (Function.update x₀ k true) - F (Function.update x₀ k false)) / 2
    refine Or.inr ⟨k, a₀, a₁, funext fun x ↦ ?_⟩
    cases hxk : x k
    · rw [hdep x (Function.update x₀ k false) (fun m hm ↦ by
        obtain rfl := Finset.mem_singleton.mp hm; simp [hxk])]; simp [a₀, a₁]; ring
    · rw [hdep x (Function.update x₀ k true) (fun m hm ↦ by
        obtain rfl := Finset.mem_singleton.mp hm; simp [hxk])]; simp [a₀, a₁]; ring

private lemma mem_twoSpinSpan_of_card_le_one {p : ℕ} (u : Finset (Fin p)) (hu : u.card ≤ 1)
    (F : (Fin p → Bool) → ℝ) (hdep : ∀ x y, (∀ k ∈ u, x k = y k) → F x = F y) :
    F ∈ twoSpinSpan p := by
  rcases exists_affine_of_card_le_one u hu F hdep with ⟨a₀, rfl⟩ | ⟨k, a₀, a₁, rfl⟩
  · exact const_mem_twoSpinSpan p a₀
  · exact (twoSpinSpan p).add_mem (const_mem_twoSpinSpan p a₀)
      ((twoSpinSpan p).smul_mem a₁ (spin_mem_twoSpinSpan k))

private lemma mem_twoSpinSpan_and_mul_of_card_le_two {p : ℕ} (s : Finset (Fin p))
    (hs : s.card ≤ 2) {m : Fin p} (hm : m ∈ s) (G : (Fin p → Bool) → ℝ)
    (hdep : ∀ x y : Fin p → Bool, (∀ k ∈ s, x k = y k) → G x = G y) :
    G ∈ twoSpinSpan p ∧ (fun x : Fin p → Bool ↦ spinVal (x m) * G x) ∈ twoSpinSpan p := by
  have hu : (s.erase m).card ≤ 1 := by rw [Finset.card_erase_of_mem hm]; omega
  let G₀ : (Fin p → Bool) → ℝ := fun x ↦
    (G (Function.update x m true) + G (Function.update x m false)) / 2
  let G₁ : (Fin p → Bool) → ℝ := fun x ↦
    (G (Function.update x m true) - G (Function.update x m false)) / 2
  have hdep' : ∀ (b : Bool) (x y : Fin p → Bool), (∀ k ∈ s.erase m, x k = y k) →
      G (Function.update x m b) = G (Function.update y m b) := fun b x y hxy ↦
    hdep _ _ fun k hk ↦ by
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm, hxy k (Finset.mem_erase.mpr ⟨hkm, hk⟩)]
  have h0 := exists_affine_of_card_le_one (s.erase m) hu G₀ fun x y hxy ↦ by
    simp only [G₀, hdep' true x y hxy, hdep' false x y hxy]
  have h1 := exists_affine_of_card_le_one (s.erase m) hu G₁ fun x y hxy ↦ by
    simp only [G₁, hdep' true x y hxy, hdep' false x y hxy]
  have hG : G = fun x ↦ G₀ x + spinVal (x m) * G₁ x := funext fun x ↦ by
    cases hxm : x m
    · have hu0 : Function.update x m false = x := Function.update_eq_self_iff.mpr hxm.symm
      simp only [G₀, G₁, hu0, spinVal_false]; ring
    · have hu1 : Function.update x m true = x := Function.update_eq_self_iff.mpr hxm.symm
      simp only [G₀, G₁, hu1, spinVal_true]; ring
  have hmG : (fun x ↦ spinVal (x m) * G x) = fun x ↦ G₁ x + spinVal (x m) * G₀ x :=
    funext fun x ↦ by
      cases hxm : x m
      · have hu0 : Function.update x m false = x := Function.update_eq_self_iff.mpr hxm.symm
        simp only [G₀, G₁, hu0, spinVal_false]; ring
      · have hu1 : Function.update x m true = x := Function.update_eq_self_iff.mpr hxm.symm
        simp only [G₀, G₁, hu1, spinVal_true]; ring
  have hcomb : ∀ F₀ F₁ : (Fin p → Bool) → ℝ,
      ((∃ a₀ : ℝ, F₀ = fun _ ↦ a₀) ∨
        (∃ (k : Fin p) (a₀ a₁ : ℝ), F₀ = fun x ↦ a₀ + a₁ * spinVal (x k))) →
      ((∃ b₀ : ℝ, F₁ = fun _ ↦ b₀) ∨
        (∃ (l : Fin p) (b₀ b₁ : ℝ), F₁ = fun x ↦ b₀ + b₁ * spinVal (x l))) →
      (fun x ↦ F₀ x + spinVal (x m) * F₁ x) ∈ twoSpinSpan p := by
    intro F₀ F₁ hF₀ hF₁
    have hmem₀ : F₀ ∈ twoSpinSpan p := by
      rcases hF₀ with ⟨a₀, rfl⟩ | ⟨k, a₀, a₁, rfl⟩
      · exact const_mem_twoSpinSpan p a₀
      · exact (twoSpinSpan p).add_mem (const_mem_twoSpinSpan p a₀)
          ((twoSpinSpan p).smul_mem a₁ (spin_mem_twoSpinSpan k))
    have hmem₁ : (fun x ↦ spinVal (x m) * F₁ x) ∈ twoSpinSpan p := by
      rcases hF₁ with ⟨b₀, rfl⟩ | ⟨l, b₀, b₁, rfl⟩
      · rw [show (fun x : Fin p → Bool ↦ spinVal (x m) * b₀) = fun x ↦ b₀ * spinVal (x m) by
          ext; ring]
        exact (twoSpinSpan p).smul_mem b₀ (spin_mem_twoSpinSpan m)
      · rw [show (fun x : Fin p → Bool ↦ spinVal (x m) * (b₀ + b₁ * spinVal (x l))) =
          fun x ↦ b₀ * spinVal (x m) + b₁ * (spinVal (x m) * spinVal (x l)) by ext; ring]
        exact (twoSpinSpan p).add_mem ((twoSpinSpan p).smul_mem b₀ (spin_mem_twoSpinSpan m))
          ((twoSpinSpan p).smul_mem b₁ (spin_mul_mem_twoSpinSpan m l))
    exact (twoSpinSpan p).add_mem hmem₀ hmem₁
  exact ⟨hG ▸ hcomb G₀ G₁ h0 h1, hmG ▸ hcomb G₁ G₀ h1 h0⟩

private lemma boltzmann_energy_diff {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (j : Fin p) (x : Fin p → Bool) :
    let H := θ (boltzmannEquiv p (Sum.inl j)) +
      ∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
        if jk.1.1 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.2)
        else if jk.1.2 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.1) else 0
    boltzmannEnergy θ x - boltzmannEnergy θ (flipCoord j x) = 2 * spinVal (x j) * H := by
  intro H
  simp only [boltzmannEnergy, Fintype.sum_sum_type, boltzmannBasis_inl, boltzmannBasis_inr]
  have hlin : (∑ a : Fin p, θ (boltzmannEquiv p (Sum.inl a)) * spinVal (x a)) -
      (∑ a : Fin p, θ (boltzmannEquiv p (Sum.inl a)) * spinVal (flipCoord j x a)) =
      2 * spinVal (x j) * θ (boltzmannEquiv p (Sum.inl j)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp; ring
    · intro a _ haj; simp [flipCoord_apply_ne haj]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hquad : (∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
        θ (boltzmannEquiv p (Sum.inr jk)) * (spinVal (x jk.1.1) * spinVal (x jk.1.2))) -
      (∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
        θ (boltzmannEquiv p (Sum.inr jk)) *
          (spinVal (flipCoord j x jk.1.1) * spinVal (flipCoord j x jk.1.2))) =
      2 * spinVal (x j) * ∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
        if jk.1.1 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.2)
        else if jk.1.2 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.1)
        else 0 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    by_cases haj : a = j
    · subst haj; simp [flipCoord_apply_ne hab.ne']; ring
    · by_cases hbj : b = j
      · subst hbj; simp [haj, flipCoord_apply_ne hab.ne]; ring
      · simp [haj, hbj, flipCoord_apply_ne haj, flipCoord_apply_ne hbj]
  linarith

private lemma boltzmann_span_invariant {p : ℕ} (hp3 : p ≤ 3)
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    ∀ f ∈ twoSpinSpan p,
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ f ∈ twoSpinSpan p := by
  let H : Fin p → (Fin p → Bool) → ℝ := fun j x ↦ θ (boltzmannEquiv p (Sum.inl j)) +
    ∑ jk : {jk : Fin p × Fin p // jk.1 < jk.2},
      if jk.1.1 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.2)
      else if jk.1.2 = j then θ (boltzmannEquiv p (Sum.inr jk)) * spinVal (x jk.1.1) else 0
  let G : Fin p → (Fin p → Bool) → ℝ := fun j x ↦
    (Real.exp (H j x) - Real.exp (-H j x)) / (Real.exp (H j x) + Real.exp (-H j x))
  have hG_dep : ∀ j : Fin p, ∀ x y : Fin p → Bool,
      (∀ k ∈ Finset.univ.erase j, x k = y k) → G j x = G j y := fun j x y hxy ↦ by
    have hH : H j x = H j y := by
      simp only [H]; congr 1
      refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
      split_ifs with haj hbj
      · subst haj; rw [hxy b (Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ b⟩)]
      · subst hbj; rw [hxy a (Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ a⟩)]
      · rfl
    simp only [G, hH]
  have hw_eq : ∀ j : Fin p, ∀ x : Fin p → Bool,
      ratioMatchingW (boltzmannDensity θ) j x = (1 - spinVal (x j) * G j x) / 2 := fun j x ↦ by
    rw [ratioMatchingW_def, boltzmannDensity_def, boltzmannDensity_def, boltzmannUnnorm,
      boltzmannUnnorm]
    have hZ := (boltzmannPartition_pos θ).ne'
    have hexp_pos := (Real.exp_pos (boltzmannEnergy θ (flipCoord j x))).ne'
    have hed : Real.exp (boltzmannEnergy θ x - boltzmannEnergy θ (flipCoord j x)) =
        Real.exp (2 * spinVal (x j) * H j x) := congrArg Real.exp (boltzmann_energy_diff θ j x)
    rw [Real.exp_sub] at hed
    have h1 : (Real.exp (boltzmannEnergy θ (flipCoord j x)) / boltzmannPartition θ) /
        (Real.exp (boltzmannEnergy θ x) / boltzmannPartition θ +
         Real.exp (boltzmannEnergy θ (flipCoord j x)) / boltzmannPartition θ) =
        1 / (1 + Real.exp (boltzmannEnergy θ x) /
          Real.exp (boltzmannEnergy θ (flipCoord j x))) := by field_simp; ring
    rw [h1, hed, inv_one_add_exp_two_mul_spin]
  have hcard : ∀ j : Fin p, (Finset.univ.erase j).card ≤ 2 := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
  intro f hf
  refine Submodule.span_induction (fun g hg ↦ ?_) ?_ (fun g₁ g₂ _ _ hg₁ hg₂ ↦ ?_)
    (fun c g _ hg ↦ ?_) hf
  · rcases hg with (h1 | ⟨j, rfl⟩) | ⟨a, b, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h1
      have h0 : steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
          (fun _ ↦ 1) = 0 := by
        ext x; rw [pseudoLikFlip_steinOp_eq (boltzmannDensity_pos θ)]; simp
      rw [h0]; exact (twoSpinSpan p).zero_mem
    · have hA : steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
          (fun x ↦ spinVal (x j)) = fun x ↦ -spinVal (x j) + G j x := by
        ext x; rw [pseudoLikFlip_steinOp_eq (boltzmannDensity_pos θ), Finset.sum_eq_single j]
        · rw [hw_eq j x]; simp only [flipCoord_apply_self, spinVal_not]
          calc ((1 - spinVal (x j) * G j x) / 2) * (-spinVal (x j) - spinVal (x j))
              = -spinVal (x j) + G j x * (spinVal (x j) * spinVal (x j)) := by ring
            _ = -spinVal (x j) + G j x := by rw [spinVal_mul_self, mul_one]
        · intro k _ hkj; simp [flipCoord_apply_ne hkj.symm]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      rw [hA]
      have hGmem : G j ∈ twoSpinSpan p := by
        by_cases hne : ∃ k : Fin p, k ≠ j
        · obtain ⟨k, hkj⟩ := hne
          exact (mem_twoSpinSpan_and_mul_of_card_le_two (Finset.univ.erase j) (hcard j)
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (G j) (hG_dep j)).1
        · push Not at hne
          have hemp : Finset.univ.erase j = ∅ := by
            ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
              iff_false, not_not]; exact hne k
          exact mem_twoSpinSpan_of_card_le_one (Finset.univ.erase j)
            (by rw [hemp, Finset.card_empty]; omega) (G j) (hG_dep j)
      exact (twoSpinSpan p).add_mem ((twoSpinSpan p).neg_mem (spin_mem_twoSpinSpan j)) hGmem
    · by_cases hab : a = b
      · subst hab
        have h1 : (fun x : Fin p → Bool ↦ spinVal (x a) * spinVal (x a)) = fun _ ↦ 1 :=
          funext fun x ↦ spinVal_mul_self (x a)
        have h0 : steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
            (fun _ ↦ 1) = 0 := by
          ext x; rw [pseudoLikFlip_steinOp_eq (boltzmannDensity_pos θ)]; simp
        rw [h1, h0]; exact (twoSpinSpan p).zero_mem
      · have hA : steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
            (fun x ↦ spinVal (x a) * spinVal (x b)) =
            fun x ↦ (-(spinVal (x a) * spinVal (x b)) + spinVal (x b) * G a x) +
              (-(spinVal (x a) * spinVal (x b)) + spinVal (x a) * G b x) := by
          ext x; rw [pseudoLikFlip_steinOp_eq (boltzmannDensity_pos θ)]
          have hsum2 : (∑ j : Fin p, ratioMatchingW (boltzmannDensity θ) j x *
                (spinVal (flipCoord j x a) * spinVal (flipCoord j x b) -
                 spinVal (x a) * spinVal (x b))) =
              ratioMatchingW (boltzmannDensity θ) a x *
                (spinVal (flipCoord a x a) * spinVal (flipCoord a x b) -
                 spinVal (x a) * spinVal (x b)) +
              ratioMatchingW (boltzmannDensity θ) b x *
                (spinVal (flipCoord b x a) * spinVal (flipCoord b x b) -
                 spinVal (x a) * spinVal (x b)) := by
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
              ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hzero : (∑ j ∈ (Finset.univ.erase a).erase b,
                ratioMatchingW (boltzmannDensity θ) j x *
                  (spinVal (flipCoord j x a) * spinVal (flipCoord j x b) -
                   spinVal (x a) * spinVal (x b))) = 0 := Finset.sum_eq_zero fun j hj ↦ by
              have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
              have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              simp [flipCoord_apply_ne hja.symm, flipCoord_apply_ne hjb.symm]
            rw [hzero, zero_add]; ring
          rw [hsum2, hw_eq a x, hw_eq b x, flipCoord_apply_self, flipCoord_apply_ne (Ne.symm hab),
            flipCoord_apply_ne hab, flipCoord_apply_self, spinVal_not, spinVal_not]
          have hsqa : spinVal (x a) * spinVal (x a) = 1 := spinVal_mul_self (x a)
          have hsqb : spinVal (x b) * spinVal (x b) = 1 := spinVal_mul_self (x b)
          linear_combination spinVal (x b) * G a x * hsqa + spinVal (x a) * G b x * hsqb
        rw [hA]
        exact (twoSpinSpan p).add_mem
          ((twoSpinSpan p).add_mem ((twoSpinSpan p).neg_mem (spin_mul_mem_twoSpinSpan a b))
            (mem_twoSpinSpan_and_mul_of_card_le_two (Finset.univ.erase a) (hcard a)
              (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) (G a) (hG_dep a)).2)
          ((twoSpinSpan p).add_mem ((twoSpinSpan p).neg_mem (spin_mul_mem_twoSpinSpan a b))
            (mem_twoSpinSpan_and_mul_of_card_le_two (Finset.univ.erase b) (hcard b)
              (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) (G b) (hG_dep b)).2)
  · have h0 : (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
        (fun _ ↦ 0) x) = 0 :=
      funext fun x ↦ steinOp_const (flip_isLinearOp p) (flipLStar_isLinearOp p) trivial 0 x
    change (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
      (fun _ ↦ 0) x) ∈ twoSpinSpan p
    rw [h0]; exact (twoSpinSpan p).zero_mem
  · have hadd : (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
        (fun z ↦ g₁ z + g₂ z) x) =
        fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ g₁ x +
          steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ g₂ x :=
      funext fun x ↦ steinOp_add (flip_isLinearOp p) (flipLStar_isLinearOp p)
        trivial trivial trivial trivial x
    change (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
      (fun z ↦ g₁ z + g₂ z) x) ∈ twoSpinSpan p
    rw [hadd]; exact (twoSpinSpan p).add_mem hg₁ hg₂
  · have hsmul : (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
        (fun z ↦ c * g z) x) =
        fun x ↦ c * steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ g x :=
      funext fun x ↦ steinOp_smul (flip_isLinearOp p) (flipLStar_isLinearOp p) c trivial trivial x
    change (fun x ↦ steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θ
      (fun z ↦ c * g z) x) ∈ twoSpinSpan p
    rw [hsmul]; exact (twoSpinSpan p).smul_mem c hg

private lemma boltzmann_fisherScore_mean_zero {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) (a : Fin (boltzmannDim p)) :
    densityExpect Measure.count (boltzmannDensity θStar)
      (fun x ↦ partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar) = 0 := by
  simp_rw [boltzmann_fisherScore_eq]
  rw [densityExpect_sub Measure.count (integrable_count_finite _) (integrable_count_finite _)]
  have h1 : densityExpect Measure.count (boltzmannDensity θStar)
      (fun _ ↦ densityExpect Measure.count (boltzmannDensity θStar)
        (boltzmannBasis ((boltzmannEquiv p).symm a))) =
      densityExpect Measure.count (boltzmannDensity θStar)
        (boltzmannBasis ((boltzmannEquiv p).symm a)) := by
    rw [densityExpect_def, integral_mul_const,
      (boltzmann_isParametricDensityModel p).integral_eq_one (Set.mem_univ _), one_mul]
  rw [h1, sub_self]

private lemma mem_fisherSpan_of_mem_twoSpinSpan {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) {g : (Fin p → Bool) → ℝ}
    (hg : g ∈ twoSpinSpan p)
    (hmean : densityExpect Measure.count (boltzmannDensity θStar) g = 0) :
    g ∈ Submodule.span ℝ (Set.range fun a : Fin (boltzmannDim p) ↦
      fun x : Fin p → Bool ↦ partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar) := by
  let fScore : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ := fun a x ↦
    partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar
  let V₀ := Submodule.span ℝ (Set.range fScore)
  have hmem_decomp : ∀ u ∈ twoSpinSpan p, ∃ c : ℝ, ∃ v ∈ V₀, u = (fun _ ↦ c) + v := by
    intro u hu
    refine Submodule.span_induction (fun w hw ↦ ?_) ⟨0, 0, V₀.zero_mem, by ext; simp⟩
      (fun u₁ u₂ _ _ ⟨c₁, v₁, hv₁, h₁⟩ ⟨c₂, v₂, hv₂, h₂⟩ ↦
        ⟨c₁ + c₂, v₁ + v₂, V₀.add_mem hv₁ hv₂, by subst h₁ h₂; ext; simp; ring⟩)
      (fun r u₁ _ ⟨c₁, v₁, hv₁, h₁⟩ ↦
        ⟨r * c₁, r • v₁, V₀.smul_mem r hv₁, by subst h₁; ext; simp; ring⟩) hu
    have hbasis_mem : ∀ α : BoltzmannIndex p,
        ∃ c : ℝ, ∃ v ∈ V₀, boltzmannBasis α = (fun _ ↦ c) + v := fun α ↦ by
      let a := boltzmannEquiv p α
      refine ⟨densityExpect Measure.count (boltzmannDensity θStar) (boltzmannBasis α),
        fScore a, Submodule.subset_span ⟨a, rfl⟩, funext fun x ↦ ?_⟩
      simp only [Pi.add_apply, fScore, boltzmann_fisherScore_eq, a, Equiv.symm_apply_apply]; ring
    rcases hw with (h1 | ⟨j, rfl⟩) | ⟨j, k, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp h1; exact ⟨1, 0, V₀.zero_mem, by ext; simp⟩
    · exact hbasis_mem (Sum.inl j)
    · by_cases hjk : j = k
      · subst hjk; exact ⟨1, 0, V₀.zero_mem, funext fun x ↦ by simp [spinVal_mul_self]⟩
      · rcases lt_trichotomy j k with hlt | heq | hgt
        · exact hbasis_mem (Sum.inr ⟨⟨j, k⟩, hlt⟩)
        · exact absurd heq hjk
        · obtain ⟨c, v, hv, h⟩ := hbasis_mem (Sum.inr ⟨⟨k, j⟩, hgt⟩)
          exact ⟨c, v, hv, funext fun x ↦ by
            simpa [boltzmannBasis_inr, mul_comm] using congrFun h x⟩
  obtain ⟨c, v, hv, rfl⟩ := hmem_decomp g hg
  have hv_mean : densityExpect Measure.count (boltzmannDensity θStar) v = 0 := by
    refine Submodule.span_induction (fun w ⟨a, ha⟩ ↦ ha ▸ boltzmann_fisherScore_mean_zero θStar a)
      (by simp [densityExpect_def]) (fun v₁ v₂ _ _ h₁ h₂ ↦ ?_) (fun r v₁ _ h₁ ↦ ?_) hv
    · change densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ v₁ x + v₂ x) = 0
      rw [densityExpect_add Measure.count (integrable_count_finite _)
        (integrable_count_finite _), h₁, h₂, add_zero]
    · change densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ r * v₁ x) = 0
      rw [densityExpect_const_mul, h₁, mul_zero]
  have hc0 : c = 0 := by
    have hadd : densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ c + v x) =
        c + densityExpect Measure.count (boltzmannDensity θStar) v := by
      rw [densityExpect_add Measure.count (integrable_count_finite _)
        (integrable_count_finite _), densityExpect_def, integral_mul_const,
        (boltzmann_isParametricDensityModel p).integral_eq_one (Set.mem_univ _), one_mul]
    have hmean' : densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ c + v x) = 0 :=
      hmean
    linarith
  subst hc0; rw [show (fun _ : Fin p → Bool ↦ (0 : ℝ)) + v = v by ext x; simp]; exact hv

private lemma boltzmann_domSteinOp (p : ℕ)
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (f : (Fin p → Bool) → ℝ) :
    f ∈ domSteinOp Measure.count (boltzmannDensity (p := p)) Set.univ flipL Set.univ
      flipLStar pseudoLikFlipH θ := by
  have hp := boltzmann_isParametricDensityModel p
  have hprob := isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp (Set.mem_univ θ)
  exact ⟨memLp_of_finite _ f, trivial, trivial, memLp_of_finite _ _, memLp_of_finite _ _,
    integrable_count_finite _⟩

private lemma boltzmann_huY (p : ℕ) :
    ∀ ϑ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (boltzmannDim p)))), ∀ z : Fin p → Bool,
      (boltzmannDensity ϑ z)⁻¹ • flipL (boltzmannDensity ϑ) z ∈ posOrthant p :=
  fun ϑ _ z j ↦ mul_pos (inv_pos.mpr (boltzmannDensity_pos ϑ z))
    (boltzmannDensity_pos ϑ (flipCoord j z))

private lemma boltzmann_hKernel (p : ℕ) :
    HasSteinFormKernel Measure.count Set.univ (boltzmannDensity (p := p))
      Set.univ flipL Set.univ flipLStar pseudoLikFlipH :=
  hasSteinFormKernel_of_hasDKernel (boltzmann_isParametricDensityModel p) (boltzmann_huY p)
    (pseudoLikFlipH_isNegDef p) (hasDKernel_flip fun θ _ x ↦ boltzmannDensity_pos θ x)

private lemma boltzmann_ae_congr_flipL (p : ℕ) :
    IsAEEqCongr Measure.count Set.univ (flipL (p := p)) := fun _ _ h ↦ by
  rw [ae_eq_count_iff] at h ⊢; rw [h]

private lemma boltzmann_ae_congr_flipLStar (p : ℕ) :
    IsAEEqCongr Measure.count Set.univ (flipLStar (p := p)) := fun _ _ h ↦ by
  rw [ae_eq_count_iff] at h ⊢; rw [h]

private lemma boltzmann_aestronglyMeasurable_flipL (p : ℕ) :
    ∀ q ∈ (Set.univ : Set ((Fin p → Bool) → ℝ)),
      AEStronglyMeasurable (flipL q) Measure.count :=
  fun _ _ ↦ Measurable.of_discrete.aestronglyMeasurable

private lemma boltzmann_aestronglyMeasurable_yHess {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    AEStronglyMeasurable
      (fun z ↦ yHess pseudoLikFlipH z ((boltzmannDensity θ z)⁻¹ • flipL (boltzmannDensity θ) z))
      Measure.count :=
  Measurable.of_discrete.aestronglyMeasurable

private lemma boltzmann_differentiableAt_yGrad {p : ℕ}
    (θ : EuclideanSpace ℝ (Fin (boltzmannDim p))) (z : Fin p → Bool) :
    DifferentiableAt ℝ (yGrad (pseudoLikFlipH (p := p)) z)
      ((boltzmannDensity θ z)⁻¹ • flipL (boltzmannDensity θ) z) :=
  differentiableAt_yGrad_pseudoLikFlipH z (boltzmann_huY p θ (Set.mem_univ θ) z)

private lemma boltzmann_fisherDom (p : ℕ) :
    ∀ ϑ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (boltzmannDim p)))),
      ∀ j : Fin (boltzmannDim p),
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (boltzmannDensity η z)) ϑ) ∈
          domSteinOp Measure.count (boltzmannDensity (p := p)) Set.univ flipL Set.univ
            flipLStar pseudoLikFlipH ϑ :=
  fun ϑ _ _ ↦ boltzmann_domSteinOp p ϑ _

private lemma boltzmann_steinOp_ae_eq_zero_iff_const {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) (g : (Fin p → Bool) → ℝ) :
    steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar g = 0 →
      ∃ c : ℝ, g = fun _ ↦ c := by
  intro hAg
  obtain ⟨c, hc⟩ := (steinOp_ae_eq_zero_iff_const (boltzmann_isParametricDensityModel p)
    (Set.mem_univ θStar) (isOpen_posOrthant p) (flip_isLinearOp p) (flipLStar_isLinearOp p)
    (boltzmann_ae_congr_flipL p) (boltzmann_ae_congr_flipLStar p) (flip_isAdjointPair p)
    (boltzmann_aestronglyMeasurable_flipL p) trivial (boltzmann_huY p θStar (Set.mem_univ θStar))
    pseudoLikFlipH_concaveOn (fun z _ hy ↦ differentiableAt_pseudoLikFlipH z hy)
    (boltzmann_differentiableAt_yGrad θStar) (boltzmann_aestronglyMeasurable_yHess θStar)
    (boltzmann_hKernel p) (boltzmann_domSteinOp p θStar g)).mp (ae_eq_count_iff.mpr hAg)
  exact ⟨c, ae_eq_count_iff.mp hc⟩

private lemma boltzmann_steinOp_matrix {p : ℕ} (hp3 : p ≤ 3)
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    ∃ B Binv : Matrix (Fin (boltzmannDim p)) (Fin (boltzmannDim p)) ℝ,
      B * Binv = 1 ∧ Binv * B = 1 ∧
      ∀ j : Fin (boltzmannDim p),
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
          (fun x ↦ partialDeriv j (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar) =
          ∑ k : Fin (boltzmannDim p), B j k •
            fun x ↦ partialDeriv k (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar := by
  let hp := boltzmann_isParametricDensityModel p
  let fScore : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ := fun a x ↦
    partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar
  let V₀ := Submodule.span ℝ (Set.range fScore)
  have hf_two : ∀ a, fScore a ∈ twoSpinSpan p := fun a ↦ by
    have heq : fScore a = (fun x ↦ boltzmannBasis ((boltzmannEquiv p).symm a) x) +
        fun _ ↦ -densityExpect Measure.count (boltzmannDensity θStar)
          (boltzmannBasis ((boltzmannEquiv p).symm a)) := funext fun x ↦ by
      simp only [fScore, boltzmann_fisherScore_eq, Pi.add_apply]; ring
    rw [heq]; refine (twoSpinSpan p).add_mem ?_ (const_mem_twoSpinSpan p _)
    rcases (boltzmannEquiv p).symm a with j | ⟨⟨j, k⟩, _⟩
    · exact spin_mem_twoSpinSpan j
    · exact spin_mul_mem_twoSpinSpan j k
  have hAf_V₀ : ∀ j : Fin (boltzmannDim p),
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar (fScore j) ∈ V₀ :=
    fun j ↦ mem_fisherSpan_of_mem_twoSpinSpan θStar
      (boltzmann_span_invariant hp3 θStar (fScore j) (hf_two j))
      (densityExpect_steinOp_eq_zero hp (flip_isAdjointPair p) (Set.mem_univ θStar) trivial
        (boltzmann_domSteinOp p θStar (fScore j)))
  have hex : ∀ j : Fin (boltzmannDim p), ∃ b : Fin (boltzmannDim p) → ℝ,
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar (fScore j) =
        ∑ k : Fin (boltzmannDim p), b k • fScore k := fun j ↦ by
    obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hAf_V₀ j)
    exact ⟨fun k ↦ b k, by simpa [Finsupp.sum_fintype] using hb.symm⟩
  choose B hB using hex
  let Bmat : Matrix (Fin (boltzmannDim p)) (Fin (boltzmannDim p)) ℝ := Matrix.of B
  have hT_inj : ∀ g ∈ V₀,
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar g = 0 → g = 0 := by
    intro g hg hAg
    obtain ⟨c, rfl⟩ := boltzmann_steinOp_ae_eq_zero_iff_const θStar g hAg
    have hmean_g : densityExpect Measure.count (boltzmannDensity θStar) (fun _ ↦ c) = 0 := by
      refine Submodule.span_induction
        (fun w ⟨a, ha⟩ ↦ ha ▸ boltzmann_fisherScore_mean_zero θStar a)
        (by simp [densityExpect_def]) (fun v₁ v₂ _ _ h₁ h₂ ↦ ?_) (fun r v₁ _ h₁ ↦ ?_) hg
      · change densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ v₁ x + v₂ x) = 0
        rw [densityExpect_add Measure.count (integrable_count_finite _)
          (integrable_count_finite _), h₁, h₂, add_zero]
      · change densityExpect Measure.count (boltzmannDensity θStar) (fun x ↦ r * v₁ x) = 0
        rw [densityExpect_const_mul, h₁, mul_zero]
    rw [densityExpect_def, integral_mul_const, hp.integral_eq_one (Set.mem_univ _),
      one_mul] at hmean_g
    subst hmean_g; rfl
  have hBt_inj : Function.Injective (Matrix.mulVecLin Bmatᵀ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let g : (Fin p → Bool) → ℝ := ∑ j : Fin (boltzmannDim p), v j • fScore j
    have hg_mem : g ∈ V₀ := Submodule.sum_mem V₀ fun j _ ↦
      V₀.smul_mem (v j) (Submodule.subset_span ⟨j, rfl⟩)
    have hAg :
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar g = 0 := by
      ext x
      have hg_eq : g = fun z ↦ ∑ j : Fin (boltzmannDim p), v j * fScore j z := by
        ext z; simp [g, Finset.sum_apply]
      rw [hg_eq, flip_steinOp_sum Finset.univ (boltzmannDensity (p := p)) θStar]
      have hsmul : ∀ j, steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
          (fun z ↦ v j * fScore j z) x =
          v j * steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
            (fScore j) x :=
        fun j ↦ steinOp_smul (flip_isLinearOp p) (flipLStar_isLinearOp p) (v j) trivial trivial x
      simp_rw [hsmul, hB]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hswap : (∑ j, v j * ∑ k, B j k * fScore k x) =
          ∑ k, (∑ j, B j k * v j) * fScore k x := by
        calc ∑ j, v j * ∑ k, B j k * fScore k x
            = ∑ j, ∑ k, B j k * v j * fScore k x :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k, ∑ j, B j k * v j * fScore k x := Finset.sum_comm
          _ = ∑ k, (∑ j, B j k * v j) * fScore k x :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hswap]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hk : (Matrix.mulVecLin Bmatᵀ v) k = 0 := congrFun hv k
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply,
          dotProduct, Bmat, Matrix.of_apply] at hk
        rw [hk, zero_mul]
    exact boltzmann_linear_combination_zero θStar v fun x ↦ by
      simpa [g, Finset.sum_apply] using congrFun (hT_inj g hg_mem hAg) x
  have hBt_surj : Function.Surjective (Matrix.mulVecLin Bmatᵀ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hBt_inj
  have hcol : ∀ k : Fin (boltzmannDim p), ∃ c : Fin (boltzmannDim p) → ℝ,
      Bmatᵀ *ᵥ c = Pi.single k 1 := fun k ↦ hBt_surj (Pi.single k 1)
  choose C hC using hcol
  let Cmat : Matrix (Fin (boltzmannDim p)) (Fin (boltzmannDim p)) ℝ := Matrix.of fun i k ↦ C k i
  have hCB : Cmatᵀ * Bmat = 1 := by
    rw [← Matrix.transpose_eq_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    ext i k
    have hik := congrFun (hC k) i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bmat, Matrix.of_apply,
      Pi.single_apply] at hik
    rw [Matrix.mul_apply, Matrix.one_apply, ← hik]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Bmat, Cmat]
  exact ⟨Bmat, Cmatᵀ, mul_eq_one_comm.mp hCB, hCB, hB⟩

/-- **Proposition,
Part 1 (Stein Scores).**
For the `p`-spin Boltzmann machine with `p ≤ 3` under pseudolikelihood (`pseudoLikFlipH`),
there exist Stein score functions `ψ_1, ..., ψ_d` spanning the Fisher score space via a
nonsingular matrix `Λ`. -/
theorem boltzmann_steinScore_exists {p : ℕ} (hp3 : p ≤ 3)
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    ∃ (ψ : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ)
      (Λ : Matrix (Fin (boltzmannDim p)) (Fin (boltzmannDim p)) ℝ),
      IsUnit Λ ∧
      (∀ k : Fin (boltzmannDim p), IsSteinScore Measure.count (boltzmannDensity (p := p))
        Set.univ flipL Set.univ flipLStar pseudoLikFlipH θStar k (ψ k)) ∧
      (∀ j : Fin (boltzmannDim p), ∀ x : Fin p → Bool,
        partialDeriv j (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar =
          ∑ k : Fin (boltzmannDim p), Λ j k * ψ k x) := by
  obtain ⟨B, Binv, hBBinv, hBinvB, hAf⟩ := boltzmann_steinOp_matrix hp3 θStar
  let BinvF : Fin (boltzmannDim p) → Fin (boltzmannDim p) → ℝ := fun i j ↦ Binv i j
  let fScore : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ := fun a x ↦
    partialDeriv a (fun ϑ ↦ Real.log (boltzmannDensity ϑ x)) θStar
  have hAf' : ∀ l : Fin (boltzmannDim p),
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar (fScore l) =
        ∑ m : Fin (boltzmannDim p), B l m • fScore m := hAf
  let ψ : Fin (boltzmannDim p) → (Fin p → Bool) → ℝ := fun k x ↦
    -∑ l : Fin (boltzmannDim p), BinvF k l * fScore l x
  let Λ : Matrix (Fin (boltzmannDim p)) (Fin (boltzmannDim p)) ℝ := -B
  have hΛ : IsUnit Λ := ⟨⟨-B, -Binv, by simp [hBBinv], by simp [hBinvB]⟩, rfl⟩
  refine ⟨ψ, Λ, hΛ, fun k ↦ ?_, fun j x ↦ ?_⟩
  · refine ⟨boltzmann_domSteinOp p θStar (ψ k), ae_eq_count_iff.mpr ?_, ?_⟩
    · ext x
      have hψ_eq : ψ k = fun z ↦ ∑ l : Fin (boltzmannDim p), (-BinvF k l) * fScore l z := by
        ext z; simp [ψ, Finset.sum_neg_distrib]
      rw [hψ_eq, flip_steinOp_sum Finset.univ (boltzmannDensity (p := p)) θStar]
      have hsmul : ∀ l, steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
          (fun z ↦ (-BinvF k l) * fScore l z) x =
          (-BinvF k l) * steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
            (fScore l) x :=
        fun l ↦ steinOp_smul (flip_isLinearOp p) (flipLStar_isLinearOp p) (-BinvF k l)
          trivial trivial x
      simp_rw [hsmul, hAf']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hswap : (∑ l, (-BinvF k l) * ∑ m, B l m * fScore m x) =
          -∑ m, (Binv * B) k m * fScore m x := by
        calc ∑ l, (-BinvF k l) * ∑ m, B l m * fScore m x
            = ∑ l, ∑ m, -(Binv k l * B l m * fScore m x) :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by simp [BinvF]; ring
          _ = -∑ m, ∑ l, (Binv k l * B l m) * fScore m x := by
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_neg_distrib]
          _ = -∑ m, (Binv * B) k m * fScore m x := by
              congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
      rw [hswap, hBinvB, Finset.sum_eq_single k]
      · simp [fScore]
      · intro m _ hmk; simp [hmk.symm]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    · have hψ_eq : ψ k = fun z ↦ ∑ l : Fin (boltzmannDim p), (-BinvF k l) * fScore l z := by
        ext z; simp [ψ, Finset.sum_neg_distrib]
      rw [hψ_eq, densityExpect_def, integral_count_eq_sum]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by
        have hmul : (∑ x : Fin p → Bool, boltzmannDensity θStar x * (-BinvF k l * fScore l x)) =
            (-BinvF k l) * densityExpect Measure.count (boltzmannDensity θStar) (fScore l) := by
          rw [densityExpect_def, integral_count_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hmul, boltzmann_fisherScore_mean_zero θStar l, mul_zero]
  · simp only [Λ, ψ, Matrix.neg_apply]
    have hneg : ∀ k : Fin (boltzmannDim p),
        (-B j k) * (-∑ l : Fin (boltzmannDim p), BinvF k l * fScore l x) =
          ∑ l : Fin (boltzmannDim p), (B j k * Binv k l) * fScore l x := fun k ↦ by
      rw [neg_mul_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [BinvF]; ring
    simp_rw [hneg]
    rw [Finset.sum_comm]
    have hmul : (∑ l : Fin (boltzmannDim p), ∑ k : Fin (boltzmannDim p),
        (B j k * Binv k l) * fScore l x) =
        ∑ l : Fin (boltzmannDim p), (B * Binv) j l * fScore l x :=
      Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
    rw [hmul, hBBinv, Finset.sum_eq_single j]
    · simp; rfl
    · intro l _ hlj; simp [hlj.symm]
    · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma boltzmann_GMatrix_eq_dirichletForm {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    (hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ x) θStar)
    (hA_diff : ∀ j : Fin (boltzmannDim p), ∀ x : Fin p → Bool,
      DifferentiableAt ℝ (fun ϑ ↦
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ
          (fun z ↦ partialDeriv j (fun η ↦ Real.log (boltzmannDensity η z)) ϑ) x) θStar)
    (hR3 : HasDifferentiationUnderIntegralAt Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar) (j k : Fin (boltzmannDim p)) :
    GMatrix Measure.count flipL flipLStar pseudoLikFlipH
        (boltzmannDensity (p := p)) θStar j k =
      dirichletForm Measure.count flipL pseudoLikFlipH (boltzmannDensity (p := p)) θStar
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (boltzmannDensity η z)) θStar)
        (fun z ↦ partialDeriv k (fun η ↦ Real.log (boltzmannDensity η z)) θStar) :=
  GMatrix_eq_dirichletForm (boltzmann_isParametricDensityModel p)
    (by simp : θStar ∈ interior Set.univ) (isOpen_posOrthant p) (flip_isLinearOp p)
    (flipLStar_isLinearOp p) (flip_isAdjointPair p) (boltzmann_aestronglyMeasurable_flipL p)
    (fun _ _ ↦ trivial) (boltzmann_huY p θStar (Set.mem_univ θStar)) pseudoLikFlipH_concaveOn
    (fun z _ hy ↦ differentiableAt_pseudoLikFlipH z hy) (boltzmann_differentiableAt_yGrad θStar)
    (boltzmann_aestronglyMeasurable_yHess θStar) (boltzmann_fisherDom p) hp_diff hA_diff
    (fun _ _ ↦ integrable_count_finite _) hR3 j k

private lemma boltzmann_dirichletForm_eq_neg_steinOp {p : ℕ}
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) (j k : Fin (boltzmannDim p)) :
    dirichletForm Measure.count flipL pseudoLikFlipH (boltzmannDensity (p := p)) θStar
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (boltzmannDensity η z)) θStar)
        (fun z ↦ partialDeriv k (fun η ↦ Real.log (boltzmannDensity η z)) θStar) =
      -densityExpect Measure.count (boltzmannDensity θStar) fun x ↦
        partialDeriv j (fun η ↦ Real.log (boltzmannDensity η x)) θStar *
          steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
            (fun z ↦ partialDeriv k (fun η ↦ Real.log (boltzmannDensity η z)) θStar) x :=
  dirichletForm_eq_neg_densityExpect_steinOp (boltzmann_isParametricDensityModel p)
    (Set.mem_univ θStar) (isOpen_posOrthant p) (flip_isLinearOp p) (flipLStar_isLinearOp p)
    (flip_isAdjointPair p) (boltzmann_aestronglyMeasurable_flipL p) trivial
    (boltzmann_huY p θStar (Set.mem_univ θStar)) pseudoLikFlipH_concaveOn
    (fun z _ hy ↦ differentiableAt_pseudoLikFlipH z hy) (boltzmann_differentiableAt_yGrad θStar)
    (boltzmann_aestronglyMeasurable_yHess θStar)
    (boltzmann_domSteinOp p θStar _) (boltzmann_domSteinOp p θStar _)

private lemma boltzmann_asymptoticEfficiency_aux {p : ℕ} (hp3 : p ≤ 3)
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    IsUnit (GMatrix Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar) ∧
    (∀ x, DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ x) θStar) ∧
    (∀ j : Fin (boltzmannDim p), ∀ x : Fin p → Bool, DifferentiableAt ℝ (fun ϑ ↦
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ
        (fun z ↦ partialDeriv j (fun η ↦ Real.log (boltzmannDensity η z)) ϑ) x) θStar) ∧
    HasDifferentiationUnderIntegralAt Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar := by
  let fScore : EuclideanSpace ℝ (Fin (boltzmannDim p)) → Fin (boltzmannDim p) →
      (Fin p → Bool) → ℝ := fun ϑ a x ↦
    partialDeriv a (fun η ↦ Real.log (boltzmannDensity η x)) ϑ
  have hp_diff : ∀ x, DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ x) θStar :=
    fun x ↦ differentiableAt_boltzmannDensity θStar x
  have hA_eq : ∀ ϑ (j : Fin (boltzmannDim p)) (x : Fin p → Bool),
      steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ (fScore ϑ j) x =
      ∑ i : Fin p, (boltzmannDensity ϑ (flipCoord i x) /
        (boltzmannDensity ϑ x + boltzmannDensity ϑ (flipCoord i x))) *
        (boltzmannBasis ((boltzmannEquiv p).symm j) (flipCoord i x) -
         boltzmannBasis ((boltzmannEquiv p).symm j) x) := fun ϑ j x ↦ by
    rw [pseudoLikFlip_steinOp_eq (boltzmannDensity_pos ϑ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ratioMatchingW_def]; simp_rw [fScore, boltzmann_fisherScore_eq]; ring
  have hA_diff : ∀ j : Fin (boltzmannDim p), ∀ x : Fin p → Bool,
      DifferentiableAt ℝ (fun ϑ ↦ steinOp flipL flipLStar pseudoLikFlipH
        (boltzmannDensity (p := p)) ϑ (fScore ϑ j) x) θStar := by
    intro j x; simp_rw [hA_eq _ j x]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hden : boltzmannDensity θStar x + boltzmannDensity θStar (flipCoord i x) ≠ 0 :=
      (add_pos (boltzmannDensity_pos θStar x) (boltzmannDensity_pos θStar (flipCoord i x))).ne'
    have hnum : DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ (flipCoord i x)) θStar :=
      hp_diff (flipCoord i x)
    have hsum : DifferentiableAt ℝ
        (fun ϑ ↦ boltzmannDensity ϑ x + boltzmannDensity ϑ (flipCoord i x)) θStar :=
      (hp_diff x).add (hp_diff (flipCoord i x))
    have hq : DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ (flipCoord i x) /
        (boltzmannDensity ϑ x + boltzmannDensity ϑ (flipCoord i x))) θStar :=
      (hnum.mul (hsum.inv hden)).congr_of_eventuallyEq
        (Eventually.of_forall fun ϑ ↦ (div_eq_mul_inv _ _).symm)
    exact hq.mul_const _
  have hR3 : HasDifferentiationUnderIntegralAt Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar := by
    intro j k; simp_rw [densityExpect_def, integral_count_eq_sum]
    have hterm : ∀ x : Fin p → Bool, DifferentiableAt ℝ (fun ϑ ↦ boltzmannDensity ϑ x *
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ
          (fScore ϑ j) x) θStar := fun x ↦ (hp_diff x).mul (hA_diff j x)
    have hfd := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin p → Bool))) fun x _ ↦
      (hterm x).hasFDerivAt
    have hsum_fn : (∑ x : Fin p → Bool, fun ϑ ↦ boltzmannDensity ϑ x *
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ (fScore ϑ j) x) =
        fun ϑ ↦ ∑ x : Fin p → Bool, boltzmannDensity ϑ x *
          steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) ϑ
            (fScore ϑ j) x := by
      ext ϑ; simp
    rw [hsum_fn] at hfd; rw [partialDeriv_def, hfd.fderiv, sum_apply]; rfl
  obtain ⟨B, Binv, hBBinv, hBinvB, hAf⟩ := boltzmann_steinOp_matrix hp3 θStar
  have hG_eq : GMatrix Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar =
      fisherInfoMatrix Measure.count (boltzmannDensity (p := p)) θStar * (-Bᵀ) := by
    ext j k
    rw [boltzmann_GMatrix_eq_dirichletForm θStar hp_diff hA_diff hR3 j k,
      boltzmann_dirichletForm_eq_neg_steinOp θStar j k]
    have hst : steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
        (fScore θStar k) = ∑ m : Fin (boltzmannDim p), B k m • fScore θStar m := hAf k
    have hpt : (fun x : Fin p → Bool ↦ boltzmannDensity θStar x * (fScore θStar j x *
        steinOp flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar
          (fScore θStar k) x)) =
        fun x ↦ ∑ m : Fin (boltzmannDim p),
          B k m * (boltzmannDensity θStar x * (fScore θStar j x * fScore θStar m x)) := by
      ext x; rw [hst]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [densityExpect_def, hpt, integral_finsetSum _ fun _ _ ↦ integrable_count_finite _]
    simp only [integral_count_eq_sum, integral_const_mul, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, fisherInfoMatrix_apply, densityExpect_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hBt : IsUnit (-Bᵀ) := ⟨⟨-Bᵀ, -Binvᵀ, by simp [← Matrix.transpose_mul, hBinvB],
    by simp [← Matrix.transpose_mul, hBBinv]⟩, rfl⟩
  have hR1 : IsUnit (GMatrix Measure.count flipL flipLStar pseudoLikFlipH
      (boltzmannDensity (p := p)) θStar) := by
    rw [hG_eq]; exact (boltzmann_fisherInfo_isUnit θStar).mul hBt
  exact ⟨hR1, hp_diff, hA_diff, hR3⟩

/-- **Proposition, Part 2 (Asymptotic
Variance Equality).** For the `p`-spin Boltzmann machine with `p ≤ 3`, the pseudolikelihood
estimator achieves the Cramér–Rao / MLE asymptotic variance `AVar[θ̂] = AVar[θ̂_MLE]` at every
parameter `θ* ∈ ℝ^d`. -/
theorem boltzmann_asymptoticEfficiency {p : ℕ} (hp3 : p ≤ 3)
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p))) :
    estimatorAVar Measure.count flipL flipLStar pseudoLikFlipH (boltzmannDensity (p := p)) θStar =
      mleAVar Measure.count (boltzmannDensity (p := p)) θStar := by
  let hp := boltzmann_isParametricDensityModel p
  obtain ⟨hR1, hp_diff, hA_diff, hR3⟩ := boltzmann_asymptoticEfficiency_aux hp3 θStar
  obtain ⟨ψ, Λ, hΛ, hψ, hspan⟩ := boltzmann_steinScore_exists hp3 θStar
  have hθStar_int : θStar ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin (boltzmannDim p)))) :=
    by simp
  exact (asymptoticEfficiency_iff hp hθStar_int (isOpen_posOrthant p) (flip_isLinearOp p)
    (flipLStar_isLinearOp p) (boltzmann_ae_congr_flipL p) (boltzmann_ae_congr_flipLStar p)
    (flip_isAdjointPair p) (boltzmann_aestronglyMeasurable_flipL p) (fun _ _ ↦ trivial)
    (boltzmann_huY p θStar (Set.mem_univ θStar)) pseudoLikFlipH_concaveOn
    (fun z _ hy ↦ differentiableAt_pseudoLikFlipH z hy) (boltzmann_differentiableAt_yGrad θStar)
    (boltzmann_aestronglyMeasurable_yHess θStar) (boltzmann_hKernel p) (boltzmann_fisherDom p)
    hp_diff hA_diff (fun _ _ ↦ integrable_count_finite _) hR3 hR1
    (boltzmann_fisherInfo_isUnit θStar) hψ).mpr
    ⟨Λ, hΛ, fun j ↦ Eventually.of_forall (hspan j)⟩

/-- **Proposition, Part 3 (Asymptotic
Normality).** For `p ≤ 3`, any consistent, asymptotically linear pseudolikelihood estimator
sequence `θ̂_n` satisfies `√n(θ̂_n - θ*) ⇝ N(0, AVar[θ̂_MLE])`. -/
theorem boltzmann_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} (hp3 : p ≤ 3)
    (θStar : EuclideanSpace ℝ (Fin (boltzmannDim p)))
    {X_rv : ℕ → Ω → (Fin p → Bool)} (hX_indep : iIndepFun X_rv P)
    (hX_law : ∀ k : ℕ, HasLaw (X_rv k) (modelMeasure Measure.count (boltzmannDensity θStar)) P)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin (boltzmannDim p))}
    (hR4 : IsAsymptoticallyLinearEstimator P θHat θStar X_rv
      (fun x ↦ (-(GMatrix Measure.count flipL flipLStar pseudoLikFlipH
        (boltzmannDensity (p := p)) θStar)⁻¹).toEuclideanLin
        (steinFisherScoreVec flipL flipLStar pseudoLikFlipH
          (boltzmannDensity (p := p)) θStar x))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ)) • (θHat n ω - θStar)) atTop id
      (fun _ ↦ P)
      (multivariateGaussian 0 (mleAVar Measure.count (boltzmannDensity (p := p)) θStar)) := by
  let hp := boltzmann_isParametricDensityModel p
  obtain ⟨hR1, hp_diff, hA_diff, hR3⟩ := boltzmann_asymptoticEfficiency_aux hp3 θStar
  obtain ⟨ψ, Λ, hΛ, hψ, hspan⟩ := boltzmann_steinScore_exists hp3 θStar
  have hprob :=
    isProbabilityMeasure_modelMeasure_of_isParametricDensityModel hp (Set.mem_univ θStar)
  have hθStar_int : θStar ∈ interior (Set.univ : Set (EuclideanSpace ℝ (Fin (boltzmannDim p)))) :=
    by simp
  exact asymptoticEfficiency_tendstoInDistribution hp hθStar_int (isOpen_posOrthant p)
    (flip_isLinearOp p) (flipLStar_isLinearOp p) (boltzmann_ae_congr_flipL p)
    (boltzmann_ae_congr_flipLStar p) (flip_isAdjointPair p)
    (boltzmann_aestronglyMeasurable_flipL p) (fun _ _ ↦ trivial)
    (boltzmann_huY p θStar (Set.mem_univ θStar)) pseudoLikFlipH_concaveOn
    (fun z _ hy ↦ differentiableAt_pseudoLikFlipH z hy) (boltzmann_differentiableAt_yGrad θStar)
    (boltzmann_aestronglyMeasurable_yHess θStar) (boltzmann_hKernel p) (boltzmann_fisherDom p)
    hp_diff hA_diff (fun _ _ ↦ integrable_count_finite _) hR3 hR1
    (boltzmann_fisherInfo_isUnit θStar) hψ ⟨Λ, hΛ, fun j ↦ Eventually.of_forall (hspan j)⟩
    Measurable.of_discrete (memLp_of_finite _ _) hX_indep hX_law hR4

end BoltzmannMachine

end Papers.arxiv_2610_29510

end
