module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Centered Tail Second-Moment Functional

Centered tail second-moment functional
$L_X(R) = \mathbb{E}[(X - \mathbb{E}X)^2 \mathbf{1}_{\{|X - \mathbb{E}X| \ge R\}}]$ for laws and
real-valued random variables (`arXiv:2608.30579v1`, Section 3.1 Eq. (3.2) and Appendix A Eq. (A.7)).

## Main declarations

- `Papers.«arxiv-2608.30579».tailSecondMoment`, `Papers.«arxiv-2608.30579».rvTailSecondMoment`:
  centered tail second-moment functionals on Borel probability laws and random variables.
- `Papers.«arxiv-2608.30579».antitone_tailSecondMoment`,
  `Papers.«arxiv-2608.30579».tailSecondMoment_of_nonpos`,
  `Papers.«arxiv-2608.30579».variance_le_sq_add_tailSecondMoment`,
  `Papers.«arxiv-2608.30579».tendsto_tailSecondMoment_atTop_zero`,
  `Papers.«arxiv-2608.30579».tailSecondMoment_map_add_const`,
  `Papers.«arxiv-2608.30579».rvTailSecondMoment_eq_tailSecondMoment_map`,
  `Papers.«arxiv-2608.30579».tailSecondMoment_unconv_gaussianReal_le`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 3.1, Eq. (3.2): `tailSecondMoment`, `rvTailSecondMoment`.
  - Appendix A (`\label{app:fisher-continuity}`), Eq. (`\label{A.7}`):
    `tailSecondMoment_unconv_gaussianReal_le`.

## Formalization notes

In Appendix A (`\label{A.7}`), Chebyshev's inequality for $G_a \sim \mathcal{N}(0, a)$ yields the
factor $1 - a / R^2$ (since $\mathrm{Var}(G_a) = a$) rather than $1 - a^2 / R^2$, and the cross
term on the preceding line involves $X_0$ rather than $X_0^2$ (which vanishes identically by
symmetry of $G_a$). We formalize the sharp inequality with $1 - a / R^2$ in
`Papers.«arxiv-2608.30579».tailSecondMoment_unconv_gaussianReal_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

section TailSecondMoment

/-- Centered tail second moment $L_\mu(R) = \int_{\{|x - m| \ge R\}} (x - m)^2\,\mathrm{d}\mu(x)$
of a Borel measure $\mu$ on $\mathbb{R}$, where $m = \int y\,\mathrm{d}\mu(y)$. -/
noncomputable def tailSecondMoment (μ : Measure ℝ) (R : ℝ) : ℝ :=
  ∫ x in {x : ℝ | R ≤ |x - ∫ y, y ∂μ|}, (x - ∫ y, y ∂μ) ^ 2 ∂μ

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».tailSecondMoment`. -/
lemma tailSecondMoment_def (μ : Measure ℝ) (R : ℝ) :
    tailSecondMoment μ R = ∫ x in {x : ℝ | R ≤ |x - ∫ y, y ∂μ|}, (x - ∫ y, y ∂μ) ^ 2 ∂μ := by rfl

/-- Centered tail second moment of the zero measure vanishes. -/
@[simp, grind =]
theorem tailSecondMoment_zero_measure (R : ℝ) : tailSecondMoment 0 R = 0 := by
  simp [tailSecondMoment_def]

/-- Centered tail second moment $L_X(R) = \int_{\{|X - \mathbb{E}X| \ge R\}}
(X - \mathbb{E}X)^2\,\mathrm{d}P$ of a real-valued random variable $X$ under $P$. -/
noncomputable def rvTailSecondMoment {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) : ℝ :=
  ∫ ω in {ω : Ω | R ≤ |X ω - ∫ ω', X ω' ∂P|}, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».rvTailSecondMoment`. -/
lemma rvTailSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω)
    (R : ℝ) : rvTailSecondMoment X P R =
      ∫ ω in {ω : Ω | R ≤ |X ω - ∫ ω', X ω' ∂P|}, (X ω - ∫ ω', X ω' ∂P) ^ 2 ∂P := by rfl

/-- Centered tail second moment of a random variable under the zero measure vanishes. -/
@[simp, grind =]
theorem rvTailSecondMoment_zero_measure {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (R : ℝ) :
    rvTailSecondMoment X 0 R = 0 := by simp [rvTailSecondMoment_def]

/-- The centered tail second moment `tailSecondMoment μ R` is always nonnegative. -/
theorem tailSecondMoment_nonneg (μ : Measure ℝ) (R : ℝ) : 0 ≤ tailSecondMoment μ R :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma integrable_centered_sq {μ : Measure ℝ} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ) :
    Integrable (fun x : ℝ ↦ (x - ∫ y, y ∂μ) ^ 2) μ :=
  (h2.sub (memLp_const (∫ y, y ∂μ))).integrable_sq

private lemma measurableSet_tail (m R : ℝ) : MeasurableSet {x : ℝ | R ≤ |x - m|} :=
  measurableSet_le measurable_const
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable

/-- Under finite measure and `MemLp id 2 μ`, `R ↦ tailSecondMoment μ R` is antitone. -/
theorem antitone_tailSecondMoment {μ : Measure ℝ} [IsFiniteMeasure μ] (h2 : MemLp id 2 μ) :
    Antitone (tailSecondMoment μ) := fun _ _ hle ↦ by
  rw [tailSecondMoment_def, tailSecondMoment_def]
  exact setIntegral_mono_set (integrable_centered_sq h2).integrableOn
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hle.trans hx)

/-- For $R \le 0$, `tailSecondMoment μ R` equals the variance `Var[id; μ]`. -/
theorem tailSecondMoment_of_nonpos {μ : Measure ℝ} {R : ℝ} (hR : R ≤ 0) :
    tailSecondMoment μ R = Var[id; μ] := by
  rw [tailSecondMoment_def, show {x : ℝ | R ≤ |x - ∫ y, y ∂μ|} = Set.univ from
    Set.eq_univ_of_forall fun _ ↦ hR.trans (abs_nonneg _), setIntegral_univ,
    variance_eq_integral measurable_id.aemeasurable]; rfl

/-- Variance bound $\mathrm{Var}_\mu(X) \le R^2 + L_\mu(R)$ for any square-integrable probability
measure $\mu$ on $\mathbb{R}$. -/
theorem variance_le_sq_add_tailSecondMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (R : ℝ) :
    Var[id; μ] ≤ R ^ 2 + tailSecondMoment μ R := by
  set m : ℝ := ∫ y, y ∂μ
  set S : Set ℝ := {x : ℝ | R ≤ |x - m|}
  have hS : MeasurableSet S := measurableSet_tail m R
  have hint : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ := integrable_centered_sq h2
  rw [variance_eq_integral measurable_id.aemeasurable, show (fun ω : ℝ ↦ (id ω - μ[id]) ^ 2) =
      fun x : ℝ ↦ (x - m) ^ 2 from rfl, ← integral_add_compl hS hint, add_comm,
    tailSecondMoment_def]
  have hprob_le : μ.real Sᶜ ≤ 1 := by
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hcompl : ∫ x in Sᶜ, (x - m) ^ 2 ∂μ ≤ R ^ 2 := by
    calc ∫ x in Sᶜ, (x - m) ^ 2 ∂μ
      _ ≤ ∫ _ in Sᶜ, R ^ 2 ∂μ := setIntegral_mono_on hint.integrableOn
          (integrable_const (R ^ 2)).integrableOn hS.compl fun x hx ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hx).le 2
      _ = μ.real Sᶜ * R ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  exact add_le_add_left hcompl _

/-- Under finite measure and `MemLp id 2 μ`, `tailSecondMoment μ R → 0` as $R \to \infty$. -/
theorem tendsto_tailSecondMoment_atTop_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : MemLp id 2 μ) : Tendsto (tailSecondMoment μ) atTop (𝓝 0) := by
  set m : ℝ := ∫ y, y ∂μ
  have hint : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ := integrable_centered_sq h2
  have hseq : Tendsto (fun n : ℕ ↦ tailSecondMoment μ n) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (x : ℝ) ↦
        ({y : ℝ | (n : ℝ) ≤ |y - m|}).indicator (fun y ↦ (y - m) ^ 2) x)
      (bound := fun x : ℝ ↦ (x - m) ^ 2)
      (fun n ↦
        (hint.integrableOn.integrable_indicator (measurableSet_tail m n)).aestronglyMeasurable)
      hint (fun n ↦ ae_of_all _ fun x ↦ by by_cases hx : (n : ℝ) ≤ |x - m| <;> simp [hx, sq_nonneg])
      (ae_of_all _ fun x ↦ by
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |x - m|
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (Set.indicator_of_notMem (not_le.mpr (hN.trans_le (Nat.cast_le.mpr hn))) _).symm)
    simpa [tailSecondMoment_def, m, integral_indicator (measurableSet_tail m _)] using hlim
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq ε hε
  refine ⟨N, fun R hR ↦ ?_⟩
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSecondMoment_nonneg μ N)] at hN0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSecondMoment_nonneg μ R)]
  exact (antitone_tailSecondMoment h2 hR).trans_lt hN0

/-- Translation invariance of `tailSecondMoment` for square-integrable probability measures. -/
theorem tailSecondMoment_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (c R : ℝ) :
    tailSecondMoment (μ.map (· + c)) R = tailSecondMoment μ R := by
  have hmean : ∫ y, y ∂(μ.map (· + c)) = (∫ y, y ∂μ) + c := by
    rw [integral_map (measurable_add_const c).aemeasurable (f := fun y : ℝ ↦ y)
        aestronglyMeasurable_id,
      integral_add (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ c) (h2.integrable one_le_two)
        (integrable_const c),
      integral_const, probReal_univ, one_smul]
  rw [tailSecondMoment_def, hmean, setIntegral_map (measurableSet_tail ((∫ y, y ∂μ) + c) R)
      (Continuous.aestronglyMeasurable (by fun_prop)) (measurable_add_const c).aemeasurable]
  simp only [Set.preimage_ofPred_eq, add_sub_add_right_eq_sub]; rfl

/-- Law-invariance bridge: `rvTailSecondMoment X P R = tailSecondMoment (P.map X) R` for any
`P`-a.e. measurable random variable $X$. -/
theorem rvTailSecondMoment_eq_tailSecondMoment_map {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    {P : Measure Ω} (hX : AEMeasurable X P) (R : ℝ) :
    rvTailSecondMoment X P R = tailSecondMoment (P.map X) R := by
  rw [tailSecondMoment_def, integral_map hX (f := fun y : ℝ ↦ y) aestronglyMeasurable_id,
    setIntegral_map (measurableSet_tail (∫ ω, X ω ∂P) R)
      (Continuous.aestronglyMeasurable (by fun_prop)) hX, rvTailSecondMoment_def]; rfl

private lemma integral_id_conv_gaussianReal {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) (v : ℝ≥0) :
    ∫ y, y ∂(P₀ ∗ gaussianReal 0 v) = ∫ x, x ∂P₀ := by
  have hp_id : Integrable (fun x : ℝ ↦ x) P₀ := h2.integrable one_le_two
  have hg_id : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hm₁ : Integrable (fun p : ℝ × ℝ ↦ p.1) (P₀.prod (gaussianReal 0 v)) := by
    simpa [mul_one] using hp_id.mul_prod (integrable_const (1 : ℝ))
  have hm₂ : Integrable (fun p : ℝ × ℝ ↦ p.2) (P₀.prod (gaussianReal 0 v)) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hg_id
  have hfst : ∫ p : ℝ × ℝ, p.1 ∂(P₀.prod (gaussianReal 0 v)) = ∫ x, x ∂P₀ := by
    have hmp : MeasurePreserving Prod.fst (P₀.prod (gaussianReal 0 v)) P₀ := measurePreserving_fst
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x)
      aestronglyMeasurable_id).symm
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun y : ℝ ↦ y)
      aestronglyMeasurable_id, integral_add hm₁ hm₂, hfst,
    show ∫ p : ℝ × ℝ, p.2 ∂(P₀.prod (gaussianReal 0 v)) =
      ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂(P₀.prod (gaussianReal 0 v)) by simp,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z), integral_id_gaussianReal]
  simp

private lemma setIntegral_id_symm_gaussianReal (v : ℝ≥0) (R : ℝ) :
    ∫ z in {z : ℝ | |z| ≤ R}, z ∂gaussianReal 0 v = 0 := by
  set G := gaussianReal 0 v
  set S : Set ℝ := {z : ℝ | |z| ≤ R}
  have hS : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hm : G.map Neg.neg = G := by simpa using @gaussianReal_map_neg 0 v
  have hneg : ∫ z in S, z ∂G = -∫ z in S, z ∂G := by
    conv_lhs => rw [← hm]
    rw [setIntegral_map hS (f := fun z : ℝ ↦ z) aestronglyMeasurable_id measurable_neg.aemeasurable,
      show Neg.neg ⁻¹' S = S by ext z; simp [S, abs_neg], integral_neg]
  linarith

/-- Chebyshev un-smoothing inequality for centered tail second moments: if $P_0$ is a centered
square-integrable probability measure on $\mathbb{R}$, $a > 0$, and $R > 0$, then
$L_{P_0}(2R) (1 - a / R^2) \le L_{P_0 * \mathcal{N}(0, a)}(R)$. -/
theorem tailSecondMoment_unconv_gaussianReal_le {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h2 : MemLp id 2 P₀) (hmean : ∫ x, x ∂P₀ = 0) {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    tailSecondMoment P₀ (2 * R) * (1 - a / R ^ 2) ≤
      tailSecondMoment (P₀ ∗ gaussianReal 0 a.toNNReal) R := by
  set G := gaussianReal 0 a.toNNReal
  have hm_conv : ∫ y, y ∂(P₀ ∗ G) = 0 := (integral_id_conv_gaussianReal h2 a.toNNReal).trans hmean
  set S₁ : Set ℝ := {x : ℝ | 2 * R ≤ |x|}
  set S₂ : Set ℝ := {z : ℝ | |z| ≤ R}
  have hS₂ : MeasurableSet S₂ := measurableSet_le continuous_abs.measurable measurable_const
  have hp_sq : Integrable (fun x : ℝ ↦ x ^ 2) P₀ := h2.integrable_sq
  have hg_sq : Integrable (fun z : ℝ ↦ z ^ 2) G :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have hp_id : Integrable (fun x : ℝ ↦ x) P₀ := h2.integrable one_le_two
  have hg_id : Integrable (fun z : ℝ ↦ z) G :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two
  have hsum_sq : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2) (P₀.prod G) :=
    (((hp_sq.mul_prod (integrable_const 1)).add
      ((hp_id.const_mul 2).mul_prod hg_id)).add
        ((integrable_const 1).mul_prod hg_sq)).congr (ae_of_all _ fun p ↦ by
          dsimp only [Pi.add_apply]; ring)
  have hsub : S₁ ×ˢ S₂ ⊆ {p : ℝ × ℝ | R ≤ |p.1 + p.2|} := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    change 2 * R ≤ |x| at hx; change |z| ≤ R at hz; change R ≤ |x + z|
    have htri : |x| - |z| ≤ |x + z| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub x (-z)
    linarith
  have hconv_ge : ∫ p in S₁ ×ˢ S₂, (p.1 + p.2) ^ 2 ∂(P₀.prod G) ≤ tailSecondMoment (P₀ ∗ G) R := by
    rw [tailSecondMoment_def, hm_conv]; simp only [sub_zero]
    rw [Measure.conv, setIntegral_map (measurableSet_le measurable_const continuous_abs.measurable)
      (Continuous.aestronglyMeasurable (by fun_prop)) measurable_add.aemeasurable]
    exact setIntegral_mono_set hsum_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  have hlower_gamma : tailSecondMoment P₀ (2 * R) * G.real S₂ ≤
      ∫ p in S₁ ×ˢ S₂, (p.1 + p.2) ^ 2 ∂(P₀.prod G) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * (1 : ℝ))
        ((P₀.restrict S₁).prod (G.restrict S₂)) :=
      hp_sq.integrableOn.mul_prod (integrable_const 1).integrableOn
    have hcross : Integrable (fun p : ℝ × ℝ ↦ (2 * p.1) * p.2)
        ((P₀.restrict S₁).prod (G.restrict S₂)) :=
      (hp_id.const_mul 2).integrableOn.mul_prod hg_id.integrableOn
    have hsum_prod : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2)
        ((P₀.restrict S₁).prod (G.restrict S₂)) := by
      rw [Measure.prod_restrict]; exact hsum_sq.integrableOn
    have hle_pt : ∫ p, (p.1 ^ 2 * 1 + (2 * p.1) * p.2) ∂((P₀.restrict S₁).prod (G.restrict S₂)) ≤
        ∫ p, (p.1 + p.2) ^ 2 ∂((P₀.restrict S₁).prod (G.restrict S₂)) :=
      integral_mono (h1.add hcross) hsum_prod fun p ↦ by dsimp only; nlinarith [sq_nonneg p.2]
    rw [integral_add h1 hcross,
      integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun x : ℝ ↦ 2 * x) (g := fun z : ℝ ↦ z),
      setIntegral_id_symm_gaussianReal, mul_zero, add_zero, setIntegral_const, smul_eq_mul, mul_one,
      Measure.prod_restrict] at hle_pt
    have htsm : tailSecondMoment P₀ (2 * R) = ∫ x in S₁, x ^ 2 ∂P₀ := by
      rw [tailSecondMoment_def, hmean]; simp [S₁]
    rwa [← htsm] at hle_pt
  have hcheb : 1 - a / R ^ 2 ≤ G.real S₂ := by
    have hcompl_prob : G.real S₂ + G.real S₂ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hS₂.compl, union_compl_self, probReal_univ]
    have htail_le : G.real S₂ᶜ ≤ a / R ^ 2 := by
      calc G.real S₂ᶜ = ∫ _ in S₂ᶜ, (1 : ℝ) ∂G := by rw [setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ z in S₂ᶜ, z ^ 2 / R ^ 2 ∂G := setIntegral_mono_on (integrable_const 1).integrableOn
            (hg_sq.div_const (R ^ 2)).integrableOn hS₂.compl fun z hz ↦ by
              rw [one_le_div (sq_pos_of_pos hR), ← sq_abs z]
              exact pow_le_pow_left₀ hR.le (not_le.mp hz).le 2
        _ ≤ ∫ z, z ^ 2 / R ^ 2 ∂G := setIntegral_le_integral (hg_sq.div_const (R ^ 2))
            (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg R))
        _ = a / R ^ 2 := by
            rw [integral_div, TauCeti.Probability.integral_sq_gaussianReal,
              Real.coe_toNNReal _ ha.le]; ring
    linarith
  exact (mul_le_mul_of_nonneg_left hcheb (tailSecondMoment_nonneg P₀ (2 * R))).trans
    (hlower_gamma.trans hconv_ge)

end TailSecondMoment

end Papers.arxiv_2608_30579
