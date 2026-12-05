module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2602_03738.EarlyShortTime
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Early Weight Dynamics and Conditional Moment Decomposition

Formalizes the conditional moments of the initial opinion-difference derivative $v_{ij}$ in
Section 5 (`Section: Early dynamics`) and Appendix A (`Appendix: Proofs`) of Nugent,
Calatayud Fernández, and Gomes (`arXiv:2602.03738v1`). See `EarlyShortTime.lean` for
short-time ODE estimates, Erdős–Rényi edge-weight moments, and pairwise distance tail laws.

## Main declarations

- `initialDistanceDeriv`, `hasDerivAt_opinionDiff_zero`: initial rate of change
  $v_{ij} = \frac{d}{dt}(x_j - x_i)\big|_{t=0}$ (`main.tex:472, 495-496`).
- `kernelMomentI`, `kernelSecondMomentJ`, `earlyVarianceF`, `earlyVarianceG`,
  `conditionalFirstMomentV`, `conditionalSecondMomentV`,
  `conditional_moments_of_initialDistanceDeriv`: Proposition 5.1 (`Prop: moments of v_ij`,
  `main.tex:516-533`) and its six-case derivation (`main.tex:608-784`).
- `earlyVarianceGAppendixA`, `earlyVarianceG_appendixA_discrepancy`: discrepancy between the
  Appendix A coefficient $4(\phi_{ij} d_{ij})^2$ and Proposition 5.1's $2(\phi_{ij} d_{ij})^2$.
- `conditional_moments_nonvacuous`: concrete product-probability-space witness satisfying all
  hypotheses of Proposition 5.1 jointly for $N = 3, p = 1/2, d = 1$.
- `network_variance_term_tendsto_zero`: vanishing of the network-variance contribution
  $N^{-2}(4/(3p) - 1) g(x) \to 0$ as $N \to \infty$ (`main.tex:540-544`).

## Source correspondence

- `main.tex`: Section 5 (`Section: Early dynamics`, lines 453–583),
  initial distance derivative (lines 472, 495–496), Proposition 5.1 (`Prop: moments of v_ij`,
  lines 516–533), large-$N$ network variance discussion (lines 540–544), and Appendix A
  (`Appendix: Proofs`, lines 606–784).

## Formalization Notes

- In Appendix A (`main.tex:697, 707, 758, 766`), Cases 3 and 4 ($n \ne i, j$ with $m = i$ or
  $m = j$) erroneously repeat the $(\phi_{ij} d_{ij})^2 \mathrm{Var}[\omega]$ term already
  counted in Cases 1 and 2 ($(n, m) = (i, i)$ and $(n, m) = (j, j)$), yielding
  $4(\phi_{ij} d_{ij})^2$ in `main.tex:766`. The exact six-case sum produces
  $g(d_{ij}, x) = 2(\phi_{ij} d_{ij})^2 + (N - 2)(J(x + d_{ij}) + J(x))$, matching the
  statement of Proposition 5.1 (`main.tex:530`).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

namespace Papers.arxiv_2602_03738

public section

/-- Initial derivative $v_{ij} = \frac{d}{dt}(x_j - x_i)\big|_{t=0}$ of the opinion difference
$d_{ij} = x_j - x_i$ (`main.tex:472, 495-496`). -/
@[expose] noncomputable def initialDistanceDeriv {N : ℕ} (φ : ℝ → ℝ)
    (x₀ : Fin N → ℝ) (w₀ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : ℝ :=
  ∑ n : Fin N,
    ((w₀ j n / degree w₀ j) * φ (x₀ n - x₀ j) * (x₀ n - x₀ j) -
     (w₀ i n / degree w₀ i) * φ (x₀ n - x₀ i) * (x₀ n - x₀ i))

theorem initialDistanceDeriv_def {N : ℕ} (φ : ℝ → ℝ)
    (x₀ : Fin N → ℝ) (w₀ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    initialDistanceDeriv φ x₀ w₀ i j =
      ∑ n : Fin N,
        ((w₀ j n / degree w₀ j) * φ (x₀ n - x₀ j) * (x₀ n - x₀ j) -
         (w₀ i n / degree w₀ i) * φ (x₀ n - x₀ i) * (x₀ n - x₀ i)) := rfl

theorem hasDerivAt_opinionDiff_zero {N : ℕ} {φ : ℝ → ℝ}
    {fPlus fMinus : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {x : ℝ → Fin N → ℝ} {w : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (htraj : IsCoupledTrajectory N φ fPlus fMinus x w) (i j : Fin N) :
    HasDerivAt (fun t => x t j - x t i) (initialDistanceDeriv φ (x 0) (w 0) i j) 0 := by
  have hd := (htraj.hasDerivAt_opinion_sum_univ le_rfl j).sub
    (htraj.hasDerivAt_opinion_sum_univ le_rfl i)
  convert hd using 1
  rw [initialDistanceDeriv_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Auxiliary integral $I_m(d, x) = \frac{1}{2}\int_{-1}^1 (\phi(y - x - d)(y - x - d) -
\phi(y - x)(y - x))^m\,dy$ (`main.tex:527-528`). -/
@[expose] noncomputable def kernelMomentI (φ : ℝ → ℝ) (m : ℕ) (d x : ℝ) : ℝ :=
  (1 / 2) * ∫ y in (-1 : ℝ)..1, (φ (y - x - d) * (y - x - d) - φ (y - x) * (y - x)) ^ m

/-- Auxiliary second-moment integral $J(x) = \frac{1}{2}\int_{-1}^1 (\phi(y - x)(y - x))^2\,dy$
(`main.tex:531`). -/
@[expose] noncomputable def kernelSecondMomentJ (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * ∫ y in (-1 : ℝ)..1, (φ (y - x) * (y - x)) ^ 2

/-- Opinion-position variance coefficient $f(d, x)$ in $\mathbb{E}[v_{ij}^2 \mid d_{ij}]$
(`main.tex:529`). -/
@[expose] noncomputable def earlyVarianceF (N : ℕ) (φ : ℝ → ℝ) (d x : ℝ) : ℝ :=
  ((N : ℝ) - 2) * ((N : ℝ) - 3) * (kernelMomentI φ 1 d x) ^ 2 +
    ((N : ℝ) - 2) * kernelMomentI φ 2 d x +
    4 * (φ d * d) ^ 2 -
    4 * (φ d * d) * ((N : ℝ) - 2) * kernelMomentI φ 1 d x

/-- Network-weight variance coefficient $g(d, x) = 2(\phi(d)d)^2 + (N - 2)(J(x + d) + J(x))$
in $\mathbb{E}[v_{ij}^2 \mid d_{ij}]$ (`main.tex:530`). -/
@[expose] noncomputable def earlyVarianceG (N : ℕ) (φ : ℝ → ℝ) (d x : ℝ) : ℝ :=
  2 * (φ d * d) ^ 2 + ((N : ℝ) - 2) * (kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x)

/-- Conditional first moment estimate $\mathbb{E}[v_{ij} \mid d_{ij} = d]$
(`main.tex:520`). -/
@[expose] noncomputable def conditionalFirstMomentV (N : ℕ) (φ : ℝ → ℝ) (d : ℝ) : ℝ :=
  (1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
    (kernelMomentI φ 1 d x - (2 / (N : ℝ)) * (kernelMomentI φ 1 d x + φ d * d))

/-- Conditional second moment estimate $\mathbb{E}[v_{ij}^2 \mid d_{ij} = d]$
(`main.tex:521-522`). -/
@[expose] noncomputable def conditionalSecondMomentV (N : ℕ) (φ : ℝ → ℝ) (p d : ℝ) : ℝ :=
  (1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
    ((1 / (N : ℝ) ^ 2) * earlyVarianceF N φ d x +
      (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x)

/-- Initial distance derivative expressed in terms of normalized edge weights
$\omega_{ab} = w_{ab} / k_a$ (`main.tex:639-641`). -/
@[expose] noncomputable def normalizedInitialDeriv {N : ℕ} (φ : ℝ → ℝ)
    (xVal : Fin N → ℝ) (ω : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∑ n : Fin N,
    (ω j n * φ (xVal n - xVal j) * (xVal n - xVal j) -
     ω i n * φ (xVal n - xVal i) * (xVal n - xVal i))

theorem normalizedInitialDeriv_eq_initialDistanceDeriv {N : ℕ} (φ : ℝ → ℝ)
    (x₀ : Fin N → ℝ) (w₀ : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    normalizedInitialDeriv φ x₀ (fun a b => w₀ a b / degree w₀ a) i j =
      initialDistanceDeriv φ x₀ w₀ i j := rfl

private lemma integrable_of_meas_bdd {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ z, |f z| ≤ C) :
    Integrable f ℙ := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact Integrable.of_bound hf_meas.aestronglyMeasurable C
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)

private lemma integrable_finset_sum_mem {Ω ι : Type*} [MeasureSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) ℙ) :
    Integrable (fun z => ∑ a ∈ s, f a z) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z := by
      ext z; rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum_mem {Ω ι : Type*} [MeasureSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) ℙ) :
    ∫ z, ∑ a ∈ s, f a z ∂ℙ = ∑ a ∈ s, ∫ z, f a z ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun z => ∑ b ∈ insert a s, f b z) = fun z => f a z + ∑ b ∈ s, f b z := by
      ext z; rw [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_mem s fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma indep_integral_mul {Ω : Type*} [MeasureSpace Ω] {f g : Ω → ℝ}
    (hind : IndepFun f g ℙ) (hf_meas : Measurable f) (hg_meas : Measurable g) :
    ∫ z, f z * g z ∂ℙ = (∫ z, f z ∂ℙ) * (∫ z, g z ∂ℙ) :=
  hind.integral_fun_mul_eq_mul_integral
    hf_meas.aestronglyMeasurable hg_meas.aestronglyMeasurable

private lemma sum_sq_six_cases {N : ℕ} {i j : Fin N} (hij : i ≠ j) (T : Fin N → ℝ) :
    (∑ n : Fin N, T n) ^ 2 =
      (∑ m : Fin N, T i * T m) +
      (∑ m : Fin N, T j * T m) +
      (∑ n ∈ (Finset.univ.erase i).erase j, T n * T i) +
      (∑ n ∈ (Finset.univ.erase i).erase j, T n * T j) +
      (∑ n ∈ (Finset.univ.erase i).erase j, T n * T n) +
      (∑ p ∈ ((Finset.univ.erase i).erase j).offDiag, T p.1 * T p.2) := by
  let S_rem : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hj_ne_i : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit_sum : ∀ f : Fin N → ℝ,
      ∑ n : Fin N, f n = f i + f j + ∑ n ∈ S_rem, f n := fun f => by
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) f hj_ne_i
    dsimp [S_rem]; linarith
  have hsq : (∑ n : Fin N, T n) ^ 2 = ∑ n : Fin N, ∑ m : Fin N, T n * T m := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => ?_; rw [Finset.mul_sum]
  rw [hsq, hsplit_sum (fun n => ∑ m : Fin N, T n * T m)]
  have hrem_split : ∑ n ∈ S_rem, ∑ m : Fin N, T n * T m =
      (∑ n ∈ S_rem, T n * T i) + (∑ n ∈ S_rem, T n * T j) +
      (∑ n ∈ S_rem, ∑ m ∈ S_rem, T n * T m) := by
    have hinner : ∀ n ∈ S_rem, ∑ m : Fin N, T n * T m =
        T n * T i + T n * T j + ∑ m ∈ S_rem, T n * T m := fun n _ =>
      hsplit_sum (fun m => T n * T m)
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hoff : ∑ n ∈ S_rem, ∑ m ∈ S_rem, T n * T m =
      (∑ n ∈ S_rem, T n * T n) + ∑ p ∈ S_rem.offDiag, T p.1 * T p.2 := by
    have hdiag_eq : S_rem.diag = S_rem.image (fun n => (n, n)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨ha, hab⟩ => ⟨a, ha, rfl, hab⟩,
        fun ⟨_, hn, ha, hb⟩ => ⟨ha ▸ hn, ha.symm.trans hb⟩⟩
    have hdiag_sum : ∑ p ∈ S_rem.diag, T p.1 * T p.2 = ∑ n ∈ S_rem, T n * T n := by
      rw [hdiag_eq, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    rw [← hdiag_sum, ← Finset.sum_union (Finset.disjoint_diag_offDiag S_rem),
      Finset.diag_union_offDiag, ← Finset.sum_product (f := fun p : Fin N × Fin N => T p.1 * T p.2)]
  rw [hrem_split, hoff]; ring

/-- Proposition 5.1 (`Prop: moments of v_ij`, `main.tex:516-533` and Appendix A `main.tex:608-784`):
conditional first and second moments of $v_{ij}$ given $d_{ij} = d \in [0, 2)$ under the
independent uniform opinion and normalized edge-weight moment approximations
\eqref{eqn: weight moment approximations}, with positive edge probability $p > 0$. -/
theorem conditional_moments_of_initialDistanceDeriv
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {N : ℕ} (hN : 2 ≤ N) {φ : ℝ → ℝ}
    (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ Mφ : ℝ, ∀ r, |φ r| ≤ Mφ)
    (hφ_symm : ∀ r ∈ Set.Icc (-2 : ℝ) 2, φ (-r) = φ r)
    {i j : Fin N} (hij : i ≠ j) {d : ℝ} (hd : d ∈ Set.Ico (0 : ℝ) 2)
    {p : ℝ} (hp : 0 < p)
    (xVal : ℝ → Ω → Fin N → ℝ) (ω : ℝ → Ω → Fin N → Fin N → ℝ)
    (hx_i : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ z, xVal x z i = x)
    (hx_j : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ z, xVal x z j = x + d)
    (hx_mem : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n z, xVal x z n ∈ Set.Icc (-1 : ℝ) 1)
    (hx_meas : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n, Measurable (fun z => xVal x z n))
    (hx_unif : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n, n ≠ i → n ≠ j → ∀ h : ℝ → ℝ,
      Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
      ∫ z, h (xVal x z n) ∂ℙ = (1 / 2) * ∫ y in (-1 : ℝ)..1, h y)
    (hω_meas : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, Measurable (fun z => ω x z a b))
    (hω_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, ∃ C : ℝ, ∀ z, |ω x z a b| ≤ C)
    (hindep_all : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d),
      iIndepFun (fun idx : Fin N ⊕ (Fin N × Fin N) => fun z =>
        match idx with
        | Sum.inl n => xVal x z n
        | Sum.inr q => ω x z q.1 q.2) ℙ)
    (hω_mean : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, a ≠ b →
      ∫ z, ω x z a b ∂ℙ = 1 / (N : ℝ))
    (hω_sq : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, a ≠ b →
      ∫ z, (ω x z a b) ^ 2 ∂ℙ = (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) + (1 / (N : ℝ)) ^ 2) :
    ((1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
        ∫ z, normalizedInitialDeriv φ (xVal x z) (ω x z) i j ∂ℙ) =
      conditionalFirstMomentV N φ d ∧
    ((1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
        ∫ z, (normalizedInitialDeriv φ (xVal x z) (ω x z) i j) ^ 2 ∂ℙ) =
      conditionalSecondMomentV N φ p d := by
  classical
  obtain ⟨Mφ, hMφ⟩ := hφ_bdd
  have hMφ_nn : 0 ≤ Mφ := le_trans (abs_nonneg _) (hMφ 0)
  have hφ_neg_d : φ (-d) = φ d := hφ_symm d ⟨by linarith [hd.1], le_of_lt hd.2⟩
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  let S_rem : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hj_ne_i : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hS_rem_card : (S_rem.card : ℝ) = (N : ℝ) - 2 := by
    have hcard : S_rem.card = N - 2 := by
      dsimp [S_rem]
      rw [Finset.card_erase_of_mem hj_ne_i, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard, Nat.cast_sub hN]; norm_num
  have hpoint : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - d),
      (∫ z, normalizedInitialDeriv φ (xVal x z) (ω x z) i j ∂ℙ =
        kernelMomentI φ 1 d x - (2 / (N : ℝ)) * (kernelMomentI φ 1 d x + φ d * d)) ∧
      (∫ z, (normalizedInitialDeriv φ (xVal x z) (ω x z) i j) ^ 2 ∂ℙ =
        (1 / (N : ℝ) ^ 2) * earlyVarianceF N φ d x +
          (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x) := by
    intro x hx
    let Z : Fin N ⊕ (Fin N × Fin N) → Ω → ℝ := fun idx z =>
      match idx with | Sum.inl n => xVal x z n | Sum.inr q => ω x z q.1 q.2
    have hZ_meas : ∀ idx, Measurable (Z idx) := fun idx => by
      cases idx with | inl n => exact hx_meas x hx n | inr q => exact hω_meas x hx q.1 q.2
    have hZ_ind : iIndepFun Z ℙ := hindep_all x hx
    let μ : ℝ := 1 / (N : ℝ)
    let σ2 : ℝ := (4 - 3 * p) / (3 * p * (N : ℝ) ^ 2)
    have hσ2_eq : (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) = σ2 :=
      normalizedWeightVariance_eq (by omega) (ne_of_gt hp)
    let c₀ : ℝ := φ d * d
    let A : ℝ → ℝ := fun y => φ (y - (x + d)) * (y - (x + d))
    let B : ℝ → ℝ := fun y => φ (y - x) * (y - x)
    let D : ℝ → ℝ := fun y => A y - B y
    let T : Ω → Fin N → ℝ := fun z n =>
      ω x z j n * φ (xVal x z n - xVal x z j) * (xVal x z n - xVal x z j) -
      ω x z i n * φ (xVal x z n - xVal x z i) * (xVal x z n - xVal x z i)
    have hTi : ∀ z, T z i = -c₀ * ω x z j i := fun z => by
      dsimp [T, c₀]; rw [hx_i x hx z, hx_j x hx z]
      have h1 : x - (x + d) = -d := by ring
      rw [sub_self, h1, hφ_neg_d]; ring
    have hTj : ∀ z, T z j = -c₀ * ω x z i j := fun z => by
      dsimp [T, c₀]; rw [hx_i x hx z, hx_j x hx z]
      have h1 : x + d - x = d := by ring
      rw [sub_self, h1]; ring
    have hTn_eq : ∀ n ∈ S_rem, ∀ z,
        T z n = ω x z j n * A (xVal x z n) - ω x z i n * B (xVal x z n) := fun n _ z => by
      dsimp [T, A, B]; rw [hx_i x hx z, hx_j x hx z]; ring
    have hA_meas : Measurable A :=
      (hφ_meas.comp (measurable_id.sub measurable_const)).mul (measurable_id.sub measurable_const)
    have hB_meas : Measurable B :=
      (hφ_meas.comp (measurable_id.sub measurable_const)).mul (measurable_id.sub measurable_const)
    have hD_meas : Measurable D := hA_meas.sub hB_meas
    let CA : ℝ := Mφ * (1 + |x + d|)
    let CB : ℝ := Mφ * (1 + |x|)
    have hCA_nn : 0 ≤ CA := by positivity
    have hCB_nn : 0 ≤ CB := by positivity
    have hCA : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |A y| ≤ CA := fun y hy => by
      dsimp [A, CA]; rw [abs_mul]
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      exact mul_le_mul (hMφ _) (by linarith [abs_sub y (x + d)]) (abs_nonneg _) hMφ_nn
    have hCB : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |B y| ≤ CB := fun y hy => by
      dsimp [B, CB]; rw [abs_mul]
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      exact mul_le_mul (hMφ _) (by linarith [abs_sub y x]) (abs_nonneg _) hMφ_nn
    have hunif_icc : ∀ (n : Fin N), n ≠ i → n ≠ j → ∀ (h : ℝ → ℝ),
        Measurable h → (∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, |h y| ≤ C) →
        (∃ C : ℝ, ∀ z, |h (xVal x z n)| ≤ C) ∧
        ∫ z, h (xVal x z n) ∂ℙ = (1 / 2) * ∫ y in (-1 : ℝ)..1, h y := by
      intro n hni hnj h hh ⟨C, hC_nn, hC⟩
      let ht : ℝ → ℝ := fun y => if y ∈ Set.Icc (-1 : ℝ) 1 then h y else 0
      have hht_meas : Measurable ht := hh.ite measurableSet_Icc measurable_const
      have hht_bdd : ∃ C', ∀ y, |ht y| ≤ C' :=
        ⟨C, fun y => by
          dsimp [ht]
          split_ifs with hy
          · exact hC y hy
          · simpa using hC_nn⟩
      refine ⟨⟨C, fun z => hC _ (hx_mem x hx n z)⟩, ?_⟩
      have h1 : ∫ z, h (xVal x z n) ∂ℙ = ∫ z, ht (xVal x z n) ∂ℙ := by
        congr 1; ext z; dsimp [ht]
        split_ifs with hz
        · rfl
        · exact False.elim (hz (hx_mem x hx n z))
      rw [h1, hx_unif x hx n hni hnj ht hht_meas hht_bdd]
      congr 1; refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hy
      dsimp [ht]
      split_ifs with hy'
      · rfl
      · exact False.elim (hy' hy)
    have hD_unif : ∀ n ∈ S_rem,
        (∃ C, ∀ z, |D (xVal x z n)| ≤ C) ∧ ∫ z, D (xVal x z n) ∂ℙ = kernelMomentI φ 1 d x := by
      intro n hn
      obtain ⟨hb, hi_eq⟩ := hunif_icc n (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        (Finset.mem_erase.mp hn).1 D hD_meas
        ⟨CA + CB, add_nonneg hCA_nn hCB_nn, fun y hy => by
          dsimp [D]; linarith [abs_sub (A y) (B y), hCA y hy, hCB y hy]⟩
      refine ⟨hb, hi_eq.trans ?_⟩
      dsimp [kernelMomentI, D, A, B]
      congr 2 with y
      simp only [pow_one, sub_sub]
    have hD2_unif : ∀ n ∈ S_rem,
        (∃ C, ∀ z, |(D (xVal x z n)) ^ 2| ≤ C) ∧
        ∫ z, (D (xVal x z n)) ^ 2 ∂ℙ = kernelMomentI φ 2 d x := by
      intro n hn
      obtain ⟨hb, hi_eq⟩ := hunif_icc n (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        (Finset.mem_erase.mp hn).1 (fun y => (D y) ^ 2) (hD_meas.pow_const 2)
        ⟨(CA + CB) ^ 2, sq_nonneg _, fun y hy => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
            (by dsimp [D]; linarith [abs_sub (A y) (B y), hCA y hy, hCB y hy]) 2⟩
      refine ⟨hb, hi_eq.trans ?_⟩
      dsimp [kernelMomentI, D, A, B]
      congr 2 with y
      simp only [sub_sub]
    have hA2_unif : ∀ n ∈ S_rem,
        (∃ C, ∀ z, |(A (xVal x z n)) ^ 2| ≤ C) ∧
        ∫ z, (A (xVal x z n)) ^ 2 ∂ℙ = kernelSecondMomentJ φ (x + d) := by
      intro n hn
      obtain ⟨hb, hi_eq⟩ := hunif_icc n (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        (Finset.mem_erase.mp hn).1 (fun y => (A y) ^ 2) (hA_meas.pow_const 2)
        ⟨CA ^ 2, sq_nonneg _, fun y hy => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCA y hy) 2⟩
      exact ⟨hb, hi_eq⟩
    have hB2_unif : ∀ n ∈ S_rem,
        (∃ C, ∀ z, |(B (xVal x z n)) ^ 2| ≤ C) ∧
        ∫ z, (B (xVal x z n)) ^ 2 ∂ℙ = kernelSecondMomentJ φ x := by
      intro n hn
      obtain ⟨hb, hi_eq⟩ := hunif_icc n (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        (Finset.mem_erase.mp hn).1 (fun y => (B y) ^ 2) (hB_meas.pow_const 2)
        ⟨CB ^ 2, sq_nonneg _, fun y hy => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCB y hy) 2⟩
      exact ⟨hb, hi_eq⟩
    have hT_meas : ∀ n : Fin N, Measurable (fun z => T z n) := fun n => by
      dsimp [T]
      exact (((hω_meas x hx j n).mul (hφ_meas.comp ((hx_meas x hx n).sub (hx_meas x hx j)))).mul
        ((hx_meas x hx n).sub (hx_meas x hx j))).sub
        (((hω_meas x hx i n).mul (hφ_meas.comp ((hx_meas x hx n).sub (hx_meas x hx i)))).mul
        ((hx_meas x hx n).sub (hx_meas x hx i)))
    have hT_bdd : ∀ n : Fin N, ∃ C, ∀ z, |T z n| ≤ C := fun n => by
      obtain ⟨C1, hC1⟩ := hω_bdd x hx j n
      obtain ⟨C2, hC2⟩ := hω_bdd x hx i n
      refine ⟨|C1| * (Mφ * 2) + |C2| * (Mφ * 2), fun z => ?_⟩
      dsimp [T]
      have hd1 : |xVal x z n - xVal x z j| ≤ 2 := abs_le.mpr
        ⟨by linarith [(hx_mem x hx n z).1, (hx_mem x hx j z).2],
         by linarith [(hx_mem x hx n z).2, (hx_mem x hx j z).1]⟩
      have hd2 : |xVal x z n - xVal x z i| ≤ 2 := abs_le.mpr
        ⟨by linarith [(hx_mem x hx n z).1, (hx_mem x hx i z).2],
         by linarith [(hx_mem x hx n z).2, (hx_mem x hx i z).1]⟩
      have t1 : |ω x z j n * φ (xVal x z n - xVal x z j) * (xVal x z n - xVal x z j)| ≤
          |C1| * (Mφ * 2) := by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul ((hC1 z).trans (le_abs_self _))
          (mul_le_mul (hMφ _) hd1 (abs_nonneg _) hMφ_nn) (by positivity) (abs_nonneg _)
      have t2 : |ω x z i n * φ (xVal x z n - xVal x z i) * (xVal x z n - xVal x z i)| ≤
          |C2| * (Mφ * 2) := by
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul ((hC2 z).trans (le_abs_self _))
          (mul_le_mul (hMφ _) hd2 (abs_nonneg _) hMφ_nn) (by positivity) (abs_nonneg _)
      linarith [abs_sub (ω x z j n * φ (xVal x z n - xVal x z j) * (xVal x z n - xVal x z j))
        (ω x z i n * φ (xVal x z n - xVal x z i) * (xVal x z n - xVal x z i))]
    have hω_bdd_nn : ∀ a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |ω x z a b| ≤ C := fun a b => by
      obtain ⟨C, hC⟩ := hω_bdd x hx a b
      exact ⟨|C|, abs_nonneg _, fun z => (hC z).trans (le_abs_self _)⟩
    have hETi : ∫ z, T z i ∂ℙ = -c₀ * μ := by
      have heq : (fun z => T z i) = fun z => -c₀ * ω x z j i := funext hTi
      rw [heq, integral_const_mul, hω_mean x hx j i hij.symm]
    have hETj : ∫ z, T z j ∂ℙ = -c₀ * μ := by
      have heq : (fun z => T z j) = fun z => -c₀ * ω x z i j := funext hTj
      rw [heq, integral_const_mul, hω_mean x hx i j hij]
    have hETn : ∀ n ∈ S_rem, ∫ z, T z n ∂ℙ = μ * kernelMomentI φ 1 d x := by
      intro n hn
      have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
      have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      have heq : (fun z => T z n) =
          fun z => ω x z j n * A (xVal x z n) - ω x z i n * B (xVal x z n) :=
        funext (hTn_eq n hn)
      have hint_jA : Integrable (fun z => ω x z j n * A (xVal x z n)) ℙ :=
        (integrable_of_meas_bdd (hω_meas x hx j n) (hω_bdd x hx j n)).mul_bdd
          (hA_meas.comp (hx_meas x hx n)).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            simpa [Real.norm_eq_abs] using hCA _ (hx_mem x hx n z))
      have hint_iB : Integrable (fun z => ω x z i n * B (xVal x z n)) ℙ :=
        (integrable_of_meas_bdd (hω_meas x hx i n) (hω_bdd x hx i n)).mul_bdd
          (hB_meas.comp (hx_meas x hx n)).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            simpa [Real.norm_eq_abs] using hCB _ (hx_mem x hx n z))
      have hind_jn : IndepFun (fun z => ω x z j n) (fun z => A (xVal x z n)) ℙ :=
        (hZ_ind.indepFun
          (by simp : (Sum.inr (j, n) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inl n)).comp
          measurable_id hA_meas
      have hind_in : IndepFun (fun z => ω x z i n) (fun z => B (xVal x z n)) ℙ :=
        (hZ_ind.indepFun
          (by simp : (Sum.inr (i, n) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inl n)).comp
          measurable_id hB_meas
      rw [heq, integral_sub hint_jA hint_iB,
        indep_integral_mul hind_jn (hω_meas x hx j n) (hA_meas.comp (hx_meas x hx n)),
        indep_integral_mul hind_in (hω_meas x hx i n) (hB_meas.comp (hx_meas x hx n)),
        hω_mean x hx j n hnj.symm, hω_mean x hx i n hni.symm]
      dsimp [μ]
      have hint_A : Integrable (fun z => A (xVal x z n)) ℙ :=
        integrable_of_meas_bdd (hA_meas.comp (hx_meas x hx n))
          ⟨CA, fun z => hCA _ (hx_mem x hx n z)⟩
      have hint_B : Integrable (fun z => B (xVal x z n)) ℙ :=
        integrable_of_meas_bdd (hB_meas.comp (hx_meas x hx n))
          ⟨CB, fun z => hCB _ (hx_mem x hx n z)⟩
      rw [← mul_sub, ← integral_sub hint_A hint_B]
      exact congrArg (μ * ·) (hD_unif n hn).2
    have hsplit_sum : ∀ f : Fin N → ℝ, ∑ n : Fin N, f n = f i + f j + ∑ n ∈ S_rem, f n :=
      fun f => by
        have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase (Finset.univ.erase i) f hj_ne_i
        dsimp [S_rem]; linarith
    have hfirst : ∫ z, normalizedInitialDeriv φ (xVal x z) (ω x z) i j ∂ℙ =
        kernelMomentI φ 1 d x - (2 / (N : ℝ)) * (kernelMomentI φ 1 d x + φ d * d) := by
      have heq_deriv : (fun z => normalizedInitialDeriv φ (xVal x z) (ω x z) i j) =
          fun z => ∑ n : Fin N, T z n := rfl
      rw [heq_deriv,
        integral_finset_sum_mem _ fun n _ => integrable_of_meas_bdd (hT_meas n) (hT_bdd n),
        hsplit_sum, hETi, hETj, Finset.sum_congr rfl hETn, Finset.sum_const, nsmul_eq_mul,
        hS_rem_card]
      dsimp [μ, c₀]; field_simp [hN0]; ring
    have hprod_int : ∀ a b : Fin N, Integrable (fun z => T z a * T z b) ℙ := fun a b => by
      obtain ⟨Cb, hCb⟩ := hT_bdd b
      exact (integrable_of_meas_bdd (hT_meas a) (hT_bdd a)).mul_bdd
        (hT_meas b).aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hCb z)
    have hTi_Ti : ∫ z, T z i * T z i ∂ℙ = c₀ ^ 2 * (σ2 + μ ^ 2) := by
      have heq : (fun z => T z i * T z i) = fun z => c₀ ^ 2 * (ω x z j i) ^ 2 := by
        ext z; rw [hTi z]; ring
      rw [heq, integral_const_mul, hω_sq x hx j i hij.symm, hσ2_eq]
    have hTj_Tj : ∫ z, T z j * T z j ∂ℙ = c₀ ^ 2 * (σ2 + μ ^ 2) := by
      have heq : (fun z => T z j * T z j) = fun z => c₀ ^ 2 * (ω x z i j) ^ 2 := by
        ext z; rw [hTj z]; ring
      rw [heq, integral_const_mul, hω_sq x hx i j hij, hσ2_eq]
    have hTi_Tj : ∫ z, T z i * T z j ∂ℙ = c₀ ^ 2 * μ ^ 2 := by
      have heq : (fun z => T z i * T z j) = fun z => c₀ ^ 2 * (ω x z j i * ω x z i j) := by
        ext z; rw [hTi z, hTj z]; ring
      have hne_idx : (Sum.inr (j, i) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inr (i, j) := by
        intro h; exact hij (Prod.mk.inj (Sum.inr.inj h)).2
      rw [heq, integral_const_mul,
        indep_integral_mul (hZ_ind.indepFun hne_idx) (hω_meas x hx j i) (hω_meas x hx i j),
        hω_mean x hx j i hij.symm, hω_mean x hx i j hij]
      ring
    -- Helper for Cases 1–4 cross terms: ω x z a b * T z n when (a, b) ∉ {(j, n), (i, n)}
    have hω_Tn_cross : ∀ (a b n : Fin N), n ∈ S_rem → a ≠ b →
        (a, b) ≠ (j, n) → (a, b) ≠ (i, n) →
        ∫ z, ω x z a b * T z n ∂ℙ = μ ^ 2 * kernelMomentI φ 1 d x := by
      intro a b n hn hab hab_jn hab_in
      let S₁ : Finset (Fin N ⊕ (Fin N × Fin N)) := {Sum.inr (a, b)}
      let S₂ : Finset (Fin N ⊕ (Fin N × Fin N)) := {Sum.inr (j, n), Sum.inr (i, n), Sum.inl n}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_singleton_left]
        simp [S₂, hab_jn, hab_in]
      let g₁ : (↥S₁ → ℝ) → ℝ := fun u => u ⟨Sum.inr (a, b), Finset.mem_singleton_self _⟩
      let g₂ : (↥S₂ → ℝ) → ℝ := fun u =>
        u ⟨Sum.inr (j, n), by simp [S₂]⟩ * A (u ⟨Sum.inl n, by simp [S₂]⟩) -
        u ⟨Sum.inr (i, n), by simp [S₂]⟩ * B (u ⟨Sum.inl n, by simp [S₂]⟩)
      have hg₁_meas : Measurable g₁ := measurable_pi_apply _
      have hg₂_meas : Measurable g₂ :=
        ((measurable_pi_apply _).mul (hA_meas.comp (measurable_pi_apply _))).sub
          ((measurable_pi_apply _).mul (hB_meas.comp (measurable_pi_apply _)))
      have hind_T : IndepFun (fun z => ω x z a b) (fun z => T z n) ℙ := by
        have hcomp := (hZ_ind.indepFun_finset S₁ S₂ hdisj hZ_meas).comp hg₁_meas hg₂_meas
        have heq₁ : (g₁ ∘ fun z (idx : S₁) => Z idx.1 z) = fun z => ω x z a b := rfl
        have heq₂ : (g₂ ∘ fun z (idx : S₂) => Z idx.1 z) = fun z => T z n := by
          ext z; dsimp [g₂, Z]; exact (hTn_eq n hn z).symm
        rwa [heq₁, heq₂] at hcomp
      rw [indep_integral_mul hind_T (hω_meas x hx a b) (hT_meas n),
        hω_mean x hx a b hab, hETn n hn]
      ring
    have hTi_Tn : ∀ n ∈ S_rem, ∫ z, T z i * T z n ∂ℙ = -c₀ * μ ^ 2 * kernelMomentI φ 1 d x := by
      intro n hn
      have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      have heq : (fun z => T z i * T z n) = fun z => (-c₀) * (ω x z j i * T z n) := by
        ext z; rw [hTi z]; ring
      rw [heq, integral_const_mul,
        hω_Tn_cross j i n hn hij.symm (fun h => hni (Prod.mk.inj h).2.symm)
          (fun h => hij (Prod.mk.inj h).1.symm)]
      ring
    have hTj_Tn : ∀ n ∈ S_rem, ∫ z, T z j * T z n ∂ℙ = -c₀ * μ ^ 2 * kernelMomentI φ 1 d x := by
      intro n hn
      have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
      have heq : (fun z => T z j * T z n) = fun z => (-c₀) * (ω x z i j * T z n) := by
        ext z; rw [hTj z]; ring
      rw [heq, integral_const_mul,
        hω_Tn_cross i j n hn hij (fun h => hij (Prod.mk.inj h).1)
          (fun h => hnj (Prod.mk.inj h).2.symm)]
      ring
    have hcase1 : ∫ z, ∑ m : Fin N, T z i * T z m ∂ℙ =
        c₀ ^ 2 * σ2 + μ ^ 2 * c₀ * (2 * c₀ - ((N : ℝ) - 2) * kernelMomentI φ 1 d x) := by
      rw [integral_finset_sum_mem _ fun m _ => hprod_int i m, hsplit_sum, hTi_Ti, hTi_Tj,
        Finset.sum_congr rfl hTi_Tn, Finset.sum_const, nsmul_eq_mul, hS_rem_card]
      ring
    have hcase2 : ∫ z, ∑ m : Fin N, T z j * T z m ∂ℙ =
        c₀ ^ 2 * σ2 + μ ^ 2 * c₀ * (2 * c₀ - ((N : ℝ) - 2) * kernelMomentI φ 1 d x) := by
      rw [integral_finset_sum_mem _ fun m _ => hprod_int j m, hsplit_sum]
      have hTj_Ti : ∫ z, T z j * T z i ∂ℙ = c₀ ^ 2 * μ ^ 2 := by
        have heq : (fun z => T z j * T z i) = fun z => T z i * T z j := by ext z; ring
        rw [heq, hTi_Tj]
      rw [hTj_Ti, hTj_Tj, Finset.sum_congr rfl hTj_Tn, Finset.sum_const, nsmul_eq_mul, hS_rem_card]
      ring
    have hcase3 : ∫ z, ∑ n ∈ S_rem, T z n * T z i ∂ℙ =
        -μ ^ 2 * c₀ * ((N : ℝ) - 2) * kernelMomentI φ 1 d x := by
      rw [integral_finset_sum_mem _ fun n _ => hprod_int n i]
      have hcomm : ∀ n ∈ S_rem, ∫ z, T z n * T z i ∂ℙ = -c₀ * μ ^ 2 * kernelMomentI φ 1 d x :=
        fun n hn => by
          have heq : (fun z => T z n * T z i) = fun z => T z i * T z n := by ext z; ring
          rw [heq, hTi_Tn n hn]
      rw [Finset.sum_congr rfl hcomm, Finset.sum_const, nsmul_eq_mul, hS_rem_card]; ring
    have hcase4 : ∫ z, ∑ n ∈ S_rem, T z n * T z j ∂ℙ =
        -μ ^ 2 * c₀ * ((N : ℝ) - 2) * kernelMomentI φ 1 d x := by
      rw [integral_finset_sum_mem _ fun n _ => hprod_int n j]
      have hcomm : ∀ n ∈ S_rem, ∫ z, T z n * T z j ∂ℙ = -c₀ * μ ^ 2 * kernelMomentI φ 1 d x :=
        fun n hn => by
          have heq : (fun z => T z n * T z j) = fun z => T z j * T z n := by ext z; ring
          rw [heq, hTj_Tn n hn]
      rw [Finset.sum_congr rfl hcomm, Finset.sum_const, nsmul_eq_mul, hS_rem_card]; ring
    have hcase5 : ∫ z, ∑ n ∈ S_rem, T z n * T z n ∂ℙ =
        ((N : ℝ) - 2) * σ2 * (kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x) +
        ((N : ℝ) - 2) * μ ^ 2 * kernelMomentI φ 2 d x := by
      rw [integral_finset_sum_mem _ fun n _ => hprod_int n n]
      have hdiag : ∀ n ∈ S_rem, ∫ z, T z n * T z n ∂ℙ =
          σ2 * (kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x) +
          μ ^ 2 * kernelMomentI φ 2 d x := by
        intro n hn
        have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
        have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have heq : (fun z => T z n * T z n) = fun z =>
            (ω x z j n) ^ 2 * (A (xVal x z n)) ^ 2 -
            2 * ((ω x z j n * ω x z i n) * (A (xVal x z n) * B (xVal x z n))) +
            (ω x z i n) ^ 2 * (B (xVal x z n)) ^ 2 := by
          ext z; rw [hTn_eq n hn z]; ring
        obtain ⟨Cωj, hCωj_nn, hCωj⟩ := hω_bdd_nn j n
        obtain ⟨Cωi, hCωi_nn, hCωi⟩ := hω_bdd_nn i n
        have hbωj2 : ∃ C, ∀ z, |(ω x z j n) ^ 2| ≤ C :=
          ⟨Cωj ^ 2, fun z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCωj z) 2⟩
        have hbωi2 : ∃ C, ∀ z, |(ω x z i n) ^ 2| ≤ C :=
          ⟨Cωi ^ 2, fun z => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hCωi z) 2⟩
        have hbωji : ∃ C, ∀ z, |ω x z j n * ω x z i n| ≤ C :=
          ⟨Cωj * Cωi, fun z => by
            rw [abs_mul]; exact mul_le_mul (hCωj z) (hCωi z) (abs_nonneg _) hCωj_nn⟩
        have hbAB : ∃ C, ∀ z, |A (xVal x z n) * B (xVal x z n)| ≤ C :=
          ⟨CA * CB, fun z => by
            rw [abs_mul]
            exact mul_le_mul (hCA _ (hx_mem x hx n z)) (hCB _ (hx_mem x hx n z))
              (abs_nonneg _) hCA_nn⟩
        have hmωj2 : Measurable (fun z => (ω x z j n) ^ 2) := (hω_meas x hx j n).pow_const 2
        have hmωi2 : Measurable (fun z => (ω x z i n) ^ 2) := (hω_meas x hx i n).pow_const 2
        have hmωji : Measurable (fun z => ω x z j n * ω x z i n) :=
          (hω_meas x hx j n).mul (hω_meas x hx i n)
        have hmA2 : Measurable (fun z => (A (xVal x z n)) ^ 2) :=
          (hA_meas.comp (hx_meas x hx n)).pow_const 2
        have hmB2 : Measurable (fun z => (B (xVal x z n)) ^ 2) :=
          (hB_meas.comp (hx_meas x hx n)).pow_const 2
        have hmAB : Measurable (fun z => A (xVal x z n) * B (xVal x z n)) :=
          (hA_meas.comp (hx_meas x hx n)).mul (hB_meas.comp (hx_meas x hx n))
        have hne_idx : (Sum.inr (j, n) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inr (i, n) := by
          intro h; exact hij (Prod.mk.inj (Sum.inr.inj h)).1.symm
        let S₁ : Finset (Fin N ⊕ (Fin N × Fin N)) := {Sum.inr (j, n), Sum.inr (i, n)}
        let S₂ : Finset (Fin N ⊕ (Fin N × Fin N)) := {Sum.inl n}
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_singleton_right]; simp [S₁]
        let f₁ : (↥S₁ → ℝ) → ℝ := fun u =>
          u ⟨Sum.inr (j, n), by simp [S₁]⟩ * u ⟨Sum.inr (i, n), by simp [S₁]⟩
        let f₂ : (↥S₂ → ℝ) → ℝ := fun u =>
          A (u ⟨Sum.inl n, by simp [S₂]⟩) * B (u ⟨Sum.inl n, by simp [S₂]⟩)
        have hf₁_meas : Measurable f₁ := (measurable_pi_apply _).mul (measurable_pi_apply _)
        have hf₂_meas : Measurable f₂ :=
          (hA_meas.comp (measurable_pi_apply _)).mul (hB_meas.comp (measurable_pi_apply _))
        have hind_ji_x : IndepFun (fun z => ω x z j n * ω x z i n)
            (fun z => A (xVal x z n) * B (xVal x z n)) ℙ := by
          have hcomp := (hZ_ind.indepFun_finset S₁ S₂ hdisj hZ_meas).comp hf₁_meas hf₂_meas
          have heq₁ : (f₁ ∘ fun z (idx : S₁) => Z idx.1 z) =
              fun z => ω x z j n * ω x z i n := rfl
          have heq₂ : (f₂ ∘ fun z (idx : S₂) => Z idx.1 z) =
              fun z => A (xVal x z n) * B (xVal x z n) := rfl
          rwa [heq₁, heq₂] at hcomp
        have hint_j2 : Integrable (fun z => (ω x z j n) ^ 2 * (A (xVal x z n)) ^ 2) ℙ :=
          (integrable_of_meas_bdd hmωj2 hbωj2).mul_bdd hmA2.aestronglyMeasurable
            (Eventually.of_forall fun z => by
              simpa [Real.norm_eq_abs] using (hA2_unif n hn).1.choose_spec z)
        have hint_ji : Integrable (fun z =>
            (ω x z j n * ω x z i n) * (A (xVal x z n) * B (xVal x z n))) ℙ :=
          (integrable_of_meas_bdd hmωji hbωji).mul_bdd hmAB.aestronglyMeasurable
            (Eventually.of_forall fun z => by
              simpa [Real.norm_eq_abs] using hbAB.choose_spec z)
        have hint_i2 : Integrable (fun z => (ω x z i n) ^ 2 * (B (xVal x z n)) ^ 2) ℙ :=
          (integrable_of_meas_bdd hmωi2 hbωi2).mul_bdd hmB2.aestronglyMeasurable
            (Eventually.of_forall fun z => by
              simpa [Real.norm_eq_abs] using (hB2_unif n hn).1.choose_spec z)
        have hint_sub : Integrable (fun z =>
            (ω x z j n) ^ 2 * (A (xVal x z n)) ^ 2 -
            2 * ((ω x z j n * ω x z i n) * (A (xVal x z n) * B (xVal x z n)))) ℙ :=
          hint_j2.sub (hint_ji.const_mul 2)
        have hind_j2_A2 : IndepFun (fun z => (ω x z j n) ^ 2)
            (fun z => (A (xVal x z n)) ^ 2) ℙ :=
          (hZ_ind.indepFun
            (by simp : (Sum.inr (j, n) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inl n)).comp
            (measurable_id.pow_const 2) (hA_meas.pow_const 2)
        have hind_i2_B2 : IndepFun (fun z => (ω x z i n) ^ 2)
            (fun z => (B (xVal x z n)) ^ 2) ℙ :=
          (hZ_ind.indepFun
            (by simp : (Sum.inr (i, n) : Fin N ⊕ (Fin N × Fin N)) ≠ Sum.inl n)).comp
            (measurable_id.pow_const 2) (hB_meas.pow_const 2)
        have hind_ji_ω : IndepFun (fun z => ω x z j n) (fun z => ω x z i n) ℙ :=
          hZ_ind.indepFun hne_idx
        rw [heq, integral_add hint_sub hint_i2, integral_sub hint_j2 (hint_ji.const_mul 2),
          integral_const_mul,
          indep_integral_mul hind_j2_A2 hmωj2 hmA2,
          indep_integral_mul hind_ji_x hmωji hmAB,
          indep_integral_mul hind_i2_B2 hmωi2 hmB2,
          indep_integral_mul hind_ji_ω (hω_meas x hx j n) (hω_meas x hx i n),
          hω_sq x hx j n hnj.symm, hω_sq x hx i n hni.symm, hσ2_eq,
          hω_mean x hx j n hnj.symm, hω_mean x hx i n hni.symm,
          (hA2_unif n hn).2, (hB2_unif n hn).2]
        have hD2_expand : kernelMomentI φ 2 d x =
            kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x -
              2 * ∫ z, A (xVal x z n) * B (xVal x z n) ∂ℙ := by
          have h1 := (hD2_unif n hn).2
          have h2 : (fun z => (D (xVal x z n)) ^ 2) = fun z =>
              (A (xVal x z n)) ^ 2 + (B (xVal x z n)) ^ 2 -
              2 * (A (xVal x z n) * B (xVal x z n)) := by ext z; dsimp [D]; ring
          have hint_A2 := integrable_of_meas_bdd hmA2 (hA2_unif n hn).1
          have hint_B2 := integrable_of_meas_bdd hmB2 (hB2_unif n hn).1
          have hint_AB := integrable_of_meas_bdd hmAB hbAB
          have hint_AB2 : Integrable
              (fun z => (A (xVal x z n)) ^ 2 + (B (xVal x z n)) ^ 2) ℙ := hint_A2.add hint_B2
          rw [h2, integral_sub hint_AB2 (hint_AB.const_mul 2),
            integral_add hint_A2 hint_B2, integral_const_mul,
            (hA2_unif n hn).2, (hB2_unif n hn).2] at h1
          linarith
        dsimp [μ]; rw [hD2_expand]; ring
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul, hS_rem_card]; ring
    have hcase6 : ∫ z, ∑ q ∈ S_rem.offDiag, T z q.1 * T z q.2 ∂ℙ =
        ((N : ℝ) - 2) * ((N : ℝ) - 3) * μ ^ 2 * (kernelMomentI φ 1 d x) ^ 2 := by
      rw [integral_finset_sum_mem _ fun q _ => hprod_int q.1 q.2]
      have hoff_term : ∀ q ∈ S_rem.offDiag,
          ∫ z, T z q.1 * T z q.2 ∂ℙ = μ ^ 2 * (kernelMomentI φ 1 d x) ^ 2 := by
        intro q hq
        obtain ⟨hq1, hq2, hq_ne⟩ := Finset.mem_offDiag.mp hq
        let S₁ : Finset (Fin N ⊕ (Fin N × Fin N)) :=
          {Sum.inr (j, q.1), Sum.inr (i, q.1), Sum.inl q.1}
        let S₂ : Finset (Fin N ⊕ (Fin N × Fin N)) :=
          {Sum.inr (j, q.2), Sum.inr (i, q.2), Sum.inl q.2}
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
          rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with h | h | h <;>
            simp [hq_ne] at h
        let f₁ : (↥S₁ → ℝ) → ℝ := fun u =>
          u ⟨Sum.inr (j, q.1), by simp [S₁]⟩ * A (u ⟨Sum.inl q.1, by simp [S₁]⟩) -
          u ⟨Sum.inr (i, q.1), by simp [S₁]⟩ * B (u ⟨Sum.inl q.1, by simp [S₁]⟩)
        let f₂ : (↥S₂ → ℝ) → ℝ := fun u =>
          u ⟨Sum.inr (j, q.2), by simp [S₂]⟩ * A (u ⟨Sum.inl q.2, by simp [S₂]⟩) -
          u ⟨Sum.inr (i, q.2), by simp [S₂]⟩ * B (u ⟨Sum.inl q.2, by simp [S₂]⟩)
        have hf₁_meas : Measurable f₁ :=
          ((measurable_pi_apply _).mul (hA_meas.comp (measurable_pi_apply _))).sub
            ((measurable_pi_apply _).mul (hB_meas.comp (measurable_pi_apply _)))
        have hf₂_meas : Measurable f₂ :=
          ((measurable_pi_apply _).mul (hA_meas.comp (measurable_pi_apply _))).sub
            ((measurable_pi_apply _).mul (hB_meas.comp (measurable_pi_apply _)))
        have hind_T : IndepFun (fun z => T z q.1) (fun z => T z q.2) ℙ := by
          have hcomp := (hZ_ind.indepFun_finset S₁ S₂ hdisj hZ_meas).comp hf₁_meas hf₂_meas
          have heq₁ : (f₁ ∘ fun z (idx : S₁) => Z idx.1 z) = fun z => T z q.1 := by
            ext z; dsimp [f₁, Z]; exact (hTn_eq q.1 hq1 z).symm
          have heq₂ : (f₂ ∘ fun z (idx : S₂) => Z idx.1 z) = fun z => T z q.2 := by
            ext z; dsimp [f₂, Z]; exact (hTn_eq q.2 hq2 z).symm
          rwa [heq₁, heq₂] at hcomp
        rw [indep_integral_mul hind_T (hT_meas q.1) (hT_meas q.2), hETn q.1 hq1, hETn q.2 hq2]
        ring
      have hoff_card : (S_rem.offDiag.card : ℝ) = ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
        rw [Finset.offDiag_card]
        have hcard : S_rem.card = N - 2 := by
          dsimp [S_rem]
          rw [Finset.card_erase_of_mem hj_ne_i, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [hcard]
        by_cases hN3 : 3 ≤ N
        · have h23 : N - 2 - 1 = N - 3 := by omega
          have hsub1 : (N - 2) * (N - 2) - (N - 2) = (N - 2) * (N - 3) := by
            calc (N - 2) * (N - 2) - (N - 2)
                = (N - 2) * (N - 2) - (N - 2) * 1 := by simp
              _ = (N - 2) * (N - 2 - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
              _ = (N - 2) * (N - 3) := by rw [h23]
          rw [hsub1, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sub hN3]; norm_num
        · have hN2 : N = 2 := by omega
          subst hN2; norm_num
      rw [Finset.sum_congr rfl hoff_term, Finset.sum_const, nsmul_eq_mul, hoff_card]; ring
    have hsecond : ∫ z, (normalizedInitialDeriv φ (xVal x z) (ω x z) i j) ^ 2 ∂ℙ =
        (1 / (N : ℝ) ^ 2) * earlyVarianceF N φ d x +
          (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x := by
      have heq_sq : (fun z => (normalizedInitialDeriv φ (xVal x z) (ω x z) i j) ^ 2) =
          fun z =>
            ((((∑ m : Fin N, T z i * T z m) + (∑ m : Fin N, T z j * T z m)) +
              (∑ n ∈ S_rem, T z n * T z i)) + (∑ n ∈ S_rem, T z n * T z j)) +
            ((∑ n ∈ S_rem, T z n * T z n) + (∑ q ∈ S_rem.offDiag, T z q.1 * T z q.2)) := by
        ext z; dsimp [normalizedInitialDeriv]
        rw [sum_sq_six_cases hij (T z)]; dsimp [S_rem]; ring
      have hint_1 : Integrable (fun z => ∑ m : Fin N, T z i * T z m) ℙ :=
        integrable_finset_sum_mem _ fun m _ => hprod_int i m
      have hint_2 : Integrable (fun z => ∑ m : Fin N, T z j * T z m) ℙ :=
        integrable_finset_sum_mem _ fun m _ => hprod_int j m
      have hint_3 : Integrable (fun z => ∑ n ∈ S_rem, T z n * T z i) ℙ :=
        integrable_finset_sum_mem _ fun n _ => hprod_int n i
      have hint_4 : Integrable (fun z => ∑ n ∈ S_rem, T z n * T z j) ℙ :=
        integrable_finset_sum_mem _ fun n _ => hprod_int n j
      have hint_5 : Integrable (fun z => ∑ n ∈ S_rem, T z n * T z n) ℙ :=
        integrable_finset_sum_mem _ fun n _ => hprod_int n n
      have hint_6 : Integrable (fun z => ∑ q ∈ S_rem.offDiag, T z q.1 * T z q.2) ℙ :=
        integrable_finset_sum_mem _ fun q _ => hprod_int q.1 q.2
      have hint_12 : Integrable (fun z =>
          (∑ m : Fin N, T z i * T z m) + (∑ m : Fin N, T z j * T z m)) ℙ :=
        hint_1.add hint_2
      have hint_123 : Integrable (fun z =>
          ((∑ m : Fin N, T z i * T z m) + (∑ m : Fin N, T z j * T z m)) +
          (∑ n ∈ S_rem, T z n * T z i)) ℙ :=
        hint_12.add hint_3
      have hint_1234 : Integrable (fun z =>
          (((∑ m : Fin N, T z i * T z m) + (∑ m : Fin N, T z j * T z m)) +
          (∑ n ∈ S_rem, T z n * T z i)) + (∑ n ∈ S_rem, T z n * T z j)) ℙ :=
        hint_123.add hint_4
      have hint_56 : Integrable (fun z =>
          (∑ n ∈ S_rem, T z n * T z n) + (∑ q ∈ S_rem.offDiag, T z q.1 * T z q.2)) ℙ :=
        hint_5.add hint_6
      rw [heq_sq, integral_add hint_1234 hint_56, integral_add hint_123 hint_4,
        integral_add hint_12 hint_3, integral_add hint_1 hint_2, integral_add hint_5 hint_6,
        hcase1, hcase2, hcase3, hcase4, hcase5, hcase6, hσ2_eq]
      dsimp [earlyVarianceF, earlyVarianceG, μ, c₀]; ring
    exact ⟨hfirst, hsecond⟩
  refine ⟨?_, ?_⟩
  · congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [hd.1, hd.2])] at hx
    exact (hpoint x hx).1
  · congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [hd.1, hd.2])] at hx
    exact (hpoint x hx).2

/-- Vanishing of the network-variance contribution $N^{-2}(4/(3p) - 1) g(d, x) \to 0$ as
$N \to \infty$ for $p > 0$ (`main.tex:540-544`). -/
theorem network_variance_term_tendsto_zero (φ : ℝ → ℝ) {p : ℝ} (hp : 0 < p) (d x : ℝ) :
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x)
      atTop (𝓝 0) := by
  let c₁ : ℝ := ((4 - 3 * p) / (3 * p)) * (2 * (φ d * d) ^ 2)
  let c₂ : ℝ := ((4 - 3 * p) / (3 * p)) *
    (kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x)
  have heq : (fun N : ℕ =>
      (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x) =
      fun N : ℕ => c₁ * ((N : ℝ)⁻¹) ^ 2 + c₂ * ((N : ℝ)⁻¹ - 2 * ((N : ℝ)⁻¹) ^ 2) := by
    ext N
    dsimp [earlyVarianceG, c₁, c₂]
    by_cases hN : N = 0
    · subst hN; simp
    · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      field_simp [hN', ne_of_gt hp]
  rw [heq]
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have h1 : Tendsto (fun N : ℕ => c₁ * ((N : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using hinv2.const_mul c₁
  have h2 : Tendsto (fun N : ℕ => c₂ * ((N : ℝ)⁻¹ - 2 * ((N : ℝ)⁻¹) ^ 2)) atTop (𝓝 0) := by
    simpa using (hinv.sub (hinv2.const_mul 2)).const_mul c₂
  simpa using h1.add h2

/-- Erroneous Appendix A formula (`main.tex:758, 766`) for the network-variance coefficient $g$,
which repeats $(\phi_{ij} d_{ij})^2$ across Cases 3 and 4 (`main.tex:697, 707`). -/
@[expose] noncomputable def earlyVarianceGAppendixA (N : ℕ) (φ : ℝ → ℝ) (d x : ℝ) : ℝ :=
  4 * (φ d * d) ^ 2 + ((N : ℝ) - 2) * (kernelSecondMomentJ φ (x + d) + kernelSecondMomentJ φ x)

/-- Discrepancy between Appendix A (`main.tex:697, 707, 758, 766`) and Proposition 5.1
(`main.tex:530`): the exact six-case variance decomposition gives coefficient
$2(\phi_{ij} d_{ij})^2$ (Cases 1 and 2 contribute $(\phi_{ij} d_{ij})^2$ each, while Cases 3
and 4 contribute $0$), so `earlyVarianceGAppendixA` exceeds `earlyVarianceG` by
$2(\phi_{ij} d_{ij})^2$, causing the full network-variance term to differ whenever $N \ne 0$,
$\phi(d) d \ne 0$, and $4 / (3p) - 1 \ne 0$. -/
theorem earlyVarianceG_appendixA_discrepancy {N : ℕ} (hN : N ≠ 0) (φ : ℝ → ℝ) {p d x : ℝ}
    (hφd : φ d * d ≠ 0) (hp_var : 4 / (3 * p) - 1 ≠ 0) :
    earlyVarianceGAppendixA N φ d x - earlyVarianceG N φ d x = 2 * (φ d * d) ^ 2 ∧
    earlyVarianceG N φ d x < earlyVarianceGAppendixA N φ d x ∧
    (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceGAppendixA N φ d x ≠
      (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) * earlyVarianceG N φ d x := by
  have hdiff : earlyVarianceGAppendixA N φ d x - earlyVarianceG N φ d x = 2 * (φ d * d) ^ 2 := by
    dsimp [earlyVarianceGAppendixA, earlyVarianceG]; ring
  have hpos : 0 < 2 * (φ d * d) ^ 2 := mul_pos two_pos (sq_pos_of_ne_zero hφd)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  refine ⟨hdiff, by linarith, ?_⟩
  intro heq
  have hzero : (1 / (N : ℝ) ^ 2) * (4 / (3 * p) - 1) *
      (earlyVarianceGAppendixA N φ d x - earlyVarianceG N φ d x) = 0 := by linarith
  rw [hdiff] at hzero
  rcases mul_eq_zero.mp hzero with h1 | h2
  · rcases mul_eq_zero.mp h1 with hN2 | hpv
    · exact one_div_ne_zero (pow_ne_zero 2 hN') hN2
    · exact hp_var hpv
  · linarith

private noncomputable def nonvacUnifMeasure : Measure ℝ :=
  (ENNReal.ofReal (1 / 2)) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private noncomputable def nonvacEdgeMeasure : Measure ℝ :=
  (ENNReal.ofReal (5 / 8)) • Measure.dirac 0 + (ENNReal.ofReal (3 / 8)) • Measure.dirac (8 / 9)

private noncomputable def nonvacCoordMeasure : Fin 3 ⊕ (Fin 3 × Fin 3) → Measure ℝ
  | Sum.inl _ => nonvacUnifMeasure
  | Sum.inr _ => nonvacEdgeMeasure

private lemma isProbabilityMeasure_nonvacUnif : IsProbabilityMeasure nonvacUnifMeasure := by
  rw [isProbabilityMeasure_iff]
  simp only [nonvacUnifMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma isProbabilityMeasure_nonvacEdge : IsProbabilityMeasure nonvacEdgeMeasure := by
  rw [isProbabilityMeasure_iff]
  simp only [nonvacEdgeMeasure, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma isProbabilityMeasure_nonvacCoord (idx : Fin 3 ⊕ (Fin 3 × Fin 3)) :
    IsProbabilityMeasure (nonvacCoordMeasure idx) := by
  cases idx with
  | inl _ => exact isProbabilityMeasure_nonvacUnif
  | inr _ => exact isProbabilityMeasure_nonvacEdge

private lemma integral_nonvacEdge {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u, f u ∂nonvacEdgeMeasure = (5 / 8 : ℝ) * f 0 + (3 / 8 : ℝ) * f (8 / 9) := by
  have hint0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac (by simp)
  have hint1 : Integrable f (Measure.dirac (8 / 9 : ℝ)) := integrable_dirac (by simp)
  have hs0 : Integrable f ((ENNReal.ofReal (5 / 8)) • Measure.dirac (0 : ℝ)) :=
    hint0.smul_measure ENNReal.ofReal_ne_top
  have hs1 : Integrable f ((ENNReal.ofReal (3 / 8)) • Measure.dirac (8 / 9 : ℝ)) :=
    hint1.smul_measure ENNReal.ofReal_ne_top
  rw [nonvacEdgeMeasure, integral_add_measure hs0 hs1,
    integral_smul_measure, integral_smul_measure,
    integral_dirac' f 0 hf.stronglyMeasurable,
    integral_dirac' f (8 / 9) hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, smul_eq_mul]

/-- Joint non-vacuity witness for Proposition 5.1 (`conditional_moments_of_initialDistanceDeriv`):
there exists a concrete probability space `Ω` (a finite product of $\mathrm{Uniform}[-1, 1]$
opinion coordinates and two-point edge-weight laws on $[0, 1]$) with $N = 3$, $i = 0$, $j = 1$,
$d = 1$, $p = 1/2$, and $\phi \equiv 1$ satisfying all hypotheses of Proposition 5.1
simultaneously. -/
theorem conditional_moments_nonvacuous :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (xVal : ℝ → Ω → Fin 3 → ℝ) (ω : ℝ → Ω → Fin 3 → Fin 3 → ℝ),
      let φ : ℝ → ℝ := fun _ => 1
      let d : ℝ := 1
      let p : ℝ := 1 / 2
      let i : Fin 3 := 0
      let j : Fin 3 := 1
      Measurable φ ∧
      (∃ Mφ : ℝ, ∀ r, |φ r| ≤ Mφ) ∧
      (∀ r ∈ Set.Icc (-2 : ℝ) 2, φ (-r) = φ r) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ z, xVal x z i = x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ z, xVal x z j = x + d) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n z, xVal x z n ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n, Measurable (fun z => xVal x z n)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ n, n ≠ i → n ≠ j → ∀ h : ℝ → ℝ,
        Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
        ∫ z, h (xVal x z n) ∂ℙ = (1 / 2) * ∫ y in (-1 : ℝ)..1, h y) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, Measurable (fun z => ω x z a b)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, ∃ C : ℝ, ∀ z, |ω x z a b| ≤ C) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d),
        iIndepFun (fun idx : Fin 3 ⊕ (Fin 3 × Fin 3) => fun z =>
          match idx with
          | Sum.inl n => xVal x z n
          | Sum.inr q => ω x z q.1 q.2) ℙ) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, a ≠ b →
        ∫ z, ω x z a b ∂ℙ = 1 / (3 : ℝ)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) (1 - d), ∀ a b, a ≠ b →
        ∫ z, (ω x z a b) ^ 2 ∂ℙ =
          (1 / (3 : ℝ) ^ 2) * (4 / (3 * p) - 1) + (1 / (3 : ℝ)) ^ 2) ∧
      (((1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
          ∫ z, normalizedInitialDeriv φ (xVal x z) (ω x z) i j ∂ℙ) =
        conditionalFirstMomentV 3 φ d ∧
       ((1 / (2 - d)) * ∫ x in (-1 : ℝ)..(1 - d),
          ∫ z, (normalizedInitialDeriv φ (xVal x z) (ω x z) i j) ^ 2 ∂ℙ) =
        conditionalSecondMomentV 3 φ p d) := by
  let Ω := Fin 3 ⊕ (Fin 3 × Fin 3) → ℝ
  let _instProbCoord : ∀ idx, IsProbabilityMeasure (nonvacCoordMeasure idx) :=
    isProbabilityMeasure_nonvacCoord
  let instMS : MeasureSpace Ω := { volume := Measure.pi nonvacCoordMeasure }
  have hP : IsProbabilityMeasure (ℙ : Measure Ω) := by
    change IsProbabilityMeasure (Measure.pi nonvacCoordMeasure)
    exact Measure.pi.instIsProbabilityMeasure nonvacCoordMeasure
  let clampIcc : ℝ → ℝ := fun u => if u ∈ Set.Icc (-1 : ℝ) 1 then u else 0
  let clampUnit : ℝ → ℝ := fun u => if u ∈ Set.Icc (0 : ℝ) 1 then u else 0
  have hclampIcc_meas : Measurable clampIcc :=
    measurable_id.ite measurableSet_Icc measurable_const
  have hclampUnit_meas : Measurable clampUnit :=
    measurable_id.ite measurableSet_Icc measurable_const
  have hclampIcc_mem : ∀ u, clampIcc u ∈ Set.Icc (-1 : ℝ) 1 := fun u => by
    dsimp [clampIcc]
    split_ifs with hu
    · exact hu
    · norm_num
  have hclampUnit_mem : ∀ u, clampUnit u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
    dsimp [clampUnit]
    split_ifs with hu
    · exact hu
    · norm_num
  let xVal : ℝ → Ω → Fin 3 → ℝ := fun x z n =>
    if n = 0 then x else if n = 1 then x + 1 else clampIcc (z (Sum.inl n))
  let ω : ℝ → Ω → Fin 3 → Fin 3 → ℝ := fun _ z a b => clampUnit (z (Sum.inr (a, b)))
  have hφ_meas : Measurable (fun _ : ℝ => (1 : ℝ)) := measurable_const
  have hφ_bdd : ∃ Mφ : ℝ, ∀ r : ℝ, |(1 : ℝ)| ≤ Mφ := ⟨1, fun _ => by norm_num⟩
  have hφ_symm : ∀ r ∈ Set.Icc (-2 : ℝ) 2, (1 : ℝ) = 1 := fun _ _ => rfl
  have hx_i : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ z, xVal x z 0 = x := fun _ _ _ => by
    simp [xVal]
  have hx_j : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ z, xVal x z 1 = x + 1 := fun _ _ _ => by
    simp [xVal]
  have hx_mem : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ n z,
      xVal x z n ∈ Set.Icc (-1 : ℝ) 1 := fun x hx n z => by
    dsimp [xVal]
    split_ifs
    · exact ⟨hx.1, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact hclampIcc_mem _
  have hx_meas : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ n,
      Measurable (fun z => xVal x z n) := fun x _ n => by
    dsimp [xVal]
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact hclampIcc_meas.comp (measurable_pi_apply (Sum.inl n))
  have hx_unif : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ n : Fin 3,
      n ≠ 0 → n ≠ 1 → ∀ h : ℝ → ℝ, Measurable h → (∃ C, ∀ y, |h y| ≤ C) →
      ∫ z, h (xVal x z n) ∂ℙ = (1 / 2) * ∫ y in (-1 : ℝ)..1, h y := by
    intro x _ n hn0 hn1 h hh_meas _
    have hn2 : n = 2 := by omega
    subst hn2
    have hcomp_eval :
        ∫ z : Ω, h (xVal x z 2) ∂ℙ = ∫ y, h (clampIcc y) ∂nonvacUnifMeasure := by
      have hfn : (fun z : Ω => h (xVal x z 2)) = fun z => (h ∘ clampIcc) (z (Sum.inl 2)) := by
        ext z; simp [xVal]
      rw [hfn]
      exact MeasureTheory.integral_comp_eval (μ := nonvacCoordMeasure) (i := Sum.inl 2)
        (hh_meas.comp hclampIcc_meas).aestronglyMeasurable
    rw [hcomp_eval, nonvacUnifMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    congr 1
    have hset : ∫ y in Set.Icc (-1 : ℝ) 1, h (clampIcc y) =
        ∫ y in Set.Icc (-1 : ℝ) 1, h y :=
      setIntegral_congr_fun measurableSet_Icc fun y hy => by
        dsimp [clampIcc]
        split_ifs
        rfl
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hω_meas : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ a b,
      Measurable (fun z => ω x z a b) := fun _ _ a b =>
    hclampUnit_meas.comp (measurable_pi_apply (Sum.inr (a, b)))
  have hω_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ a b,
      ∃ C : ℝ, ∀ z, |ω x z a b| ≤ C := fun _ _ a b =>
    ⟨1, fun z => abs_le.mpr ⟨by linarith [(hclampUnit_mem (z (Sum.inr (a, b)))).1],
      (hclampUnit_mem (z (Sum.inr (a, b)))).2⟩⟩
  have hindep_all : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)),
      iIndepFun (fun idx : Fin 3 ⊕ (Fin 3 × Fin 3) => fun z =>
        match idx with
        | Sum.inl n => xVal x z n
        | Sum.inr q => ω x z q.1 q.2) ℙ := by
    intro x _
    let X : Fin 3 ⊕ (Fin 3 × Fin 3) → ℝ → ℝ := fun idx u =>
      match idx with
      | Sum.inl n => if n = 0 then x else if n = 1 then x + 1 else clampIcc u
      | Sum.inr _ => clampUnit u
    have hX_meas : ∀ idx, AEMeasurable (X idx) (nonvacCoordMeasure idx) := fun idx => by
      cases idx with
      | inl n =>
        dsimp [X]
        split_ifs
        · exact measurable_const.aemeasurable
        · exact measurable_const.aemeasurable
        · exact hclampIcc_meas.aemeasurable
      | inr _ => exact hclampUnit_meas.aemeasurable
    have hpi : iIndepFun (fun idx (z : Ω) => X idx (z idx)) (ℙ : Measure Ω) :=
      ProbabilityTheory.iIndepFun_pi (X := X) hX_meas
    exact hpi.congr fun idx => EventuallyEq.of_eq (by
      cases idx with
      | inl n => rfl
      | inr q => rfl)
  have hω_mean : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ a b : Fin 3, a ≠ b →
      ∫ z, ω x z a b ∂ℙ = 1 / (3 : ℝ) := by
    intro x _ a b _
    have heval : ∫ z : Ω, ω x z a b ∂ℙ = ∫ u, clampUnit u ∂nonvacEdgeMeasure :=
      MeasureTheory.integral_comp_eval (μ := nonvacCoordMeasure) (i := Sum.inr (a, b))
        hclampUnit_meas.aestronglyMeasurable
    rw [heval, integral_nonvacEdge hclampUnit_meas]
    simp [clampUnit]; norm_num
  have hω_sq : ∀ x ∈ Set.Icc (-1 : ℝ) (1 - (1 : ℝ)), ∀ a b : Fin 3, a ≠ b →
      ∫ z, (ω x z a b) ^ 2 ∂ℙ =
        (1 / (3 : ℝ) ^ 2) * (4 / (3 * (1 / 2 : ℝ)) - 1) + (1 / (3 : ℝ)) ^ 2 := by
    intro x _ a b _
    have hsq_meas : Measurable (fun u : ℝ => (clampUnit u) ^ 2) := hclampUnit_meas.pow_const 2
    have heval : ∫ z : Ω, (ω x z a b) ^ 2 ∂ℙ =
        ∫ u, (clampUnit u) ^ 2 ∂nonvacEdgeMeasure :=
      MeasureTheory.integral_comp_eval (μ := nonvacCoordMeasure) (i := Sum.inr (a, b))
        hsq_meas.aestronglyMeasurable
    rw [heval, integral_nonvacEdge hsq_meas]
    simp [clampUnit]; norm_num
  have hmoms := @conditional_moments_of_initialDistanceDeriv Ω instMS hP 3 (by norm_num)
    (fun _ => 1) hφ_meas hφ_bdd hφ_symm (0 : Fin 3) (1 : Fin 3) (by decide)
    (1 : ℝ) ⟨by norm_num, by norm_num⟩ (1 / 2 : ℝ) (by norm_num)
    xVal ω hx_i hx_j hx_mem hx_meas hx_unif hω_meas hω_bdd
    (fun x hx => by
      refine (hindep_all x hx).congr fun idx => EventuallyEq.of_eq ?_
      cases idx
      · rfl
      · rfl)
    hω_mean hω_sq
  refine ⟨Ω, instMS, hP, xVal, ω, hφ_meas, hφ_bdd, hφ_symm, hx_i, hx_j, hx_mem, hx_meas,
    hx_unif, hω_meas, hω_bdd, ?_, hω_mean, hω_sq, hmoms⟩
  intro x hx
  refine (hindep_all x hx).congr fun idx => EventuallyEq.of_eq ?_
  cases idx
  · rfl
  · rfl

end

end Papers.arxiv_2602_03738
