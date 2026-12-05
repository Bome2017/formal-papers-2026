module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2602_19469.CountSpaceWalk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time Count-Space Lévy Processes

Formalizes continuous-time count-space Lévy eigenvalues, Markov rate matrices, matrix
exponential semigroup expansion, and Poisson-limit embedding from Subsection `ctstime`
(`GaussianCircle21SPARevision.tex:409-423`) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `countLevyKernel`, `countLevyExponent`, `countLevyEigenval`, `countLevyEigenvalRepaired`,
  `countLevyRateMatrix`, `countLevyRateRealMatrix`, `countFiberUniformDist`: continuous-time
  count-space Lévy jump kernel, exponents, eigenvalues, and rate matrices.
- `countLevyRateMatrix_offDiag_eq`, `countLevyRateMatrix_offDiag_eq_sum_countTransitionProb`,
  `countLevyRateMatrix_im_eq_zero`, `countLevyRateMatrix_sum_eq_zero`,
  `countLevyRateRealMatrix_offDiag_nonneg`, `countLevyRateRealMatrix_isMarkovGenerator`,
  `exp_countLevyRateRealMatrix_eq`, `countLevyEigenvalRepaired_poisson_limit`: Markov generator
  characterization, semigroup spectral expansion, and Poisson limit (`\lambda \to \infty`).
- `erratum_countLevy_atom_c`, `countLevyRateRealMatrix_witness`: atom-$c$ centering discrepancy
  at $\zeta_0 = d$ and unconditional non-vacuous witness.

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 409–423 (Subsection `\label{ctstime}`, continuous-time
  count process; v1 labels `propcts:00ab` and `spectral:0011a` are absent in v2).

## Formalization notes

- Lines 413, 422 (`ctstime`, continuous-time count process): interpreting
  $(h_l Q_l(\zeta) - 1) / (d - \zeta_0)$ as $1$ when $\zeta_0 = d$ adds the atom mass
  $c = \gamma(\delta_0 d)$ to every exponent $\psi_l$ (including $l = 0$), yielding
  $\kappa_0(\tau) = e^{c \tau} \neq 1$; the true rate matrix `countLevyRateRealMatrix` centers by
  subtracting $c$, generating Markov semigroup eigenvalues `countLevyEigenvalRepaired` with
  $\kappa_0(\tau) = 1$ (see `erratum_countLevy_atom_c`).
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix

public section

/-! ### Continuous-Time Count Process (`ctstime`, lines 409–423) -/

/-- The normalized Lévy-type jump kernel $\frac{h_l Q_l(\zeta; (\theta_k)) - 1}{d - \zeta_0}$
for $\zeta_0 < d$, interpreted as $1$ when $\zeta_0 = d$
(`GaussianCircle21SPARevision.tex:413, 422`). -/
noncomputable def countLevyKernel (q d : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (ζ : ZMod q → ℕ) : ℂ :=
  if ζ 0 = d then 1
  else ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ - 1) / ((d - ζ 0 : ℕ) : ℂ)

theorem countLevyKernel_def (q d : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (ζ : ZMod q → ℕ) :
    countLevyKernel q d l ζ =
      if ζ 0 = d then 1
      else ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ - 1) / ((d - ζ 0 : ℕ) : ℂ) := (rfl)

/-- Continuous-time grouped Lévy exponent
$\psi_l(\gamma) = \sum_{\zeta \in \mathcal{P}_{d,q}}
\frac{h_l Q_l(\zeta; (\theta_k)) - 1}{d - \zeta_0} \gamma(\zeta)$
(`GaussianCircle21SPARevision.tex:411-415`). -/
noncomputable def countLevyExponent (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
  ∑ ζ ∈ Finset.piAntidiag Finset.univ d, (γ ζ : ℂ) * countLevyKernel q d l ζ

theorem countLevyExponent_def (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    countLevyExponent q d γ l =
      ∑ ζ ∈ Finset.piAntidiag Finset.univ d, (γ ζ : ℂ) * countLevyKernel q d l ζ := (rfl)

/-- Continuous-time count-process eigenvalues
$\kappa_l(\tau) = \exp\left\{\tau \int_{\mathcal{P}_{d,q}}
\frac{h_l Q_l(\zeta; (\theta_k)) - 1}{d - \zeta_0} \gamma(d\zeta)\right\}$
(Subsection `ctstime`, `GaussianCircle21SPARevision.tex:411-415`). -/
noncomputable def countLevyEigenval (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (τ : ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
  Complex.exp ((τ : ℂ) * countLevyExponent q d γ l)

theorem countLevyEigenval_def (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (τ : ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    countLevyEigenval q d γ τ l = Complex.exp ((τ : ℂ) * countLevyExponent q d γ l) := (rfl)

/-- Continuous-time count-space transition rate matrix $Q_{nm}$ (from state $m$ to state $n$,
Subsection `ctstime`, `GaussianCircle21SPARevision.tex:416-422`), centering the atom at
$\zeta_0 = d$ so that $\sum_{n \in \mathcal{P}_{d,q}} Q_{nm} = 0$. -/
noncomputable def countLevyRateMatrix (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (m n : ZMod q → ℕ) : ℂ :=
  (uniformMultinomialProb q d n : ℂ) *
    ∑ l ∈ nonzeroCountSet q d,
      (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)

theorem countLevyRateMatrix_def (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (m n : ZMod q → ℕ) :
    countLevyRateMatrix q d γ m n =
      (uniformMultinomialProb q d n : ℂ) *
        ∑ l ∈ nonzeroCountSet q d,
          (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := (rfl)

/-- **Continuous-time rate matrix formula (Subsection `ctstime`,
`GaussianCircle21SPARevision.tex:416-421`)**: for $n \neq m$ in $\mathcal{P}_{d,q}$,
$Q_{nm} = \mathfrak{p}(n; d) \sum_{|l| \le d}
\left(\sum_{\zeta \in \mathcal{P}_{d,q}} \frac{h_l Q_l(\zeta) - 1}{d - \zeta_0} \gamma(\zeta)\right)
h_l Q_l(m) \overline{Q_l(n)}$. -/
theorem countLevyRateMatrix_offDiag_eq {q d : ℕ} [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d)
    (hnm : n ≠ m) :
    countLevyRateMatrix q d γ m n =
      (uniformMultinomialProb q d n : ℂ) *
        ∑ l ∈ nonzeroCountSet q d,
          countLevyExponent q d γ l *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  rw [countLevyRateMatrix_def]
  congr 1
  have hsplit : ∑ l ∈ nonzeroCountSet q d,
      (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) =
      (∑ l ∈ nonzeroCountSet q d,
        countLevyExponent q d γ l *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) -
      (γ (Pi.single 0 d) : ℂ) *
        ∑ l ∈ nonzeroCountSet q d,
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, mvKrawtchouk_dual_orthog hm hn,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hnm), mul_zero, sub_zero]

/-- Row-sum conservation for the continuous-time count-space rate matrix:
$\sum_{n \in \mathcal{P}_{d,q}} Q_{nm} = 0$. -/
theorem countLevyRateMatrix_sum_eq_zero {q d : ℕ} [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (m : ZMod q → ℕ) :
    ∑ n ∈ Finset.piAntidiag Finset.univ d, countLevyRateMatrix q d γ m n = 0 := by
  simp_rw [countLevyRateMatrix_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hpull : ∑ n ∈ Finset.piAntidiag Finset.univ d,
      (uniformMultinomialProb q d n : ℂ) *
        ((countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
      ((countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m) *
        ∑ n ∈ Finset.piAntidiag Finset.univ d,
          (uniformMultinomialProb q d n : ℂ) * star (mvKrawtchouk q l n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hpull, orthog_zero_left_sum ((mem_nonzeroCountSet_iff l).mp hl)]
  by_cases hl0 : l = 0
  · subst hl0
    simp only [↓reduceIte]
    have h0mem : (Pi.single 0 d : ZMod q → ℕ) ∈ Finset.piAntidiag Finset.univ d :=
      (mem_piAntidiag_univ_iff _ d).mpr (by simp)
    have hexp0 : countLevyExponent q d γ 0 = (γ (Pi.single 0 d) : ℂ) := by
      rw [countLevyExponent_def, Finset.sum_eq_single (Pi.single 0 d)]
      · simp [countLevyKernel_def]
      · intro ζ hζ hne
        have hζ0 : ζ 0 ≠ d := by
          intro h0; apply hne; ext j
          by_cases hj : j = 0
          · subst hj; simp [h0]
          · rw [Pi.single_eq_of_ne hj]
            have hsum := (mem_piAntidiag_univ_iff ζ d).mp hζ
            rw [sum_zmod_ne_zero, h0] at hsum
            have hrest0 : ∑ k : {k : ZMod q // k ≠ 0}, ζ k.1 = 0 := by omega
            exact Finset.sum_eq_zero_iff.mp hrest0 ⟨j, hj⟩ (Finset.mem_univ _)
        simp [countLevyKernel_def, hζ0]
      · intro hnot; exact absurd h0mem hnot
    simp [hexp0]
  · simp [hl0]

/-- Fiber-uniform exchangeable step distribution on $\mathbb{Z}_q^d$ supported on
$\{v \in \mathbb{Z}_q^d : \mathrm{counts}(v) = \zeta\}$. -/
noncomputable def countFiberUniformDist (q d : ℕ) [NeZero q] (ζ : ZMod q → ℕ) :
    (Fin d → ZMod q) → ℝ :=
  fun v ↦ if counts v = ζ then ((Nat.multinomial Finset.univ ζ : ℝ))⁻¹ else 0

lemma countFiberUniformDist_def (q d : ℕ) [NeZero q] (ζ : ZMod q → ℕ) :
    countFiberUniformDist q d ζ =
      fun v ↦ if counts v = ζ then ((Nat.multinomial Finset.univ ζ : ℝ))⁻¹ else 0 := (rfl)

private lemma zeta_zero_ne_d_of_ne_single {q d : ℕ} [NeZero q] {ζ : ZMod q → ℕ}
    (hζ : ζ ∈ Finset.piAntidiag Finset.univ d) (hne : ζ ≠ Pi.single 0 d) :
    ζ 0 ≠ d ∧ ζ 0 < d := by
  have hsum := (mem_piAntidiag_univ_iff ζ d).mp hζ
  have hle : ζ 0 ≤ d := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  have hne_d : ζ 0 ≠ d := fun h0 ↦ hne <| funext fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [h0]
    · rw [Pi.single_eq_of_ne hj]
      rw [sum_zmod_ne_zero, h0] at hsum
      exact Finset.sum_eq_zero_iff.mp (by omega : ∑ k : {k : ZMod q // k ≠ 0}, ζ k.1 = 0)
        ⟨j, hj⟩ (Finset.mem_univ _)
  exact ⟨hne_d, lt_of_le_of_ne hle hne_d⟩

private lemma isExchangeableProbDist_countFiberUniformDist {q d : ℕ} [NeZero q]
    {ζ : ZMod q → ℕ} (hζ : ζ ∈ Finset.piAntidiag Finset.univ d) :
    IsExchangeableProbDist q d (countFiberUniformDist q d ζ) := by
  rw [isExchangeableProbDist_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨⟨fun v ↦ ?_, ?_⟩, fun σ v ↦ ?_⟩
  · dsimp only [countFiberUniformDist]; split_ifs <;> positivity
  · simp_rw [countFiberUniformDist]
    rw [← Finset.sum_filter, Finset.sum_const,
      card_fiber_counts ((mem_piAntidiag_univ_iff ζ d).mp hζ), nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _)))]
  · simp [countFiberUniformDist, counts_comp_equiv]

private lemma countProb_countFiberUniformDist {q d : ℕ} [NeZero q]
    {ζ : ZMod q → ℕ} (hζ : ζ ∈ Finset.piAntidiag Finset.univ d) (m : ZMod q → ℕ) :
    countProb (countFiberUniformDist q d ζ) m = if m = ζ then 1 else 0 := by
  rw [countProb_def]
  split_ifs with hm
  · subst hm
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = m),
        countFiberUniformDist q d m v =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin d → ZMod q ↦ counts v = m),
          ((Nat.multinomial Finset.univ m : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp [countFiberUniformDist, (Finset.mem_filter.mp hv).2]
    rw [hcongr, Finset.sum_const, card_fiber_counts ((mem_piAntidiag_univ_iff m d).mp hζ),
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _)))]
  · exact Finset.sum_eq_zero fun v hv ↦ by
      simp [countFiberUniformDist, (Finset.mem_filter.mp hv).2, hm]

private lemma groupedEigenval_countFiberUniformDist {q d : ℕ} [NeZero q]
    {ζ : ZMod q → ℕ} (hζ : ζ ∈ Finset.piAntidiag Finset.univ d)
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : l ∈ nonzeroCountSet q d) :
    groupedEigenval (countFiberUniformDist q d ζ) l =
      (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ := by
  rw [groupedEigenval_eq_sum_countProb (isExchangeableProbDist_countFiberUniformDist hζ)
    ((mem_nonzeroCountSet_iff l).mp hl)]
  simp_rw [countProb_countFiberUniformDist hζ]
  rw [Finset.sum_eq_single ζ]
  · simp
  · intro m _ hm; simp [hm]
  · intro hnot; exact absurd hζ hnot

private lemma countTransitionProb_countFiberUniformDist_eq {q d : ℕ} [NeZero q]
    {ζ m n : ZMod q → ℕ} (hζ : ζ ∈ Finset.piAntidiag Finset.univ d)
    (hm : m ∈ Finset.piAntidiag Finset.univ d) (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (countTransitionProb (countFiberUniformDist q d ζ) 1 m n : ℂ) =
      (uniformMultinomialProb q d n : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  have hp := isExchangeableProbDist_countFiberUniformDist hζ
  rw [countTransitionProb_eq_complex hp 1 hm hn]
  congr 1
  rw [← sum_nonzeroCountSet_eq_one_add _ (by simp [groupedEigenval_zero hp.isProbDist])]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [pow_one, groupedEigenval_countFiberUniformDist hζ hl]

/-- Off-diagonal entries of `countLevyRateMatrix` decompose as nonnegative-weight linear
combinations of 1-step count-space transition probabilities `countTransitionProb` on
fiber-uniform exchangeable distributions (`GaussianCircle21SPARevision.tex:416-423`). -/
theorem countLevyRateMatrix_offDiag_eq_sum_countTransitionProb {q d : ℕ} [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d) (hn : n ∈ Finset.piAntidiag Finset.univ d)
    (hmn : m ≠ n) :
    countLevyRateMatrix q d γ m n =
      ∑ ζ ∈ (Finset.piAntidiag Finset.univ d).erase (Pi.single 0 d),
        ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) *
          countTransitionProb (countFiberUniformDist q d ζ) 1 m n : ℝ) : ℂ) := by
  rw [countLevyRateMatrix_offDiag_eq γ hm hn hmn.symm, Finset.mul_sum]
  simp_rw [countLevyExponent_def, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h0mem : (Pi.single 0 d : ZMod q → ℕ) ∈ Finset.piAntidiag Finset.univ d :=
    (mem_piAntidiag_univ_iff _ d).mpr (by simp)
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hsingle0 : (∑ l ∈ nonzeroCountSet q d, (uniformMultinomialProb q d n : ℂ) *
      ((γ (Pi.single 0 d) : ℂ) * countLevyKernel q d l (Pi.single 0 d) *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n))) = 0 := by
    have hpull : ∀ l ∈ nonzeroCountSet q d, (uniformMultinomialProb q d n : ℂ) *
        ((γ (Pi.single 0 d) : ℂ) * countLevyKernel q d l (Pi.single 0 d) *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
        ((uniformMultinomialProb q d n : ℂ) * (γ (Pi.single 0 d) : ℂ)) *
          ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m *
            star (mvKrawtchouk q l n)) := fun l _ ↦ by
      simp [countLevyKernel_def]; ring
    rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum, mvKrawtchouk_dual_orthog hm hn,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), mul_zero]
  rw [hsingle0, zero_add]
  refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
  have hζ_mem := (Finset.mem_erase.mp hζ).2
  have hζ0_ne := (zeta_zero_ne_d_of_ne_single hζ_mem (Finset.mem_erase.mp hζ).1).1
  have hterm : ∀ l ∈ nonzeroCountSet q d, (uniformMultinomialProb q d n : ℂ) *
      ((γ ζ : ℂ) * countLevyKernel q d l ζ * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
      ((γ ζ : ℂ) / ((d - ζ 0 : ℕ) : ℂ)) * ((uniformMultinomialProb q d n : ℂ) *
        ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m * star (mvKrawtchouk q l n))) -
      (((γ ζ : ℂ) / ((d - ζ 0 : ℕ) : ℂ)) * (uniformMultinomialProb q d n : ℂ)) *
        ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
    intro l _
    rw [countLevyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hζ0_ne]
    ring
  have hsub0 : (∑ l ∈ nonzeroCountSet q d,
      (((γ ζ : ℂ) / ((d - ζ 0 : ℕ) : ℂ)) * (uniformMultinomialProb q d n : ℂ)) *
        ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n))) = 0 := by
    rw [← Finset.mul_sum, mvKrawtchouk_dual_orthog hm hn,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsub0, sub_zero, ← Finset.mul_sum,
    ← Finset.mul_sum, ← countTransitionProb_countFiberUniformDist_eq hζ_mem hm hn]
  push_cast; ring

/-- Every entry of `countLevyRateMatrix q d γ` on $\mathcal{P}_{d,q} \times \mathcal{P}_{d,q}$
is purely real (`im = 0`). -/
theorem countLevyRateMatrix_im_eq_zero {q d : ℕ} [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d) (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (countLevyRateMatrix q d γ m n).im = 0 := by
  by_cases hmn : m = n
  · subst hmn
    have hsum := countLevyRateMatrix_sum_eq_zero (q := q) (d := d) γ m
    rw [← Finset.add_sum_erase _ _ hm] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, Complex.neg_im, Complex.im_sum, Finset.sum_eq_zero]
    · norm_num
    · intro n' hn'
      rw [countLevyRateMatrix_offDiag_eq_sum_countTransitionProb γ hm
        (Finset.mem_erase.mp hn').2 (Finset.mem_erase.mp hn').1.symm, Complex.im_sum]
      exact Finset.sum_eq_zero fun ζ _ ↦ Complex.ofReal_im _
  · rw [countLevyRateMatrix_offDiag_eq_sum_countTransitionProb γ hm hn hmn, Complex.im_sum]
    exact Finset.sum_eq_zero fun ζ _ ↦ Complex.ofReal_im _

/-- Real continuous-time count-space transition rate matrix on $\mathcal{P}_{d,q}$
(`GaussianCircle21SPARevision.tex:416-422`). -/
noncomputable def countLevyRateRealMatrix (q d : ℕ) [NeZero q] (γ : (ZMod q → ℕ) → ℝ) :
    Matrix ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)
      ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d) ℝ :=
  Matrix.of fun m n ↦ (countLevyRateMatrix q d γ m.1 n.1).re

lemma countLevyRateRealMatrix_apply (q d : ℕ) [NeZero q] (γ : (ZMod q → ℕ) → ℝ)
    (m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)) :
    countLevyRateRealMatrix q d γ m n = (countLevyRateMatrix q d γ m.1 n.1).re := (rfl)

lemma countLevyRateRealMatrix_coe {q d : ℕ} [NeZero q] (γ : (ZMod q → ℕ) → ℝ)
    (m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)) :
    ((countLevyRateRealMatrix q d γ m n : ℝ) : ℂ) = countLevyRateMatrix q d γ m.1 n.1 :=
  Complex.ext rfl (countLevyRateMatrix_im_eq_zero γ m.2 n.2).symm

/-- Off-diagonal entries of `countLevyRateRealMatrix q d γ` are nonnegative whenever `0 ≤ γ ζ`
for all $\zeta \in \mathcal{P}_{d,q} \setminus \{\delta_0 d\}$. -/
theorem countLevyRateRealMatrix_offDiag_nonneg {q d : ℕ} [NeZero q] {γ : (ZMod q → ℕ) → ℝ}
    (hγ : ∀ ζ ∈ Finset.piAntidiag Finset.univ d, ζ ≠ Pi.single 0 d → 0 ≤ γ ζ)
    {m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)} (hmn : m ≠ n) :
    0 ≤ countLevyRateRealMatrix q d γ m n := by
  rw [countLevyRateRealMatrix_apply, countLevyRateMatrix_offDiag_eq_sum_countTransitionProb
    γ m.2 n.2 (fun h ↦ hmn (Subtype.ext h)), Complex.re_sum]
  refine Finset.sum_nonneg fun ζ hζ ↦ ?_
  rw [Complex.ofReal_re]
  exact mul_nonneg (div_nonneg (hγ ζ (Finset.mem_erase.mp hζ).2 (Finset.mem_erase.mp hζ).1)
    (Nat.cast_nonneg _)) (countTransitionProb_nonneg
      (isExchangeableProbDist_countFiberUniformDist (Finset.mem_erase.mp hζ).2).isProbDist
      1 m.1 n.1)

/-- `countLevyRateRealMatrix q d γ` is a `Matrix.IsMarkovGenerator` whenever `0 ≤ γ ζ` on
$\mathcal{P}_{d,q} \setminus \{\delta_0 d\}$ (`GaussianCircle21SPARevision.tex:416-423`). -/
theorem countLevyRateRealMatrix_isMarkovGenerator {q d : ℕ} [NeZero q] {γ : (ZMod q → ℕ) → ℝ}
    (hγ : ∀ ζ ∈ Finset.piAntidiag Finset.univ d, ζ ≠ Pi.single 0 d → 0 ≤ γ ζ) :
    Matrix.IsMarkovGenerator (countLevyRateRealMatrix q d γ) := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨(Matrix.isMetzler_iff_hasNonnegOffDiag _).mpr fun _ _ hmn ↦
    countLevyRateRealMatrix_offDiag_nonneg hγ hmn, fun m ↦ Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_sum, Complex.ofReal_zero]
  simp_rw [countLevyRateRealMatrix_coe]
  rw [Finset.sum_coe_sort (Finset.piAntidiag Finset.univ d)]
  exact countLevyRateMatrix_sum_eq_zero γ m.1

/-- Repaired continuous-time count-process eigenvalues
$\kappa_l^{\mathrm{rep}}(\tau) = \exp(\tau (\psi_l(\gamma) - \gamma(\delta_0 d)))$, centering
the atom at $\zeta_0 = d$ so $\kappa_0^{\mathrm{rep}}(\tau) = 1$
(`GaussianCircle21SPARevision.tex:413, 422`). -/
noncomputable def countLevyEigenvalRepaired (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (τ : ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
  Complex.exp ((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)))

theorem countLevyEigenvalRepaired_def (q d : ℕ) [NeZero q]
    (γ : (ZMod q → ℕ) → ℝ) (τ : ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    countLevyEigenvalRepaired q d γ τ l =
      Complex.exp ((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ))) := (rfl)

private lemma spectral_kernel_mul {q d : ℕ} [NeZero q] (f g : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ)
    (m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)) :
    (∑ k : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d),
      ((uniformMultinomialProb q d k.1 : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        f l * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
          star (mvKrawtchouk q l k.1)) *
      ((uniformMultinomialProb q d n.1 : ℂ) * ∑ l' ∈ nonzeroCountSet q d,
        g l' * (mvKrawtchoukScale q d l' : ℂ) * mvKrawtchouk q l' k.1 *
          star (mvKrawtchouk q l' n.1))) =
    (uniformMultinomialProb q d n.1 : ℂ) * ∑ l ∈ nonzeroCountSet q d,
      (f l * g l) * (mvKrawtchoukScale q d l : ℂ) *
        mvKrawtchouk q l m.1 * star (mvKrawtchouk q l n.1) := by
  rw [Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d) (fun k ↦
    ((uniformMultinomialProb q d k : ℂ) * ∑ l ∈ nonzeroCountSet q d,
      f l * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 * star (mvKrawtchouk q l k)) *
    ((uniformMultinomialProb q d n.1 : ℂ) * ∑ l' ∈ nonzeroCountSet q d,
      g l' * (mvKrawtchoukScale q d l' : ℂ) * mvKrawtchouk q l' k *
        star (mvKrawtchouk q l' n.1)))]
  have hexp : ∀ k ∈ Finset.piAntidiag Finset.univ d,
      ((uniformMultinomialProb q d k : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        f l * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
          star (mvKrawtchouk q l k)) *
      ((uniformMultinomialProb q d n.1 : ℂ) * ∑ l' ∈ nonzeroCountSet q d,
        g l' * (mvKrawtchoukScale q d l' : ℂ) * mvKrawtchouk q l' k *
          star (mvKrawtchouk q l' n.1)) =
      ∑ l ∈ nonzeroCountSet q d, ∑ l' ∈ nonzeroCountSet q d,
        (uniformMultinomialProb q d n.1 : ℂ) *
          ((f l * g l' * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
            star (mvKrawtchouk q l' n.1)) * ((mvKrawtchoukScale q d l' : ℂ) *
            ((uniformMultinomialProb q d k : ℂ) *
              star (mvKrawtchouk q l k) * mvKrawtchouk q l' k))) := fun k _ ↦ by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ l' ∈ nonzeroCountSet q d,
      (f l * g l' * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
        star (mvKrawtchouk q l' n.1)) * ((mvKrawtchoukScale q d l' : ℂ) *
        ∑ k ∈ Finset.piAntidiag Finset.univ d, (uniformMultinomialProb q d k : ℂ) *
          star (mvKrawtchouk q l k) * mvKrawtchouk q l' k) =
      if l' = l then (f l * g l) * (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
        star (mvKrawtchouk q l n.1) else 0 := fun l' hl' ↦ by
    rw [orthog_inner_sum ((mem_nonzeroCountSet_iff l').mp hl')
      ((mem_nonzeroCountSet_iff l).mp hl)]
    by_cases hll' : l' = l
    · subst hll'
      simp only [↓reduceIte]
      rw [mul_comm (mvKrawtchoukScale q d l' : ℂ) _, scale_inv_mul_self, mul_one]
    · simp [hll', Ne.symm hll']
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hl h]

private lemma countLevyRateRealMatrix_pow {q d : ℕ} [NeZero q] (γ : (ZMod q → ℕ) → ℝ) (t : ℕ)
    (m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)) :
    (((countLevyRateRealMatrix q d γ ^ t) m n : ℝ) : ℂ) =
      (uniformMultinomialProb q d n.1 : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) ^ t *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 * star (mvKrawtchouk q l n.1) := by
  induction t generalizing m n with
  | zero =>
    simp only [pow_zero, one_mul, Matrix.one_apply, mvKrawtchouk_dual_orthog m.2 n.2]
    have hne : (uniformMultinomialProb q d n.1 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (uniformMultinomialProb_pos n.1))
    by_cases hmn : m = n
    · subst hmn; simp [mul_inv_cancel₀ hne]
    · simp [hmn]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, ih, countLevyRateRealMatrix_coe, countLevyRateMatrix_def]
    rw [spectral_kernel_mul (fun l ↦ (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) ^ t)
      (fun l ↦ countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)) m n]
    exact congrArg _ <| Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ]

open scoped Matrix.Norms.Operator in
private lemma matrix_exp_hasSum_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (m n : ι) :
    HasSum (fun t : ℕ ↦ ((t.factorial : ℝ)⁻¹) * (A ^ t) m n) (NormedSpace.exp A m n) := by
  have hhas : HasSum (fun t : ℕ ↦ ((t.factorial : ℝ)⁻¹) • A ^ t) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  let eval : Matrix ι ι ℝ →+ ℝ := ⟨⟨fun M ↦ M m n, rfl⟩, fun _ _ ↦ rfl⟩
  have heval : Continuous (eval : Matrix ι ι ℝ → ℝ) := continuous_apply_apply m n
  exact (hhas.map eval heval).congr_fun fun t ↦ by
    change (t.factorial : ℝ)⁻¹ * (A ^ t) m n = ((t.factorial : ℝ)⁻¹ • A ^ t) m n
    simp [Matrix.smul_apply, smul_eq_mul]

/-- Spectral expansion of the continuous-time semigroup $\exp(\tau Q)$ generated by
`countLevyRateRealMatrix q d γ` (`GaussianCircle21SPARevision.tex:411-422`). -/
theorem exp_countLevyRateRealMatrix_eq {q d : ℕ} [NeZero q] (γ : (ZMod q → ℕ) → ℝ) (τ : ℝ)
    (m n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod q)) d)) :
    ((NormedSpace.exp (τ • countLevyRateRealMatrix q d γ) m n : ℝ) : ℂ) =
      (uniformMultinomialProb q d n.1 : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        countLevyEigenvalRepaired q d γ τ l * (mvKrawtchoukScale q d l : ℂ) *
          mvKrawtchouk q l m.1 * star (mvKrawtchouk q l n.1) := by
  have hhas_mn : HasSum
      (fun t : ℕ ↦ (τ ^ t / (t.factorial : ℝ)) * (countLevyRateRealMatrix q d γ ^ t) m n)
      (NormedSpace.exp (τ • countLevyRateRealMatrix q d γ) m n) :=
    (matrix_exp_hasSum_apply (τ • countLevyRateRealMatrix q d γ) m n).congr_fun fun t ↦ by
      simp [smul_pow, div_eq_inv_mul, mul_assoc]
  rw [← hhas_mn.tsum_eq, Complex.ofReal_tsum]
  have hterm : ∀ t : ℕ,
      (((τ ^ t / (t.factorial : ℝ)) * (countLevyRateRealMatrix q d γ ^ t) m n : ℝ) : ℂ) =
        (uniformMultinomialProb q d n.1 : ℂ) * ∑ l ∈ nonzeroCountSet q d,
          (((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ))) ^ t /
            (t.factorial : ℂ)) * ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
              star (mvKrawtchouk q l n.1)) := fun t ↦ by
    rw [Complex.ofReal_mul, countLevyRateRealMatrix_pow, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, mul_left_comm, Finset.mul_sum]
    exact congrArg _ <| Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow]; ring
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hsum_tsum :
      (∑' t : ℕ, ∑ l ∈ nonzeroCountSet q d,
        (((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ))) ^ t /
          (t.factorial : ℂ)) * ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
            star (mvKrawtchouk q l n.1))) =
      ∑ l ∈ nonzeroCountSet q d, ∑' t : ℕ,
        (((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ))) ^ t /
          (t.factorial : ℂ)) * ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m.1 *
            star (mvKrawtchouk q l n.1)) :=
    Summable.tsum_finsetSum fun l _ ↦
      (NormedSpace.expSeries_div_summable
        ((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ)))).mul_right _
  rw [hsum_tsum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp : (∑' t : ℕ,
      ((τ : ℂ) * (countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ))) ^ t /
        (t.factorial : ℂ)) = countLevyEigenvalRepaired q d γ τ l := by
    rw [countLevyEigenvalRepaired_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_right, hexp, mul_assoc, mul_assoc, mul_assoc]

/-- **Poisson limit (`λ → ∞`) for count-space Lévy eigenvalues**
(`GaussianCircle21SPARevision.tex:409-423`): for `0 ≤ γ ζ` on $\zeta \neq \delta_0 d$ and
`0 ≤ τ`, the explicit sequence $\lambda_k \to \infty$ and exchangeable step distributions $p_k$
satisfy $\exp(\tau \lambda_k (\kappa_l^{(k)} - 1)) = \kappa_l^{\mathrm{rep}}(\tau)$ for all $k$,
and $\exp(\tau Q)$ is a stochastic matrix. -/
theorem countLevyEigenvalRepaired_poisson_limit {q d : ℕ} [NeZero q] (γ : (ZMod q → ℕ) → ℝ)
    (hγ : ∀ ζ ∈ Finset.piAntidiag Finset.univ d, ζ ≠ Pi.single 0 d → 0 ≤ γ ζ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (lam : ℕ → ℝ) (pSeq : ℕ → (Fin d → ZMod q) → ℝ),
      (∀ k, 0 < lam k) ∧ Filter.Tendsto lam Filter.atTop Filter.atTop ∧
      (∀ k, IsExchangeableProbDist q d (pSeq k)) ∧
      ProbabilityTheory.IsStochasticMatrix
        (NormedSpace.exp (τ • countLevyRateRealMatrix q d γ)) ∧
      (∀ l ∈ nonzeroCountSet q d, ∀ k : ℕ,
        Complex.exp ((τ : ℂ) * (lam k : ℂ) * (groupedEigenval (pSeq k) l - 1)) =
          countLevyEigenvalRepaired q d γ τ l) ∧
      (∀ l ∈ nonzeroCountSet q d, Filter.Tendsto
        (fun k ↦ Complex.exp ((τ : ℂ) * (lam k : ℂ) * (groupedEigenval (pSeq k) l - 1)))
        Filter.atTop (nhds (countLevyEigenvalRepaired q d γ τ l))) := by
  let Γ : Finset (ZMod q → ℕ) := (Finset.piAntidiag Finset.univ d).erase (Pi.single 0 d)
  let S : ℝ := ∑ ζ ∈ Γ, γ ζ / ((d - ζ 0 : ℕ) : ℝ)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun ζ hζ ↦
    div_nonneg (hγ ζ (Finset.mem_erase.mp hζ).2 (Finset.mem_erase.mp hζ).1) (Nat.cast_nonneg _)
  let lam : ℕ → ℝ := fun k ↦ (k : ℝ) + 1 + S
  let pSeq : ℕ → (Fin d → ZMod q) → ℝ := fun k v ↦ (1 - S / lam k) * (if v = 0 then 1 else 0) +
    ∑ ζ ∈ Γ, (γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k) * countFiberUniformDist q d ζ v
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; linarith
  have ht : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + (1 + S)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlam_tend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    ht.congr fun k ↦ by dsimp [lam]; ring
  have hp_exch : ∀ k, IsExchangeableProbDist q d (pSeq k) := fun k ↦ by
    have hS_le : S / lam k ≤ 1 := div_le_one_of_le₀ (by dsimp [lam]; linarith) (hlam_pos k).le
    rw [isExchangeableProbDist_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨⟨fun v ↦ ?_, ?_⟩, fun σ v ↦ ?_⟩
    · refine add_nonneg (mul_nonneg (sub_nonneg.mpr hS_le) (by split_ifs <;> norm_num))
        (Finset.sum_nonneg fun ζ hζ ↦ mul_nonneg (div_nonneg (div_nonneg
          (hγ ζ (Finset.mem_erase.mp hζ).2 (Finset.mem_erase.mp hζ).1) (Nat.cast_nonneg _))
          (hlam_pos k).le) (by dsimp [countFiberUniformDist]; split_ifs <;> positivity))
    · simp_rw [pSeq, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ v : Fin d → ZMod q, (if v = 0 then (1 : ℝ) else 0) = 1 := by simp
      rw [h0, mul_one, Finset.sum_comm]
      have hfib : ∑ ζ ∈ Γ, ∑ v : Fin d → ZMod q,
          γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k * countFiberUniformDist q d ζ v = S / lam k := by
        rw [Finset.sum_congr rfl fun ζ hζ ↦ by
          rw [← Finset.mul_sum, (ProbabilityTheory.isProbDist_iff.mp
            (isExchangeableProbDist_countFiberUniformDist
              (Finset.mem_erase.mp hζ).2).isProbDist).2, mul_one], ← Finset.sum_div]
      rw [hfib, sub_add_cancel]
    · simp only [pSeq]
      have hzero : (v ∘ σ = 0) ↔ (v = 0) :=
        ⟨fun h ↦ funext fun i ↦ by obtain ⟨j, rfl⟩ := σ.surjective i; exact congrFun h j,
          fun h ↦ by subst h; rfl⟩
      simp_rw [hzero]
      exact congrArg _ (Finset.sum_congr rfl fun ζ _ ↦ by
        simp [countFiberUniformDist, counts_comp_equiv])
  have heq : ∀ l ∈ nonzeroCountSet q d, ∀ k : ℕ,
      Complex.exp ((τ : ℂ) * (lam k : ℂ) * (groupedEigenval (pSeq k) l - 1)) =
        countLevyEigenvalRepaired q d γ τ l := fun l hl k ↦ by
    have hl_le := (mem_nonzeroCountSet_iff l).mp hl
    have hlamC : (lam k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos k).ne'
    let r₀ := canonicalIndexVec q d l hl_le
    have hge : groupedEigenval (pSeq k) l = charFuncZMod (pSeq k) r₀ := by
      rw [groupedEigenval_def, dite_eq_left hl_le]
    have hcf : charFuncZMod (pSeq k) r₀ = (1 - (S : ℂ) / (lam k : ℂ)) +
        ∑ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k : ℝ) : ℂ) *
          ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ) := by
      rw [charFuncZMod_def]
      simp_rw [pSeq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_eq_single (0 : Fin d → ZMod q)]
        · simp
        · intro v _ hv; simp [hv]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
        simp_rw [Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
        rw [← charFuncZMod_def,
          ← groupedEigenval_countFiberUniformDist (Finset.mem_erase.mp hζ).2 hl,
          groupedEigenval_def, dite_eq_left hl_le]
    have hS_split : (S : ℂ) = ∑ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) : ℝ) : ℂ) := by simp [S]
    have hcomb : (1 - (S : ℂ) / (lam k : ℂ)) +
        ∑ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k : ℝ) : ℂ) *
          ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ) - 1 =
        (lam k : ℂ)⁻¹ * ∑ ζ ∈ Γ, (γ ζ : ℂ) * countLevyKernel q d l ζ := by
      have hterm : ∀ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k : ℝ) : ℂ) *
          ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ) -
          ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) : ℝ) : ℂ) / (lam k : ℂ) =
          (lam k : ℂ)⁻¹ * ((γ ζ : ℂ) * countLevyKernel q d l ζ) := fun ζ hζ ↦ by
        have h0 := (zeta_zero_ne_d_of_ne_single
          (Finset.mem_erase.mp hζ).2 (Finset.mem_erase.mp hζ).1).1
        rw [countLevyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]; push_cast; ring
      calc _ = (∑ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) / lam k : ℝ) : ℂ) *
              ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l ζ)) -
            (∑ ζ ∈ Γ, ((γ ζ / ((d - ζ 0 : ℕ) : ℝ) : ℝ) : ℂ) / (lam k : ℂ)) := by
            rw [hS_split, Finset.sum_div]; ring
        _ = (lam k : ℂ)⁻¹ * ∑ ζ ∈ Γ, (γ ζ : ℂ) * countLevyKernel q d l ζ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have harg : (lam k : ℂ) * (groupedEigenval (pSeq k) l - 1) =
        countLevyExponent q d γ l - (γ (Pi.single 0 d) : ℂ) := by
      rw [hge, hcf, hcomb, ← mul_assoc, mul_inv_cancel₀ hlamC, one_mul]
      have h0mem : (Pi.single 0 d : ZMod q → ℕ) ∈ Finset.piAntidiag Finset.univ d :=
        (mem_piAntidiag_univ_iff _ d).mpr (by simp)
      rw [countLevyExponent_def, ← Finset.add_sum_erase _ _ h0mem]
      have hk0 : countLevyKernel q d l (Pi.single 0 d) = 1 := by simp [countLevyKernel_def]
      rw [hk0, mul_one]; dsimp only [Γ]; ring
    rw [mul_assoc, harg, countLevyEigenvalRepaired_def]
  exact ⟨lam, pSeq, hlam_pos, hlam_tend, hp_exch,
    Matrix.isStochasticMatrix_exp_smul (countLevyRateRealMatrix_isMarkovGenerator hγ) hτ, heq,
    fun l hl ↦ tendsto_const_nhds.congr fun k ↦ (heq l hl k).symm⟩

/-- **Source discrepancy (`GaussianCircle21SPARevision.tex:413, 422`)**: interpreting
$(h_l Q_l(\zeta) - 1)/(d - \zeta_0)$ as $1$ when $\zeta_0 = d$ gives literal eigenvalue
`countLevyEigenval 2 1 γ 1 0 = Complex.exp 1 ≠ 1` for a pure atom $\gamma = \delta_{\delta_0 1}$,
even though `countLevyRateRealMatrix 2 1 γ = 0`, `NormedSpace.exp (1 • 0) = 1`, and
`countLevyEigenvalRepaired 2 1 γ 1 0 = 1`. -/
theorem erratum_countLevy_atom_c :
    let s₀ : ZMod 2 → ℕ := Pi.single 0 1
    let γ : (ZMod 2 → ℕ) → ℝ := Pi.single s₀ 1
    countLevyEigenval 2 1 γ 1 0 = Complex.exp 1 ∧
    countLevyEigenval 2 1 γ 1 0 ≠ 1 ∧
    countLevyEigenvalRepaired 2 1 γ 1 0 = 1 ∧
    countLevyRateRealMatrix 2 1 γ = 0 ∧
    NormedSpace.exp ((1 : ℝ) • countLevyRateRealMatrix 2 1 γ) = 1 := by
  let s₀ : ZMod 2 → ℕ := Pi.single 0 1
  let γ : (ZMod 2 → ℕ) → ℝ := Pi.single s₀ 1
  have hs₀_mem : s₀ ∈ Finset.piAntidiag Finset.univ 1 :=
    (mem_piAntidiag_univ_iff s₀ 1).mpr (by simp [s₀])
  have hexp_all : ∀ l : {k : ZMod 2 // k ≠ 0} → ℕ, countLevyExponent 2 1 γ l = 1 := fun l ↦ by
    rw [countLevyExponent_def, Finset.sum_eq_single s₀]
    · have hk : countLevyKernel 2 1 l s₀ = 1 := by simp [countLevyKernel_def, s₀]
      simp [γ, hk]
    · intro ζ _ hne; simp [γ, hne]
    · intro hnot; exact absurd hs₀_mem hnot
  have hlit : countLevyEigenval 2 1 γ 1 0 = Complex.exp 1 := by
    simp [countLevyEigenval_def, hexp_all]
  have hne1 : countLevyEigenval 2 1 γ 1 0 ≠ 1 := by
    rw [hlit]; intro h
    have hr := congrArg Complex.re h
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hr
    linarith [Real.add_one_lt_exp one_ne_zero]
  have hγs : γ (Pi.single 0 1) = 1 := by simp [γ, s₀]
  have hrep : countLevyEigenvalRepaired 2 1 γ 1 0 = 1 := by
    rw [countLevyEigenvalRepaired_def, hexp_all 0, hγs]; simp
  have hQ0 : countLevyRateRealMatrix 2 1 γ = 0 := by
    ext m n
    rw [countLevyRateRealMatrix_apply, countLevyRateMatrix_def]
    simp [hexp_all, hγs]
  exact ⟨hlit, hne1, hrep, hQ0, by rw [hQ0, smul_zero, NormedSpace.exp_zero]⟩

/-- Unconditional non-vacuous witness for `countLevyRateRealMatrix_isMarkovGenerator` and
`exp_countLevyRateRealMatrix_eq` at $q = 2, d = 2, \gamma = \delta_{(1, 1)}, \tau = 1$. -/
theorem countLevyRateRealMatrix_witness :
    let ζ₀ : ZMod 2 → ℕ := ![1, 1]
    let γ : (ZMod 2 → ℕ) → ℝ := Pi.single ζ₀ 1
    let m : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod 2)) 2) :=
      ⟨![2, 0], (mem_piAntidiag_univ_iff ![2, 0] 2).mpr (by decide)⟩
    let n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod 2)) 2) :=
      ⟨![1, 1], (mem_piAntidiag_univ_iff ![1, 1] 2).mpr (by decide)⟩
    Matrix.IsMarkovGenerator (countLevyRateRealMatrix 2 2 γ) ∧
    countLevyRateRealMatrix 2 2 γ m n = 1 ∧
    countLevyRateRealMatrix 2 2 γ m n ≠ 0 ∧
    ((NormedSpace.exp ((1 : ℝ) • countLevyRateRealMatrix 2 2 γ) m n : ℝ) : ℂ) =
      (uniformMultinomialProb 2 2 n.1 : ℂ) * ∑ l ∈ nonzeroCountSet 2 2,
        countLevyEigenvalRepaired 2 2 γ 1 l * (mvKrawtchoukScale 2 2 l : ℂ) *
          mvKrawtchouk 2 l m.1 * star (mvKrawtchouk 2 l n.1) := by
  let ζ₀ : ZMod 2 → ℕ := ![1, 1]
  let γ : (ZMod 2 → ℕ) → ℝ := Pi.single ζ₀ 1
  let m : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod 2)) 2) :=
    ⟨![2, 0], (mem_piAntidiag_univ_iff ![2, 0] 2).mpr (by decide)⟩
  let n : ↥(Finset.piAntidiag (Finset.univ : Finset (ZMod 2)) 2) :=
    ⟨![1, 1], (mem_piAntidiag_univ_iff ![1, 1] 2).mpr (by decide)⟩
  have hγ : ∀ ζ ∈ Finset.piAntidiag Finset.univ 2, ζ ≠ Pi.single 0 2 → 0 ≤ γ ζ :=
    fun ζ _ _ ↦ by dsimp [γ]; rw [Pi.single_apply]; split_ifs <;> norm_num
  have hζ₀_ne : ζ₀ ≠ Pi.single 0 2 := fun h ↦ by have h1 := congrFun h 1; simp [ζ₀] at h1
  have hζ₀_mem : ζ₀ ∈ (Finset.piAntidiag Finset.univ 2).erase (Pi.single 0 2) :=
    Finset.mem_erase.mpr ⟨hζ₀_ne, (mem_piAntidiag_univ_iff ζ₀ 2).mpr (by decide)⟩
  have hmn_ne : m.1 ≠ n.1 := fun h ↦ by have h0 := congrFun h 0; simp [m, n] at h0
  have hQmn : countLevyRateRealMatrix 2 2 γ m n = 1 := by
    rw [countLevyRateRealMatrix_apply,
      countLevyRateMatrix_offDiag_eq_sum_countTransitionProb γ m.2 n.2 hmn_ne, Complex.re_sum,
      Finset.sum_eq_single ζ₀ _ (fun h ↦ absurd hζ₀_mem h)]
    · rw [Complex.ofReal_re]
      have hm_single : m.1 = Pi.single 0 2 := by ext j; fin_cases j <;> decide
      have hm_sum : ∑ j : ZMod 2, m.1 j = 2 := by decide
      have hmult_m : Nat.multinomial Finset.univ m.1 = 1 := by
        rw [hm_single, Nat.multinomial_single]
      have htrans : countTransitionProb (countFiberUniformDist 2 2 ζ₀) 1 m.1 n.1 = 1 := by
        rw [countTransitionProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_sum h, hmult_m,
          Nat.cast_one, inv_one, one_mul]
        have hx0 : ∀ x ∈ Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦ counts x = m.1),
            x = 0 := fun x hx ↦ by
          have h1 := (congrFun (Finset.mem_filter.mp hx).2 1).trans (by decide : m.1 1 = 0)
          rw [counts_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
          exact funext fun i ↦ (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) (x i)
            (h1 (Finset.mem_univ i))
        have h0mem : (0 : Fin 2 → ZMod 2) ∈
            Finset.univ.filter (fun x : Fin 2 → ZMod 2 ↦ counts x = m.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext j; rw [counts_apply]; fin_cases j <;> decide⟩
        rw [Finset.sum_eq_single 0 (fun x hx hne ↦ absurd (hx0 x hx) hne)
          (fun hnot ↦ absurd h0mem hnot)]
        have hy : ∀ y ∈ Finset.univ.filter (fun y : Fin 2 → ZMod 2 ↦ counts y = n.1),
            ((Matrix.of (fun a b : Fin 2 → ZMod 2 ↦ countFiberUniformDist 2 2 ζ₀ (b - a))) ^ 1)
              0 y = ((Nat.multinomial Finset.univ ζ₀ : ℝ))⁻¹ := fun y hy ↦ by
          rw [pow_one, Matrix.of_apply, sub_zero, countFiberUniformDist,
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hy).2 h]
        rw [Finset.sum_congr rfl hy, Finset.sum_const,
          card_fiber_counts (by decide : ∑ j : ZMod 2, n.1 j = 2), nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _)))
      have hden : 2 - ζ₀ 0 = 1 := by decide
      rw [show γ ζ₀ = 1 by simp [γ], hden, Nat.cast_one, div_one, one_mul, htrans]
    · intro ζ _ hne; simp [γ, hne]
  exact ⟨countLevyRateRealMatrix_isMarkovGenerator hγ, hQmn, by rw [hQmn]; norm_num,
    exp_countLevyRateRealMatrix_eq γ 1 m n⟩


end

end Papers.arxiv_2602_19469
