module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Chakraborty, Varinder Kumar, "Fredholm
   Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes",
   arXiv:2601.10753, https://arxiv.org/abs/2601.10753. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10753.CanonicalOperator
public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ClassInvariants
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Zeta-Regularized Determinant via Hurwitz Zeta Function

This module formalizes Appendix A of Chakraborty and Kumar,
*Fredholm Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier
Modes* (`arXiv:2601.10753v1`):

- **Sections A.1 & A.2**: The multiplicity-$2$ characterization
  of the singular values $|k + \tfrac{1}{2}|$ (`abs_halfInt_eq_nat_add_half_iff`,
  `abs_halfInt_preimage_eq_pair`, `abs_halfInt_multiplicity_two`, `range_abs_halfInt`), the
  spectral zeta function $\zeta_{|\widetilde{A}|}(s) = 2\,\zeta(s, \tfrac{1}{2})$
  (`twistedSpectralZeta`), its Dirichlet series over $\mathbb{N}$ (`hasSum_twistedSpectralZeta`)
  and over $\mathbb{Z}$ (`hasSum_twistedSpectralZeta_over_int`), and the Hurwitz–Riemann identity
  $\zeta_{|\widetilde{A}|}(s) = 2(2^s - 1)\zeta(s)$ for $\mathrm{Re}(s) > 1$
  (`twistedSpectralZeta_eq_riemannZeta`, Proposition A.3).
- **Section A.3**: Analytic continuation to $\mathrm{Re}(w) < 0$
  via the Hurwitz functional equation (`hurwitzZeta_half_eq_of_re_lt_zero`), derivative evaluation
  $\zeta'(0, \tfrac{1}{2}) = -\tfrac{1}{2}\log 2$ (`deriv_hurwitzZeta_half_zero`,
  `lerch_half_formula_check`), $\zeta'_{|\widetilde{A}|}(0) = -\log 2$
  (`deriv_twistedSpectralZeta_zero`), and the zeta-regularized determinant
  $\det_\zeta(|\widetilde{A}|) = \exp(-\zeta'_{|\widetilde{A}|}(0)) = 2$
  (`twistedZetaDet`, `twistedZetaDet_eq_two`, Theorem A.4).
- **Section A.4**: Comparison with the standard periodic derivative operator $D = i\frac{d}{dx}$
  (`stdDerivativeSpectralZeta`, `hasSum_stdDerivativeSpectralZeta`, `stdDerivativeZetaDet_eq`,
  `unitModeZetaDet_eq`, `zetaDet_comparison_ratio`, `secA4_line784_algebraic_counterexample`,
  and `secA4_stdZeta_counterexample`).
- **Section A.5**: Finite partial-product form of $\prod_{n=0}^{N-1}(n + \tfrac{1}{2})$
  (`twistedHalfInt_prod_eq_odd_div_two`).
- **Section A.6**: The heat trace $\mathrm{Tr}(e^{-t|\widetilde{A}|^2})$
  (`twistedHeatTrace`, `twistedHeatTrace_eq_two_mul_nat`), its identification with
  `Real.jacobiTheta2 0 (Real.exp (-t))` (`twistedHeatTrace_eq_jacobiTheta2`,
  `twistedHeatTrace_ne_two_mul_jacobiTheta2`), its exact modular transformation via the
  two-variable Jacobi theta function (`twistedHeatTrace_modular`), the small-$t$ asymptotic
  $\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) - \sqrt{\pi/t} = o(1)$ as $t \to 0^+$
  (`twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero`,
  `twistedHeatTrace_isLittleO_sub_sqrt_pi_div`, `proposition_A_7_repair`), and refutations of
  the unscaled asymptotic $1/\sqrt{\pi t} + O(1)$ stated in Proposition A.7
  (`proposition_A_7_counterexample`, `proposition_A_7_isBigO_counterexample`).

## Main declarations

- `Papers.arxiv_2601_10753.abs_halfInt_eq_nat_add_half_iff`,
  `Papers.arxiv_2601_10753.abs_halfInt_preimage_eq_pair`,
  `Papers.arxiv_2601_10753.abs_halfInt_multiplicity_two`,
  `Papers.arxiv_2601_10753.range_abs_halfInt`: Section A.1 multiplicity-$2$ spectrum.
- `Papers.arxiv_2601_10753.twistedSpectralZeta`: spectral zeta function
  $\zeta_{|\widetilde{A}|}(s) = 2\,\zeta(s, \tfrac{1}{2})$.
- `Papers.arxiv_2601_10753.hasSum_twistedSpectralZeta`,
  `Papers.arxiv_2601_10753.hasSum_twistedSpectralZeta_over_int`,
  `Papers.arxiv_2601_10753.twistedSpectralZeta_eq_riemannZeta`: Proposition A.3.
- `Papers.arxiv_2601_10753.twistedZetaDet`,
  `Papers.arxiv_2601_10753.twistedZetaDet_eq_two`: Theorem A.4.
- `Papers.arxiv_2601_10753.stdDerivativeSpectralZeta`,
  `Papers.arxiv_2601_10753.hasSum_stdDerivativeSpectralZeta`,
  `Papers.arxiv_2601_10753.secA4_line784_algebraic_counterexample`,
  `Papers.arxiv_2601_10753.secA4_stdZeta_counterexample`: Section A.4 comparison and
  counterexamples.
- `Papers.arxiv_2601_10753.twistedHeatTrace`,
  `Papers.arxiv_2601_10753.twistedHeatTrace_eq_jacobiTheta2`,
  `Papers.arxiv_2601_10753.twistedHeatTrace_ne_two_mul_jacobiTheta2`,
  `Papers.arxiv_2601_10753.twistedHeatTrace_modular`,
  `Papers.arxiv_2601_10753.twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero`,
  `Papers.arxiv_2601_10753.twistedHeatTrace_isLittleO_sub_sqrt_pi_div`,
  `Papers.arxiv_2601_10753.proposition_A_7_repair`,
  `Papers.arxiv_2601_10753.proposition_A_7_counterexample`,
  `Papers.arxiv_2601_10753.proposition_A_7_isBigO_counterexample`: Section A.6 heat trace and
  Proposition A.7 analysis.

## Source correspondence

Corresponds to `Main.tex`:
- Sections A.1–A.2 (`\label{prop:zeta-hurwitz}`, Proposition A.3):
  `abs_halfInt_eq_nat_add_half_iff`, `abs_halfInt_preimage_eq_pair`, `abs_halfInt_multiplicity_two`,
  `range_abs_halfInt`, `twistedSpectralZeta`, `hasSum_twistedSpectralZeta`,
  `hasSum_twistedSpectralZeta_over_int`, `twistedSpectralZeta_eq_riemannZeta`.
- Section A.3 (`\label{thm:zeta-det}`, Theorem A.4): `hurwitzZeta_half_eq_of_re_lt_zero`,
  `deriv_hurwitzZeta_half_zero`, `lerch_half_formula_check`, `deriv_twistedSpectralZeta_zero`,
  `twistedZetaDet`, `twistedZetaDet_eq_two`.
- Section A.4: `stdDerivativeSpectralZeta`, `hasSum_stdDerivativeSpectralZeta`,
  `stdDerivativeZetaDet_eq`, `unitModeZetaDet_eq`, `zetaDet_comparison_ratio`,
  `secA4_line784_algebraic_counterexample`, `secA4_stdZeta_counterexample`.
- Section A.5: `twistedHalfInt_prod_eq_odd_div_two`.
- Section A.6 (Proposition A.7): `twistedHeatTrace`, `twistedHeatTrace_eq_two_mul_nat`,
  `twistedHeatTrace_eq_jacobiTheta2`, `twistedHeatTrace_ne_two_mul_jacobiTheta2`,
  `twistedHeatTrace_modular`, `twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero`,
  `twistedHeatTrace_isLittleO_sub_sqrt_pi_div`, `proposition_A_7_repair`,
  `proposition_A_7_counterexample`, `proposition_A_7_isBigO_counterexample`.
-/

namespace Papers.arxiv_2601_10753

public section

open scoped Topology
open Filter Set Complex

/-! ### 1. Sections A.1 & A.2: Spectral Zeta Function and Hurwitz Zeta Relation -/

/-- **Section A.1**: Characterization of the two integer modes $k \in \mathbb{Z}$ whose
singular value $|k + \tfrac{1}{2}|$ equals $n + \tfrac{1}{2}$ for $n \in \mathbb{N}$. -/
theorem abs_halfInt_eq_nat_add_half_iff (k : ℤ) (n : ℕ) :
    |(k : ℝ) + 1 / 2| = (n : ℝ) + 1 / 2 ↔ k = (n : ℤ) ∨ k = -((n : ℤ) + 1) := by
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 / 2 := by positivity
  rw [abs_eq hnonneg]
  constructor
  · rintro (h | h)
    · left
      have hk : (k : ℝ) = ((n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hk
    · right
      have hk : (k : ℝ) = ((-((n : ℤ) + 1) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hk
  · rintro (rfl | rfl)
    · left; push_cast; ring
    · right; push_cast; ring

/-- **Section A.1**: Preimage of $n + \tfrac{1}{2}$ under $k \mapsto |k + \tfrac{1}{2}|$ is
the unordered pair $\{n, -(n + 1)\}$. -/
theorem abs_halfInt_preimage_eq_pair (n : ℕ) :
    {k : ℤ | |(k : ℝ) + 1 / 2| = (n : ℝ) + 1 / 2} = {(n : ℤ), -((n : ℤ) + 1)} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact abs_halfInt_eq_nat_add_half_iff k n

/-- **Section A.1**: Each eigenvalue $n + \tfrac{1}{2}$ ($n \in \mathbb{N}$) of
$|\widetilde{A}|$ has multiplicity $2$. -/
theorem abs_halfInt_multiplicity_two (n : ℕ) :
    {k : ℤ | |(k : ℝ) + 1 / 2| = (n : ℝ) + 1 / 2}.ncard = 2 := by
  rw [abs_halfInt_preimage_eq_pair]
  exact Set.ncard_pair (by omega)

/-- **Section A.1**: The set of singular values $\{|k + \tfrac{1}{2}| : k \in \mathbb{Z}\}$
coincides with $\{n + \tfrac{1}{2} : n \in \mathbb{N}\}$. -/
theorem range_abs_halfInt :
    Set.range (fun k : ℤ ↦ |(k : ℝ) + 1 / 2|) =
      Set.range (fun n : ℕ ↦ (n : ℝ) + 1 / 2) := by
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : 0 ≤ k
    · refine ⟨k.toNat, ?_⟩
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      exact ((abs_halfInt_eq_nat_add_half_iff k k.toNat).mpr (Or.inl hkn)).symm
    · refine ⟨(-k - 1).toNat, ?_⟩
      have hkn : k = -(((-k - 1).toNat : ℤ) + 1) := by omega
      exact ((abs_halfInt_eq_nat_add_half_iff k (-k - 1).toNat).mpr (Or.inr hkn)).symm
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), (abs_halfInt_eq_nat_add_half_iff n n).mpr (Or.inl rfl)⟩

/-- **Section A.1 & A.2**: The spectral zeta function of $|\widetilde{A}|$, defined via the
Hurwitz zeta function at $a = \tfrac{1}{2}$ by
$\zeta_{|\widetilde{A}|}(s) := 2\,\zeta(s, \tfrac{1}{2})$, which provides its meromorphic
continuation to $\mathbb{C} \setminus \{1\}$. -/
noncomputable def twistedSpectralZeta (s : ℂ) : ℂ :=
  2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s

theorem twistedSpectralZeta_def :
    twistedSpectralZeta =
      fun s ↦ 2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s := by
  unfold twistedSpectralZeta
  rfl

@[simp]
theorem twistedSpectralZeta_apply (s : ℂ) :
    twistedSpectralZeta s = 2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s := by
  unfold twistedSpectralZeta
  rfl

/-- Analyticity of $\zeta_{|\widetilde{A}|}(s)$ on $\mathbb{C} \setminus \{1\}$. -/
theorem differentiableAt_twistedSpectralZeta {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ twistedSpectralZeta s := by
  rw [twistedSpectralZeta_def]
  exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hs).const_mul 2

/-- **Proposition A.3(1)**: For $\mathrm{Re}(s) > 1$, the
Dirichlet series $2 \sum_{n=0}^\infty (n + \tfrac{1}{2})^{-s}$ converges to
$\zeta_{|\widetilde{A}|}(s) = 2\,\zeta(s, \tfrac{1}{2})$. -/
theorem hasSum_twistedSpectralZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (2 : ℂ) * ((n : ℂ) + 1 / 2) ^ (-s)) (twistedSpectralZeta s) := by
  rw [twistedSpectralZeta_apply]
  have ha : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hh := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).mul_left 2
  refine hh.congr_fun fun n ↦ ?_
  have hcast : ((n : ℂ) + ((1 / 2 : ℝ) : ℂ)) = (n : ℂ) + 1 / 2 := by push_cast; ring
  rw [hcast, cpow_neg, ← one_div]

private lemma hasSum_hurwitzZeta_half_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((|(n : ℝ) + 1 / 2| : ℝ) : ℂ) ^ (-s))
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s) := by
  have ha : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).congr_fun fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  rw [abs_of_pos hpos, cpow_neg, ← one_div]
  push_cast
  ring

/-- **Section A.1**: Equivalent summation over all $k \in \mathbb{Z}$ of the singular values
$|k + \tfrac{1}{2}|^{-s}$ of $\widetilde{A}$ for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_twistedSpectralZeta_over_int {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℤ ↦ ((|(k : ℝ) + 1 / 2| : ℝ) : ℂ) ^ (-s)) (twistedSpectralZeta s) := by
  let f : ℤ → ℂ := fun k ↦ ((|(k : ℝ) + 1 / 2| : ℝ) : ℂ) ^ (-s)
  have hf₁ : HasSum (fun n : ℕ ↦ f ↑n)
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s) := by
    simpa [f] using hasSum_hurwitzZeta_half_cpow hs
  have hf_shift : HasSum (fun n : ℕ ↦ f (-(↑(n + 1) : ℤ)))
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s) := by
    refine (hasSum_hurwitzZeta_half_cpow hs).congr_fun fun n ↦ ?_
    simp only [f, Int.cast_neg, Nat.cast_add, Nat.cast_one]
    congr 2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
    have hneg : (-↑((n : ℤ) + 1) + 1 / 2 : ℝ) = -((n : ℝ) + 1 / 2) := by push_cast; ring
    rw [hneg, abs_neg, abs_of_pos hpos]
  have hasSum_nat_succ : ∀ (g : ℕ → ℂ) (a : ℂ),
      HasSum (fun n : ℕ ↦ g (n + 1)) a → HasSum g (a + g 0) := by
    intro g a h
    simpa using (hasSum_nat_add_iff 1).mp h
  have hf₂ : HasSum (fun n : ℕ ↦ f (-↑n))
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s + f 0) :=
    hasSum_nat_succ (fun n : ℕ ↦ f (-↑n))
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s)
      (hf_shift.congr_fun fun n ↦ by simp)
  have htot := HasSum.of_nat_of_neg hf₁ hf₂
  have hsum_eq : HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s +
      (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s + f 0) - f 0 =
      twistedSpectralZeta s := by
    rw [twistedSpectralZeta_apply]
    ring
  rwa [hsum_eq] at htot

private lemma two_cpow_mul_neg (s : ℂ) : (2 : ℂ) ^ s * (2 : ℂ) ^ (-s) = 1 := by
  rw [← cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), add_neg_cancel, cpow_zero]

private lemma two_mul_cpow (z s : ℂ) (hs : s ≠ 0) : (2 * z) ^ s = (2 : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_cpow hs]
  · have h2z : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
    rw [cpow_def_of_ne_zero h2z, cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      cpow_def_of_ne_zero hz, ← Complex.exp_add]
    congr 1
    have hlog := Complex.log_ofReal_mul (r := 2) (by norm_num) hz
    rw [Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat] at hlog
    rw [hlog]
    ring

private lemma tsum_even_nat_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℂ) ^ s) = (2 : ℂ) ^ (-s) * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_re] at hs; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hs, ← tsum_mul_left]
  congr 1 with m
  have hcast : ((2 * m : ℕ) : ℂ) = (2 : ℂ) * (m : ℂ) := by push_cast; ring
  rw [hcast, two_mul_cpow _ _ hs0, one_div, mul_inv, ← cpow_neg]
  ring

private lemma tsum_odd_nat_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, 1 / ((2 * m + 1 : ℕ) : ℂ) ^ s) =
      (2 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_re] at hs; linarith
  have ha : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  rw [← (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).tsum_eq, ← tsum_mul_left]
  congr 1 with m
  have hcast : ((2 * m + 1 : ℕ) : ℂ) = (2 : ℂ) * ((m : ℂ) + ((1 / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hcast, two_mul_cpow _ _ hs0, one_div, mul_inv, ← cpow_neg]
  ring

private lemma summable_one_div_nat_cpow_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) := by
  have ha : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ha hs).summable.congr fun n ↦ ?_
  simp

private lemma hurwitzZeta_half_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
      ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hsum := summable_one_div_nat_cpow_of_one_lt_re hs
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s)
    (hsum.comp_injective (fun a b h ↦ by omega))
    (hsum.comp_injective (fun a b h ↦ by omega))
  have htot : (2 : ℂ) ^ (-s) * riemannZeta s +
      (2 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
      riemannZeta s := by
    rw [← tsum_even_nat_cpow hs, ← tsum_odd_nat_cpow hs, zeta_eq_tsum_one_div_nat_cpow hs]
    exact hsplit
  generalize HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s = H at htot ⊢
  generalize riemannZeta s = Z at htot ⊢
  have h2 : (2 : ℂ) ^ (-s) * H = (1 - (2 : ℂ) ^ (-s)) * Z := by
    linear_combination htot
  calc H = ((2 : ℂ) ^ s * (2 : ℂ) ^ (-s)) * H := by rw [two_cpow_mul_neg, one_mul]
    _ = (2 : ℂ) ^ s * ((2 : ℂ) ^ (-s) * H) := by ring
    _ = (2 : ℂ) ^ s * ((1 - (2 : ℂ) ^ (-s)) * Z) := by rw [h2]
    _ = ((2 : ℂ) ^ s - (2 : ℂ) ^ s * (2 : ℂ) ^ (-s)) * Z := by ring
    _ = ((2 : ℂ) ^ s - 1) * Z := by rw [two_cpow_mul_neg]

/-- **Proposition A.3(2)**: For $\mathrm{Re}(s) > 1$,
$\zeta_{|\widetilde{A}|}(s) = 2(2^s - 1)\zeta(s)$. -/
theorem twistedSpectralZeta_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    twistedSpectralZeta s = 2 * ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  rw [twistedSpectralZeta_apply, hurwitzZeta_half_eq_of_one_lt_re hs]
  ring

/-! ### 2. Section A.3: Derivative at $s = 0$ and the Zeta-Determinant -/

private lemma unitAddCircle_half_neg :
    -(((1 / 2 : ℝ) : UnitAddCircle)) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  symm
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← QuotientAddGroup.mk_add, show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num]
  exact AddCircle.coe_period (1 : ℝ)

private lemma expZeta_half_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HurwitzZeta.expZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
      ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  rw [← (HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / 2 : ℝ) hs).tsum_eq]
  have hsum_alt : Summable (fun n : ℕ ↦
      cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * n) / (n : ℂ) ^ s) :=
    (HurwitzZeta.hasSum_expZeta_of_one_lt_re (1 / 2 : ℝ) hs).summable
  have hsplit := tsum_even_add_odd
    (f := fun n : ℕ ↦ cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * n) / (n : ℂ) ^ s)
    (hsum_alt.comp_injective (fun a b h ↦ by omega))
    (hsum_alt.comp_injective (fun a b h ↦ by omega))
  have heven : (∑' m : ℕ,
      cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m : ℕ) : ℂ)) /
        ((2 * m : ℕ) : ℂ) ^ s) =
      (2 : ℂ) ^ (-s) * riemannZeta s := by
    rw [← tsum_even_nat_cpow hs]
    congr 1 with m
    have hexp : 2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m : ℕ) : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * I) := by push_cast; ring
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_div]
  have hodd : (∑' m : ℕ,
      cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ)) /
        ((2 * m + 1 : ℕ) : ℂ) ^ s) =
      -((1 - (2 : ℂ) ^ (-s)) * riemannZeta s) := by
    have hodd_pos := tsum_odd_nat_cpow hs
    rw [hurwitzZeta_half_eq_of_one_lt_re hs] at hodd_pos
    have hsimp : (2 : ℂ) ^ (-s) * (((2 : ℂ) ^ s - 1) * riemannZeta s) =
        (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
      generalize riemannZeta s = Z
      calc (2 : ℂ) ^ (-s) * (((2 : ℂ) ^ s - 1) * Z)
          = ((2 : ℂ) ^ s * (2 : ℂ) ^ (-s) - (2 : ℂ) ^ (-s)) * Z := by ring
        _ = (1 - (2 : ℂ) ^ (-s)) * Z := by rw [two_cpow_mul_neg]
    rw [hsimp] at hodd_pos
    rw [← hodd_pos, ← tsum_neg]
    congr 1 with m
    have hexp : 2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * I) + ↑Real.pi * I := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
      one_mul, Complex.exp_pi_mul_I]
    ring
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
  calc (∑' n : ℕ, cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * n) / (n : ℂ) ^ s)
      = (∑' m : ℕ,
          cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m : ℕ) : ℂ)) /
            ((2 * m : ℕ) : ℂ) ^ s) +
        (∑' m : ℕ,
          cexp (2 * ↑Real.pi * I * ((1 / 2 : ℝ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ)) /
            ((2 * m + 1 : ℕ) : ℂ) ^ s) := hsplit.symm
    _ = (2 : ℂ) ^ (-s) * riemannZeta s + -((1 - (2 : ℂ) ^ (-s)) * riemannZeta s) := by
          rw [heven, hodd]
    _ = ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
          rw [h2pow]
          generalize riemannZeta s = Z
          ring

/-- Functional identity $\zeta(w, \tfrac{1}{2}) = (2^w - 1)\zeta(w)$ on the left half-plane
$\mathrm{Re}(w) < 0$. -/
theorem hurwitzZeta_half_eq_of_re_lt_zero {w : ℂ} (hw : w.re < 0) :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w =
      ((2 : ℂ) ^ w - 1) * riemannZeta w := by
  set s : ℂ := 1 - w
  have hs : 1 < s.re := by simp [s]; linarith
  have hw_eq : w = 1 - s := by simp [s]
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hs_ne1 : s ≠ 1 := by
    intro h
    rw [h, one_re] at hs
    exact lt_irrefl 1 hs
  rw [hw_eq, HurwitzZeta.hurwitzZeta_one_sub _ hs_nat (Or.inr hs_ne1), unitAddCircle_half_neg,
    expZeta_half_eq_of_one_lt_re hs]
  have hcos : cexp (-↑Real.pi * I * s / 2) + cexp (↑Real.pi * I * s / 2) =
      2 * Complex.cos (↑Real.pi * s / 2) := by
    rw [Complex.cos]
    have h1 : ↑Real.pi * s / 2 * I = ↑Real.pi * I * s / 2 := by ring
    have h2 : -(↑Real.pi * s / 2) * I = -↑Real.pi * I * s / 2 := by ring
    rw [h1, h2]
    ring
  calc (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
        (cexp (-↑Real.pi * I * s / 2) * (((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s) +
          cexp (↑Real.pi * I * s / 2) * (((2 : ℂ) ^ (1 - s) - 1) * riemannZeta s))
      = ((2 : ℂ) ^ (1 - s) - 1) *
          ((2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
            (cexp (-↑Real.pi * I * s / 2) + cexp (↑Real.pi * I * s / 2)) * riemannZeta s) := by
        ring
    _ = ((2 : ℂ) ^ (1 - s) - 1) *
          (2 * (2 * ↑Real.pi) ^ (-s) * Complex.Gamma s *
            Complex.cos (↑Real.pi * s / 2) * riemannZeta s) := by
        rw [hcos]; ring
    _ = ((2 : ℂ) ^ (1 - s) - 1) * riemannZeta (1 - s) := by
        rw [riemannZeta_one_sub hs_nat hs_ne1]

/-- **Section A.3 (Step 2)**: Derivative of the Hurwitz zeta function at $s = 0$,
$\zeta'(0, \tfrac{1}{2}) = -\tfrac{1}{2}\log 2$. -/
theorem deriv_hurwitzZeta_half_zero :
    deriv (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 =
      -((Real.log 2 : ℝ) : ℂ) / 2 := by
  let f₁ : ℂ → ℂ := HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)
  let f₂ : ℂ → ℂ := fun w ↦ ((2 : ℂ) ^ w - 1) * riemannZeta w
  have hf₁_diff : DifferentiableAt ℂ f₁ 0 :=
    HurwitzZeta.differentiableAt_hurwitzZeta _ (by norm_num : (0 : ℂ) ≠ 1)
  have hu : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) ^ w - 1) ((2 : ℂ) ^ (0 : ℂ) * Complex.log 2) 0 := by
    have hpow := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))
    simpa using hpow.sub_const 1
  have hv : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  have hf₂_deriv : HasDerivAt f₂ (-((Real.log 2 : ℝ) : ℂ) / 2) 0 := by
    have hmul := hu.mul hv
    have hval : ((2 : ℂ) ^ (0 : ℂ) * Complex.log 2) * riemannZeta 0 +
        ((2 : ℂ) ^ (0 : ℂ) - 1) * deriv riemannZeta 0 = -((Real.log 2 : ℝ) : ℂ) / 2 := by
      rw [cpow_zero, riemannZeta_zero, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rwa [hval] at hmul
  let w : ℕ → ℂ := fun n ↦ (((-(n + 1 : ℝ)⁻¹ : ℝ)) : ℂ)
  have hw_re : ∀ n : ℕ, (w n).re < 0 := by
    intro n
    simp only [w, ofReal_re, neg_lt_zero, inv_pos]
    positivity
  have hw_ne : ∀ n : ℕ, w n ≠ 0 := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [hw_re n]
  have hw_tendsto : Tendsto w atTop (nhds 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ -((n + 1 : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    change Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ -((n + 1 : ℝ)⁻¹)) atTop (nhds 0)
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hagree : ∀ n : ℕ, f₁ (w n) = f₂ (w n) :=
    fun n ↦ hurwitzZeta_half_eq_of_re_lt_zero (hw_re n)
  have hf₀ : f₁ 0 = f₂ 0 := by
    have ht₁ := (hf₁_diff.continuousAt.tendsto).comp hw_tendsto
    have ht₂ := (hf₂_deriv.continuousAt.tendsto).comp hw_tendsto
    have hcomp : f₁ ∘ w = f₂ ∘ w := funext hagree
    rw [hcomp] at ht₁
    exact tendsto_nhds_unique ht₁ ht₂
  have hsl₁ : Tendsto (fun n : ℕ ↦ (w n)⁻¹ * (f₁ (w n) - f₁ 0)) atTop (nhds (deriv f₁ 0)) := by
    have hsl := hf₁_diff.hasDerivAt.tendsto_slope_zero
    have hw_nhds : Tendsto w atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_tendsto, Eventually.of_forall hw_ne⟩
    convert hsl.comp hw_nhds using 1
    ext n
    simp [zero_add]
  have hsl₂ : Tendsto (fun n : ℕ ↦ (w n)⁻¹ * (f₂ (w n) - f₂ 0)) atTop
      (nhds (-((Real.log 2 : ℝ) : ℂ) / 2)) := by
    have hsl := hf₂_deriv.tendsto_slope_zero
    have hw_nhds : Tendsto w atTop (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr ⟨hw_tendsto, Eventually.of_forall hw_ne⟩
    convert hsl.comp hw_nhds using 1
    ext n
    simp [zero_add]
  have hsl_eq : (fun n : ℕ ↦ (w n)⁻¹ * (f₁ (w n) - f₁ 0)) =
      (fun n : ℕ ↦ (w n)⁻¹ * (f₂ (w n) - f₂ 0)) := by
    ext n
    rw [hagree n, hf₀]
  rw [hsl_eq] at hsl₁
  exact tendsto_nhds_unique hsl₁ hsl₂

/-- **Section A.3 (Step 2, Lerch's formula check)**: Verification that Lerch's formula
$\log(\Gamma(\tfrac{1}{2})/\sqrt{2\pi}) = -\tfrac{1}{2}\log 2$ agrees with
$\zeta'(0, \tfrac{1}{2})$. -/
theorem lerch_half_formula_check :
    Complex.log ((Real.Gamma (1 / 2) : ℂ) / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) =
      -((Real.log 2 : ℝ) : ℂ) / 2 := by
  rw [Real.Gamma_one_half_eq, ← Complex.ofReal_div]
  have hratio : Real.sqrt Real.pi / Real.sqrt (2 * Real.pi) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  rw [hratio, ← Complex.ofReal_log (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- **Section A.3 (Step 3)**: Derivative of the spectral zeta function at $s = 0$,
$\zeta'_{|\widetilde{A}|}(0) = -\log 2$. -/
theorem deriv_twistedSpectralZeta_zero :
    deriv twistedSpectralZeta 0 = -((Real.log 2 : ℝ) : ℂ) := by
  have hdiff : DifferentiableAt ℂ (HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) 0 :=
    HurwitzZeta.differentiableAt_hurwitzZeta _ (by norm_num : (0 : ℂ) ≠ 1)
  rw [twistedSpectralZeta_def, deriv_const_mul 2 hdiff, deriv_hurwitzZeta_half_zero]
  ring

/-- **Section A.3**: The zeta-regularized determinant
$\det_\zeta(|\widetilde{A}|) := \exp(-\zeta'_{|\widetilde{A}|}(0))$. -/
noncomputable def twistedZetaDet : ℂ :=
  Complex.exp (-deriv twistedSpectralZeta 0)

theorem twistedZetaDet_def :
    twistedZetaDet = Complex.exp (-deriv twistedSpectralZeta 0) := by
  unfold twistedZetaDet
  rfl

/-- **Theorem A.4**: The zeta-regularized determinant of
$|\widetilde{A}|$ equals $2$. -/
theorem twistedZetaDet_eq_two : twistedZetaDet = 2 := by
  rw [twistedZetaDet_def, deriv_twistedSpectralZeta_zero, neg_neg, ← Complex.ofReal_exp,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-! ### 3. Section A.4: Comparison with the Standard Derivative Operator -/

/-- **Section A.4**: Spectral zeta function of the standard periodic derivative operator
$D = i\frac{d}{dx}$ on $L^2([0,1])$ with the zero mode excluded,
$\zeta_{|D|}(s) = 2 \sum_{n=1}^\infty (2\pi n)^{-s} = 2(2\pi)^{-s}\zeta(s)$. -/
noncomputable def stdDerivativeSpectralZeta (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℂ) ^ (-s)) * riemannZeta s

theorem stdDerivativeSpectralZeta_def :
    stdDerivativeSpectralZeta = fun s ↦ 2 * ((2 * Real.pi : ℂ) ^ (-s)) * riemannZeta s := by
  unfold stdDerivativeSpectralZeta
  rfl

@[simp]
theorem stdDerivativeSpectralZeta_apply (s : ℂ) :
    stdDerivativeSpectralZeta s = 2 * ((2 * Real.pi : ℂ) ^ (-s)) * riemannZeta s := by
  unfold stdDerivativeSpectralZeta
  rfl

/-- **Section A.4**: For $\mathrm{Re}(s) > 1$, the Dirichlet series over nonzero modes
$2 \sum_{n=1}^\infty (2\pi n)^{-s}$ converges to $\zeta_{|D|}(s) = 2(2\pi)^{-s}\zeta(s)$. -/
theorem hasSum_stdDerivativeSpectralZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 2 * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-s))
      (stdDerivativeSpectralZeta s) := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_re] at hs; linarith
  have hzeta : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (summable_one_div_nat_cpow_of_one_lt_re hs).hasSum
  have hshift : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ s) (riemannZeta s) := by
    have h := (hasSum_nat_add_iff' 1).mpr hzeta
    simpa [Finset.sum_range_one, zero_cpow hs0] using h
  rw [stdDerivativeSpectralZeta_apply]
  refine (hshift.mul_left (2 * (2 * (Real.pi : ℂ)) ^ (-s))).congr_fun fun n ↦ ?_
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hn_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul : ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-s) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    rw [Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg h2pi_nonneg hn_nonneg (-s)
  rw [hmul, one_div, ← cpow_neg]
  push_cast
  ring

/-- Derivative of $\zeta_{|D|}(s) = 2(2\pi)^{-s}\zeta(s)$ at $s = 0$: the scaling factor
$(2\pi)^{-s}$ cancels $2\zeta'(0) = -\log(2\pi)$, yielding $\zeta'_{|D|}(0) = 0$. -/
theorem deriv_stdDerivativeSpectralZeta_zero :
    deriv stdDerivativeSpectralZeta 0 = 0 := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast h2pi_pos.ne'
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_log h2pi_pos.le]
  have hu : HasDerivAt (fun s : ℂ ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s)))
      (2 * ((2 * (Real.pi : ℂ)) ^ (-(0 : ℂ)) * (-1) * Complex.log (2 * (Real.pi : ℂ)))) 0 := by
    have hneg : HasDerivAt (fun s : ℂ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    simpa using (hneg.const_cpow (Or.inl h2pi_ne)).const_mul 2
  have hv : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt
  have hmul := hu.mul hv
  have hfun : ((fun s : ℂ ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s))) * riemannZeta) =
      stdDerivativeSpectralZeta := by
    ext s; simp [stdDerivativeSpectralZeta_apply]
  rw [hfun] at hmul
  rw [hmul.deriv, neg_zero, cpow_zero, riemannZeta_zero, deriv_riemannZeta_zero, hlog]
  ring

/-- **Section A.4**: On $[0,1]$ where $|D|$ has eigenvalues $2\pi n$ ($n \ge 1$) of
multiplicity $2$, $\det_\zeta(|D|) = \exp(-\zeta'_{|D|}(0)) = 1$. -/
theorem stdDerivativeZetaDet_eq :
    Complex.exp (-deriv stdDerivativeSpectralZeta 0) = 1 := by
  rw [deriv_stdDerivativeSpectralZeta_zero, neg_zero, Complex.exp_zero]

/-- On $[0, 2\pi]$ where the nonzero eigenvalues of $|i\frac{d}{dx}|$ are $n \ge 1$ with
multiplicity $2$, the spectral zeta function $2\zeta(s)$ has zeta-regularized determinant
$\exp(-(2\zeta)'(0)) = 2\pi$. -/
theorem unitModeZetaDet_eq :
    Complex.exp (-deriv (fun s : ℂ ↦ 2 * riemannZeta s) 0) = 2 * Real.pi := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_log h2pi_pos.le]
  have hv : DifferentiableAt ℂ riemannZeta 0 :=
    differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)
  rw [deriv_const_mul 2 hv, deriv_riemannZeta_zero, hlog]
  have hsimp : -(2 * (-((Real.log (2 * Real.pi) : ℝ) : ℂ) / 2)) =
      ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by ring
  rw [hsimp, ← Complex.ofReal_exp, Real.exp_log h2pi_pos]
  push_cast
  ring

/-- **Section A.4 (Remark)**: Ratio $(2\pi) / \det_\zeta(|\widetilde{A}|) = \pi$. -/
theorem zetaDet_comparison_ratio :
    (2 * Real.pi : ℂ) / twistedZetaDet = Real.pi := by
  rw [twistedZetaDet_eq_two]
  ring

/-- **Section A.4 (Counterexample to Main.tex:784)**: For $\mathrm{Re}(s) > 1$,
$1 + 2\sum_{n=1}^\infty (2\pi n)^{-s}$ equals $1 + 2(2\pi)^{-s}\zeta(s)$ rather than
$1 + 2(2\pi)^{-s}(\zeta(s) - 1)$, because the summation already begins at $n = 1$. -/
theorem secA4_line784_algebraic_counterexample {s : ℂ} (hs : 1 < s.re) :
    1 + (∑' n : ℕ, 2 * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-s)) =
      1 + 2 * ((2 * Real.pi : ℂ) ^ (-s)) * riemannZeta s ∧
    1 + (∑' n : ℕ, 2 * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-s)) ≠
      1 + 2 * ((2 * Real.pi : ℂ) ^ (-s)) * (riemannZeta s - 1) := by
  have htsum : (∑' n : ℕ, 2 * ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-s)) =
      2 * ((2 * Real.pi : ℂ) ^ (-s)) * riemannZeta s := by
    rw [(hasSum_stdDerivativeSpectralZeta hs).tsum_eq, stdDerivativeSpectralZeta_apply]
  refine ⟨by rw [htsum], ?_⟩
  rw [htsum]
  intro heq
  have hzero : 2 * ((2 * Real.pi : ℂ) ^ (-s)) = 0 := by
    linear_combination heq
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 2 * Real.pi by positivity).ne'
  have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [cpow_def_of_ne_zero h2pi_ne]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (by norm_num) hpow_ne hzero

/-- **Section A.4 (Counterexample to Main.tex:784–788)**: In `Main.tex` (lines 784–788), the
spectral zeta function of $|D|$ is written $f_{\mathrm{paper}}(s) = 1 + 2(2\pi)^{-s}(\zeta(s) - 1)$
and its zeta-regularized determinant is stated as $2\pi$. Because $\zeta(0) = -\tfrac{1}{2}$ and
$\zeta'(0) = -\tfrac{1}{2}\log(2\pi)$, differentiating $f_{\mathrm{paper}}(s)$ at $s = 0$ yields
$f'_{\mathrm{paper}}(0) = 2\log(2\pi)$, so $\exp(-f'_{\mathrm{paper}}(0)) = (2\pi)^{-2} \neq 2\pi$
(and $\exp(-\zeta'_{|D|}(0)) = 1 \neq 2\pi$ for the zero-mode-excluded series $2(2\pi)^{-s}\zeta(s)$
on $[0,1]$). -/
theorem secA4_stdZeta_counterexample :
    let paperStdSpectralZeta : ℂ → ℂ :=
      fun s ↦ 1 + 2 * ((2 * Real.pi : ℂ) ^ (-s)) * (riemannZeta s - 1)
    Complex.exp (-deriv paperStdSpectralZeta 0) = ((2 * Real.pi : ℂ) ^ 2)⁻¹ ∧
      Complex.exp (-deriv paperStdSpectralZeta 0) ≠ 2 * Real.pi ∧
      Complex.exp (-deriv stdDerivativeSpectralZeta 0) ≠ 2 * Real.pi := by
  intro paperStdSpectralZeta
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_log h2pi_pos.le]
  have hu : HasDerivAt (fun s : ℂ ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s)))
      (2 * ((2 * (Real.pi : ℂ)) ^ (-(0 : ℂ)) * (-1) * Complex.log (2 * (Real.pi : ℂ)))) 0 := by
    have hneg : HasDerivAt (fun s : ℂ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    simpa using (hneg.const_cpow (Or.inl h2pi_ne)).const_mul 2
  have hv : HasDerivAt (fun s : ℂ ↦ riemannZeta s - 1) (deriv riemannZeta 0) 0 :=
    ((differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt).sub_const 1
  have hmul := (hu.mul hv).const_add 1
  have hfun : (fun x : ℂ ↦
      1 + ((fun s : ℂ ↦ 2 * ((2 * (Real.pi : ℂ)) ^ (-s))) * fun s : ℂ ↦ riemannZeta s - 1) x) =
      paperStdSpectralZeta := by
    ext s; simp [paperStdSpectralZeta, mul_assoc]
  rw [hfun] at hmul
  have hderiv : deriv paperStdSpectralZeta 0 = 2 * ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hmul.deriv, neg_zero, cpow_zero, riemannZeta_zero, deriv_riemannZeta_zero, hlog]
    ring
  have hexp : Complex.exp (-deriv paperStdSpectralZeta 0) = ((2 * Real.pi : ℂ) ^ 2)⁻¹ := by
    rw [hderiv]
    have harg : -(2 * ((Real.log (2 * Real.pi) : ℝ) : ℂ)) =
        ((Real.log (((2 * Real.pi) ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp, Real.exp_log (inv_pos.mpr (sq_pos_of_pos h2pi_pos))]
    push_cast
    ring
  refine ⟨hexp, ?_, ?_⟩
  · rw [hexp]
    intro heq
    have hreal : (((2 * Real.pi) ^ 2)⁻¹ : ℝ) = 2 * Real.pi := by
      exact_mod_cast heq
    have hgt1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hlt1 : ((2 * Real.pi) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    linarith
  · rw [stdDerivativeZetaDet_eq]
    intro heq
    have hreal : (1 : ℝ) = 2 * Real.pi := by exact_mod_cast heq
    linarith [Real.two_le_pi]

/-! ### 4. Section A.5: Partial-Product Representation -/

/-- **Section A.5**: Finite partial-product identity
$\prod_{n=0}^{N-1} (n + \tfrac{1}{2}) = \prod_{n=0}^{N-1} \frac{2n + 1}{2}$. -/
theorem twistedHalfInt_prod_eq_odd_div_two (N : ℕ) :
    (∏ n ∈ Finset.range N, ((n : ℝ) + 1 / 2)) =
      ∏ n ∈ Finset.range N, ((2 * (n : ℝ) + 1) / 2) := by
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  ring

/-! ### 5. Section A.6: Heat Trace via Jacobi Theta and Proposition A.4 -/

/-- **Section A.6**: The heat trace
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) = \sum_{k \in \mathbb{Z}} e^{-t(k + 1/2)^2}$. -/
noncomputable def twistedHeatTrace (t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-t * ((k : ℝ) + 1 / 2) ^ 2)

theorem twistedHeatTrace_def :
    twistedHeatTrace = fun t ↦ ∑' k : ℤ, Real.exp (-t * ((k : ℝ) + 1 / 2) ^ 2) := by
  unfold twistedHeatTrace
  rfl

@[simp]
theorem twistedHeatTrace_apply (t : ℝ) :
    twistedHeatTrace t = ∑' k : ℤ, Real.exp (-t * ((k : ℝ) + 1 / 2) ^ 2) := by
  unfold twistedHeatTrace
  rfl

/-- Summability of the heat-trace terms over $\mathbb{N}$ for $t > 0$. -/
theorem summable_twistedHeatTrace_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)) := by
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-t)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
  nlinarith

/-- Summability of the heat-trace terms over $\mathbb{Z}$ for $t > 0$. -/
theorem summable_twistedHeatTrace_int {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ ↦ Real.exp (-t * ((k : ℝ) + 1 / 2) ^ 2)) := by
  have hnat := summable_twistedHeatTrace_nat ht
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · have hshift : Summable (fun n : ℕ ↦
        Real.exp (-t * ((↑(-(↑(n + 1) : ℤ)) : ℝ) + 1 / 2) ^ 2)) := by
      refine hnat.congr fun n ↦ ?_
      congr 1
      push_cast
      ring
    rwa [← summable_nat_add_iff 1]

/-- **Section A.6**: Symmetry of the spectrum yields
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) = 2 \sum_{n=0}^\infty e^{-t(n + 1/2)^2}$ for $t > 0$. -/
theorem twistedHeatTrace_eq_two_mul_nat {t : ℝ} (ht : 0 < t) :
    twistedHeatTrace t = 2 * ∑' n : ℕ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2) := by
  rw [twistedHeatTrace_apply]
  let f : ℤ → ℝ := fun k ↦ Real.exp (-t * ((k : ℝ) + 1 / 2) ^ 2)
  have hnat := summable_twistedHeatTrace_nat ht
  have hf₁ : HasSum (fun n : ℕ ↦ f ↑n) (∑' n : ℕ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)) := by
    simpa [f] using hnat.hasSum
  have hshift : HasSum (fun n : ℕ ↦ f (-(↑(n + 1) : ℤ)))
      (∑' n : ℕ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)) := by
    refine hnat.hasSum.congr_fun fun n ↦ ?_
    simp only [f]
    congr 1
    push_cast
    ring
  have hasSum_nat_succ : ∀ (g : ℕ → ℝ) (a : ℝ),
      HasSum (fun n : ℕ ↦ g (n + 1)) a → HasSum g (a + g 0) := by
    intro g a h
    simpa using (hasSum_nat_add_iff 1).mp h
  have hf₂ : HasSum (fun n : ℕ ↦ f (-↑n))
      ((∑' n : ℕ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)) + f 0) :=
    hasSum_nat_succ (fun n : ℕ ↦ f (-↑n))
      (∑' n : ℕ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2))
      (hshift.congr_fun fun n ↦ by simp)
  rw [(HasSum.of_nat_of_neg hf₁ hf₂).tsum_eq]
  ring

/-- **Section A.6**: Exact identification with the classical second Jacobi theta function
$\vartheta_2(0, q) = 2 q^{1/4} \sum_{n=0}^\infty q^{n(n+1)}$ at $q = e^{-t}$:
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) = \vartheta_2(0, e^{-t})$ for all $t > 0$. -/
theorem twistedHeatTrace_eq_jacobiTheta2 {t : ℝ} (ht : 0 < t) :
    twistedHeatTrace t = Real.jacobiTheta2 0 (Real.exp (-t)) := by
  rw [twistedHeatTrace_eq_two_mul_nat ht, Real.jacobiTheta2_zero_left, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  congr 1 with n
  rw [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **Section A.6 (Convention Note for Main.tex:835)**: Because `Real.jacobiTheta2 0 q` already
includes the classical prefactor $2$, the heat trace equals $\vartheta_2(0, e^{-t})$ rather than
$2\,\vartheta_2(0, e^{-t})$ for every $t > 0$. -/
theorem twistedHeatTrace_ne_two_mul_jacobiTheta2 {t : ℝ} (ht : 0 < t) :
    twistedHeatTrace t ≠ 2 * Real.jacobiTheta2 0 (Real.exp (-t)) := by
  rw [twistedHeatTrace_eq_jacobiTheta2 ht]
  have hpos : 0 < Real.jacobiTheta2 0 (Real.exp (-t)) :=
    Real.jacobiTheta2_zero_pos (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  linarith

/-- **Section A.6 (Exact Modular / Poisson Summation Identity)**: For every $t > 0$,
$$
\mathrm{Tr}\bigl(e^{-t|\widetilde{A}|^2}\bigr)
  = \sqrt{\frac{\pi}{t}} \sum_{n \in \mathbb{Z}} (-1)^n e^{-\pi^2 n^2 / t}.
$$ -/
theorem twistedHeatTrace_modular {t : ℝ} (ht : 0 < t) :
    twistedHeatTrace t =
      Real.sqrt (Real.pi / t) *
        ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t) := by
  let z : ℂ := I * (t : ℂ) / (2 * (Real.pi : ℂ))
  let τ : ℂ := I * (t : ℂ) / (Real.pi : ℂ)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hlhs : ((twistedHeatTrace t : ℝ) : ℂ) =
      cexp (-(t : ℂ) / 4) * jacobiTheta₂ z τ := by
    rw [twistedHeatTrace_apply, Complex.ofReal_tsum, jacobiTheta₂, ← tsum_mul_left]
    congr 1 with k
    rw [Complex.ofReal_exp, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    simp only [z, τ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hnegIτ : -I * τ = (((t / Real.pi : ℝ) : ℂ)) := by
    simp only [τ]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have hsqrt_factor : 1 / (-I * τ) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
    rw [hnegIτ]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow (div_nonneg ht.le Real.pi_pos.le),
      ← Real.sqrt_eq_rpow, ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div ht.le]
    field_simp
  have hexp_cancel : cexp (-(t : ℂ) / 4) * cexp (-↑Real.pi * I * z ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(t : ℂ) / 4 + -↑Real.pi * I * z ^ 2 / τ = 0 := by
      simp only [z, τ]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    rw [hzero, Complex.exp_zero]
  have hzτ : z / τ = 1 / 2 := by
    simp only [z, τ]
    field_simp
  have hinvτ : -1 / τ = I * (Real.pi : ℂ) / (t : ℂ) := by
    simp only [τ]
    field_simp
    ring_nf
    simp only [I_sq]
  have hrhs_sum : jacobiTheta₂ (z / τ) (-1 / τ) =
      ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t) : ℝ) : ℂ) := by
    rw [hzτ, hinvτ, jacobiTheta₂, Complex.ofReal_tsum]
    congr 1 with n
    rw [jacobiTheta₂_term, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_exp]
    have hexp : 2 * ↑Real.pi * I * (n : ℂ) * (1 / 2) +
        ↑Real.pi * I * (n : ℂ) ^ 2 * (I * ↑Real.pi / (t : ℂ)) =
        (n : ℂ) * (↑Real.pi * I) + ((-Real.pi ^ 2 * (n : ℝ) ^ 2 / t : ℝ) : ℂ) := by
      push_cast
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hcomplex : ((twistedHeatTrace t : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / t) *
        ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t) : ℝ) : ℂ) := by
    calc ((twistedHeatTrace t : ℝ) : ℂ)
        = cexp (-(t : ℂ) / 4) * jacobiTheta₂ z τ := hlhs
      _ = cexp (-(t : ℂ) / 4) *
            (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-↑Real.pi * I * z ^ 2 / τ) *
              jacobiTheta₂ (z / τ) (-1 / τ)) := by
          rw [jacobiTheta₂_functional_equation z τ]
      _ = (cexp (-(t : ℂ) / 4) * cexp (-↑Real.pi * I * z ^ 2 / τ)) *
            (1 / (-I * τ) ^ (1 / 2 : ℂ)) * jacobiTheta₂ (z / τ) (-1 / τ) := by ring
      _ = 1 * ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) *
            ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t) : ℝ) : ℂ) := by
          rw [hexp_cancel, hsqrt_factor, hrhs_sum]
      _ = ((Real.sqrt (Real.pi / t) *
            ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t) : ℝ) : ℂ) := by
          push_cast; ring
  exact Complex.ofReal_injective hcomplex

private lemma summable_gaussian_pi_sq_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 * c)) := by
  have hlt1 : Real.exp (-Real.pi ^ 2 * c) < 1 :=
    Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) hc)
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-Real.pi ^ 2 * c)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) hlt1
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have hpi : 0 < Real.pi ^ 2 * c := mul_pos (sq_pos_of_pos Real.pi_pos) hc
  nlinarith

private lemma dual_theta_tsum_split {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t)) =
      1 + (∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
            Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) +
          ∑' m : ℕ, (-1 : ℝ) ^ (-(↑(m + 1) : ℤ)) *
            Real.exp (-Real.pi ^ 2 * (-(↑(m + 1) : ℤ) : ℝ) ^ 2 / t)) := by
  let g : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t)
  have hbase := (summable_gaussian_pi_sq_nat (inv_pos.mpr ht)).norm
  have hpos_sum : Summable (fun n : ℕ ↦ g ↑n) := by
    refine Summable.of_norm_bounded hbase fun n ↦ ?_
    simp only [g, Real.norm_eq_abs, abs_mul, Int.cast_natCast, zpow_natCast,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, div_eq_mul_inv]
    exact le_rfl
  have hneg_sum : Summable (fun n : ℕ ↦ g (-↑n)) := by
    refine Summable.of_norm_bounded hbase fun n ↦ ?_
    simp only [g, Real.norm_eq_abs, abs_mul, Int.cast_neg, Int.cast_natCast, neg_sq,
      zpow_neg, zpow_natCast, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_mul,
      div_eq_mul_inv]
    exact le_rfl
  have hasSum_nat_succ : ∀ (h : ℕ → ℝ) (a : ℝ),
      HasSum (fun n : ℕ ↦ h (n + 1)) a → HasSum h (a + h 0) := by
    intro h a hs
    simpa using (hasSum_nat_add_iff 1).mp hs
  have hf₁ : HasSum (fun n : ℕ ↦ g ↑n) (g 0 + ∑' m : ℕ, g ↑(m + 1)) := by
    have h2 : HasSum (fun m : ℕ ↦ g ↑(m + 1)) (∑' m : ℕ, g ↑(m + 1)) :=
      (hpos_sum.comp_injective (fun a b h ↦ by omega)).hasSum
    simpa [add_comm] using hasSum_nat_succ (fun n : ℕ ↦ g ↑n) (∑' m : ℕ, g ↑(m + 1))
      (h2.congr_fun fun n ↦ by simp)
  have hf₂ : HasSum (fun n : ℕ ↦ g (-↑n)) (g 0 + ∑' m : ℕ, g (-(↑(m + 1) : ℤ))) := by
    have h2 : HasSum (fun m : ℕ ↦ g (-↑(m + 1))) (∑' m : ℕ, g (-(↑(m + 1) : ℤ))) :=
      (hneg_sum.comp_injective (fun a b h ↦ by omega)).hasSum
    simpa [add_comm] using hasSum_nat_succ (fun n : ℕ ↦ g (-↑n))
      (∑' m : ℕ, g (-(↑(m + 1) : ℤ))) (h2.congr_fun fun n ↦ by simp)
  rw [(HasSum.of_nat_of_neg hf₁ hf₂).tsum_eq]
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0]
  simp only [g, Int.cast_natCast, Int.cast_neg]
  ring

private lemma dual_theta_tail_norm_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖(∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t)) - 1‖ ≤
      2 * Real.exp (-Real.pi ^ 2 / t) * (∑' m : ℕ, Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2)) := by
  set C : ℝ := ∑' m : ℕ, Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2)
  have hC_sum : Summable (fun m : ℕ ↦ Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2)) := by
    simpa using summable_gaussian_pi_sq_nat zero_lt_one
  have hdom : Summable (fun m : ℕ ↦ Real.exp (-Real.pi ^ 2 / t) *
      Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2)) :=
    hC_sum.mul_left _
  have hterm : ∀ m : ℕ, ‖(-1 : ℝ) ^ (↑(m + 1) : ℤ) *
      Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖ ≤
      Real.exp (-Real.pi ^ 2 / t) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2) := by
    intro m
    rw [Real.norm_eq_abs, abs_mul, zpow_natCast, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq : 1 + (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
    have hpi_sq : 0 ≤ Real.pi ^ 2 * (m : ℝ) ^ 2 := by positivity
    have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr ht1
    have hmul : Real.pi ^ 2 * (m : ℝ) ^ 2 ≤ Real.pi ^ 2 * (m : ℝ) ^ 2 * t⁻¹ := by
      simpa using mul_le_mul_of_nonneg_left hinv hpi_sq
    have hdiv : Real.pi ^ 2 / t + Real.pi ^ 2 * (m : ℝ) ^ 2 * t⁻¹ ≤
        Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t := by
      have h1 : (Real.pi ^ 2 * (1 + (m : ℝ) ^ 2)) / t ≤
          Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)) ht0.le
      have h2 : (Real.pi ^ 2 * (1 + (m : ℝ) ^ 2)) / t =
          Real.pi ^ 2 / t + Real.pi ^ 2 * (m : ℝ) ^ 2 * t⁻¹ := by ring
      linarith
    have h3 : -Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t =
        -(Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) := by ring
    have h4 : -Real.pi ^ 2 / t + -Real.pi ^ 2 * (m : ℝ) ^ 2 =
        -(Real.pi ^ 2 / t + Real.pi ^ 2 * (m : ℝ) ^ 2) := by ring
    linarith
  have hsum_norm : Summable (fun m : ℕ ↦ ‖(-1 : ℝ) ^ (↑(m + 1) : ℤ) *
      Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
  have hpos_le : ‖∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
      Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖ ≤
      Real.exp (-Real.pi ^ 2 / t) * C :=
    calc ‖∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
            Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖
        ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ (↑(m + 1) : ℤ) *
            Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : ℕ, Real.exp (-Real.pi ^ 2 / t) * Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2) :=
          hsum_norm.tsum_le_tsum hterm hdom
      _ = Real.exp (-Real.pi ^ 2 / t) * C := tsum_mul_left
  have hneg_eq_pos :
      (∑' m : ℕ, (-1 : ℝ) ^ (-(↑(m + 1) : ℤ)) *
        Real.exp (-Real.pi ^ 2 * (-(↑(m + 1) : ℤ) : ℝ) ^ 2 / t)) =
      ∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
        Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t) := by
    congr 1 with m
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    congr 2
    push_cast
    ring
  rw [dual_theta_tsum_split ht0, add_sub_cancel_left, hneg_eq_pos]
  calc ‖(∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
          Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)) +
        (∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
          Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t))‖
      ≤ ‖∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
          Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖ +
        ‖∑' m : ℕ, (-1 : ℝ) ^ (↑(m + 1) : ℤ) *
          Real.exp (-Real.pi ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / t)‖ := norm_add_le _ _
    _ ≤ Real.exp (-Real.pi ^ 2 / t) * C + Real.exp (-Real.pi ^ 2 / t) * C :=
        add_le_add hpos_le hpos_le
    _ = 2 * Real.exp (-Real.pi ^ 2 / t) * C := by ring

private lemma sqrt_pi_div_mul_exp_neg_pi_sq_div_le {t : ℝ} (ht : 0 < t) :
    Real.sqrt (Real.pi / t) * Real.exp (-Real.pi ^ 2 / t) ≤
      4 * t / Real.pi ^ 3 + 4 * t ^ 2 / Real.pi ^ 4 := by
  set u : ℝ := Real.pi ^ 2 / t
  have hu : 0 < u := div_pos (sq_pos_of_pos Real.pi_pos) ht
  have hsqrt_le : Real.sqrt (Real.pi / t) ≤ Real.pi / t + 1 := by
    nlinarith [Real.sq_sqrt (div_nonneg Real.pi_pos.le ht.le), Real.sqrt_nonneg (Real.pi / t)]
  have hexp_half : u / 2 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  have hexp_sq : (u / 2) ^ 2 ≤ Real.exp u := by
    have hsq : (u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_half 2
    have he2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rwa [he2] at hsq
  have hexp_le : Real.exp (-Real.pi ^ 2 / t) ≤ 4 / u ^ 2 := by
    have hneg : -Real.pi ^ 2 / t = -u := by simp only [u]; ring
    rw [hneg, Real.exp_neg]
    have hinv : (Real.exp u)⁻¹ ≤ ((u / 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hexp_sq
    have h4 : ((u / 2) ^ 2)⁻¹ = 4 / u ^ 2 := by field_simp; ring
    rwa [h4] at hinv
  have hprod : Real.sqrt (Real.pi / t) * Real.exp (-Real.pi ^ 2 / t) ≤
      (Real.pi / t + 1) * (4 / u ^ 2) :=
    mul_le_mul hsqrt_le hexp_le (Real.exp_nonneg _) (by positivity)
  have heq : (Real.pi / t + 1) * (4 / u ^ 2) = 4 * t / Real.pi ^ 3 + 4 * t ^ 2 / Real.pi ^ 4 := by
    simp only [u]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
  linarith

/-- **Proposition A.7 (Repaired Remainder Limit)**: As $t \to 0^+$,
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) - \sqrt{\pi / t} \to 0$. -/
theorem twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero :
    Tendsto (fun t : ℝ ↦ twistedHeatTrace t - Real.sqrt (Real.pi / t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set C : ℝ := ∑' m : ℕ, Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2)
  have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ Real.exp_nonneg _
  have hbound_tendsto :
      Tendsto (fun t : ℝ ↦ (4 * t / Real.pi ^ 3 + 4 * t ^ 2 / Real.pi ^ 4) * (2 * C))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous
        (fun t : ℝ ↦ (4 * t / Real.pi ^ 3 + 4 * t ^ 2 / Real.pi ^ 4) * (2 * C)) := by
      fun_prop
    have ht0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hsub : twistedHeatTrace t - Real.sqrt (Real.pi / t) =
      Real.sqrt (Real.pi / t) *
        ((∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t)) - 1) := by
    rw [twistedHeatTrace_modular ht0]
    ring
  rw [hsub, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (Real.pi / t) *
        ‖(∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi ^ 2 * (n : ℝ) ^ 2 / t)) - 1‖
      ≤ Real.sqrt (Real.pi / t) * (2 * Real.exp (-Real.pi ^ 2 / t) * C) :=
        mul_le_mul_of_nonneg_left (dual_theta_tail_norm_le ht0 ht1) (Real.sqrt_nonneg _)
    _ = (Real.sqrt (Real.pi / t) * Real.exp (-Real.pi ^ 2 / t)) * (2 * C) := by ring
    _ ≤ (4 * t / Real.pi ^ 3 + 4 * t ^ 2 / Real.pi ^ 4) * (2 * C) :=
        mul_le_mul_of_nonneg_right (sqrt_pi_div_mul_exp_neg_pi_sq_div_le ht0) (by positivity)

/-- **Proposition A.7 (Repaired $o(1)$ Remainder)**: As $t \to 0^+$,
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) - \sqrt{\pi / t} = o(1)$. -/
theorem twistedHeatTrace_isLittleO_sub_sqrt_pi_div :
    Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun t : ℝ ↦ twistedHeatTrace t - Real.sqrt (Real.pi / t)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hnorm := (tendsto_zero_iff_norm_tendsto_zero.mp
    twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero).eventually (gt_mem_nhds hc)
  filter_upwards [hnorm] with t ht
  simpa using ht.le

/-- **Proposition A.7 (Repaired Small-$t$ Heat-Trace Asymptotic)**: As $t \to 0^+$,
$\sqrt{t}\,\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) \to \sqrt{\pi}$, i.e.
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) \sim \sqrt{\pi / t}$. -/
theorem proposition_A_7_repair :
    Tendsto (fun t : ℝ ↦ Real.sqrt t * twistedHeatTrace t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt Real.pi)) := by
  have hsqrt0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Tendsto Real.sqrt (nhds 0) (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun t : ℝ ↦ Real.sqrt t * (twistedHeatTrace t - Real.sqrt (Real.pi / t)) +
        Real.sqrt Real.pi)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt Real.pi)) := by
    simpa using (hsqrt0.mul twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero).add
      (tendsto_const_nhds (x := Real.sqrt Real.pi))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [mul_sub, Real.sqrt_div Real.pi_pos.le,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht).ne', sub_add_cancel]

/-- **Proposition A.7 (Counterexample to Main.tex:842)**: In Proposition A.7 (`Main.tex`,
line 842), the leading small-$t$ asymptotic of the heat trace is stated as
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) \sim 1/\sqrt{\pi t}$ (so
$\sqrt{t}\,\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) \to 1/\sqrt{\pi}$ as $t \to 0^+$).
Because the true limit is $\sqrt{\pi} \neq 1/\sqrt{\pi}$, the stated asymptotic fails. -/
theorem proposition_A_7_counterexample :
    ¬ Tendsto (fun t : ℝ ↦ Real.sqrt t * twistedHeatTrace t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt Real.pi)) := by
  intro hbad
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  have heq := tendsto_nhds_unique proposition_A_7_repair hbad
  have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = 1 := by
    calc Real.sqrt Real.pi * Real.sqrt Real.pi
        = Real.sqrt Real.pi * (1 / Real.sqrt Real.pi) := by nth_rw 2 [heq]
      _ = 1 := mul_one_div_cancel hpos.ne'
  rw [Real.mul_self_sqrt Real.pi_pos.le] at hsq
  linarith [Real.two_le_pi]

/-- **Proposition A.7 (Counterexample to Main.tex:842)**: The literal remainder estimate
$\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) - 1/\sqrt{\pi t} = O(1)$ as $t \to 0^+$ fails, because
multiplying by $\sqrt{t}$ would force $\sqrt{t}\,\mathrm{Tr}(e^{-t|\widetilde{A}|^2}) \to
1/\sqrt{\pi}$, contradicting `proposition_A_7_counterexample`. -/
theorem proposition_A_7_isBigO_counterexample :
    ¬ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
        (fun t : ℝ ↦ twistedHeatTrace t - 1 / Real.sqrt (Real.pi * t))
        (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hO
  rcases hO.bound with ⟨C, hC⟩
  have hsqrt0 : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Tendsto Real.sqrt (nhds 0) (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hmul0 : Tendsto
      (fun t : ℝ ↦ Real.sqrt t * (twistedHeatTrace t - 1 / Real.sqrt (Real.pi * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsqrt0.mul_const C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, hC] with t _ hCt
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    have h1 : ‖(1 : ℝ)‖ = 1 := norm_one
    rw [h1, mul_one] at hCt
    exact mul_le_mul_of_nonneg_left hCt (Real.sqrt_nonneg t)
  have hbad : Tendsto (fun t : ℝ ↦ Real.sqrt t * twistedHeatTrace t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt Real.pi)) := by
    have hadd : Tendsto
        (fun t : ℝ ↦ Real.sqrt t * (twistedHeatTrace t - 1 / Real.sqrt (Real.pi * t)) +
          1 / Real.sqrt Real.pi)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Real.sqrt Real.pi)) := by
      simpa using hmul0.add (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi))
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [Real.sqrt_mul Real.pi_pos.le]
    field_simp
    ring
  exact proposition_A_7_counterexample hbad

end

end Papers.arxiv_2601_10753
