module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Dimitrić, Đorđe Vučković,
   Milica Žigić, "An interpolation problem for extended Gevrey regularity", arXiv:2609.06258,
   https://arxiv.org/abs/2609.06258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2609_06258.Weights

import PaperLib.Analysis.Calculus.CartanGorny
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Extended Gelfand–Shilov Spaces, Associated Function, and Characterizations

Formalization of the extended Gelfand–Shilov spaces of Roumieu type
$\mathcal{S}_{\{\mathcal{M}_\sigma\}}^{\{\mathcal{M}_\sigma\}}(\mathbb{R})$ and Beurling
type $\mathcal{S}_{(\mathcal{M}_\sigma)}^{(\mathcal{M}_\sigma)}(\mathbb{R})$ associated to the
weight matrix $\mathcal{M}_\sigma = \{(M_n^{\tau,\sigma})_{n \in \mathbb{N}_0} : \tau > 0\}$
for $\sigma > 1$, their submodules inside Schwartz space, the associated function
$T_{\tau,\sigma}$, the quantitative Cartan–Gorny bridge between separated and joint
power-derivative bounds, five-way equivalent characterizations, Fourier invariance, and the
Gaussian non-vacuity witness.

## Main declarations

- **Extended Gelfand–Shilov spaces**: `Papers.arxiv_2609_06258.ExtGevrey.MemExtGSRoumieu`,
  `MemExtGSBeurling`, `memExtGSRoumieu_def`, `memExtGSBeurling_def`,
  `memExtGSRoumieu_ofReal_iff`, `memExtGSBeurling_ofReal_iff`,
  `MemExtGSRoumieu.toSchwartzMap`, `MemExtGSBeurling.toSchwartzMap`,
  `ExtGSRoumieuSubmodule`, `ExtGSBeurlingSubmodule`, `mem_toSchwartzMap`,
  `integrable_pow_mul_iteratedDeriv`, `memExtGSRoumieu_iff_sSup`, `memExtGSBeurling_iff_sSup`.
- **Associated function**: `extAssocFun`, `extAssocFun_def`, `extAssocFun_nonpos`,
  `extAssocFun_eq_zero_of_le_one`, `extAssocFun_nonneg`, `bddAbove_extAssocFun_range`,
  `log_pow_div_extGevreyWeight_le_extAssocFun`, `pow_div_extGevreyWeight_le_exp_extAssocFun`,
  `extAssocFun_mono`, `extAssocFun_anti_tau`, `forall_norm_pow_mul_le_iff_mul_exp_extAssocFun`,
  `bddAbove_mul_exp_extAssocFun_iff`.
- **Cartan–Gorny bridge and Fourier invariance**: `extGevreyWeight_two_mul_le`,
  `norm_pow_mul_iteratedDeriv_le_of_separated`, `norm_pow_mul_iteratedDeriv_fourier_le`,
  `fourier_memExtGSRoumieu`, `fourier_memExtGSBeurling`, `fourier_memExtGSRoumieu_iff`,
  `fourier_memExtGSBeurling_iff`.
- **Equivalent characterizations**: `memExtGSRoumieu_tfae`, `memExtGSBeurling_tfae`,
  `memExtGSRoumieu_iff_cond2`, `memExtGSRoumieu_iff_cond3`, `memExtGSRoumieu_iff_cond4`,
  `memExtGSRoumieu_iff_cond5`, `memExtGSBeurling_iff_cond2`, `memExtGSBeurling_iff_cond3`,
  `memExtGSBeurling_iff_cond4`, `memExtGSBeurling_iff_cond5`.
- **Gaussian witness**: `gaussianPi`, `fourier_gaussianPi`, `gaussianPi_memExtGSBeurling`,
  `gaussianPi_memExtGSRoumieu`.

## Source correspondence

Reference: `novo.tex` (`arXiv:2609.06258`).

- `\label{Def:extGSs}` (`lines 669–684`): `MemExtGSRoumieu`, `MemExtGSBeurling`,
  `ExtGSRoumieuSubmodule`, `ExtGSBeurlingSubmodule`.
- `\label{eq:associated-function}` (`lines 691–698`): `extAssocFun` and basic API.
- `\label{conditions}` (`lines 705–721`, `[TTZ2025, Thm 5]`): `memExtGSRoumieu_tfae` and
  `memExtGSRoumieu_iff_cond2`–`cond5`.
- Beurling counterpart (`line 723`, `[TTZ2025, Thm 6]`): `memExtGSBeurling_tfae` and
  `memExtGSBeurling_iff_cond2`–`cond5`.
- Fourier invariance (`line 865`, `[TTZ2025, Thm 4]`): `fourier_memExtGSRoumieu`,
  `fourier_memExtGSBeurling`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace Papers.arxiv_2609_06258.ExtGevrey

/-! ### Elementary derivative, integrability, and norm helpers -/

private lemma norm_ofReal_pow_mul (x : ℝ) (α : ℕ) (z : ℂ) :
    ‖(x : ℂ) ^ α * z‖ = |x| ^ α * ‖z‖ := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]

private lemma iteratedDeriv_comp_ofReal (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (x : ℝ) :
    iteratedDeriv n (Complex.ofReal ∘ f) x = Complex.ofReal (iteratedDeriv n f x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf' := contDiff_succ_iff_deriv.mp (hf.of_le (by norm_cast : (n + 1 : ℕ∞ω) ≤ n + 1))
    have hderiv : deriv (Complex.ofReal ∘ f) = Complex.ofReal ∘ deriv f := by
      ext y; exact (hf'.1 y).hasDerivAt.ofReal_comp.deriv
    rw [iteratedDeriv_succ', hderiv, ih hf'.2.2, iteratedDeriv_succ']

private lemma iteratedDeriv_ofReal_pow (i β : ℕ) (x : ℝ) :
    iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ β) x =
      (β.descFactorial i : ℂ) * (x : ℂ) ^ (β - i) := by
  have hfn : (fun y : ℝ ↦ (y : ℂ) ^ β) = Complex.ofReal ∘ fun y : ℝ ↦ y ^ β := by ext y; simp
  rw [hfn, iteratedDeriv_comp_ofReal i (by fun_prop) x, iteratedDeriv_pow]; push_cast; rfl

private lemma descFactorial_le_factorial (n k : ℕ) : n.descFactorial k ≤ n.factorial := by
  by_cases hk : k ≤ n
  · exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq
      (Nat.factorial_mul_descFactorial hk)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]; exact Nat.zero_le _

private lemma integrable_of_one_add_sq_norm_le {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    {B : ℝ} (h : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ B) : Integrable f volume := by
  refine (integrable_inv_one_add_sq.const_mul B).mono' hf (ae_of_all volume fun x ↦ ?_)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h x

private lemma integral_norm_le_pi_mul_of_one_add_sq_le {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {B : ℝ}
    (h : ∀ x : ℝ, (1 + x ^ 2) * ‖f x‖ ≤ B) : ∫ x : ℝ, ‖f x‖ ≤ B * Real.pi := by
  have hf_int := integrable_of_one_add_sq_norm_le hf h
  have hbound : ∀ x : ℝ, ‖f x‖ ≤ B * (1 + x ^ 2)⁻¹ := fun x ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h x
  calc ∫ x : ℝ, ‖f x‖
      ≤ ∫ x : ℝ, B * (1 + x ^ 2)⁻¹ :=
        integral_mono hf_int.norm (integrable_inv_one_add_sq.const_mul B) hbound
    _ = B * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := integral_const_mul B _
    _ = B * Real.pi := by rw [integral_univ_inv_one_add_sq]

private lemma integrable_pow_mul_of_bounds {f : ℝ → ℂ} (hf : Continuous f)
    (hbd : ∀ α : ℕ, ∃ B ≥ (0 : ℝ), ∀ x : ℝ, ‖(x : ℂ) ^ α * f x‖ ≤ B) (α : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ α * f x) := by
  obtain ⟨B₀, _, h0⟩ := hbd α
  obtain ⟨B₂, _, h2⟩ := hbd (α + 2)
  refine integrable_of_one_add_sq_norm_le (B := B₀ + B₂)
    ((Complex.continuous_ofReal.pow α).mul hf).aestronglyMeasurable fun x ↦ ?_
  have h_eq : (1 + x ^ 2) * ‖(x : ℂ) ^ α * f x‖ =
      ‖(x : ℂ) ^ α * f x‖ + ‖(x : ℂ) ^ (α + 2) * f x‖ := by
    rw [norm_ofReal_pow_mul, norm_ofReal_pow_mul, pow_add, ← sq_abs x]; ring
  rw [h_eq]; exact add_le_add (h0 x) (h2 x)

private lemma forall_le_iff_bddAbove_sSup_le {α : Type*} [Nonempty α] (f : α → ℝ) (B : ℝ) :
    (∀ x, f x ≤ B) ↔ BddAbove (Set.range f) ∧ sSup (Set.range f) ≤ B :=
  ⟨fun h ↦ ⟨⟨B, forall_mem_range.mpr h⟩, csSup_le (Set.range_nonempty f) (forall_mem_range.mpr h)⟩,
   fun ⟨hbdd, hsup⟩ x ↦ (le_csSup hbdd (Set.mem_range_self x)).trans hsup⟩

private lemma one_add_sq_mul_pow_norm_le {f : ℝ → ℂ} {τ σ C : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hC : 0 ≤ C) (hbd : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * f x‖ ≤ C * extGevreyWeight τ σ α)
    (β : ℕ) (x : ℝ) :
    (1 + x ^ 2) * ‖(x : ℂ) ^ β * f x‖ ≤ 2 * C * extGevreyWeight τ σ (β + 2) := by
  have h_eq : (1 + x ^ 2) * ‖(x : ℂ) ^ β * f x‖ =
      ‖(x : ℂ) ^ β * f x‖ + ‖(x : ℂ) ^ (β + 2) * f x‖ := by
    rw [norm_ofReal_pow_mul, norm_ofReal_pow_mul, pow_add, ← sq_abs x]; ring
  have hmono := extGevreyWeight_monotone hτ hσ (by omega : β ≤ β + 2)
  rw [h_eq]; linarith [hbd β x, hbd (β + 2) x, mul_le_mul_of_nonneg_left hmono hC]

/-! ### Extended Gelfand–Shilov spaces -/

/-- Membership in the extended Gelfand–Shilov space of Roumieu type associated to `σ > 1`:
`φ : ℝ → ℂ` is smooth and satisfies uniform bounds
`‖x ^ α * iteratedDeriv β φ x‖ ≤ C * M_α^{τ,σ} * M_β^{τ,σ}` for some `τ, C > 0`. -/
def MemExtGSRoumieu (σ : ℝ) (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧
    ∃ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C * extGevreyWeight τ σ α * extGevreyWeight τ σ β

/-- Definitional expansion of `MemExtGSRoumieu`. -/
theorem memExtGSRoumieu_def (σ : ℝ) (φ : ℝ → ℂ) :
    MemExtGSRoumieu σ φ ↔
      ContDiff ℝ ∞ φ ∧ ∃ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
        ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
          C * extGevreyWeight τ σ α * extGevreyWeight τ σ β :=
  Iff.rfl

/-- Membership in the extended Gelfand–Shilov space of Beurling type associated to `σ > 1`:
`φ : ℝ → ℂ` is smooth and for every `τ > 0` there exists `C > 0` such that
`‖x ^ α * iteratedDeriv β φ x‖ ≤ C * M_α^{τ,σ} * M_β^{τ,σ}` for all `α, β, x`. -/
def MemExtGSBeurling (σ : ℝ) (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧
    ∀ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C * extGevreyWeight τ σ α * extGevreyWeight τ σ β

/-- Definitional expansion of `MemExtGSBeurling`. -/
theorem memExtGSBeurling_def (σ : ℝ) (φ : ℝ → ℂ) :
    MemExtGSBeurling σ φ ↔
      ContDiff ℝ ∞ φ ∧ ∀ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
        ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
          C * extGevreyWeight τ σ α * extGevreyWeight τ σ β :=
  Iff.rfl

/-- Smoothness of a Roumieu extended Gelfand–Shilov function. -/
theorem MemExtGSRoumieu.contDiff {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ) :
    ContDiff ℝ ∞ φ :=
  hφ.1

/-- Smoothness of a Beurling extended Gelfand–Shilov function. -/
theorem MemExtGSBeurling.contDiff {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSBeurling σ φ) :
    ContDiff ℝ ∞ φ :=
  hφ.1

/-- Every Beurling extended Gelfand–Shilov function belongs to the Roumieu space. -/
theorem MemExtGSBeurling.memExtGSRoumieu {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSBeurling σ φ) :
    MemExtGSRoumieu σ φ :=
  let ⟨C, hC, hbd⟩ := hφ.2 1 one_pos
  ⟨hφ.1, 1, one_pos, C, hC, hbd⟩

private lemma norm_ofReal_pow_mul_iteratedDeriv {φ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ φ)
    (α β : ℕ) (x : ℝ) :
    ‖(x : ℂ) ^ α * iteratedDeriv β (Complex.ofReal ∘ φ) x‖ =
      |x ^ α * iteratedDeriv β φ x| := by
  rw [iteratedDeriv_comp_ofReal β (hcd.of_le (mod_cast le_top)) x]; norm_cast

/-- Characterization of `MemExtGSRoumieu` for real-valued smooth functions embedded into `ℂ`. -/
theorem memExtGSRoumieu_ofReal_iff (σ : ℝ) {φ : ℝ → ℝ} :
    MemExtGSRoumieu σ (Complex.ofReal ∘ φ) ↔
      ContDiff ℝ ∞ φ ∧ ∃ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
        |x ^ α * iteratedDeriv β φ x| ≤
          C * extGevreyWeight τ σ α * extGevreyWeight τ σ β := by
  constructor
  · rintro ⟨hcd, τ, hτ, C, hC, hbd⟩
    have hcd_re : ContDiff ℝ ∞ φ := Complex.reCLM.contDiff.comp hcd
    exact ⟨hcd_re, τ, hτ, C, hC, fun α β x ↦
      norm_ofReal_pow_mul_iteratedDeriv hcd_re α β x ▸ hbd α β x⟩
  · rintro ⟨hcd, τ, hτ, C, hC, hbd⟩
    exact ⟨Complex.ofRealCLM.contDiff.comp hcd, τ, hτ, C, hC, fun α β x ↦
      (norm_ofReal_pow_mul_iteratedDeriv hcd α β x).symm ▸ hbd α β x⟩

/-- Characterization of `MemExtGSBeurling` for real-valued smooth functions embedded into `ℂ`. -/
theorem memExtGSBeurling_ofReal_iff (σ : ℝ) {φ : ℝ → ℝ} :
    MemExtGSBeurling σ (Complex.ofReal ∘ φ) ↔
      ContDiff ℝ ∞ φ ∧ ∀ τ > 0, ∃ C > 0, ∀ α β : ℕ, ∀ x : ℝ,
        |x ^ α * iteratedDeriv β φ x| ≤
          C * extGevreyWeight τ σ α * extGevreyWeight τ σ β := by
  constructor
  · rintro ⟨hcd, hbd⟩
    have hcd_re : ContDiff ℝ ∞ φ := Complex.reCLM.contDiff.comp hcd
    exact ⟨hcd_re, fun τ hτ ↦ let ⟨C, hC, h⟩ := hbd τ hτ
      ⟨C, hC, fun α β x ↦ norm_ofReal_pow_mul_iteratedDeriv hcd_re α β x ▸ h α β x⟩⟩
  · rintro ⟨hcd, hbd⟩
    exact ⟨Complex.ofRealCLM.contDiff.comp hcd, fun τ hτ ↦ let ⟨C, hC, h⟩ := hbd τ hτ
      ⟨C, hC, fun α β x ↦ (norm_ofReal_pow_mul_iteratedDeriv hcd α β x).symm ▸ h α β x⟩⟩

/-- Supremum formulation of `MemExtGSRoumieu`. -/
theorem memExtGSRoumieu_iff_sSup (σ : ℝ) (φ : ℝ → ℂ) :
    MemExtGSRoumieu σ φ ↔
      ContDiff ℝ ∞ φ ∧ ∃ τ > 0, ∃ C > 0, ∀ α β : ℕ,
        BddAbove (Set.range fun x : ℝ ↦ ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖) ∧
          sSup (Set.range fun x : ℝ ↦ ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖) ≤
            C * extGevreyWeight τ σ α * extGevreyWeight τ σ β := by
  simp only [memExtGSRoumieu_def, forall_le_iff_bddAbove_sSup_le]

/-- Supremum formulation of `MemExtGSBeurling`. -/
theorem memExtGSBeurling_iff_sSup (σ : ℝ) (φ : ℝ → ℂ) :
    MemExtGSBeurling σ φ ↔
      ContDiff ℝ ∞ φ ∧ ∀ τ > 0, ∃ C > 0, ∀ α β : ℕ,
        BddAbove (Set.range fun x : ℝ ↦ ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖) ∧
          sSup (Set.range fun x : ℝ ↦ ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖) ≤
            C * extGevreyWeight τ σ α * extGevreyWeight τ σ β := by
  simp only [memExtGSBeurling_def, forall_le_iff_bddAbove_sSup_le]

/-- The zero function belongs to `MemExtGSRoumieu σ`. -/
theorem memExtGSRoumieu_zero (σ : ℝ) : MemExtGSRoumieu σ 0 := by
  refine ⟨contDiff_const, 1, one_pos, 1, one_pos, fun α β x ↦ ?_⟩
  have hderiv : iteratedDeriv β (0 : ℝ → ℂ) x = 0 := by
    change iteratedDeriv β (fun _ : ℝ ↦ (0 : ℂ)) x = 0; cases β <;> simp
  rw [hderiv, mul_zero, norm_zero]
  have := extGevreyWeight_pos (1 : ℝ) σ α; have := extGevreyWeight_pos (1 : ℝ) σ β; positivity

/-- The zero function belongs to `MemExtGSBeurling σ`. -/
theorem memExtGSBeurling_zero (σ : ℝ) : MemExtGSBeurling σ 0 := by
  refine ⟨contDiff_const, fun τ _ ↦ ⟨1, one_pos, fun α β x ↦ ?_⟩⟩
  have hderiv : iteratedDeriv β (0 : ℝ → ℂ) x = 0 := by
    change iteratedDeriv β (fun _ : ℝ ↦ (0 : ℂ)) x = 0; cases β <;> simp
  rw [hderiv, mul_zero, norm_zero]
  have := extGevreyWeight_pos τ σ α; have := extGevreyWeight_pos τ σ β; positivity

/-- Sum closure of `MemExtGSRoumieu σ`. -/
theorem MemExtGSRoumieu.add {σ : ℝ} {φ ψ : ℝ → ℂ}
    (hφ : MemExtGSRoumieu σ φ) (hψ : MemExtGSRoumieu σ ψ) :
    MemExtGSRoumieu σ (φ + ψ) := by
  obtain ⟨τ₁, hτ₁, C₁, hC₁, hbd₁⟩ := hφ.2
  obtain ⟨τ₂, hτ₂, C₂, hC₂, hbd₂⟩ := hψ.2
  refine ⟨hφ.1.add hψ.1, max τ₁ τ₂, lt_of_lt_of_le hτ₁ (le_max_left τ₁ τ₂), C₁ + C₂,
    add_pos hC₁ hC₂, fun α β x ↦ ?_⟩
  rw [iteratedDeriv_add (hφ.1.contDiffAt.of_le (mod_cast le_top))
    (hψ.1.contDiffAt.of_le (mod_cast le_top)), mul_add]
  have h1 := (hbd₁ α β x).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (extGevreyWeight_mono_tau (le_max_left τ₁ τ₂) α) hC₁.le)
    (extGevreyWeight_mono_tau (le_max_left τ₁ τ₂) β)
    (extGevreyWeight_pos _ _ _).le (mul_nonneg hC₁.le (extGevreyWeight_pos _ _ _).le))
  have h2 := (hbd₂ α β x).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (extGevreyWeight_mono_tau (le_max_right τ₁ τ₂) α) hC₂.le)
    (extGevreyWeight_mono_tau (le_max_right τ₁ τ₂) β)
    (extGevreyWeight_pos _ _ _).le (mul_nonneg hC₂.le (extGevreyWeight_pos _ _ _).le))
  linarith [norm_add_le ((x : ℂ) ^ α * iteratedDeriv β φ x) ((x : ℂ) ^ α * iteratedDeriv β ψ x)]

/-- Sum closure of `MemExtGSBeurling σ`. -/
theorem MemExtGSBeurling.add {σ : ℝ} {φ ψ : ℝ → ℂ}
    (hφ : MemExtGSBeurling σ φ) (hψ : MemExtGSBeurling σ ψ) :
    MemExtGSBeurling σ (φ + ψ) := by
  refine ⟨hφ.1.add hψ.1, fun τ hτ ↦ ?_⟩
  obtain ⟨C₁, hC₁, hbd₁⟩ := hφ.2 τ hτ
  obtain ⟨C₂, hC₂, hbd₂⟩ := hψ.2 τ hτ
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun α β x ↦ ?_⟩
  rw [iteratedDeriv_add (hφ.1.contDiffAt.of_le (mod_cast le_top))
    (hψ.1.contDiffAt.of_le (mod_cast le_top)), mul_add]
  linarith [norm_add_le ((x : ℂ) ^ α * iteratedDeriv β φ x) ((x : ℂ) ^ α * iteratedDeriv β ψ x),
    hbd₁ α β x, hbd₂ α β x]

/-- Scalar-multiplication closure of `MemExtGSRoumieu σ`. -/
theorem MemExtGSRoumieu.smul {σ : ℝ} (c : ℂ) {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ) :
    MemExtGSRoumieu σ (c • φ) := by
  obtain ⟨τ, hτ, C, hC, hbd⟩ := hφ.2
  refine ⟨hφ.1.const_smul c, τ, hτ, max ‖c‖ 1 * C, by positivity, fun α β x ↦ ?_⟩
  rw [iteratedDeriv_const_smul (hφ.1.contDiffAt.of_le (mod_cast le_top)) c, smul_eq_mul,
    mul_left_comm, norm_mul]
  exact (mul_le_mul (le_max_left ‖c‖ 1) (hbd α β x) (norm_nonneg _)
    (by positivity : 0 ≤ max ‖c‖ 1)).trans_eq (by ring)

/-- Scalar-multiplication closure of `MemExtGSBeurling σ`. -/
theorem MemExtGSBeurling.smul {σ : ℝ} (c : ℂ) {φ : ℝ → ℂ} (hφ : MemExtGSBeurling σ φ) :
    MemExtGSBeurling σ (c • φ) := by
  refine ⟨hφ.1.const_smul c, fun τ hτ ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hφ.2 τ hτ
  refine ⟨max ‖c‖ 1 * C, by positivity, fun α β x ↦ ?_⟩
  rw [iteratedDeriv_const_smul (hφ.1.contDiffAt.of_le (mod_cast le_top)) c, smul_eq_mul,
    mul_left_comm, norm_mul]
  exact (mul_le_mul (le_max_left ‖c‖ 1) (hbd α β x) (norm_nonneg _)
    (by positivity : 0 ≤ max ‖c‖ 1)).trans_eq (by ring)

/-- Convert a function in the Roumieu extended Gelfand–Shilov space into a Schwartz function. -/
noncomputable def MemExtGSRoumieu.toSchwartzMap {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSRoumieu σ φ) : 𝓢(ℝ, ℂ) where
  toFun := φ
  smooth' := hφ.1
  decay' k n := by
    obtain ⟨τ, _, C, _, hbd⟩ := hφ.2
    refine ⟨C * extGevreyWeight τ σ k * extGevreyWeight τ σ n, fun x ↦ ?_⟩
    simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      norm_ofReal_pow_mul] using hbd k n x

@[simp, grind =]
theorem MemExtGSRoumieu.toSchwartzMap_apply {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSRoumieu σ φ) (x : ℝ) : hφ.toSchwartzMap x = φ x := rfl

@[simp]
theorem MemExtGSRoumieu.coe_toSchwartzMap {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSRoumieu σ φ) : (hφ.toSchwartzMap : ℝ → ℂ) = φ := rfl

/-- Convert a function in the Beurling extended Gelfand–Shilov space into a Schwartz function. -/
noncomputable def MemExtGSBeurling.toSchwartzMap {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSBeurling σ φ) : 𝓢(ℝ, ℂ) :=
  hφ.memExtGSRoumieu.toSchwartzMap

@[simp, grind =]
theorem MemExtGSBeurling.toSchwartzMap_apply {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSBeurling σ φ) (x : ℝ) : hφ.toSchwartzMap x = φ x := rfl

@[simp]
theorem MemExtGSBeurling.coe_toSchwartzMap {σ : ℝ} {φ : ℝ → ℂ}
    (hφ : MemExtGSBeurling σ φ) : (hφ.toSchwartzMap : ℝ → ℂ) = φ := rfl

/-- The Roumieu extended Gelfand–Shilov space as a complex submodule of `𝓢(ℝ, ℂ)`. -/
def ExtGSRoumieuSubmodule (σ : ℝ) : Submodule ℂ 𝓢(ℝ, ℂ) where
  carrier := {f : 𝓢(ℝ, ℂ) | MemExtGSRoumieu σ f}
  zero_mem' := memExtGSRoumieu_zero σ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_extGSRoumieuSubmodule {σ : ℝ} {f : 𝓢(ℝ, ℂ)} :
    f ∈ ExtGSRoumieuSubmodule σ ↔ MemExtGSRoumieu σ f := Iff.rfl

/-- The Beurling extended Gelfand–Shilov space as a complex submodule of `𝓢(ℝ, ℂ)`. -/
def ExtGSBeurlingSubmodule (σ : ℝ) : Submodule ℂ 𝓢(ℝ, ℂ) where
  carrier := {f : 𝓢(ℝ, ℂ) | MemExtGSBeurling σ f}
  zero_mem' := memExtGSBeurling_zero σ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =]
theorem mem_extGSBeurlingSubmodule {σ : ℝ} {f : 𝓢(ℝ, ℂ)} :
    f ∈ ExtGSBeurlingSubmodule σ ↔ MemExtGSBeurling σ f := Iff.rfl

/-- The Schwartz function induced by a Roumieu member belongs to `ExtGSRoumieuSubmodule σ`. -/
theorem mem_toSchwartzMap {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ) :
    hφ.toSchwartzMap ∈ ExtGSRoumieuSubmodule σ := hφ

/-- The Beurling submodule is contained in the Roumieu submodule. -/
theorem extGSBeurlingSubmodule_le_roumieu (σ : ℝ) :
    ExtGSBeurlingSubmodule σ ≤ ExtGSRoumieuSubmodule σ :=
  fun _ hf ↦ hf.memExtGSRoumieu

/-- Every function in `MemExtGSRoumieu σ` has integrable weighted derivatives
`x ↦ (x : ℂ) ^ α * iteratedDeriv β φ x`. -/
theorem integrable_pow_mul_iteratedDeriv {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ)
    (α β : ℕ) : Integrable (fun x : ℝ ↦ (x : ℂ) ^ α * iteratedDeriv β φ x) := by
  obtain ⟨τ, _, C, hC, hbd⟩ := hφ.2
  have hcont : Continuous (iteratedDeriv β φ) := hφ.1.continuous_iteratedDeriv β (mod_cast le_top)
  refine integrable_pow_mul_of_bounds hcont (fun k ↦ ⟨C * extGevreyWeight τ σ k *
    extGevreyWeight τ σ β, ?_, fun x ↦ hbd k β x⟩) α
  have := extGevreyWeight_pos τ σ k; have := extGevreyWeight_pos τ σ β; positivity

/-- Every function in `MemExtGSRoumieu σ` is integrable on `ℝ`. -/
theorem MemExtGSRoumieu.integrable {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ) :
    Integrable φ := by simpa using integrable_pow_mul_iteratedDeriv hφ 0 0

/-- Every function in `MemExtGSBeurling σ` is integrable on `ℝ`. -/
theorem MemExtGSBeurling.integrable {σ : ℝ} {φ : ℝ → ℂ} (hφ : MemExtGSBeurling σ φ) :
    Integrable φ := hφ.memExtGSRoumieu.integrable

/-! ### Associated function `T_{τ,σ}` -/

/-- The associated function `T_{τ,σ}(x) = sup_{n ∈ ℕ} log (x ^ n / M_n^{τ,σ})` for `x > 0`
and `0` for `x ≤ 0`. -/
noncomputable def extAssocFun (τ σ x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else sSup (Set.range fun n : ℕ ↦ Real.log (x ^ n / extGevreyWeight τ σ n))

/-- Definitional expansion of `extAssocFun`. -/
theorem extAssocFun_def (τ σ x : ℝ) :
    extAssocFun τ σ x =
      if x ≤ 0 then 0 else sSup (Set.range fun n : ℕ ↦ Real.log (x ^ n / extGevreyWeight τ σ n)) :=
  rfl

/-- For `x ≤ 0`, `extAssocFun τ σ x = 0`. -/
@[simp, grind =]
theorem extAssocFun_nonpos (τ σ : ℝ) {x : ℝ} (hx : x ≤ 0) : extAssocFun τ σ x = 0 := by
  simp [extAssocFun_def, hx]

/-- For `τ > 0` and `σ > 1`, the range defining `extAssocFun τ σ x` is bounded above. -/
theorem bddAbove_extAssocFun_range {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (x : ℝ) :
    BddAbove (Set.range fun n : ℕ ↦ Real.log (x ^ n / extGevreyWeight τ σ n)) := by
  let c : ℝ := max |x| 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨A, hA, hbd⟩ := pow_le_extGevreyWeight_absorb hc hτ hσ
  refine ⟨Real.log A, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  by_cases hx0 : x ^ n / extGevreyWeight τ σ n = 0
  · rw [hx0, Real.log_zero]; exact Real.log_nonneg hA
  · rw [← Real.log_abs]
    refine Real.log_le_log (abs_pos.mpr hx0) ?_
    rw [abs_div, abs_pow, abs_of_pos (extGevreyWeight_pos τ σ n),
      div_le_iff₀ (extGevreyWeight_pos τ σ n)]
    calc |x| ^ n ≤ c ^ n := pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n
      _ ≤ c ^ n * extGevreyWeight (τ / 2) σ n :=
          le_mul_of_one_le_right (pow_nonneg hc.le _)
            (one_le_extGevreyWeight (half_pos hτ).le σ n)
      _ ≤ A * extGevreyWeight τ σ n := hbd n

/-- For `0 ≤ τ` and `x ≤ 1`, `extAssocFun τ σ x = 0`. -/
theorem extAssocFun_eq_zero_of_le_one {τ : ℝ} (hτ : 0 ≤ τ) (σ : ℝ) {x : ℝ} (hx : x ≤ 1) :
    extAssocFun τ σ x = 0 := by
  by_cases hx0 : x ≤ 0
  · exact extAssocFun_nonpos τ σ hx0
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    rw [extAssocFun_def, ite_eq_right (fun h ↦ absurd h hx0)]
    have hle0 : ∀ n : ℕ, Real.log (x ^ n / extGevreyWeight τ σ n) ≤ 0 := fun n ↦
      Real.log_nonpos (div_nonneg (pow_nonneg hx_pos.le n) (extGevreyWeight_pos τ σ n).le)
        ((div_le_one (extGevreyWeight_pos τ σ n)).mpr
          ((pow_le_one₀ hx_pos.le hx).trans (one_le_extGevreyWeight hτ σ n)))
    exact le_antisymm (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hle0))
      (le_csSup ⟨0, Set.forall_mem_range.mpr hle0⟩ ⟨0, by simp⟩)

/-- Nonnegativity of `extAssocFun τ σ x` for `τ > 0` and `σ > 1`. -/
theorem extAssocFun_nonneg {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (x : ℝ) :
    0 ≤ extAssocFun τ σ x := by
  by_cases hx0 : x ≤ 0
  · rw [extAssocFun_nonpos τ σ hx0]
  · rw [extAssocFun_def, ite_eq_right (fun h ↦ absurd h hx0)]
    exact le_csSup (bddAbove_extAssocFun_range hτ hσ x) ⟨0, by simp⟩

/-- Each logarithmic term `log (x ^ n / M_n^{τ,σ})` is bounded above by `extAssocFun τ σ x`
whenever `0 ≤ x`, `τ > 0`, and `σ > 1`. -/
theorem log_pow_div_extGevreyWeight_le_extAssocFun {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.log (x ^ n / extGevreyWeight τ σ n) ≤ extAssocFun τ σ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [extAssocFun_nonpos τ σ le_rfl]; cases n <;> simp
  · rw [extAssocFun_def, ite_eq_right hx_pos.not_ge]
    exact le_csSup (bddAbove_extAssocFun_range hτ hσ x) (Set.mem_range_self n)

/-- Fundamental associated-function bound: `x ^ n / M_n^{τ,σ} ≤ exp (T_{τ,σ}(x))` for `0 ≤ x`,
`τ > 0`, and `σ > 1`. -/
theorem pow_div_extGevreyWeight_le_exp_extAssocFun {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / extGevreyWeight τ σ n ≤ Real.exp (extAssocFun τ σ x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [extAssocFun_nonpos τ σ le_rfl, Real.exp_zero]; cases n <;> simp
  · rw [← Real.exp_log (div_pos (pow_pos hx_pos n) (extGevreyWeight_pos τ σ n)), Real.exp_le_exp]
    exact log_pow_div_extGevreyWeight_le_extAssocFun hτ hσ hx n

/-- Monotonicity of `extAssocFun τ σ` in the argument `x`. -/
theorem extAssocFun_mono {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) : Monotone (extAssocFun τ σ) := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [extAssocFun_nonpos τ σ hx0]; exact extAssocFun_nonneg hτ hσ y
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    rw [extAssocFun_def, ite_eq_right hx0]
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n ↦ ?_)
    exact (Real.log_le_log (div_pos (pow_pos hx_pos n) (extGevreyWeight_pos τ σ n))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_pos.le hxy n)
        (extGevreyWeight_pos τ σ n).le)).trans
      (log_pow_div_extGevreyWeight_le_extAssocFun hτ hσ hy_pos.le n)

/-- Antitonicity of `extAssocFun τ σ x` in the parameter `τ > 0`. -/
theorem extAssocFun_anti_tau {τ₁ τ₂ σ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hσ : 1 < σ)
    (x : ℝ) : extAssocFun τ₂ σ x ≤ extAssocFun τ₁ σ x := by
  by_cases hx0 : x ≤ 0
  · rw [extAssocFun_nonpos τ₂ σ hx0, extAssocFun_nonpos τ₁ σ hx0]
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    rw [extAssocFun_def, ite_eq_right hx0]
    refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun n ↦ ?_)
    exact (Real.log_le_log (div_pos (pow_pos hx_pos n) (extGevreyWeight_pos τ₂ σ n))
      (div_le_div_of_nonneg_left (pow_nonneg hx_pos.le n) (extGevreyWeight_pos τ₁ σ n)
        (extGevreyWeight_mono_tau hτ n))).trans
      (log_pow_div_extGevreyWeight_le_extAssocFun hτ₁ hσ hx_pos.le n)

/-- Equivalence between polynomial-weight bounds `‖x ^ α * f x‖ ≤ C * M_α^{τ,σ}` and
associated-function exponential decay `‖f x‖ * exp (T_{τ,σ}(|x|)) ≤ C` at identical `(τ, C)`. -/
theorem forall_norm_pow_mul_le_iff_mul_exp_extAssocFun {τ σ C : ℝ}
    (hτ : 0 < τ) (hσ : 1 < σ) (hC : 0 < C) (f : ℝ → ℂ) :
    (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * f x‖ ≤ C * extGevreyWeight τ σ α) ↔
      (∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C) := by
  constructor
  · intro hbd x
    by_cases hx1 : |x| ≤ 1
    · rw [extAssocFun_eq_zero_of_le_one hτ.le σ hx1, Real.exp_zero, mul_one]; simpa using hbd 0 x
    · have hx_pos : 0 < |x| := lt_trans zero_lt_one (lt_of_not_ge hx1)
      by_cases hfx : f x = 0
      · simp [hfx, hC.le]
      · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
        have hsup : extAssocFun τ σ |x| ≤ Real.log (C / ‖f x‖) := by
          rw [extAssocFun_def, ite_eq_right hx_pos.not_ge]
          refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun α ↦ ?_)
          refine Real.log_le_log (div_pos (pow_pos hx_pos α) (extGevreyWeight_pos τ σ α)) ?_
          rw [div_le_div_iff₀ (extGevreyWeight_pos τ σ α) hfx_pos, mul_comm,
            mul_comm ‖f x‖ (|x| ^ α), ← norm_ofReal_pow_mul x α (f x)]
          exact (hbd α x).trans_eq (by ring)
        calc ‖f x‖ * Real.exp (extAssocFun τ σ |x|)
            ≤ ‖f x‖ * Real.exp (Real.log (C / ‖f x‖)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsup) hfx_pos.le
          _ = C := by rw [Real.exp_log (div_pos hC hfx_pos), mul_div_cancel₀ _ hfx_pos.ne']
  · intro hbd α x
    have hmul : ‖f x‖ * (|x| ^ α / extGevreyWeight τ σ α) ≤ C :=
      (mul_le_mul_of_nonneg_left (pow_div_extGevreyWeight_le_exp_extAssocFun hτ hσ
        (abs_nonneg x) α) (norm_nonneg _)).trans (hbd x)
    rw [norm_ofReal_pow_mul, mul_comm (|x| ^ α)]
    rwa [mul_div_assoc', div_le_iff₀ (extGevreyWeight_pos τ σ α)] at hmul

/-- Boundedness of `x ↦ ‖f x‖ * exp (T_{τ,σ}(|x|))` is equivalent to existence of a positive
uniform bound `C > 0`. -/
theorem bddAbove_mul_exp_extAssocFun_iff (τ σ : ℝ) (f : ℝ → ℂ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f x‖ * Real.exp (extAssocFun τ σ |x|)) ↔
      ∃ C > (0 : ℝ), ∀ x : ℝ, ‖f x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦
    (hB (Set.mem_range_self x)).trans (le_max_left _ _)⟩,
   fun ⟨C, _, hC⟩ ↦ ⟨C, Set.forall_mem_range.mpr hC⟩⟩

/-! ### Quantitative Cartan–Gorny bridge and Fourier invariance -/

/-- Index-doubling absorption: for `τ > 0` and `σ > 1`, there exists `A ≥ 1` such that
`M_{2n}^{τ,σ} ≤ A * M_n^{2 * τ * 2^σ, σ}` for all `n : ℕ`. -/
theorem extGevreyWeight_two_mul_le {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ A ≥ (1 : ℝ), ∀ n : ℕ,
      extGevreyWeight τ σ (2 * n) ≤ A * extGevreyWeight (2 * τ * (2 : ℝ) ^ σ) σ n := by
  let h : ℝ := (2 : ℝ) ^ (τ * (2 : ℝ) ^ σ)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos two_pos _
  have hτ₂_pos : 0 < 2 * τ * (2 : ℝ) ^ σ := by positivity
  refine ⟨extGevreyAbsorbConst h (2 * τ * (2 : ℝ) ^ σ) σ,
    one_le_extGevreyAbsorbConst hh_pos.le hτ₂_pos.le (zero_lt_one.trans hσ).le, fun n ↦ ?_⟩
  have hsplit : extGevreyWeight τ σ (2 * n) =
      h ^ ((n : ℝ) ^ σ) * extGevreyWeight (τ * (2 : ℝ) ^ σ) σ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [extGevreyWeight_of_ne_zero τ σ (by omega),
        extGevreyWeight_of_ne_zero (τ * (2 : ℝ) ^ σ) σ hn]
      push_cast
      rw [Real.mul_rpow two_pos.le hn_pos.le]
      congr 1
      · rw [Real.mul_rpow two_pos.le hn_pos.le, ← Real.rpow_mul two_pos.le]; congr 1; ring
      · rw [Real.mul_rpow two_pos.le hn_pos.le]; ring_nf
  have habs := rpow_mul_extGevreyWeight_half_le hh_pos hτ₂_pos hσ n
  rw [show (2 * τ * (2 : ℝ) ^ σ) / 2 = τ * (2 : ℝ) ^ σ by ring] at habs
  exact hsplit.le.trans habs

private lemma norm_pow_mul_iteratedDeriv_large_x_cg {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hC : 0 < C)
    (hx_bound : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α)
    (hd_bound : ∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β)
    {α β : ℕ} (hβ : 1 ≤ β) {x : ℝ} (hx2 : 2 ≤ |x|) :
    let G₀ : ℝ := C * extGevreyWeight τ σ (2 * α) / |x| ^ (2 * α)
    let Gₘ : ℝ := C * extGevreyWeight τ σ (2 * β)
    ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
      2 * (2 * Real.exp 1 ^ 2) ^ β *
        (|x| ^ (2 * α) * G₀ * max (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) Gₘ) ^
          (1 / 2 : ℝ) := by
  intro G₀ Gₘ
  have hx_pos : 0 < |x| := by linarith
  let a : ℝ := if 0 ≤ x then x else x - 1
  have hab : a < a + 1 := by linarith
  have hx_mem : x ∈ Set.Icc a (a + 1) := by by_cases hx0 : 0 ≤ x <;> simp [a, hx0]
  have hxy_abs : ∀ y ∈ Set.Icc a (a + 1), |x| ≤ |y| := fun y hy ↦ by
    by_cases hx0 : 0 ≤ x
    · simp only [a, hx0, ↓reduceIte, Set.mem_Icc] at hy
      rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hy.1)]; exact hy.1
    · simp only [a, hx0, ↓reduceIte, Set.mem_Icc] at hy
      have hx_neg : x < 0 := lt_of_not_ge hx0
      have hy_x : y ≤ x := by linarith [hy.2]
      rw [abs_of_neg hx_neg, abs_of_neg (lt_of_le_of_lt hy_x hx_neg)]; linarith
  have hG₀_pos : 0 < G₀ := by have := extGevreyWeight_pos τ σ (2 * α); positivity
  have hG₀ : ∀ y ∈ Set.Icc a (a + 1), ‖φ y‖ ≤ G₀ := fun y hy ↦ by
    have hy_pos : 0 < |y| := lt_of_lt_of_le hx_pos (hxy_abs y hy)
    have hbd_y : |y| ^ (2 * α) * ‖φ y‖ ≤ C * extGevreyWeight τ σ (2 * α) := by
      simpa only [norm_ofReal_pow_mul] using hx_bound (2 * α) y
    exact ((div_le_div_of_nonneg_right hbd_y (pow_pos hy_pos _).le).trans'
      (by rw [mul_div_cancel_left₀ _ (pow_pos hy_pos _).ne'])).trans
      (div_le_div_of_nonneg_left (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le)
        (pow_pos hx_pos _) (pow_le_pow_left₀ hx_pos.le (hxy_abs y hy) (2 * α)))
  have hcd2β : ContDiff ℝ (2 * β) φ :=
    hφ.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * β : ℕ) : ℕ∞) ≤ ⊤))
  have hcg := hcd2β.norm_iteratedDeriv_le_cartanGorny hab (by omega : 2 ≤ 2 * β) hβ
    (by omega : β < 2 * β) hG₀ (fun y _ ↦ hd_bound (2 * β) y) hx_mem
  have hβ_ne : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf_rpow : (β : ℝ) / ((2 * β : ℕ) : ℝ) = 1 / 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
  have hcoeff : Real.exp 1 ^ 2 * ((2 * β : ℕ) : ℝ) / (β : ℝ) = 2 * Real.exp 1 ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp
  rw [hhalf_rpow, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hcoeff,
    show (a + 1 - a : ℝ) = 1 by ring, div_one] at hcg
  have hmax_nn : 0 ≤ max (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) Gₘ :=
    le_max_of_le_right (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le)
  have hpow_sq : |x| ^ α = ((|x| ^ α) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (pow_nonneg hx_pos.le α)]
  have hcomb : |x| ^ α * G₀ ^ (1 / 2 : ℝ) *
      (max (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) Gₘ) ^ (1 / 2 : ℝ) =
      (|x| ^ (2 * α) * G₀ * max (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) Gₘ) ^
        (1 / 2 : ℝ) := by
    conv_lhs => rw [hpow_sq]
    rw [← Real.mul_rpow (sq_nonneg _) hG₀_pos.le,
      ← Real.mul_rpow (mul_nonneg (sq_nonneg _) hG₀_pos.le) hmax_nn, ← pow_mul, mul_comm α 2]
  rw [norm_ofReal_pow_mul, ← hcomb]
  exact (mul_le_mul_of_nonneg_left hcg (pow_nonneg hx_pos.le α)).trans_eq (by ring)

private lemma norm_pow_mul_iteratedDeriv_large_x {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C)
    (hx_bound : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α)
    (hd_bound : ∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β)
    {A₂ Af Ap : ℝ} (hA₂ : ∀ n : ℕ, extGevreyWeight τ σ (2 * n) ≤
      A₂ * extGevreyWeight (2 * τ * (2 : ℝ) ^ σ) σ n)
    (hAf : ∀ n : ℕ, (n.factorial : ℝ) ≤ Af * extGevreyWeight τ σ n)
    (hAp : ∀ n : ℕ, (4 * Real.exp 1 ^ 2) ^ n * extGevreyWeight (2 * τ * (2 : ℝ) ^ σ) σ n ≤
      Ap * extGevreyWeight (4 * τ * (2 : ℝ) ^ σ) σ n)
    (hA₂_ge : 1 ≤ A₂) (hAf_ge : 1 ≤ Af) (hAp_ge : 1 ≤ Ap)
    {α β : ℕ} (hβ : 1 ≤ β) {x : ℝ} (hx2 : 2 ≤ |x|) :
    ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
      2 * C * A₂ ^ 2 * Af * Ap * extGevreyWeight (4 * τ * (2 : ℝ) ^ σ) σ α *
        extGevreyWeight (4 * τ * (2 : ℝ) ^ σ) σ β := by
  let τ₁ : ℝ := 2 * τ * (2 : ℝ) ^ σ
  let τ' : ℝ := 4 * τ * (2 : ℝ) ^ σ
  have hτ₁_le_τ' : τ₁ ≤ τ' := by dsimp [τ₁, τ']; gcongr; norm_num
  have hA₂_pos : 0 < A₂ := lt_of_lt_of_le zero_lt_one hA₂_ge
  have hx_pos : 0 < |x| := by linarith
  let G₀ : ℝ := C * extGevreyWeight τ σ (2 * α) / |x| ^ (2 * α)
  let Gₘ : ℝ := C * extGevreyWeight τ σ (2 * β)
  have hG₀_pos : 0 < G₀ := by have := extGevreyWeight_pos τ σ (2 * α); positivity
  have hmul_sq := norm_pow_mul_iteratedDeriv_large_x_cg (α := α) hφ hC hx_bound hd_bound hβ hx2
  dsimp only at hmul_sq
  have hMα_bd : extGevreyWeight τ σ (2 * α) ≤ A₂ * extGevreyWeight τ' σ α :=
    (hA₂ α).trans (mul_le_mul_of_nonneg_left (extGevreyWeight_mono_tau hτ₁_le_τ' α) hA₂_pos.le)
  have hMβ_bd : (4 * Real.exp 1 ^ 2) ^ β * extGevreyWeight τ σ (2 * β) ≤
      A₂ * Ap * extGevreyWeight τ' σ β := calc
    (4 * Real.exp 1 ^ 2) ^ β * extGevreyWeight τ σ (2 * β)
      ≤ (4 * Real.exp 1 ^ 2) ^ β * (A₂ * extGevreyWeight τ₁ σ β) :=
        mul_le_mul_of_nonneg_left (hA₂ β) (by positivity)
    _ = A₂ * ((4 * Real.exp 1 ^ 2) ^ β * extGevreyWeight τ₁ σ β) := by ring
    _ ≤ A₂ * (Ap * extGevreyWeight τ' σ β) := mul_le_mul_of_nonneg_left (hAp β) hA₂_pos.le
    _ = A₂ * Ap * extGevreyWeight τ' σ β := by ring
  rcases le_total Gₘ (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) with hmax | hmax
  · rw [max_eq_left hmax] at hmul_sq
    have hfac1 : (1 : ℝ) ≤ ((2 * β).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * β)
    have hxG₀ : |x| ^ α * G₀ ≤ C * extGevreyWeight τ σ (2 * α) := by
      have hdiv_le : |x| ^ α / |x| ^ (2 * α) ≤ 1 :=
        (div_le_one (pow_pos hx_pos _)).mpr (pow_le_pow_right₀ (by linarith) (by omega))
      calc |x| ^ α * G₀ = (|x| ^ α / |x| ^ (2 * α)) * (C * extGevreyWeight τ σ (2 * α)) := by
            dsimp [G₀]; ring
        _ ≤ 1 * (C * extGevreyWeight τ σ (2 * α)) := mul_le_mul_of_nonneg_right hdiv_le
            (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le)
        _ = C * extGevreyWeight τ σ (2 * α) := one_mul _
    have hsq_le : |x| ^ (2 * α) * G₀ * (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) ≤
        (C * extGevreyWeight τ σ (2 * α) * ((2 * β).factorial : ℝ) * 2 ^ β) ^ 2 := by
      rw [show |x| ^ (2 * α) * G₀ * (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β)) =
          (|x| ^ α * G₀) ^ 2 * ((2 * β).factorial : ℝ) * (2 ^ β) ^ 2 by
        rw [show |x| ^ (2 * α) = (|x| ^ α) ^ 2 by rw [← pow_mul]; ring_nf,
          show (2 : ℝ) ^ (2 * β) = (2 ^ β) ^ 2 by rw [← pow_mul]; ring_nf]; ring]
      have hfac_sq : ((2 * β).factorial : ℝ) ≤ ((2 * β).factorial : ℝ) * ((2 * β).factorial : ℝ) :=
        le_mul_of_one_le_right (by positivity) hfac1
      have h1 : (|x| ^ α * G₀) ^ 2 ≤ (C * extGevreyWeight τ σ (2 * α)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hxG₀ 2
      exact (mul_le_mul_of_nonneg_right (mul_le_mul h1 hfac_sq (by positivity) (by positivity))
        (by positivity)).trans_eq (by ring)
    have hrpow : (|x| ^ (2 * α) * G₀ * (((2 * β).factorial : ℝ) * G₀ * 2 ^ (2 * β))) ^
        (1 / 2 : ℝ) ≤ C * extGevreyWeight τ σ (2 * α) * ((2 * β).factorial : ℝ) * 2 ^ β := by
      refine (Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)).trans_eq ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg hC.le
        (extGevreyWeight_pos _ _ _).le) (by positivity)) (by positivity))]
    calc ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖
        ≤ 2 * (2 * Real.exp 1 ^ 2) ^ β *
            (C * extGevreyWeight τ σ (2 * α) * ((2 * β).factorial : ℝ) * 2 ^ β) :=
          hmul_sq.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
      _ = 2 * C * extGevreyWeight τ σ (2 * α) *
            ((4 * Real.exp 1 ^ 2) ^ β * ((2 * β).factorial : ℝ)) := by
          rw [show (4 * Real.exp 1 ^ 2) ^ β = (2 * Real.exp 1 ^ 2) ^ β * 2 ^ β by
            rw [← mul_pow]; ring_nf]; ring
      _ ≤ 2 * C * extGevreyWeight τ σ (2 * α) *
            ((4 * Real.exp 1 ^ 2) ^ β * (Af * extGevreyWeight τ σ (2 * β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAf (2 * β)) (by positivity))
            (mul_nonneg (by positivity) (extGevreyWeight_pos _ _ _).le)
      _ = (2 * C * Af * extGevreyWeight τ σ (2 * α)) *
            ((4 * Real.exp 1 ^ 2) ^ β * extGevreyWeight τ σ (2 * β)) := by ring
      _ ≤ (2 * C * Af * (A₂ * extGevreyWeight τ' σ α)) * (A₂ * Ap * extGevreyWeight τ' σ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMα_bd (by positivity)) hMβ_bd
            (mul_nonneg (by positivity) (extGevreyWeight_pos _ _ _).le)
            (mul_nonneg (by positivity) (mul_nonneg hA₂_pos.le (extGevreyWeight_pos _ _ _).le))
      _ = 2 * C * A₂ ^ 2 * Af * Ap * extGevreyWeight τ' σ α * extGevreyWeight τ' σ β := by ring
  · rw [max_eq_right hmax] at hmul_sq
    have hMα_ge : 1 ≤ extGevreyWeight τ σ (2 * α) := one_le_extGevreyWeight hτ.le σ (2 * α)
    have hMβ_ge : 1 ≤ extGevreyWeight τ σ (2 * β) := one_le_extGevreyWeight hτ.le σ (2 * β)
    have hsq_le : |x| ^ (2 * α) * G₀ * Gₘ ≤
        (C * extGevreyWeight τ σ (2 * α) * extGevreyWeight τ σ (2 * β)) ^ 2 := by
      rw [show |x| ^ (2 * α) * G₀ * Gₘ =
          (C * extGevreyWeight τ σ (2 * α)) * (C * extGevreyWeight τ σ (2 * β)) by
        dsimp [G₀, Gₘ]; rw [mul_div_cancel₀ _ (pow_pos hx_pos _).ne']]
      have h1 : extGevreyWeight τ σ (2 * α) ≤ extGevreyWeight τ σ (2 * α) ^ 2 := by nlinarith
      have h2 : extGevreyWeight τ σ (2 * β) ≤ extGevreyWeight τ σ (2 * β) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (extGevreyWeight_pos _ _ _).le
        (by positivity)) (sq_nonneg C)).trans_eq' (by ring) |>.trans_eq (by ring)
    have hrpow : (|x| ^ (2 * α) * G₀ * Gₘ) ^ (1 / 2 : ℝ) ≤
        C * extGevreyWeight τ σ (2 * α) * extGevreyWeight τ σ (2 * β) := by
      refine (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le _) hG₀_pos.le)
        (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le)) hsq_le (by norm_num)).trans_eq ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (mul_nonneg hC.le
        (extGevreyWeight_pos _ _ _).le) (extGevreyWeight_pos _ _ _).le)]
    have hpow24 : (2 * Real.exp 1 ^ 2) ^ β ≤ (4 * Real.exp 1 ^ 2) ^ β :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [Real.exp_pos 1]) β
    have hAf1 : 2 * C * A₂ ^ 2 * Ap ≤ 2 * C * A₂ ^ 2 * Af * Ap := by
      have hAp_pos : 0 ≤ Ap := zero_le_one.trans hAp_ge
      have h1 := mul_le_mul_of_nonneg_left hAf_ge (by positivity : 0 ≤ 2 * C * A₂ ^ 2 * Ap)
      rw [mul_one] at h1; exact h1.trans_eq (by ring)
    calc ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖
        ≤ 2 * (4 * Real.exp 1 ^ 2) ^ β *
            (C * extGevreyWeight τ σ (2 * α) * extGevreyWeight τ σ (2 * β)) :=
          hmul_sq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow24 zero_le_two) hrpow
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx_pos.le _) hG₀_pos.le)
              (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le)) _) (by positivity))
      _ = (2 * C * extGevreyWeight τ σ (2 * α)) *
            ((4 * Real.exp 1 ^ 2) ^ β * extGevreyWeight τ σ (2 * β)) := by ring
      _ ≤ (2 * C * (A₂ * extGevreyWeight τ' σ α)) * (A₂ * Ap * extGevreyWeight τ' σ β) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMα_bd (by positivity)) hMβ_bd
            (mul_nonneg (by positivity) (extGevreyWeight_pos _ _ _).le)
            (mul_nonneg (by positivity) (mul_nonneg hA₂_pos.le (extGevreyWeight_pos _ _ _).le))
      _ = (2 * C * A₂ ^ 2 * Ap) * extGevreyWeight τ' σ α * extGevreyWeight τ' σ β := by ring
      _ ≤ (2 * C * A₂ ^ 2 * Af * Ap) * extGevreyWeight τ' σ α * extGevreyWeight τ' σ β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAf1
            (extGevreyWeight_pos _ _ _).le) (extGevreyWeight_pos _ _ _).le

/-- **Quantitative separated-to-joint Cartan–Gorny bridge**:
if `φ ∈ C^∞(ℝ)` satisfies `‖x ^ α * φ x‖ ≤ C * M_α^{τ,σ}` and `‖φ^(β)(x)‖ ≤ C * M_β^{τ,σ}`
for all `α, β : ℕ` and `x ∈ ℝ`, then for all `α, β : ℕ` and `x : ℝ`,
`‖x ^ α * φ^(β)(x)‖ ≤ C' * M_α^{4 τ 2^σ, σ} * M_β^{4 τ 2^σ, σ}` with `C' > 0` independent of
`α, β, x`. In particular, the new parameter `4 τ 2^σ` shrinks linearly to `0` as `τ → 0⁺`. -/
theorem norm_pow_mul_iteratedDeriv_le_of_separated {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hσ : 1 < σ) (hτ : 0 < τ) (hC : 0 < C)
    (hx_bound : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α)
    (hd_bound : ∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β) :
    ∃ C' > (0 : ℝ), ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C' * extGevreyWeight (4 * τ * (2 : ℝ) ^ σ) σ α *
          extGevreyWeight (4 * τ * (2 : ℝ) ^ σ) σ β := by
  let τ₁ : ℝ := 2 * τ * (2 : ℝ) ^ σ
  let τ' : ℝ := 4 * τ * (2 : ℝ) ^ σ
  have h2σ_ge : (1 : ℝ) ≤ (2 : ℝ) ^ σ := Real.one_le_rpow one_le_two (zero_lt_one.trans hσ).le
  have hτ_le_τ' : τ ≤ τ' := by nlinarith
  have hτ₁_pos : 0 < τ₁ := by positivity
  have hτ'_pos : 0 < τ' := by positivity
  obtain ⟨A₂, hA₂_ge, hA₂⟩ := extGevreyWeight_two_mul_le hτ hσ
  obtain ⟨Af, hAf_ge, hAf⟩ := factorial_le_extGevreyWeight one_pos hτ hσ
  obtain ⟨Ap, hAp_ge, hAp⟩ :=
    pow_le_extGevreyWeight_absorb (c := 4 * Real.exp 1 ^ 2) (by positivity) hτ'_pos hσ
  rw [show τ' / 2 = τ₁ by dsimp [τ₁, τ']; ring] at hAp
  let C' : ℝ := 2 * C * A₂ ^ 2 * Af * Ap
  have hfac_ap : 1 ≤ 2 * A₂ ^ 2 * Af :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hA₂_ge))
      hAf_ge
  have hfac_all : 1 ≤ 2 * A₂ ^ 2 * Af * Ap := one_le_mul_of_one_le_of_one_le hfac_ap hAp_ge
  refine ⟨C', by positivity, fun α β x ↦ ?_⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · have hC_le : C ≤ C' := by
      have h1 := mul_le_mul_of_nonneg_left hfac_all hC.le
      rw [mul_one] at h1; exact h1.trans_eq (by dsimp [C']; ring)
    calc ‖(x : ℂ) ^ α * iteratedDeriv 0 φ x‖ = ‖(x : ℂ) ^ α * φ x‖ := by simp
      _ ≤ C * extGevreyWeight τ σ α := hx_bound α x
      _ ≤ C' * extGevreyWeight τ' σ α * extGevreyWeight τ' σ 0 := by
          simpa using mul_le_mul hC_le (extGevreyWeight_mono_tau hτ_le_τ' α)
            (extGevreyWeight_pos _ _ _).le (by positivity)
  · by_cases hx2 : |x| < 2
    · have h4e2_ge2 : (2 : ℝ) ≤ 4 * Real.exp 1 ^ 2 := by
        have := Real.one_le_exp zero_le_one; nlinarith
      have hx_pow : |x| ^ α ≤ Ap * extGevreyWeight τ' σ α := by
        calc |x| ^ α
            ≤ (4 * Real.exp 1 ^ 2) ^ α := pow_le_pow_left₀ (abs_nonneg x) (hx2.le.trans h4e2_ge2) α
          _ ≤ (4 * Real.exp 1 ^ 2) ^ α * extGevreyWeight τ₁ σ α :=
              le_mul_of_one_le_right (by positivity) (one_le_extGevreyWeight hτ₁_pos.le σ α)
          _ ≤ Ap * extGevreyWeight τ' σ α := hAp α
      have hd_le : ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ' σ β :=
        (hd_bound β x).trans (mul_le_mul_of_nonneg_left (extGevreyWeight_mono_tau hτ_le_τ' β) hC.le)
      have hconst_le : Ap * C ≤ C' := by
        have h1 := mul_le_mul_of_nonneg_left hfac_ap (mul_nonneg (zero_le_one.trans hAp_ge) hC.le)
        rw [mul_one] at h1; exact h1.trans_eq (by dsimp [C']; ring)
      calc ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖
          = |x| ^ α * ‖iteratedDeriv β φ x‖ := norm_ofReal_pow_mul x α _
        _ ≤ (Ap * extGevreyWeight τ' σ α) * (C * extGevreyWeight τ' σ β) :=
            mul_le_mul hx_pow hd_le (norm_nonneg _)
              (mul_nonneg (zero_le_one.trans hAp_ge) (extGevreyWeight_pos _ _ _).le)
        _ = (Ap * C) * extGevreyWeight τ' σ α * extGevreyWeight τ' σ β := by ring
        _ ≤ C' * extGevreyWeight τ' σ α * extGevreyWeight τ' σ β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le
              (extGevreyWeight_pos _ _ _).le) (extGevreyWeight_pos _ _ _).le
    · exact norm_pow_mul_iteratedDeriv_large_x hφ hτ hC hx_bound hd_bound hA₂
        (fun n ↦ by simpa using hAf n) hAp hA₂_ge hAf_ge hAp_ge (Nat.pos_of_ne_zero hβ)
        (le_of_not_gt hx2)

private lemma fourier_iteratedDeriv_mul_pow_bound {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hσ : 1 < σ) (hτ : 0 < τ) (hC : 0 < C)
    (hbound : ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C * extGevreyWeight τ σ α * extGevreyWeight τ σ β)
    (β k : ℕ) (x : ℝ) :
    (1 + x ^ 2) *
        ‖iteratedDeriv k (fun y : ℝ ↦ (-2 * Real.pi * Complex.I * (y : ℂ)) ^ β * φ y) x‖ ≤
      2 * C * (2 : ℝ) ^ k * (2 * Real.pi) ^ β * (β.factorial : ℝ) *
        extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k := by
  have hg_eq : (fun y : ℝ ↦ (-2 * Real.pi * Complex.I * (y : ℂ)) ^ β * φ y) =
      fun y : ℝ ↦ (-2 * Real.pi * Complex.I) ^ β * ((y : ℂ) ^ β * φ y) := by
    ext y; rw [mul_pow, mul_assoc]
  have hpow_cd : ContDiffAt ℝ k (fun y : ℝ ↦ (y : ℂ) ^ β) x :=
    (Complex.ofRealCLM.contDiff.pow β).contDiffAt
  have hφ_cdAt : ContDiffAt ℝ k φ x := hφ.contDiffAt.of_le (mod_cast le_top)
  rw [hg_eq, iteratedDeriv_const_mul ((-2 * Real.pi * Complex.I) ^ β) (hpow_cd.mul hφ_cdAt),
    iteratedDeriv_fun_mul hpow_cd hφ_cdAt, norm_mul, norm_pow, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    Complex.norm_I, mul_one]
  have hsum_le : (1 + x ^ 2) * ‖∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ β) x *
        iteratedDeriv (k - i) φ x‖ ≤
      (2 : ℝ) ^ k * (β.factorial : ℝ) *
        (2 * C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k) := by
    have hsum1 : (1 + x ^ 2) * ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ β) x *
          iteratedDeriv (k - i) φ x‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (β.factorial : ℝ) *
          (2 * C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k) := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
      rw [iteratedDeriv_ofReal_pow i β x, mul_assoc, mul_assoc, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast]
      have hdesc : (β.descFactorial i : ℝ) ≤ (β.factorial : ℝ) := by
        exact_mod_cast descFactorial_le_factorial β i
      have hmono1 :=
        extGevreyWeight_monotone hτ.le (zero_lt_one.trans hσ).le (by omega : β - i ≤ β + 2)
      have hmono2 :=
        extGevreyWeight_monotone hτ.le (zero_lt_one.trans hσ).le (by omega : β - i + 2 ≤ β + 2)
      have hmonok := extGevreyWeight_monotone hτ.le (zero_lt_one.trans hσ).le (by omega : k - i ≤ k)
      have hb1 : ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖ ≤
          C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k :=
        (hbound (β - i) (k - i) x).trans (mul_le_mul (mul_le_mul_of_nonneg_left hmono1 hC.le)
          hmonok (extGevreyWeight_pos _ _ _).le (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le))
      have hb2 : ‖(x : ℂ) ^ (β - i + 2) * iteratedDeriv (k - i) φ x‖ ≤
          C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k :=
        (hbound (β - i + 2) (k - i) x).trans (mul_le_mul (mul_le_mul_of_nonneg_left hmono2 hC.le)
          hmonok (extGevreyWeight_pos _ _ _).le (mul_nonneg hC.le (extGevreyWeight_pos _ _ _).le))
      have h_eq : (1 + x ^ 2) * ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖ =
          ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖ +
            ‖(x : ℂ) ^ (β - i + 2) * iteratedDeriv (k - i) φ x‖ := by
        rw [norm_ofReal_pow_mul, norm_ofReal_pow_mul, pow_add, ← sq_abs x]; ring
      have hterm : (1 + x ^ 2) * ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖ ≤
          2 * C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k := by rw [h_eq]; linarith
      calc (1 + x ^ 2) * ((k.choose i : ℝ) *
            ((β.descFactorial i : ℝ) * ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖))
          = (k.choose i : ℝ) * (β.descFactorial i : ℝ) *
              ((1 + x ^ 2) * ‖(x : ℂ) ^ (β - i) * iteratedDeriv (k - i) φ x‖) := by ring
        _ ≤ (k.choose i : ℝ) * (β.factorial : ℝ) *
              (2 * C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdesc (by positivity)) hterm
              (by positivity) (by positivity)
    refine hsum1.trans_eq ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ)) = (2 : ℝ) ^ k from by exact_mod_cast Nat.sum_range_choose k]
  calc (1 + x ^ 2) * ((2 * Real.pi) ^ β * ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ β) x *
          iteratedDeriv (k - i) φ x‖)
      = (2 * Real.pi) ^ β * ((1 + x ^ 2) * ‖∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℂ) * iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ β) x *
          iteratedDeriv (k - i) φ x‖) := by ring
    _ ≤ (2 * Real.pi) ^ β * ((2 : ℝ) ^ k * (β.factorial : ℝ) *
          (2 * C * extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * C * (2 : ℝ) ^ k * (2 * Real.pi) ^ β * (β.factorial : ℝ) *
          extGevreyWeight τ σ (β + 2) * extGevreyWeight τ σ k := by ring

/-- **Quantitative Fourier invariance**: if `φ ∈ C^∞(ℝ)` satisfies joint bounds
`‖x ^ α * φ^(β)(x)‖ ≤ C * M_α^{τ,σ} * M_β^{τ,σ}`, then `φ` is integrable, `𝓕 φ ∈ C^∞(ℝ)`,
and `‖ξ ^ α * (𝓕 φ)^(β)(ξ)‖ ≤ C' * M_α^{4τ,σ} * M_β^{4τ,σ}` with `C' > 0` independent of
`α, β, ξ`. -/
theorem norm_pow_mul_iteratedDeriv_fourier_le {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hσ : 1 < σ) (hτ : 0 < τ) (hC : 0 < C)
    (hbound : ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C * extGevreyWeight τ σ α * extGevreyWeight τ σ β) :
    Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
      ∃ C' > (0 : ℝ), ∀ α β : ℕ, ∀ ξ : ℝ,
        ‖(ξ : ℂ) ^ α * iteratedDeriv β (𝓕 φ) ξ‖ ≤
          C' * extGevreyWeight (4 * τ) σ α * extGevreyWeight (4 * τ) σ β := by
  have hint_deriv : ∀ α β : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) ^ α * iteratedDeriv β φ x) :=
    fun α β ↦ integrable_pow_mul_of_bounds (hφ.continuous_iteratedDeriv β (mod_cast le_top))
      (fun k ↦ ⟨C * extGevreyWeight τ σ k * extGevreyWeight τ σ β,
        (by have := extGevreyWeight_pos τ σ k; have := extGevreyWeight_pos τ σ β; positivity),
        fun x ↦ hbound k β x⟩) α
  have hint_pow : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n • φ x) := fun n ↦ by
    simpa only [Complex.real_smul, Complex.ofReal_pow, iteratedDeriv_zero] using hint_deriv n 0
  have hint_norm_pow : ∀ n : ℕ, Integrable (fun x : ℝ ↦ ‖x‖ ^ n * ‖φ x‖) := fun n ↦ by
    simpa only [Real.norm_eq_abs, ← norm_ofReal_pow_mul, iteratedDeriv_zero] using
      (hint_deriv n 0).norm
  refine ⟨by simpa using hint_deriv 0 0, Real.contDiff_fourier (fun n _ ↦ hint_norm_pow n), ?_⟩
  obtain ⟨A₁, hA₁_ge, hA₁⟩ :=
    pow_le_extGevreyWeight_absorb (c := 2) (τ := 2 * τ) two_pos (by linarith) hσ
  obtain ⟨A₂, hA₂_ge, hA₂⟩ :=
    factorial_le_extGevreyWeight (c := 2 * Real.pi) (τ := 2 * τ) (by positivity) (by linarith) hσ
  obtain ⟨A₃, hA₃_ge, hA₃⟩ := extGevreyWeight_shift_absorb (τ := 2 * τ) (by linarith) hσ 2
  rw [show (2 * τ) / 2 = τ by ring] at hA₁ hA₃
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one hA₁_ge
  let C' : ℝ := 2 * C * Real.pi * A₁ * A₂ * A₃
  refine ⟨C', by positivity, fun α β ξ ↦ ?_⟩
  let g : ℝ → ℂ := fun x ↦ (-2 * Real.pi * Complex.I * (x : ℂ)) ^ β * φ x
  have hg_cd : ContDiff ℝ ∞ g := ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow β).mul hφ
  have hg_bd := fourier_iteratedDeriv_mul_pow_bound hφ hσ hτ hC hbound β
  have hg_int : ∀ k : ℕ, Integrable (iteratedDeriv k g) := fun k ↦
    integrable_of_one_add_sq_norm_le
      (hg_cd.continuous_iteratedDeriv k (mod_cast le_top)).aestronglyMeasurable (hg_bd k)
  have hF_deriv : iteratedDeriv β (𝓕 φ) = 𝓕 g := by
    simpa only [g, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, smul_eq_mul] using
      Real.iteratedDeriv_fourier (f := φ) (N := (⊤ : ℕ∞)) (fun n _ ↦ hint_pow n) le_top
  have hF_id : 𝓕 (iteratedDeriv α g) ξ =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ α * iteratedDeriv β (𝓕 φ) ξ := by
    simpa [hF_deriv, smul_eq_mul] using congrFun (Real.fourier_iteratedDeriv (f := g)
      (N := (⊤ : ℕ∞)) hg_cd (fun k _ ↦ hg_int k) le_top) ξ
  have hnorm_lhs : ‖(ξ : ℂ) ^ α * iteratedDeriv β (𝓕 φ) ξ‖ ≤ ‖𝓕 (iteratedDeriv α g) ξ‖ := by
    rw [hF_id, mul_pow, mul_assoc, norm_mul ((2 * Real.pi * Complex.I) ^ α)]
    refine le_mul_of_one_le_left (norm_nonneg ((ξ : ℂ) ^ α * iteratedDeriv β (𝓕 φ) ξ)) ?_
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact one_le_pow₀ (by linarith [Real.two_le_pi])
  have hint_gα := integral_norm_le_pi_mul_of_one_add_sq_le
    (hg_cd.continuous_iteratedDeriv α (mod_cast le_top)).aestronglyMeasurable (hg_bd α)
  have hnorm_F : ‖𝓕 (iteratedDeriv α g) ξ‖ ≤
      (2 * C * Real.pi) * ((2 : ℝ) ^ α * extGevreyWeight τ σ α) *
        (((2 * Real.pi) ^ β * (β.factorial : ℝ)) * extGevreyWeight τ σ (β + 2)) :=
    (Real.norm_fourier_le_integral_norm _ ξ).trans (hint_gα.trans_eq (by ring))
  have hα_bd : (2 : ℝ) ^ α * extGevreyWeight τ σ α ≤ A₁ * extGevreyWeight (4 * τ) σ α :=
    (hA₁ α).trans (mul_le_mul_of_nonneg_left
      (extGevreyWeight_mono_tau (by linarith) α) hA₁_pos.le)
  have hβ_bd : ((2 * Real.pi) ^ β * (β.factorial : ℝ)) * extGevreyWeight τ σ (β + 2) ≤
      (A₂ * A₃) * extGevreyWeight (4 * τ) σ β := by
    calc ((2 * Real.pi) ^ β * (β.factorial : ℝ)) * extGevreyWeight τ σ (β + 2)
        ≤ (A₂ * extGevreyWeight (2 * τ) σ β) * (A₃ * extGevreyWeight (2 * τ) σ β) :=
          mul_le_mul (hA₂ β) (hA₃ β) (extGevreyWeight_pos _ _ _).le
            (mul_nonneg (zero_le_one.trans hA₂_ge) (extGevreyWeight_pos _ _ _).le)
      _ = (A₂ * A₃) * (extGevreyWeight (2 * τ) σ β * extGevreyWeight (2 * τ) σ β) := by ring
      _ = (A₂ * A₃) * extGevreyWeight (4 * τ) σ β := by
          rw [← extGevreyWeight_add_tau, show 2 * τ + 2 * τ = 4 * τ by ring]
  calc ‖(ξ : ℂ) ^ α * iteratedDeriv β (𝓕 φ) ξ‖
      ≤ ‖𝓕 (iteratedDeriv α g) ξ‖ := hnorm_lhs
    _ ≤ (2 * C * Real.pi) * ((2 : ℝ) ^ α * extGevreyWeight τ σ α) *
          (((2 * Real.pi) ^ β * (β.factorial : ℝ)) * extGevreyWeight τ σ (β + 2)) := hnorm_F
    _ ≤ (2 * C * Real.pi) * (A₁ * extGevreyWeight (4 * τ) σ α) *
          ((A₂ * A₃) * extGevreyWeight (4 * τ) σ β) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hα_bd (by positivity)) hβ_bd
          (mul_nonneg (by positivity) (extGevreyWeight_pos _ _ _).le)
          (mul_nonneg (by positivity) (mul_nonneg hA₁_pos.le (extGevreyWeight_pos _ _ _).le))
    _ = C' * extGevreyWeight (4 * τ) σ α * extGevreyWeight (4 * τ) σ β := by dsimp [C']; ring

/-- **Fourier invariance (Roumieu)**: for `σ > 1`, `φ ∈ S_{{M_σ}}^{{M_σ}}(ℝ)` implies
`𝓕 φ ∈ S_{{M_σ}}^{{M_σ}}(ℝ)`. -/
theorem fourier_memExtGSRoumieu {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : MemExtGSRoumieu σ φ) :
    MemExtGSRoumieu σ (𝓕 φ) := by
  obtain ⟨τ, hτ, C, hC, hbd⟩ := hφ.2
  obtain ⟨_, hF_cd, C', hC', hF_bd⟩ := norm_pow_mul_iteratedDeriv_fourier_le hφ.1 hσ hτ hC hbd
  exact ⟨hF_cd, 4 * τ, by positivity, C', hC', hF_bd⟩

/-- **Fourier invariance (Beurling)**: for `σ > 1`, `φ ∈ S_{(M_σ)}^{(M_σ)}(ℝ)` implies
`𝓕 φ ∈ S_{(M_σ)}^{(M_σ)}(ℝ)`. -/
theorem fourier_memExtGSBeurling {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : MemExtGSBeurling σ φ) :
    MemExtGSBeurling σ (𝓕 φ) := by
  refine ⟨(fourier_memExtGSRoumieu hσ hφ.memExtGSRoumieu).1, fun τ' hτ' ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hφ.2 (τ' / 4) (by positivity)
  obtain ⟨_, _, C', hC', hF_bd⟩ :=
    norm_pow_mul_iteratedDeriv_fourier_le hφ.1 hσ (by positivity : 0 < τ' / 4) hC hbd
  rw [show 4 * (τ' / 4) = τ' by ring] at hF_bd
  exact ⟨C', hC', hF_bd⟩

private lemma norm_iteratedDeriv_le_of_pow_mul_fourier {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {σ τ C : ℝ} (hσ : 1 < σ) (hτ : 0 < τ) (hC : 0 < C)
    (hx_bound : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α)
    (hF_bound : ∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :
    ∃ C' > (0 : ℝ), ∀ β : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv β φ x‖ ≤ C' * extGevreyWeight (4 * τ) σ β := by
  have hφ_int : Integrable φ := by
    simpa using integrable_pow_mul_of_bounds hφ.continuous (fun k ↦ ⟨C * extGevreyWeight τ σ k,
      (by have := extGevreyWeight_pos τ σ k; positivity), fun x ↦ hx_bound k x⟩) 0
  have hF_cont : Continuous (𝓕 φ) :=
    (Real.contDiff_fourier (f := φ) (N := 0) fun n hn ↦ by
      cases Nat.le_zero.mp (ENat.natCast_le_natCast.mp hn); simpa using hφ_int.norm).continuous
  have hF_int_pow : ∀ n : ℕ, Integrable (fun ξ : ℝ ↦ ξ ^ n • 𝓕 φ ξ) := fun n ↦ by
    simpa only [Complex.real_smul, Complex.ofReal_pow] using
      integrable_pow_mul_of_bounds hF_cont (fun k ↦ ⟨C * extGevreyWeight τ σ k,
        (by have := extGevreyWeight_pos τ σ k; positivity), fun ξ ↦ hF_bound k ξ⟩) n
  have hinv : φ = fun x : ℝ ↦ 𝓕 (𝓕 φ) (-x) := by
    ext x
    exact (congrFun (hφ.continuous.fourierInv_fourier_eq hφ_int
      (by simpa using hF_int_pow 0)) x).symm.trans (Real.fourierInv_eq_fourier_neg (𝓕 φ) x)
  obtain ⟨A₁, hA₁_ge, hA₁⟩ := extGevreyWeight_shift_absorb (τ := 2 * τ) (by linarith) hσ 2
  obtain ⟨A₂, hA₂_ge, hA₂⟩ :=
    pow_le_extGevreyWeight_absorb (c := 2 * Real.pi) (τ := 4 * τ) (by positivity) (by linarith) hσ
  rw [show (2 * τ) / 2 = τ by ring] at hA₁
  rw [show (4 * τ) / 2 = 2 * τ by ring] at hA₂
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one hA₁_ge
  let C' : ℝ := 2 * C * Real.pi * A₁ * A₂
  refine ⟨C', by positivity, fun β x ↦ ?_⟩
  have hderiv_φ : iteratedDeriv β φ x = (-1 : ℝ) ^ β • iteratedDeriv β (𝓕 (𝓕 φ)) (-x) := by
    nth_rw 1 [hinv]; exact iteratedDeriv_comp_neg β (𝓕 (𝓕 φ)) x
  have hderiv_F : iteratedDeriv β (𝓕 (𝓕 φ)) =
      𝓕 (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I * ξ) ^ β • 𝓕 φ ξ) :=
    Real.iteratedDeriv_fourier (f := 𝓕 φ) (N := (⊤ : ℕ∞)) (fun n _ ↦ hF_int_pow n) le_top
  have hint_bd : ∀ ξ : ℝ, (1 + ξ ^ 2) *
      ‖(-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ β • 𝓕 φ ξ‖ ≤
      2 * C * (2 * Real.pi) ^ β * extGevreyWeight τ σ (β + 2) := fun ξ ↦ by
    have hnorm_eq : ‖(-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ β • 𝓕 φ ξ‖ =
        (2 * Real.pi) ^ β * ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ := by
      rw [smul_eq_mul, mul_pow, mul_assoc, norm_mul, norm_pow, norm_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one]
    rw [hnorm_eq, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (one_add_sq_mul_pow_norm_le hτ.le (zero_lt_one.trans hσ).le
      hC.le hF_bound β ξ) (by positivity)).trans_eq (by ring)
  have hint_norm := integral_norm_le_pi_mul_of_one_add_sq_le
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      (-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ β • 𝓕 φ ξ)).aestronglyMeasurable hint_bd
  calc ‖iteratedDeriv β φ x‖
      = ‖𝓕 (fun ξ : ℝ ↦ (-2 * Real.pi * Complex.I * ξ) ^ β • 𝓕 φ ξ) (-x)‖ := by
        rw [hderiv_φ, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          hderiv_F]
    _ ≤ ∫ ξ : ℝ, ‖(-2 * Real.pi * Complex.I * (ξ : ℂ)) ^ β • 𝓕 φ ξ‖ :=
        Real.norm_fourier_le_integral_norm _ (-x)
    _ ≤ (2 * C * (2 * Real.pi) ^ β * extGevreyWeight τ σ (β + 2)) * Real.pi := hint_norm
    _ = 2 * C * Real.pi * ((2 * Real.pi) ^ β * extGevreyWeight τ σ (β + 2)) := by ring
    _ ≤ 2 * C * Real.pi * ((2 * Real.pi) ^ β * (A₁ * extGevreyWeight (2 * τ) σ β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA₁ β)
          (by positivity : 0 ≤ (2 * Real.pi) ^ β))
          (by positivity : 0 ≤ 2 * C * Real.pi)
    _ = (2 * C * Real.pi * A₁) * ((2 * Real.pi) ^ β * extGevreyWeight (2 * τ) σ β) := by ring
    _ ≤ (2 * C * Real.pi * A₁) * (A₂ * extGevreyWeight (4 * τ) σ β) :=
        mul_le_mul_of_nonneg_left (hA₂ β) (by positivity)
    _ = C' * extGevreyWeight (4 * τ) σ β := by dsimp [C']; ring

private lemma norm_pow_mul_iteratedDeriv_of_fourier_separated {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφ_int : Integrable φ) (hF_cd : ContDiff ℝ ∞ (𝓕 φ))
    {σ τ C : ℝ} (hσ : 1 < σ) (hτ : 0 < τ) (hC : 0 < C)
    (hFd_bound : ∀ α : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv α (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ α)
    (hFx_bound : ∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :
    ∃ C' > (0 : ℝ), ∀ α β : ℕ, ∀ x : ℝ,
      ‖(x : ℂ) ^ α * iteratedDeriv β φ x‖ ≤
        C' * extGevreyWeight (16 * τ * (2 : ℝ) ^ σ) σ α *
          extGevreyWeight (16 * τ * (2 : ℝ) ^ σ) σ β := by
  obtain ⟨C₁, hC₁, hF_joint⟩ :=
    norm_pow_mul_iteratedDeriv_le_of_separated hF_cd hσ hτ hC hFx_bound hFd_bound
  obtain ⟨hF_int, _, C₂, hC₂, hFF_joint⟩ :=
    norm_pow_mul_iteratedDeriv_fourier_le hF_cd hσ (by positivity : 0 < 4 * τ * (2 : ℝ) ^ σ)
      hC₁ hF_joint
  have hinv : φ = fun x : ℝ ↦ 𝓕 (𝓕 φ) (-x) := by
    ext x
    exact (congrFun (hφ.continuous.fourierInv_fourier_eq hφ_int hF_int) x).symm.trans
      (Real.fourierInv_eq_fourier_neg (𝓕 φ) x)
  refine ⟨C₂, hC₂, fun α β x ↦ ?_⟩
  have hderiv_φ : iteratedDeriv β φ x = (-1 : ℝ) ^ β • iteratedDeriv β (𝓕 (𝓕 φ)) (-x) := by
    nth_rw 1 [hinv]; exact iteratedDeriv_comp_neg β (𝓕 (𝓕 φ)) x
  rw [hderiv_φ, norm_ofReal_pow_mul, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, ← abs_neg x, ← norm_ofReal_pow_mul,
    show 16 * τ * (2 : ℝ) ^ σ = 4 * (4 * τ * (2 : ℝ) ^ σ) by ring]
  exact hFF_joint α β (-x)

/-! ### Five-way equivalences for Roumieu and Beurling spaces -/

/-- **Five-way characterization of the Roumieu extended Gelfand–Shilov space**:
for `σ > 1` and `φ ∈ C^∞(ℝ)`, the joint power-derivative condition, separated spatial and
derivative bounds, spatial and Fourier-decay bounds, Fourier-side separated bounds (with
integrability of `φ` and smoothness of `𝓕 φ`), and associated-function exponential decay bounds
are all equivalent. -/
theorem memExtGSRoumieu_tfae {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    List.TFAE
      [ MemExtGSRoumieu σ φ,
        ∃ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β),
        ∃ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β),
        Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
          ∃ τ > 0, ∃ C > 0,
            (∀ α : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv α (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ α) ∧
            (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β),
        ∃ τ > 0, ∃ C > 0,
          (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C) ∧
          (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFun τ σ |ξ|) ≤ C) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, τ, hτ, C, hC, hbd⟩
    exact ⟨τ, hτ, C, hC, fun α x ↦ by simpa using hbd α 0 x, fun β x ↦ by simpa using hbd 0 β x⟩
  tfae_have 2 → 1 := by
    rintro ⟨τ, hτ, C, hC, hx, hd⟩
    obtain ⟨C', hC', hbd⟩ := norm_pow_mul_iteratedDeriv_le_of_separated hφ hσ hτ hC hx hd
    exact ⟨hφ, 4 * τ * (2 : ℝ) ^ σ, by positivity, C', hC', hbd⟩
  tfae_have 1 → 3 := by
    rintro ⟨_, τ, hτ, C, hC, hbd⟩
    obtain ⟨_, _, C', hC', hF_bd⟩ := norm_pow_mul_iteratedDeriv_fourier_le hφ hσ hτ hC hbd
    refine ⟨4 * τ, by positivity, max C C', lt_of_lt_of_le hC (le_max_left _ _),
      fun α x ↦ (by simpa using hbd α 0 x : ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α).trans
        (mul_le_mul (le_max_left C C') (extGevreyWeight_mono_tau (by linarith) α)
          (extGevreyWeight_pos _ _ _).le (lt_of_lt_of_le hC (le_max_left _ _)).le),
      fun β ξ ↦ (by simpa using hF_bd β 0 ξ :
        ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C' * extGevreyWeight (4 * τ) σ β).trans
        (mul_le_mul_of_nonneg_right (le_max_right C C') (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 3 → 2 := by
    rintro ⟨τ, hτ, C, hC, hx, hF⟩
    obtain ⟨C', hC', hd⟩ := norm_iteratedDeriv_le_of_pow_mul_fourier hφ hσ hτ hC hx hF
    refine ⟨4 * τ, by positivity, max C C', lt_of_lt_of_le hC (le_max_left _ _),
      fun α x ↦ (hx α x).trans (mul_le_mul (le_max_left C C')
        (extGevreyWeight_mono_tau (by linarith) α) (extGevreyWeight_pos _ _ _).le
        (lt_of_lt_of_le hC (le_max_left _ _)).le),
      fun β x ↦ (hd β x).trans (mul_le_mul_of_nonneg_right (le_max_right C C')
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 4 := by
    rintro ⟨_, τ, hτ, C, hC, hbd⟩
    obtain ⟨hφ_int, hF_cd, C', hC', hF_bd⟩ := norm_pow_mul_iteratedDeriv_fourier_le hφ hσ hτ hC hbd
    exact ⟨hφ_int, hF_cd, 4 * τ, by positivity, C', hC',
      fun α ξ ↦ by simpa using hF_bd 0 α ξ, fun β ξ ↦ by simpa using hF_bd β 0 ξ⟩
  tfae_have 4 → 1 := by
    rintro ⟨hφ_int, hF_cd, τ, hτ, C, hC, hFd, hFx⟩
    obtain ⟨C', hC', hbd⟩ :=
      norm_pow_mul_iteratedDeriv_of_fourier_separated hφ hφ_int hF_cd hσ hτ hC hFd hFx
    exact ⟨hφ, 16 * τ * (2 : ℝ) ^ σ, by positivity, C', hC', hbd⟩
  tfae_have 3 ↔ 5 := by
    constructor <;> rintro ⟨τ, hτ, C, hC, h1, h2⟩
    · exact ⟨τ, hτ, C, hC,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC φ).mp h1,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC (𝓕 φ)).mp h2⟩
    · exact ⟨τ, hτ, C, hC,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC φ).mpr h1,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC (𝓕 φ)).mpr h2⟩
  tfae_finish

/-- **Five-way characterization of the Beurling extended Gelfand–Shilov space**:
for `σ > 1` and `φ ∈ C^∞(ℝ)`, the Beurling counterparts of conditions 1–5 are all equivalent. -/
theorem memExtGSBeurling_tfae {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    List.TFAE
      [ MemExtGSBeurling σ φ,
        ∀ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β),
        ∀ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β),
        Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
          ∀ τ > 0, ∃ C > 0,
            (∀ α : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv α (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ α) ∧
            (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β),
        ∀ τ > 0, ∃ C > 0,
          (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C) ∧
          (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFun τ σ |ξ|) ≤ C) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨_, hbd⟩ τ hτ
    obtain ⟨C, hC, h⟩ := hbd τ hτ
    exact ⟨C, hC, fun α x ↦ by simpa using h α 0 x, fun β x ↦ by simpa using h 0 β x⟩
  tfae_have 2 → 1 := by
    intro h2
    refine ⟨hφ, fun τ' hτ' ↦ ?_⟩
    let τ : ℝ := τ' / (4 * (2 : ℝ) ^ σ)
    have hτ : 0 < τ := div_pos hτ' (by positivity)
    obtain ⟨C, hC, hx, hd⟩ := h2 τ hτ
    obtain ⟨C', hC', hbd⟩ := norm_pow_mul_iteratedDeriv_le_of_separated hφ hσ hτ hC hx hd
    rw [show 4 * τ * (2 : ℝ) ^ σ = τ' by dsimp [τ]; field_simp] at hbd
    exact ⟨C', hC', hbd⟩
  tfae_have 1 → 3 := by
    intro h1 τ' hτ'
    have hF := fourier_memExtGSBeurling hσ h1
    obtain ⟨C₁, hC₁, hbd₁⟩ := h1.2 τ' hτ'
    obtain ⟨C₂, hC₂, hbd₂⟩ := hF.2 τ' hτ'
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
      fun α x ↦ (by simpa using hbd₁ α 0 x :
        ‖(x : ℂ) ^ α * φ x‖ ≤ C₁ * extGevreyWeight τ' σ α).trans
        (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (extGevreyWeight_pos _ _ _).le),
      fun β ξ ↦ (by simpa using hbd₂ β 0 ξ :
        ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C₂ * extGevreyWeight τ' σ β).trans
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 3 → 2 := by
    intro h3 τ' hτ'
    let τ : ℝ := τ' / 4
    have hτ : 0 < τ := by positivity
    obtain ⟨C, hC, hx, hF⟩ := h3 τ hτ
    obtain ⟨C', hC', hd⟩ := norm_iteratedDeriv_le_of_pow_mul_fourier hφ hσ hτ hC hx hF
    rw [show 4 * τ = τ' by dsimp [τ]; ring] at hd
    refine ⟨max C C', lt_of_lt_of_le hC (le_max_left _ _),
      fun α x ↦ (hx α x).trans (mul_le_mul (le_max_left C C')
        (extGevreyWeight_mono_tau (show τ ≤ τ' by dsimp [τ]; linarith) α)
        (extGevreyWeight_pos _ _ _).le (lt_of_lt_of_le hC (le_max_left _ _)).le),
      fun β x ↦ (hd β x).trans (mul_le_mul_of_nonneg_right (le_max_right C C')
        (extGevreyWeight_pos _ _ _).le)⟩
  tfae_have 1 → 4 := by
    intro h1
    have hF := fourier_memExtGSBeurling hσ h1
    refine ⟨h1.integrable, hF.contDiff, fun τ hτ ↦ ?_⟩
    obtain ⟨C, hC, hbd⟩ := hF.2 τ hτ
    exact ⟨C, hC, fun α ξ ↦ by simpa using hbd 0 α ξ, fun β ξ ↦ by simpa using hbd β 0 ξ⟩
  tfae_have 4 → 1 := by
    rintro ⟨hφ_int, hF_cd, h4⟩
    refine ⟨hφ, fun τ' hτ' ↦ ?_⟩
    let τ : ℝ := τ' / (16 * (2 : ℝ) ^ σ)
    have hτ : 0 < τ := div_pos hτ' (by positivity)
    obtain ⟨C, hC, hFd, hFx⟩ := h4 τ hτ
    obtain ⟨C', hC', hbd⟩ :=
      norm_pow_mul_iteratedDeriv_of_fourier_separated hφ hφ_int hF_cd hσ hτ hC hFd hFx
    rw [show 16 * τ * (2 : ℝ) ^ σ = τ' by dsimp [τ]; field_simp] at hbd
    exact ⟨C', hC', hbd⟩
  tfae_have 3 ↔ 5 := by
    constructor <;> intro h τ hτ <;> obtain ⟨C, hC, h1, h2⟩ := h τ hτ
    · exact ⟨C, hC,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC φ).mp h1,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC (𝓕 φ)).mp h2⟩
    · exact ⟨C, hC,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC φ).mpr h1,
        (forall_norm_pow_mul_le_iff_mul_exp_extAssocFun hτ hσ hC (𝓕 φ)).mpr h2⟩
  tfae_finish

/-- Equivalence between `MemExtGSRoumieu` and separated spatial/derivative bounds. -/
theorem memExtGSRoumieu_iff_cond2 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ τ > 0, ∃ C > 0,
        (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
        (∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSRoumieu_tfae hσ hφ).out 1 2

/-- Equivalence between `MemExtGSRoumieu` and separated spatial/Fourier-decay bounds. -/
theorem memExtGSRoumieu_iff_cond3 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ τ > 0, ∃ C > 0,
        (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
        (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSRoumieu_tfae hσ hφ).out 1 3

/-- Equivalence between `MemExtGSRoumieu` and separated Fourier-side bounds. -/
theorem memExtGSRoumieu_iff_cond4 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
        ∃ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv α (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSRoumieu_tfae hσ hφ).out 1 4

/-- Equivalence between `MemExtGSRoumieu` and associated-function exponential decay bounds. -/
theorem memExtGSRoumieu_iff_cond5 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSRoumieu σ φ ↔
      ∃ τ > 0, ∃ C > 0,
        (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C) ∧
        (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFun τ σ |ξ|) ≤ C) :=
  (memExtGSRoumieu_tfae hσ hφ).out 1 5

/-- Equivalence between `MemExtGSBeurling` and separated spatial/derivative bounds. -/
theorem memExtGSBeurling_iff_cond2 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∀ τ > 0, ∃ C > 0,
        (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
        (∀ β : ℕ, ∀ x : ℝ, ‖iteratedDeriv β φ x‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSBeurling_tfae hσ hφ).out 1 2

/-- Equivalence between `MemExtGSBeurling` and separated spatial/Fourier-decay bounds. -/
theorem memExtGSBeurling_iff_cond3 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∀ τ > 0, ∃ C > 0,
        (∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * φ x‖ ≤ C * extGevreyWeight τ σ α) ∧
        (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSBeurling_tfae hσ hφ).out 1 3

/-- Equivalence between `MemExtGSBeurling` and separated Fourier-side bounds. -/
theorem memExtGSBeurling_iff_cond4 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      Integrable φ ∧ ContDiff ℝ ∞ (𝓕 φ) ∧
        ∀ τ > 0, ∃ C > 0,
          (∀ α : ℕ, ∀ ξ : ℝ, ‖iteratedDeriv α (𝓕 φ) ξ‖ ≤ C * extGevreyWeight τ σ α) ∧
          (∀ β : ℕ, ∀ ξ : ℝ, ‖(ξ : ℂ) ^ β * 𝓕 φ ξ‖ ≤ C * extGevreyWeight τ σ β) :=
  (memExtGSBeurling_tfae hσ hφ).out 1 4

/-- Equivalence between `MemExtGSBeurling` and associated-function exponential decay bounds. -/
theorem memExtGSBeurling_iff_cond5 {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    MemExtGSBeurling σ φ ↔
      ∀ τ > 0, ∃ C > 0,
        (∀ x : ℝ, ‖φ x‖ * Real.exp (extAssocFun τ σ |x|) ≤ C) ∧
        (∀ ξ : ℝ, ‖𝓕 φ ξ‖ * Real.exp (extAssocFun τ σ |ξ|) ≤ C) :=
  (memExtGSBeurling_tfae hσ hφ).out 1 5

/-- Fourier transform characterization of `MemExtGSRoumieu` for integrable smooth functions. -/
theorem fourier_memExtGSRoumieu_iff {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφ_int : Integrable φ) :
    MemExtGSRoumieu σ (𝓕 φ) ↔ MemExtGSRoumieu σ φ := by
  refine ⟨fun hF ↦ ?_, fun h ↦ fourier_memExtGSRoumieu hσ h⟩
  rw [memExtGSRoumieu_iff_cond4 hσ hφ]
  obtain ⟨τ, hτ, C, hC, hbd⟩ := hF.2
  exact ⟨hφ_int, hF.1, τ, hτ, C, hC, fun α ξ ↦ by simpa using hbd 0 α ξ,
    fun β ξ ↦ by simpa using hbd β 0 ξ⟩

/-- Fourier transform characterization of `MemExtGSBeurling` for integrable smooth functions. -/
theorem fourier_memExtGSBeurling_iff {σ : ℝ} (hσ : 1 < σ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφ_int : Integrable φ) :
    MemExtGSBeurling σ (𝓕 φ) ↔ MemExtGSBeurling σ φ := by
  refine ⟨fun hF ↦ ?_, fun h ↦ fourier_memExtGSBeurling hσ h⟩
  rw [memExtGSBeurling_iff_cond4 hσ hφ]
  refine ⟨hφ_int, hF.1, fun τ hτ ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := hF.2 τ hτ
  exact ⟨C, hC, fun α ξ ↦ by simpa using hbd 0 α ξ, fun β ξ ↦ by simpa using hbd β 0 ξ⟩

/-! ### Gaussian non-vacuity witness -/

/-- Normalized Gaussian function `x ↦ exp (-π * x ^ 2)` serving as a non-trivial Fourier
eigenfunction witness in all extended Gelfand–Shilov spaces (`σ > 1`). -/
noncomputable def gaussianPi (x : ℝ) : ℂ :=
  Complex.exp (-Real.pi * (x : ℂ) ^ 2)

/-- Definitional expansion of `gaussianPi`. -/
theorem gaussianPi_def (x : ℝ) :
    gaussianPi x = Complex.exp (-Real.pi * (x : ℂ) ^ 2) := rfl

@[simp, grind =]
theorem gaussianPi_zero : gaussianPi 0 = 1 := by simp [gaussianPi_def]

/-- Smoothness of `gaussianPi`. -/
theorem contDiff_gaussianPi : ContDiff ℝ ∞ gaussianPi := by
  change ContDiff ℝ ∞ fun x : ℝ ↦ Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))).cexp

/-- `gaussianPi` is fixed by the Fourier transform `𝓕`. -/
theorem fourier_gaussianPi : 𝓕 gaussianPi = gaussianPi := by
  have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
  have hfn : gaussianPi = fun x : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x; simp [gaussianPi_def]
  rw [hfn, h]; ext t; simp

private lemma pow_mul_exp_neg_pi_sq_le_factorial (α : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    u ^ α * Real.exp (-Real.pi * u ^ 2) ≤ (α.factorial : ℝ) := by
  have hpow_le : u ^ α ≤ (α.factorial : ℝ) * Real.exp (Real.pi * u ^ 2) := by
    by_cases hu1 : u ≤ 1
    · have hpow1 : u ^ α ≤ 1 := pow_le_one₀ hu hu1
      have hfac1 : (1 : ℝ) ≤ (α.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos α
      have hexp1 : (1 : ℝ) ≤ Real.exp (Real.pi * u ^ 2) :=
        Real.one_le_exp (mul_nonneg Real.pi_pos.le (sq_nonneg u))
      nlinarith
    · have hu_gt1 : 1 < u := lt_of_not_ge hu1
      have hterm : (u ^ 2) ^ α / (α.factorial : ℝ) ≤ Real.exp (u ^ 2) :=
        (Finset.single_le_sum (f := fun i ↦ (u ^ 2) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self α))).trans
          (Real.sum_le_exp_of_nonneg (sq_nonneg u) (α + 1))
      have hpow_sq : u ^ α ≤ (u ^ 2) ^ α := by
        rw [← pow_mul]; exact pow_le_pow_right₀ hu_gt1.le (by omega)
      have hexp_pi : Real.exp (u ^ 2) ≤ Real.exp (Real.pi * u ^ 2) :=
        Real.exp_le_exp.mpr (le_mul_of_one_le_left (sq_nonneg u) (by linarith [Real.two_le_pi]))
      have hfac_pos : (0 : ℝ) < (α.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos α
      rw [div_le_iff₀ hfac_pos, mul_comm] at hterm
      exact hpow_sq.trans (hterm.trans (mul_le_mul_of_nonneg_left hexp_pi hfac_pos.le))
  calc u ^ α * Real.exp (-Real.pi * u ^ 2)
      ≤ ((α.factorial : ℝ) * Real.exp (Real.pi * u ^ 2)) * Real.exp (-Real.pi * u ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = (α.factorial : ℝ) * Real.exp (Real.pi * u ^ 2 + -Real.pi * u ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ = (α.factorial : ℝ) := by
        rw [show Real.pi * u ^ 2 + -Real.pi * u ^ 2 = 0 by ring, Real.exp_zero, mul_one]

/-- The Gaussian `gaussianPi` belongs to `MemExtGSBeurling σ` for every `σ > 1`. -/
theorem gaussianPi_memExtGSBeurling {σ : ℝ} (hσ : 1 < σ) :
    MemExtGSBeurling σ gaussianPi := by
  rw [memExtGSBeurling_iff_cond3 hσ contDiff_gaussianPi, fourier_gaussianPi]
  intro τ hτ
  obtain ⟨A, hA_ge, hA⟩ := factorial_le_extGevreyWeight one_pos hτ hσ
  refine ⟨A, lt_of_lt_of_le zero_lt_one hA_ge, ?_⟩
  have hbd : ∀ α : ℕ, ∀ x : ℝ, ‖(x : ℂ) ^ α * gaussianPi x‖ ≤ A * extGevreyWeight τ σ α := by
    intro α x
    have hnorm : ‖(x : ℂ) ^ α * gaussianPi x‖ = |x| ^ α * Real.exp (-Real.pi * x ^ 2) := by
      rw [norm_ofReal_pow_mul, gaussianPi_def,
        show -↑Real.pi * (x : ℂ) ^ 2 = ((-Real.pi * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [hnorm, ← sq_abs x]
    exact (pow_mul_exp_neg_pi_sq_le_factorial α |x| (abs_nonneg x)).trans (by simpa using hA α)
  exact ⟨hbd, hbd⟩

/-- The Gaussian `gaussianPi` belongs to `MemExtGSRoumieu σ` for every `σ > 1`. -/
theorem gaussianPi_memExtGSRoumieu {σ : ℝ} (hσ : 1 < σ) :
    MemExtGSRoumieu σ gaussianPi :=
  (gaussianPi_memExtGSBeurling hσ).memExtGSRoumieu

end Papers.arxiv_2609_06258.ExtGevrey
