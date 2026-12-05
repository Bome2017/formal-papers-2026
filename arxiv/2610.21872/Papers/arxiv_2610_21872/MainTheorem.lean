module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Bec, Thomas Le Corre, Aurélien
   Garivier, "On Minimum Divergence for Distribution Reconstruction", arXiv:2610.21872,
   https://arxiv.org/abs/2610.21872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21872.AtMostTwoConfig
public import Papers.arxiv_2610_21872.ExponentialFamily

/-!
# Characterization of Kullback–Leibler as the Unique Entropy-Adapted $f$-Divergence

Main theorem and concrete $f$-divergence corollaries from Section 2.3,
Section 4 (`\label{s:Proof}`, lines 1002–1126), and Section 5 of Justin Bec,
Thomas Le Corre, and Aurélien Garivier, *On Minimum Divergence for Distribution Reconstruction*
(`arXiv:2610.21872`).

## Main declarations

* `isEntropyAdapted_iff_isKLEquivalent`: Theorem 1, proving that for any
  free family $\mathcal{T} = (T^0, \dots, T^k)$ with $T^0 \equiv 1$ and $k \ge 1$, a $C^2$
  $f$-divergence generator is $\mathcal{T}$-entropy-adapted iff $D_f$ is equivalent to KL.
* `not_isEntropyAdapted_revKLGen`, `not_isEntropyAdapted_hellingerGen`,
  `not_isEntropyAdapted_chiSqGen`, `not_isEntropyAdapted_quarticGen`,
  `isEntropyAdapted_alphaDivGen_iff`, `not_isEntropyAdapted_revKLGen_affine`,
  `not_isEntropyAdapted_hellingerGen_affine`, `not_isEntropyAdapted_chiSqGen_affine`:
  concrete non-adaptedness corollaries for standard $f$-divergences.

## Source correspondence

* `preprint.tex`: Figure 3 (lines 383–409),
  `\label{thm:main}` (lines 422–428), `\label{s:Proof}` (lines 1002–1126), and
  `\label{s:num-adapted}` (lines 1295–1321).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2610_21872

/-! ### Main Theorem and standard divergence corollaries -/

section MainTheoremAndCorollaries

/-- **Theorem 1**: for any free moment family $\mathcal{T} = (T^0, \dots, T^k)$
with $T^0 \equiv 1$ and $k \ge 1$, a $C^2$ $f$-divergence generator $f$ is
$\mathcal{T}$-entropy-adapted if and only if $D_f$ is equivalent to Kullback–Leibler divergence
(`IsKLEquivalent f`). -/
theorem isEntropyAdapted_iff_isKLEquivalent {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T)
    {f : ℝ → ℝ} (hf : IsC2FDivergenceGenerator f) :
    IsEntropyAdapted f T ↔ IsKLEquivalent f := by
  refine ⟨fun hadapt ↦ ?_, isEntropyAdapted_of_isKLEquivalent hf hT.apply_zero⟩
  let f₀ : ℝ → ℝ := fun x ↦ f x - deriv f 1 * (x - 1)
  have hf₀ : IsC2FDivergenceGenerator f₀ := hf.sub_deriv_one
  have hf₀1 : deriv f₀ 1 = 0 := deriv_sub_deriv_one_one hf
  have hadapt₀ : IsEntropyAdapted f₀ T := by
    have heq : f₀ = fun x ↦ 1 * f x + (-deriv f 1) * (x - 1) := by ext x; dsimp [f₀]; ring
    rw [heq]
    exact (isEntropyAdapted_const_mul_add_sub_one hf zero_lt_one (-deriv f 1) hT.apply_zero).mpr
      hadapt
  have hconst : ∀ s > 0, ∀ u > 0,
      deriv (fLegendreDualAux f₀) s = deriv (fLegendreDualAux f₀) u := by
    by_cases hfiber : ∃ V : Fin k → ℝ, ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        nonconstMoments T x₁ = V ∧ nonconstMoments T x₂ = V ∧ nonconstMoments T x₃ = V
    · exact deriv_fLegendreDualAux_eq_of_fiber_three hk hT hf₀ hf₀1 hadapt₀ hfiber
    · exact deriv_fLegendreDualAux_eq_of_atMostTwo hk hT hf₀ hf₀1 hadapt₀ (not_exists.mp hfiber)
  have hkl₀ : IsKLEquivalent f₀ := isKLEquivalent_of_deriv_fLegendreDualAux_const hf₀ hconst
  obtain ⟨A, hA, B, hAB⟩ := (isKLEquivalent_iff_exists_affine hf₀.isFDivergenceGenerator).mp hkl₀
  refine (isKLEquivalent_iff_exists_affine hf.isFDivergenceGenerator).mpr
    ⟨A, hA, B + deriv f 1, fun x hx ↦ ?_⟩
  have h0 := hAB x hx
  dsimp [f₀] at h0
  linarith

/-- The reverse Kullback–Leibler generator $f(t) = -\log t$ is not $\mathcal{T}$-entropy-adapted
for any free moment family $\mathcal{T}$ with $k \ge 1$. -/
theorem not_isEntropyAdapted_revKLGen {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) :
    ¬ IsEntropyAdapted revKLGen T :=
  fun h ↦ not_isKLEquivalent_revKLGen
    ((isEntropyAdapted_iff_isKLEquivalent hk hT isC2FDivergenceGenerator_revKLGen).mp h)

/-- The Hellinger generator $f(t) = \frac{1}{2}(\sqrt{t} - 1)^2$ is not
$\mathcal{T}$-entropy-adapted for any free moment family $\mathcal{T}$ with $k \ge 1$. -/
theorem not_isEntropyAdapted_hellingerGen {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) :
    ¬ IsEntropyAdapted hellingerGen T :=
  fun h ↦ not_isKLEquivalent_hellingerGen
    ((isEntropyAdapted_iff_isKLEquivalent hk hT isC2FDivergenceGenerator_hellingerGen).mp h)

/-- The Pearson $\chi^2$ generator $f(t) = \frac{1}{2}(t - 1)^2$ is not
$\mathcal{T}$-entropy-adapted for any free moment family $\mathcal{T}$ with $k \ge 1$. -/
theorem not_isEntropyAdapted_chiSqGen {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) :
    ¬ IsEntropyAdapted chiSqGen T :=
  fun h ↦ not_isKLEquivalent_chiSqGen
    ((isEntropyAdapted_iff_isKLEquivalent hk hT isC2FDivergenceGenerator_chiSqGen).mp h)

/-- The quartic generator $f(t) = (t - 1)^4$ (having $f''(1) = 0$) is not
$\mathcal{T}$-entropy-adapted for any free moment family $\mathcal{T}$ with $k \ge 1$. -/
theorem not_isEntropyAdapted_quarticGen {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) :
    ¬ IsEntropyAdapted quarticGen T :=
  fun h ↦ not_isKLEquivalent_quarticGen
    ((isEntropyAdapted_iff_isKLEquivalent hk hT isC2FDivergenceGenerator_quarticGen).mp h)

/-- Within the $\alpha$-divergence family, `alphaDivGen α` is $\mathcal{T}$-entropy-adapted if
and only if $\alpha = 1$ (Kullback–Leibler). -/
theorem isEntropyAdapted_alphaDivGen_iff {k : ℕ} (hk : 1 ≤ k)
    {T : Fin (k + 1) → ℝ → ℝ} (hT : IsFreeMomentFamily T) (α : ℝ) :
    IsEntropyAdapted (alphaDivGen α) T ↔ α = 1 :=
  (isEntropyAdapted_iff_isKLEquivalent hk hT (isC2FDivergenceGenerator_alphaDivGen α)).trans
    isKLEquivalent_alphaDivGen_iff

/-- Reverse Kullback–Leibler divergence is not $(1, x)$-entropy-adapted (Figure 3). -/
theorem not_isEntropyAdapted_revKLGen_affine :
    ¬ IsEntropyAdapted revKLGen ![fun _ : ℝ ↦ 1, fun x : ℝ ↦ x] :=
  not_isEntropyAdapted_revKLGen le_rfl isFreeMomentFamily_affine

/-- Hellinger divergence is not $(1, x)$-entropy-adapted (Figure 3). -/
theorem not_isEntropyAdapted_hellingerGen_affine :
    ¬ IsEntropyAdapted hellingerGen ![fun _ : ℝ ↦ 1, fun x : ℝ ↦ x] :=
  not_isEntropyAdapted_hellingerGen le_rfl isFreeMomentFamily_affine

/-- Pearson $\chi^2$ divergence is not $(1, x)$-entropy-adapted. -/
theorem not_isEntropyAdapted_chiSqGen_affine :
    ¬ IsEntropyAdapted chiSqGen ![fun _ : ℝ ↦ 1, fun x : ℝ ↦ x] :=
  not_isEntropyAdapted_chiSqGen le_rfl isFreeMomentFamily_affine

end MainTheoremAndCorollaries

end Papers.arxiv_2610_21872
