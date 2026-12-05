/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "The logistic-normal integral
   and the moments of the logistic-normal distribution", arXiv:2607.07889 (v2),
   https://arxiv.org/abs/2607.07889. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_07889.ModularTransform

/-!
# Holomorphic Uniqueness of the Mordell Integral

This module recalls Proposition A.1(3) of Appendix A (`paperR1.tex`,
line 1078) directly from `ModularForm.mordellIntegral_unique` in
`PaperLib.NumberTheory.ModularForms.MordellIntegral`: for $\tau \in \mathcal{H}$
($\mathrm{Im}(\tau) > 0$), $z \mapsto h(z; \tau)$ is the unique entire function satisfying both
quasi-periodicity equations (`\label{Mprop1}`, `\label{Mprop2}`).

## Main declarations

- `Papers.«arxiv-2607.07889».mordellIntegral_unique`: Appendix A, Proposition A.1(3) — for
  $\tau \in \mathcal{H}$, $z \mapsto h(z; \tau)$ (`ModularForm.mordellIntegral`) is the unique
  entire function satisfying both quasi-periodicity equations (`\label{Mprop1}`, `\label{Mprop2}`),
  recalled from `ModularForm.mordellIntegral_unique`.
- `Papers.«arxiv-2607.07889».mordellIntegral_unique_of_im_pos`: Specialization of
  `mordellIntegral_unique` for $\tau \in \mathbb{C}$ with $\mathrm{Im}(\tau) > 0$.

## Source correspondence

- `paperR1.tex`, Appendix A (Proposition A.1(3), line 1078;
  `\label{Mprop1}`, `\label{Mprop2}`, lines 1070–1078).
-/

public section

namespace Papers.arxiv_2607_07889

open Complex

/-! ### Appendix A, Proposition A.1(3): Holomorphic Uniqueness of the Mordell Integral -/

/-- Appendix A, Proposition A.1(3) (`paperR1.tex`, line 1078): for $\tau \in \mathcal{H}$,
$z \mapsto h(z; \tau)$ (`ModularForm.mordellIntegral`) is the unique entire function satisfying
the two quasi-periodicity equations (`\label{Mprop1}`, `\label{Mprop2}`). -/
theorem mordellIntegral_unique (τ : UpperHalfPlane) (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f)
    (hf_one : ∀ z : ℂ, f z + f (z + 1) =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
        Complex.exp (Real.pi * I / (τ : ℂ) * (z + 1 / 2) ^ 2))
    (hf_tau : ∀ z : ℂ,
      f z + Complex.exp (-2 * Real.pi * I * z - Real.pi * I * (τ : ℂ)) * f (z + (τ : ℂ)) =
        2 * Complex.exp (-Real.pi * I * z - Real.pi * I * (τ : ℂ) / 4)) :
    ∀ z : ℂ, f z = ModularForm.mordellIntegral z τ :=
  ModularForm.mordellIntegral_unique hf_diff hf_one hf_tau

/-- Appendix A, Proposition A.1(3) (`paperR1.tex`, line 1078) for $\tau \in \mathbb{C}$ with
$\mathrm{Im}(\tau) > 0$: $z \mapsto h(z; \tau)$ is the unique entire function satisfying the two
quasi-periodicity equations (`\label{Mprop1}`, `\label{Mprop2}`). -/
theorem mordellIntegral_unique_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f)
    (hf_one : ∀ z : ℂ, f z + f (z + 1) =
      (2 / (-I * τ) ^ (1 / 2 : ℂ)) * Complex.exp (Real.pi * I / τ * (z + 1 / 2) ^ 2))
    (hf_tau : ∀ z : ℂ,
      f z + Complex.exp (-2 * Real.pi * I * z - Real.pi * I * τ) * f (z + τ) =
        2 * Complex.exp (-Real.pi * I * z - Real.pi * I * τ / 4)) :
    ∀ z : ℂ, f z = ModularForm.mordellIntegral z ⟨τ, hτ⟩ :=
  mordellIntegral_unique ⟨τ, hτ⟩ f hf_diff hf_one hf_tau

end Papers.arxiv_2607_07889
