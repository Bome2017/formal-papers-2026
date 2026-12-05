module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debomita Chakraborty, Saurabh Trivedi, "On
   Strong Bi-Lipschitz Triviality of Deformations", arXiv:2609.17034,
   https://arxiv.org/abs/2609.17034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17034.BiLipschitzTriviality
public import Papers.arxiv_2609_17034.NotStronglyTrivial
public import Papers.arxiv_2609_17034.Smoothness

/-!
# Main Counterexample Theorem (Converse Failure of Thom–Levine)

Combines Propositions 2.1, 2.2, and 2.3 of Debomita Chakraborty and Saurabh Trivedi, *On Strong
Bi-Lipschitz Triviality of Deformations* (`arXiv:2609.17034`) to establish the main result of the
paper: the converse of the Lipschitz Thom–Levine triviality criterion fails in general.
Specifically, for every $\varepsilon \in (0, 1)$, the smooth one-parameter deformation
$F_\varepsilon(x, y, t) = \rho(\kappa_\varepsilon(x, t)) + y^2$ of $f_0(x, y) = \rho(x) + y^2$
has an isolated critical point at $(0, 0)$ for every $t \in \mathbb{R}$, is bi-Lipschitz trivial,
yet is not strongly bi-Lipschitz trivial.

## Main declarations

- `Papers.arxiv_2609_17034.counterexampleDefm_main_properties`: parametric summary combining
  `C^∞`-smoothness, one-parameter deformation, isolated singularity at $(0, 0)$ for every slice,
  bi-Lipschitz triviality, and failure of strong bi-Lipschitz triviality for all
  $0 < \varepsilon < 1$.
- `Papers.arxiv_2609_17034.exists_biLipschitzTrivial_not_stronglyBiLipschitzTrivial`:
  existential main theorem instantiated at $\varepsilon = 1 / 2$.

## Source correspondence

- `StrongTriviality.tex:45-47`: `exists_biLipschitzTrivial_not_stronglyBiLipschitzTrivial`.
- `StrongTriviality.tex:75-76, 98, 100-102, 259-265, 433-435`:
  `counterexampleDefm_main_properties`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17034

/-- Combined summary of Propositions 2.1, 2.2, and 2.3: for every `0 < ε < 1`,
`counterexampleDefm ε` is a `C^∞`-smooth one-parameter deformation of `centralGerm` whose
time-`t` slices all have `(0, 0)` as their unique critical point, and which is bi-Lipschitz
trivial without being strongly bi-Lipschitz trivial. -/
theorem counterexampleDefm_main_properties {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (counterexampleDefm ε) ∧
    IsOneParamDeformation centralGerm (counterexampleDefm ε) ∧
    (∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (counterexampleSlice ε t) p = 0 ↔ p = 0) ∧
    IsBiLipschitzTrivial centralGerm (counterexampleDefm ε) ∧
    ¬ IsStronglyBiLipschitzTrivial (counterexampleDefm ε) :=
  ⟨counterexampleDefm_contDiff ε,
   counterexampleDefm_isOneParamDeformation ε,
   fun t p ↦ counterexampleSlice_isolated_critical_point hε0 hε1 t p,
   counterexampleDefm_isBiLipschitzTrivial hε0 hε1,
   counterexampleDefm_not_isStronglyBiLipschitzTrivial hε0 hε1⟩

/-- Main theorem of Chakraborty–Trivedi (`arXiv:2609.17034`): there exist a smooth function germ
`f : (ℝ^2, 0) → (ℝ, 0)` and a `C^∞` one-parameter deformation `F` of `f` such that every slice
`f_t` has an isolated critical point at `(0, 0)` and `F` is bi-Lipschitz trivial, yet `F` is not
strongly bi-Lipschitz trivial. -/
theorem exists_biLipschitzTrivial_not_stronglyBiLipschitzTrivial :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ),
      IsOneParamDeformation f F ∧
      (∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2), fderiv ℝ (fun q ↦ F (q, t)) p = 0 ↔ p = 0) ∧
      IsBiLipschitzTrivial f F ∧
      ¬ IsStronglyBiLipschitzTrivial F := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨_, hdefm, hisol, hbi, hnot⟩ := counterexampleDefm_main_properties h0 h1
  exact ⟨centralGerm, counterexampleDefm (1 / 2), hdefm, hisol, hbi, hnot⟩

end Papers.arxiv_2609_17034
