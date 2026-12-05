module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W{\l}odzimierz Fechner, "A note on two
   functional inequalities", arXiv:2611.11403 (v1), https://arxiv.org/abs/2611.11403. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2611_11403.Defs
public import Papers.arxiv_2611_11403.PlusCase
public import Papers.arxiv_2611_11403.MinusCase

/-!
# Main Characterization Theorem for Composite Functional Inequalities

This module combines the $(I_+)$ and $(I_-)$ analyses to obtain the unified claims and the main
characterization theorem of Fechner: a real function $f : \mathbb{R} \to \mathbb{R}$ solves at
least one of $(I_+)$ or $(I_-)$ if and only if $f = 0$ or $f(x) = x$ for all $x \in \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2611.11403».claim1`: unified evaluation at `0`, `1`, `-1` and nonvanishing off `0`.
- `Papers.«arxiv-2611.11403».claim2`: unified modulus bounds for `z > 0`.
- `Papers.«arxiv-2611.11403».claim3`: unified positivity rigidity `0 < f z → f z = z` for `z > 0`.
- `Papers.«arxiv-2611.11403».claim4`: unified dichotomy `f z = -z ∨ f z = z` for `z > 0`.
- `Papers.«arxiv-2611.11403».solvesIneq_iff`: full characterization of solutions to $(I_+)$ or
  $(I_-)$.

## Source correspondence

- `Claim 1` (`main_arxiv_2.tex:74-76`): `claim1`.
- `Claim 2` (`main_arxiv_2.tex:142-145`): `claim2`.
- `Claim 3` (`main_arxiv_2.tex:178-180`): `claim3`.
- `Claim 4` (`main_arxiv_2.tex:197-199`): `claim4`.
- `Theorem` (`main_arxiv_2.tex:61-70`, `\label{P,M}`): `solvesIneq_iff`.
- Compiled source version: `arXiv:2611.11403v1`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2611_11403

public section

/-- Any nonzero solution to $(I_+)$ or $(I_-)$ satisfies `f 0 = 0`, `f 1 = 1`, `f (-1) = -1`,
and `f t ≠ 0` for all `t ≠ 0`. -/
theorem claim1 {f : ℝ → ℝ} (hf : SolvesIneqPlus f ∨ SolvesIneqMinus f) (hf0 : f ≠ 0) :
    f 0 = 0 ∧ f 1 = 1 ∧ f (-1) = -1 ∧ ∀ t : ℝ, t ≠ 0 → f t ≠ 0 :=
  hf.elim (fun h ↦ claim1_plus h hf0) (fun h ↦ claim1_minus h hf0)

/-- Unified modulus bounds on `(0, ∞)` for a nonzero solution `f` under $(I_+)$ and $(I_-)$. -/
theorem claim2 {f : ℝ → ℝ} (hf0 : f ≠ 0) :
    (SolvesIneqPlus f → ∀ z : ℝ, 0 < z → |f z| ≤ z) ∧
      (SolvesIneqMinus f → ∀ z : ℝ, 0 < z → z ≤ |f z| ∧ 0 < f (f z ^ 2)) :=
  ⟨fun h ↦ claim2_plus h hf0, fun h ↦ claim2_minus h hf0⟩

/-- If `f` is a nonzero solution to $(I_+)$ or $(I_-)$, then `0 < f z` implies `f z = z` for all
`z > 0`. -/
theorem claim3 {f : ℝ → ℝ} (hf : SolvesIneqPlus f ∨ SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → 0 < f z → f z = z :=
  hf.elim (fun h ↦ claim3_plus h hf0) (fun h ↦ claim3_minus h hf0)

/-- If `f` is a nonzero solution to $(I_+)$ or $(I_-)$, then `f z = -z` or `f z = z` for all
`z > 0`. -/
theorem claim4 {f : ℝ → ℝ} (hf : SolvesIneqPlus f ∨ SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → f z = -z ∨ f z = z :=
  hf.elim (fun h ↦ claim4_plus h hf0) (fun h ↦ claim4_minus h hf0)

/-- A function `f : ℝ → ℝ` solves at least one of $(I_+)$ or $(I_-)$ if and only if `f = 0` or
`f x = x` for every `x : ℝ`. -/
theorem solvesIneq_iff (f : ℝ → ℝ) :
    (SolvesIneqPlus f ∨ SolvesIneqMinus f) ↔ f = 0 ∨ ∀ x : ℝ, f x = x := by
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · right
      exact hf.elim (fun h ↦ claim5 h hf0) (fun h ↦ claim6 h hf0)
  · rintro (rfl | hid)
    · exact Or.inl solvesIneqPlus_zero
    · have hfid : f = id := funext hid
      rw [hfid]
      exact Or.inl solvesIneqPlus_id

end

end Papers.arxiv_2611_11403
