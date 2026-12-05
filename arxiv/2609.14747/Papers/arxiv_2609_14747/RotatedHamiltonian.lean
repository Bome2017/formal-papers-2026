module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14747.Lagrangian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `\pi/4`-Rotated Coordinates and Rotated Hamiltonian

Formalizes the $\pi/4$ canonical coordinate rotation and rotated Hamiltonian $H_{\mathrm{LV}}''$
(Eqs. 33–36) in Section 5.3 of Dima Watkins and Gene Chen, *"A Canonical Lagrangian Formulation of
the Two-Dimensional Lotka-Volterra System"* (`arXiv:2609.14747v1`):
1. Canonical $\pi/4$-rotated logarithmic coordinates
   $p = (\ln x + \ln y)/\sqrt{2}$, $q = (\ln y - \ln x)/\sqrt{2}$ and their exponential inverse.
2. Preservation of the canonical Poisson bracket under the $\pi/4$ $\mathrm{SO}(2)$ phase-space
   rotation.
3. The rotated Hamiltonian $H_{\mathrm{LV}}''$, its identification with $C(x, y)$ and
   $H_{\mathrm{LV}}$, its canonical Poisson brackets and Hamilton's equations (Eqs. 35–36), and a
   counterexample documenting the extraneous minus sign printed in Eq. (36) of `arXiv:2609.14747v1`.

## Main declarations

- `Papers.«arxiv-2609.14747».rotatedCoord`, `Papers.«arxiv-2609.14747».invRotatedCoord`, and
  `Papers.«arxiv-2609.14747».rotPiOverFour`: $\pi/4$-rotated canonical coordinates.
- `Papers.«arxiv-2609.14747».canonicalPoissonBracket_rotPiOverFour`: canonical bracket invariance
  under $R_{\pi/4}$.
- `Papers.«arxiv-2609.14747».lvRotatedHamiltonian` and
  `Papers.«arxiv-2609.14747».IsLVRotatedHamiltonianSolution`: rotated Hamiltonian
  $H_{\mathrm{LV}}''$ and Hamilton's equations (Eqs. 34–36).
- `Papers.«arxiv-2609.14747».isLVSolution_iff_isLVRotatedHamiltonianSolution`: equivalence with the
  Lotka-Volterra system.
- `Papers.«arxiv-2609.14747».erratum_eq32_sign_counterexample`: counterexample documenting the
  extraneous leading minus sign in Eq. (36) of `arXiv:2609.14747v1`.

## Source correspondence

- `main.tex`, Section 5.3 (`Rotated-Coordinates Transformation`),
  Eqs. (33)–(36) (`\label{eq:hamiltonian-of-rotated-lv}`,
  `\label{eq:lv-prime-hamiltonian-q-dot}`, `\label{eq:lv-prime-hamiltonian-p-dot}`).
- Note on Eq. (36): In `main.tex` (`\label{eq:lv-prime-hamiltonian-p-dot}`, Eq. 36), the right-hand
  side of $-\dot{p} = \partial H_{\mathrm{LV}}''/\partial q$ carries an extraneous leading minus
  sign: differentiating Eq. (34) gives $+\frac{1}{\sqrt{2}}(-\delta e^{(p-q)/\sqrt{2}} +
  \beta e^{(p+q)/\sqrt{2}} + \gamma - \alpha)$. See `partialSnd_lvRotatedHamiltonian` and
  `erratum_eq32_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

/-! ### Canonical `\pi/4` Rotation and Rotated Hamiltonian (Eqs. 33–36) -/

/-- Symmetric `\pi/4`-rotated logarithmic coordinates
`p = (\ln x + \ln y)/\sqrt{2}`, `q = (\ln y - \ln x)/\sqrt{2}`. -/
@[expose] def rotatedCoord (x y : ℝ) : ℝ × ℝ :=
  ((Real.log x + Real.log y) / Real.sqrt 2, (Real.log y - Real.log x) / Real.sqrt 2)

@[simp]
theorem rotatedCoord_apply (x y : ℝ) :
    rotatedCoord x y =
      ((Real.log x + Real.log y) / Real.sqrt 2, (Real.log y - Real.log x) / Real.sqrt 2) :=
  rfl

/-- Inverse rotated coordinate map `(x, y) = (e^{(p - q)/\sqrt{2}}, e^{(p + q)/\sqrt{2}})`. -/
@[expose] def invRotatedCoord (p q : ℝ) : ℝ × ℝ :=
  (Real.exp ((p - q) / Real.sqrt 2), Real.exp ((p + q) / Real.sqrt 2))

@[simp]
theorem invRotatedCoord_apply (p q : ℝ) :
    invRotatedCoord p q =
      (Real.exp ((p - q) / Real.sqrt 2), Real.exp ((p + q) / Real.sqrt 2)) :=
  rfl

theorem rotatedCoord_invRotatedCoord (p q : ℝ) :
    rotatedCoord (Real.exp ((p - q) / Real.sqrt 2)) (Real.exp ((p + q) / Real.sqrt 2)) =
      (p, q) := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [rotatedCoord_apply, Real.log_exp]
  ext <;> dsimp only <;> field_simp <;> rw [h2sq] <;> ring

theorem invRotatedCoord_rotatedCoord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    invRotatedCoord ((Real.log x + Real.log y) / Real.sqrt 2)
      ((Real.log y - Real.log x) / Real.sqrt 2) = (x, y) := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [invRotatedCoord_apply]
  have h1 : ((Real.log x + Real.log y) / Real.sqrt 2 -
      (Real.log y - Real.log x) / Real.sqrt 2) / Real.sqrt 2 = Real.log x := by
    field_simp
    rw [h2sq]
    ring
  have h2' : ((Real.log x + Real.log y) / Real.sqrt 2 +
      (Real.log y - Real.log x) / Real.sqrt 2) / Real.sqrt 2 = Real.log y := by
    field_simp
    rw [h2sq]
    ring
  rw [h1, h2', Real.exp_log hx, Real.exp_log hy]

/-- Linear `\pi/4` rotation `(p_0, q_0) \mapsto ((p_0 + q_0)/\sqrt{2}, (q_0 - p_0)/\sqrt{2})`
on canonical coordinates, preserving the canonical Poisson bracket. -/
@[expose] def rotPiOverFour (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + z.2) / Real.sqrt 2, (z.2 - z.1) / Real.sqrt 2)

theorem rotPiOverFour_apply (p₀ q₀ : ℝ) :
    rotPiOverFour (p₀, q₀) = ((p₀ + q₀) / Real.sqrt 2, (q₀ - p₀) / Real.sqrt 2) :=
  rfl

theorem rotPiOverFour_logCoord (x y : ℝ) :
    rotPiOverFour (logCoord x y) = rotatedCoord x y :=
  rfl

/-- Pullback along the `\pi/4` rotation preserves the canonical Poisson bracket:
`\{F \circ R_{\pi/4}, G \circ R_{\pi/4}\}(z) = \{F, G\}(R_{\pi/4}(z))` for `C^1` functions. -/
theorem canonicalPoissonBracket_rotPiOverFour {F G : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (z : ℝ × ℝ) :
    canonicalPoissonBracket (fun w ↦ F (rotPiOverFour w)) (fun w ↦ G (rotPiOverFour w)) z =
      canonicalPoissonBracket F G (rotPiOverFour z) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1 : HasDerivAt (fun x : ℝ ↦ rotPiOverFour (x, z.2))
      (1 / Real.sqrt 2, -1 / Real.sqrt 2) z.1 := by
    have ha : HasDerivAt (fun x : ℝ ↦ (x + z.2) / Real.sqrt 2) (1 / Real.sqrt 2) z.1 := by
      simpa using ((hasDerivAt_id z.1).fun_add (hasDerivAt_const z.1 z.2)).div_const _
    have hb : HasDerivAt (fun x : ℝ ↦ (z.2 - x) / Real.sqrt 2) (-1 / Real.sqrt 2) z.1 := by
      simpa using ((hasDerivAt_const z.1 z.2).fun_sub (hasDerivAt_id z.1)).div_const _
    exact ha.prodMk hb
  have hc2 : HasDerivAt (fun y : ℝ ↦ rotPiOverFour (z.1, y))
      (1 / Real.sqrt 2, 1 / Real.sqrt 2) z.2 := by
    have ha : HasDerivAt (fun y : ℝ ↦ (z.1 + y) / Real.sqrt 2) (1 / Real.sqrt 2) z.2 := by
      simpa using ((hasDerivAt_const z.2 z.1).fun_add (hasDerivAt_id z.2)).div_const _
    have hb : HasDerivAt (fun y : ℝ ↦ (y - z.1) / Real.sqrt 2) (1 / Real.sqrt 2) z.2 := by
      simpa using ((hasDerivAt_id z.2).fun_sub (hasDerivAt_const z.2 z.1)).div_const _
    exact ha.prodMk hb
  have hF1 : HasDerivAt (fun x : ℝ ↦ F (rotPiOverFour (x, z.2)))
      (partialFst F (rotPiOverFour z) * (1 / Real.sqrt 2) +
        partialSnd F (rotPiOverFour z) * (-1 / Real.sqrt 2)) z.1 := by
    have hcomp := (hF.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
      (Set.mem_univ (rotPiOverFour z))).comp_hasDerivAt z.1 hc1
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hF2 : HasDerivAt (fun y : ℝ ↦ F (rotPiOverFour (z.1, y)))
      (partialFst F (rotPiOverFour z) * (1 / Real.sqrt 2) +
        partialSnd F (rotPiOverFour z) * (1 / Real.sqrt 2)) z.2 := by
    have hcomp := (hF.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
      (Set.mem_univ (rotPiOverFour z))).comp_hasDerivAt z.2 hc2
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hG1 : HasDerivAt (fun x : ℝ ↦ G (rotPiOverFour (x, z.2)))
      (partialFst G (rotPiOverFour z) * (1 / Real.sqrt 2) +
        partialSnd G (rotPiOverFour z) * (-1 / Real.sqrt 2)) z.1 := by
    have hcomp := (hG.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
      (Set.mem_univ (rotPiOverFour z))).comp_hasDerivAt z.1 hc1
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  have hG2 : HasDerivAt (fun y : ℝ ↦ G (rotPiOverFour (z.1, y)))
      (partialFst G (rotPiOverFour z) * (1 / Real.sqrt 2) +
        partialSnd G (rotPiOverFour z) * (1 / Real.sqrt 2)) z.2 := by
    have hcomp := (hG.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
      (Set.mem_univ (rotPiOverFour z))).comp_hasDerivAt z.2 hc2
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
  rw [canonicalPoissonBracket_def, canonicalPoissonBracket_def,
    partialFst_def, partialSnd_def, partialFst_def, partialSnd_def,
    hF1.deriv, hF2.deriv, hG1.deriv, hG2.deriv]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, h2]
  calc
    (partialFst F (rotPiOverFour z) * (1 / Real.sqrt 2) +
          partialSnd F (rotPiOverFour z) * (-1 / Real.sqrt 2)) *
        (partialFst G (rotPiOverFour z) * (1 / Real.sqrt 2) +
          partialSnd G (rotPiOverFour z) * (1 / Real.sqrt 2)) -
      (partialFst G (rotPiOverFour z) * (1 / Real.sqrt 2) +
          partialSnd G (rotPiOverFour z) * (-1 / Real.sqrt 2)) *
        (partialFst F (rotPiOverFour z) * (1 / Real.sqrt 2) +
          partialSnd F (rotPiOverFour z) * (1 / Real.sqrt 2))
      = 2 * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) *
          (partialFst F (rotPiOverFour z) * partialSnd G (rotPiOverFour z) -
            partialFst G (rotPiOverFour z) * partialSnd F (rotPiOverFour z)) := by ring
    _ = partialFst F (rotPiOverFour z) * partialSnd G (rotPiOverFour z) -
          partialFst G (rotPiOverFour z) * partialSnd F (rotPiOverFour z) := by
        rw [hsq]
        ring

/-- Rotated-coordinates Lotka-Volterra Hamiltonian
`H_{\mathrm{LV}}''(p, q) = \delta e^{(p - q)/\sqrt{2}} + \beta e^{(p + q)/\sqrt{2}} -
p(\gamma + \alpha)/\sqrt{2} + q(\gamma - \alpha)/\sqrt{2}`. -/
@[expose] def lvRotatedHamiltonian (α β γ δ p q : ℝ) : ℝ :=
  δ * Real.exp ((p - q) / Real.sqrt 2) + β * Real.exp ((p + q) / Real.sqrt 2) -
    p * ((γ + α) / Real.sqrt 2) + q * ((γ - α) / Real.sqrt 2)

theorem lvRotatedHamiltonian_def (α β γ δ p q : ℝ) :
    lvRotatedHamiltonian α β γ δ p q =
      δ * Real.exp ((p - q) / Real.sqrt 2) + β * Real.exp ((p + q) / Real.sqrt 2) -
        p * ((γ + α) / Real.sqrt 2) + q * ((γ - α) / Real.sqrt 2) :=
  rfl

/-- `H_{\mathrm{LV}}''` equals `H_{\mathrm{LV}}` precomposed with the inverse `\pi/4` rotation,
and recovers `C(x, y)` in rotated coordinates for `x, y > 0`. -/
theorem lvRotatedHamiltonian_eq_lvHamiltonian (α β γ δ p q : ℝ) :
    lvRotatedHamiltonian α β γ δ p q =
      lvHamiltonian α β γ δ ((p - q) / Real.sqrt 2) ((p + q) / Real.sqrt 2) := by
  rw [lvRotatedHamiltonian_def, lvHamiltonian_def]
  ring

theorem lvRotatedHamiltonian_rotatedCoord {α β γ δ x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    lvRotatedHamiltonian α β γ δ (rotatedCoord x y).1 (rotatedCoord x y).2 =
      lvInvariant α β γ δ x y := by
  rw [lvRotatedHamiltonian_eq_lvHamiltonian]
  have hinv := invRotatedCoord_rotatedCoord hx hy
  simp only [invRotatedCoord_apply, Prod.mk.injEq] at hinv
  have h1 : (((rotatedCoord x y).1 - (rotatedCoord x y).2) / Real.sqrt 2) = Real.log x :=
    Real.exp_injective (hinv.1.trans (Real.exp_log hx).symm)
  have h2 : (((rotatedCoord x y).1 + (rotatedCoord x y).2) / Real.sqrt 2) = Real.log y :=
    Real.exp_injective (hinv.2.trans (Real.exp_log hy).symm)
  rw [h1, h2, lvHamiltonian_logCoord hx hy]

/-- First Hamilton equation for `H_{\mathrm{LV}}''`:
`\partial H_{\mathrm{LV}}'' / \partial p =
\frac{1}{\sqrt{2}}(\delta e^{(p - q)/\sqrt{2}} + \beta e^{(p + q)/\sqrt{2}} - \gamma - \alpha)`. -/
theorem partialFst_lvRotatedHamiltonian (α β γ δ p q : ℝ) :
    partialFst (fun z : ℝ × ℝ ↦ lvRotatedHamiltonian α β γ δ z.1 z.2) (p, q) =
      1 / Real.sqrt 2 *
        (δ * Real.exp ((p - q) / Real.sqrt 2) +
          β * Real.exp ((p + q) / Real.sqrt 2) - γ - α) := by
  rw [partialFst_def]
  have ha : HasDerivAt (fun u : ℝ ↦ (u - q) / Real.sqrt 2) ((1 - 0) / Real.sqrt 2) p :=
    ((hasDerivAt_id p).fun_sub (hasDerivAt_const p q)).div_const _
  have hb : HasDerivAt (fun u : ℝ ↦ (u + q) / Real.sqrt 2) ((1 + 0) / Real.sqrt 2) p :=
    ((hasDerivAt_id p).fun_add (hasDerivAt_const p q)).div_const _
  have h1 : HasDerivAt
      (fun u : ℝ ↦ δ * Real.exp ((u - q) / Real.sqrt 2) +
        β * Real.exp ((u + q) / Real.sqrt 2) -
        u * ((γ + α) / Real.sqrt 2) + q * ((γ - α) / Real.sqrt 2))
      (δ * (Real.exp ((p - q) / Real.sqrt 2) * ((1 - 0) / Real.sqrt 2)) +
        β * (Real.exp ((p + q) / Real.sqrt 2) * ((1 + 0) / Real.sqrt 2)) -
        1 * ((γ + α) / Real.sqrt 2) + 0) p :=
    (((ha.exp.const_mul δ).fun_add (hb.exp.const_mul β)).fun_sub
      ((hasDerivAt_id p).mul_const ((γ + α) / Real.sqrt 2))).fun_add
      (hasDerivAt_const p (q * ((γ - α) / Real.sqrt 2)))
  change deriv
      (fun u : ℝ ↦ δ * Real.exp ((u - q) / Real.sqrt 2) +
        β * Real.exp ((u + q) / Real.sqrt 2) -
        u * ((γ + α) / Real.sqrt 2) + q * ((γ - α) / Real.sqrt 2)) p = _
  rw [h1.deriv]
  ring

/-- Second Hamilton equation for `H_{\mathrm{LV}}''` (repaired sign):
`\partial H_{\mathrm{LV}}'' / \partial q =
+\frac{1}{\sqrt{2}}(-\delta e^{(p - q)/\sqrt{2}} + \beta e^{(p + q)/\sqrt{2}} +
\gamma - \alpha)`. -/
theorem partialSnd_lvRotatedHamiltonian (α β γ δ p q : ℝ) :
    partialSnd (fun z : ℝ × ℝ ↦ lvRotatedHamiltonian α β γ δ z.1 z.2) (p, q) =
      1 / Real.sqrt 2 *
        (-δ * Real.exp ((p - q) / Real.sqrt 2) +
          β * Real.exp ((p + q) / Real.sqrt 2) + γ - α) := by
  rw [partialSnd_def]
  have ha : HasDerivAt (fun v : ℝ ↦ (p - v) / Real.sqrt 2) ((0 - 1) / Real.sqrt 2) q :=
    ((hasDerivAt_const q p).fun_sub (hasDerivAt_id q)).div_const _
  have hb : HasDerivAt (fun v : ℝ ↦ (p + v) / Real.sqrt 2) ((0 + 1) / Real.sqrt 2) q :=
    ((hasDerivAt_const q p).fun_add (hasDerivAt_id q)).div_const _
  have h1 : HasDerivAt
      (fun v : ℝ ↦ δ * Real.exp ((p - v) / Real.sqrt 2) +
        β * Real.exp ((p + v) / Real.sqrt 2) -
        p * ((γ + α) / Real.sqrt 2) + v * ((γ - α) / Real.sqrt 2))
      (δ * (Real.exp ((p - q) / Real.sqrt 2) * ((0 - 1) / Real.sqrt 2)) +
        β * (Real.exp ((p + q) / Real.sqrt 2) * ((0 + 1) / Real.sqrt 2)) - 0 +
        1 * ((γ - α) / Real.sqrt 2)) q :=
    (((ha.exp.const_mul δ).fun_add (hb.exp.const_mul β)).fun_sub
      (hasDerivAt_const q (p * ((γ + α) / Real.sqrt 2)))).fun_add
      ((hasDerivAt_id q).mul_const ((γ - α) / Real.sqrt 2))
  change deriv
      (fun v : ℝ ↦ δ * Real.exp ((p - v) / Real.sqrt 2) +
        β * Real.exp ((p + v) / Real.sqrt 2) -
        p * ((γ + α) / Real.sqrt 2) + v * ((γ - α) / Real.sqrt 2)) q = _
  rw [h1.deriv]
  ring

/-- Counterexample showing that the un-repaired right-hand side of Eq. (36) in `main.tex`
(with an extraneous leading minus sign) disagrees with `\partial H_{\mathrm{LV}}''/\partial q`. -/
theorem erratum_eq32_sign_counterexample :
    ∃ (α β γ δ p q : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      partialSnd (fun z : ℝ × ℝ ↦ lvRotatedHamiltonian α β γ δ z.1 z.2) (p, q) ≠
        -(1 / Real.sqrt 2) *
          (-δ * Real.exp ((p - q) / Real.sqrt 2) +
            β * Real.exp ((p + q) / Real.sqrt 2) + γ - α) := by
  refine ⟨1, 1, 2, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [partialSnd_lvRotatedHamiltonian]
  simp only [sub_self, add_zero, zero_div, Real.exp_zero]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  intro h
  have h' := congrArg (fun r ↦ Real.sqrt 2 * r) h
  field_simp at h'
  linarith

/-- Canonical Poisson bracket `\{q, H_{\mathrm{LV}}''\} = \partial H_{\mathrm{LV}}''/\partial p`. -/
theorem canonicalPoissonBracket_snd_lvRotatedHamiltonian (α β γ δ p q : ℝ) :
    canonicalPoissonBracket Prod.snd
        (fun z : ℝ × ℝ ↦ lvRotatedHamiltonian α β γ δ z.1 z.2) (p, q) =
      -(1 / Real.sqrt 2 *
        (δ * Real.exp ((p - q) / Real.sqrt 2) +
          β * Real.exp ((p + q) / Real.sqrt 2) - γ - α)) := by
  rw [canonicalPoissonBracket_def, partialFst_snd, partialSnd_snd,
    partialFst_lvRotatedHamiltonian α β γ δ p q]
  ring

/-- Canonical Poisson bracket `\{p, H_{\mathrm{LV}}''\} = \partial H_{\mathrm{LV}}''/\partial q`. -/
theorem canonicalPoissonBracket_fst_lvRotatedHamiltonian (α β γ δ p q : ℝ) :
    canonicalPoissonBracket Prod.fst
        (fun z : ℝ × ℝ ↦ lvRotatedHamiltonian α β γ δ z.1 z.2) (p, q) =
      1 / Real.sqrt 2 *
        (-δ * Real.exp ((p - q) / Real.sqrt 2) +
          β * Real.exp ((p + q) / Real.sqrt 2) + γ - α) := by
  rw [canonicalPoissonBracket_def, partialFst_fst, partialSnd_fst,
    partialSnd_lvRotatedHamiltonian α β γ δ p q]
  ring

/-- Predicate that `(p, q)` satisfies canonical Hamilton's equations for `H_{\mathrm{LV}}''` at `t`:
`\dot{q} = \partial H_{\mathrm{LV}}''/\partial p` and
`-\dot{p} = \partial H_{\mathrm{LV}}''/\partial q`. -/
@[expose] def IsLVRotatedHamiltonianSolution (α β γ δ : ℝ) (p q : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt q
      (1 / Real.sqrt 2 *
        (δ * Real.exp ((p t - q t) / Real.sqrt 2) +
          β * Real.exp ((p t + q t) / Real.sqrt 2) - γ - α)) t ∧
    HasDerivAt p
      (-(1 / Real.sqrt 2 *
        (-δ * Real.exp ((p t - q t) / Real.sqrt 2) +
          β * Real.exp ((p t + q t) / Real.sqrt 2) + γ - α))) t

theorem isLVRotatedHamiltonianSolution_iff (α β γ δ : ℝ) (p q : ℝ → ℝ) (t : ℝ) :
    IsLVRotatedHamiltonianSolution α β γ δ p q t ↔
      HasDerivAt q
          (1 / Real.sqrt 2 *
            (δ * Real.exp ((p t - q t) / Real.sqrt 2) +
              β * Real.exp ((p t + q t) / Real.sqrt 2) - γ - α)) t ∧
        HasDerivAt p
          (-(1 / Real.sqrt 2 *
            (-δ * Real.exp ((p t - q t) / Real.sqrt 2) +
              β * Real.exp ((p t + q t) / Real.sqrt 2) + γ - α))) t :=
  Iff.rfl

/-- Positive trajectories `(x, y)` solve the Lotka-Volterra system iff their rotated logarithmic
coordinates `p = (\ln x + \ln y)/\sqrt{2}`, `q = (\ln y - \ln x)/\sqrt{2}` satisfy Hamilton's
equations for `H_{\mathrm{LV}}''` (Eqs. 35–36 with repaired sign in Eq. 36). -/
theorem isLVSolution_iff_isLVRotatedHamiltonianSolution {α β γ δ : ℝ} {x y : ℝ → ℝ} {t : ℝ}
    (hx : 0 < x t) (hy : 0 < y t) (hcx : ContinuousAt x t) (hcy : ContinuousAt y t) :
    IsLVSolution α β γ δ x y t ↔
      IsLVRotatedHamiltonianSolution α β γ δ
        (fun s ↦ (Real.log (x s) + Real.log (y s)) / Real.sqrt 2)
        (fun s ↦ (Real.log (y s) - Real.log (x s)) / Real.sqrt 2) t := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff1 :
      (((Real.log (x t) + Real.log (y t)) / Real.sqrt 2 -
          (Real.log (y t) - Real.log (x t)) / Real.sqrt 2) / Real.sqrt 2) = Real.log (x t) := by
    field_simp; rw [h2sq]; ring
  have hsum1 :
      (((Real.log (x t) + Real.log (y t)) / Real.sqrt 2 +
          (Real.log (y t) - Real.log (x t)) / Real.sqrt 2) / Real.sqrt 2) = Real.log (y t) := by
    field_simp; rw [h2sq]; ring
  rw [isLVSolution_iff, isLVRotatedHamiltonianSolution_iff, hdiff1, hsum1,
    Real.exp_log hx, Real.exp_log hy]
  constructor
  · rintro ⟨hdx, hdy⟩
    have hlogx := hdx.log hx.ne'
    have hlogy := hdy.log hy.ne'
    refine ⟨?_, ?_⟩
    · convert (hlogy.fun_sub hlogx).div_const (Real.sqrt 2) using 1
      have hx0 : x t ≠ 0 := hx.ne'
      have hy0 : y t ≠ 0 := hy.ne'
      field_simp; ring
    · convert (hlogx.fun_add hlogy).div_const (Real.sqrt 2) using 1
      have hx0 : x t ≠ 0 := hx.ne'
      have hy0 : y t ≠ 0 := hy.ne'
      field_simp; ring
  · rintro ⟨hdq, hdp⟩
    have hlogx_d : HasDerivAt (fun s ↦ Real.log (x s))
        ((-(1 / Real.sqrt 2 * (-δ * x t + β * y t + γ - α)) -
          1 / Real.sqrt 2 * (δ * x t + β * y t - γ - α)) / Real.sqrt 2) t := by
      have hsub := (hdp.fun_sub hdq).div_const (Real.sqrt 2)
      have hfn : (fun s ↦ ((Real.log (x s) + Real.log (y s)) / Real.sqrt 2 -
          (Real.log (y s) - Real.log (x s)) / Real.sqrt 2) / Real.sqrt 2) =
          fun s ↦ Real.log (x s) := by
        ext s; field_simp; rw [h2sq]; ring
      simpa [hfn] using hsub
    have hlogy_d : HasDerivAt (fun s ↦ Real.log (y s))
        ((-(1 / Real.sqrt 2 * (-δ * x t + β * y t + γ - α)) +
          1 / Real.sqrt 2 * (δ * x t + β * y t - γ - α)) / Real.sqrt 2) t := by
      have hadd := (hdp.fun_add hdq).div_const (Real.sqrt 2)
      have hfn : (fun s ↦ ((Real.log (x s) + Real.log (y s)) / Real.sqrt 2 +
          (Real.log (y s) - Real.log (x s)) / Real.sqrt 2) / Real.sqrt 2) =
          fun s ↦ Real.log (y s) := by
        ext s; field_simp; rw [h2sq]; ring
      simpa [hfn] using hadd
    have hxeq : (fun s ↦ Real.exp (Real.log (x s))) =ᶠ[nhds t] x := by
      filter_upwards [hcx.eventually (Ioi_mem_nhds hx)] with s hs
      exact Real.exp_log hs
    have hyeq : (fun s ↦ Real.exp (Real.log (y s))) =ᶠ[nhds t] y := by
      filter_upwards [hcy.eventually (Ioi_mem_nhds hy)] with s hs
      exact Real.exp_log hs
    refine ⟨?_, ?_⟩
    · have hexp_x := hlogx_d.exp.congr_of_eventuallyEq hxeq.symm
      rw [Real.exp_log hx] at hexp_x
      convert hexp_x using 1
      field_simp; rw [h2sq]; ring
    · have hexp_y := hlogy_d.exp.congr_of_eventuallyEq hyeq.symm
      rw [Real.exp_log hy] at hexp_y
      convert hexp_y using 1
      field_simp; rw [h2sq]; ring

end

end Papers.arxiv_2609_14747
