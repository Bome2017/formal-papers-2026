module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar A. Abuloha, Marwan Aloqeili, Ahmad Y.
   Al-Dweik, F. M. Mahomed, "Linearization Problem for Third-Order ODEs with Four- and
   Five-Dimensional Lie Symmetry Algebras under Contact Transformations", arXiv:2605.06704 (v1),
   https://arxiv.org/abs/2605.06704v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06704.InvariantPullback

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Point Transformations and Vanishing of $I_4$ under Point Linearization

This module defines point transformations and point equivalence of third-order scalar ODEs on
`Jet1` / `Jet2` as specializations of contact transformations where $\varphi$ and $\psi$ are
independent of $p$, and proves that Cartan relative invariant $I_4 = J_{3_q}$ vanishes under any
point equivalence to the canonical linear forms $L_{5;1}$ and $L_{4;1}$.

## Main definitions

- `Papers.arxiv_2605_06704.IsPointTransOn`
- `Papers.arxiv_2605_06704.IsPointEquivOn`

## Main results

- `Papers.arxiv_2605_06704.IsPointEquivOn.isContactEquivOn`
- `Papers.arxiv_2605_06704.invI4_eq_zero_of_pointEquiv`
- `Papers.arxiv_2605_06704.invI4_eq_zero_of_pointEquiv_canonicalL51`
- `Papers.arxiv_2605_06704.invI4_eq_zero_of_pointEquiv_canonicalL41`
- `Papers.arxiv_2605_06704.not_pointEquivOn_canonicalL51_of_invI4_ne_zero`
- `Papers.arxiv_2605_06704.not_pointEquivOn_canonicalL41_of_invI4_ne_zero`
- `Papers.arxiv_2605_06704.pointEquiv_canonicalL51_nonempty`

## Source correspondence

- `arXiv:2605.06704`
  (`Equivalence_Linearizable_third-order_ODEs_Four_and_Five-dimensional_contact__V14.tex`):
  Section 4, Remark 4.4 (`[Dweik2019]` Theorem 2.1) and Remark 4.6 (`[Dweik2018_2]` Theorem 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_06704

open Filter Matrix Set Topology
open scoped ContDiff Topology

/-! ### 1. Point transformations and point equivalence -/

/-- A contact transformation `(φ, ψ, χ)` on an open set `U₁ ⊆ Jet1` is a point transformation if
both `φ` and `ψ` are independent of the first-derivative coordinate `p` (`jet1Partial 2`). -/
@[expose] def IsPointTransOn (U₁ : Set Jet1) (φ ψ χ lam : Jet1 → ℝ) : Prop :=
  IsContactTransOn U₁ φ ψ χ lam ∧
    ∀ w ∈ U₁, jet1Partial 2 φ w = 0 ∧ jet1Partial 2 ψ w = 0

/-- Point equivalence of two third-order ODEs $u''' = f(x, u, p, q)$ and
$\bar{u}''' = \bar{f}(\bar{x}, \bar{u}, \bar{p}, \bar{q})$ on an open set `U ⊆ Jet2` via a
point transformation `(φ, ψ, χ)` prolonged to `Jet2`. -/
@[expose] def IsPointEquivOn (U : Set Jet2) (f fbar : Jet2 → ℝ) (φ ψ χ : Jet1 → ℝ) : Prop :=
  ∃ (U₁ : Set Jet1) (lam : Jet1 → ℝ) (S : Jet2 → Matrix (Fin 4) (Fin 4) ℝ),
    IsPointTransOn U₁ φ ψ χ lam ∧
    (∀ z ∈ U, projJet1 z ∈ U₁) ∧
    (∀ z ∈ U, totalDeriv f (fun y ↦ φ (projJet1 y)) z ≠ 0) ∧
    IsCoframeEquivOn U f fbar
      (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
        (fun y ↦ χ (projJet1 y))) S

/-- Every point equivalence is in particular a contact equivalence. -/
theorem IsPointEquivOn.isContactEquivOn {U : Set Jet2} {f fbar : Jet2 → ℝ} {φ ψ χ : Jet1 → ℝ}
    (h : IsPointEquivOn U f fbar φ ψ χ) :
    IsContactEquivOn U f fbar φ ψ χ := by
  obtain ⟨U₁, lam, S, hpt, hproj, hdφ, hco⟩ := h
  exact ⟨U₁, lam, S, hpt.1, hproj, hdφ, hco⟩

/-! ### 2. Vanishing of $I_4$ under point equivalence -/

private theorem jet1Partial_eq_deriv (i : Fin 3) (h : Jet1 → ℝ) (w : Jet1) :
    jet1Partial i h w = deriv (fun t : ℝ ↦ h (Function.update w i (w i + t))) 0 := rfl

private theorem fin3_vec_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private theorem prolongContactMat_eq (f fbar : Jet2 → ℝ) (φ ψ χ lam : Jet1 → ℝ) (z : Jet2) :
    prolongContactMat f fbar φ ψ χ lam z =
      !![lam (projJet1 z), 0, 0, 0;
         partialU (fun y ↦ χ (projJet1 y)) z -
           (totalDeriv f (fun y ↦ χ (projJet1 y)) z /
             totalDeriv f (fun y ↦ φ (projJet1 y)) z) *
             partialU (fun y ↦ φ (projJet1 y)) z,
         partialP (fun y ↦ χ (projJet1 y)) z -
           (totalDeriv f (fun y ↦ χ (projJet1 y)) z /
             totalDeriv f (fun y ↦ φ (projJet1 y)) z) *
             partialP (fun y ↦ φ (projJet1 y)) z, 0, 0;
         partialU (fun y ↦ totalDeriv f (fun w ↦ χ (projJet1 w)) y /
             totalDeriv f (fun w ↦ φ (projJet1 w)) y) z -
           fbar (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
             (fun y ↦ χ (projJet1 y)) z) * partialU (fun y ↦ φ (projJet1 y)) z,
         partialP (fun y ↦ totalDeriv f (fun w ↦ χ (projJet1 w)) y /
             totalDeriv f (fun w ↦ φ (projJet1 w)) y) z -
           fbar (prolongContact f (fun y ↦ φ (projJet1 y)) (fun y ↦ ψ (projJet1 y))
             (fun y ↦ χ (projJet1 y)) z) * partialP (fun y ↦ φ (projJet1 y)) z,
         partialQ (fun y ↦ totalDeriv f (fun w ↦ χ (projJet1 w)) y /
             totalDeriv f (fun w ↦ φ (projJet1 w)) y) z, 0;
         partialU (fun y ↦ φ (projJet1 y)) z,
         partialP (fun y ↦ φ (projJet1 y)) z, 0,
         totalDeriv f (fun y ↦ φ (projJet1 y)) z] := rfl

private theorem jet2Partial_2_comp_projJet1 (h : Jet1 → ℝ) (z : Jet2) :
    jet2Partial 2 (fun y ↦ h (projJet1 y)) z = jet1Partial 2 h (projJet1 z) := by
  rw [jet2Partial_def, jet1Partial_eq_deriv]
  congr 1; funext t; congr 1; funext k; fin_cases k <;> rfl

/-- If $u''' = f$ is point-equivalent on `U` to an ODE $u''' = \bar{f}$ satisfying the Cartan
branch invariants $I_3 \neq 0$, $I_6 = I_8 = I_{10} = I_{11} = I_{12} = 0$, and $I_4(\bar{f}) = 0$,
then $I_4(f) = 0$ on `U`. -/
theorem invI4_eq_zero_of_pointEquiv {U : Set Jet2} {f fbar : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {φ ψ χ : Jet1 → ℝ}
    (heq : IsPointEquivOn U f fbar φ ψ χ)
    (hfbar :
      let Φ := prolongContact f (fun w ↦ φ (projJet1 w)) (fun w ↦ ψ (projJet1 w))
        (fun w ↦ χ (projJet1 w))
      ∀ y ∈ U, ContDiffAt ℝ ∞ fbar (Φ y) ∧ invI3 fbar (Φ y) ≠ 0 ∧
        (invI6 fbar =ᶠ[𝓝 (Φ y)] 0) ∧ (invI8 fbar =ᶠ[𝓝 (Φ y)] 0) ∧
        invI10 fbar (Φ y) = 0 ∧ invI11 fbar (Φ y) = 0 ∧ invI12 fbar (Φ y) = 0 ∧
        invI4 fbar (Φ y) = 0) :
    ∀ z ∈ U, invI4 f z = 0 := by
  have heq' := heq
  obtain ⟨_, _, _, hpt, hproj, _, hco⟩ := heq'
  obtain ⟨hU, hΦ_on, _⟩ := hco
  let φt : Jet2 → ℝ := fun w ↦ φ (projJet1 w)
  let ψt : Jet2 → ℝ := fun w ↦ ψ (projJet1 w)
  let χt : Jet2 → ℝ := fun w ↦ χ (projJet1 w)
  let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
  have hpb := coframeEquiv_target_pullback hf heq.isContactEquivOn
    (fun y hy ↦
      let h := hfbar y hy
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  intro z hz
  have hth4 := (hpb z hz).2.2.2.2.2.2.2 (Pi.single 2 1)
  have hrhs : baseTheta4 f z ![Pi.single 2 1] = invI4 f z := by
    have hv : (![Pi.single (2 : Fin 4) (1 : ℝ)] : Fin 1 → Jet2) =
        fun _ ↦ baseDualVec f z 1 := by
      funext i; fin_cases i; exact (baseDualVec_one f z).symm
    rw [hv, baseTheta4_def, omegaForm_apply, Fin.sum_univ_four,
      baseCoframe_baseDualVec, baseCoframe_baseDualVec,
      baseCoframe_baseDualVec, baseCoframe_baseDualVec]
    simp
  have hΦd : DifferentiableAt ℝ Φ z :=
    (hΦ_on.contDiffAt (hU.mem_nhds hz)).differentiableAt (by decide)
  have hcomp (k : Fin 4) : fderiv ℝ Φ z (Pi.single 2 1) k =
      fderiv ℝ (fun y ↦ Φ y k) z (Pi.single 2 1) := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).hasFDerivAt.comp
      z hΦd.hasFDerivAt
    change _ = fderiv ℝ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) ∘ Φ) z (Pi.single 2 1)
    rw [hp.fderiv]; rfl
  have h0d : DifferentiableAt ℝ φt z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt.comp z hΦd
  have h1d : DifferentiableAt ℝ ψt z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiableAt.comp z hΦd
  have hw0 : fderiv ℝ Φ z (Pi.single 2 1) 0 = 0 := by
    have hφ0 : (fun y ↦ Φ y 0) = φt := rfl
    rw [hcomp 0, hφ0, ← jet2Partial_eq_fderiv_pt h0d 2, jet2Partial_2_comp_projJet1]
    exact (hpt.2 (projJet1 z) (hproj z hz)).1
  have hw1 : fderiv ℝ Φ z (Pi.single 2 1) 1 = 0 := by
    have hψ1 : (fun y ↦ Φ y 1) = ψt := rfl
    rw [hcomp 1, hψ1, ← jet2Partial_eq_fderiv_pt h1d 2, jet2Partial_2_comp_projJet1]
    exact (hpt.2 (projJet1 z) (hproj z hz)).2
  have hlhs : baseTheta4 fbar (Φ z) ![fderiv ℝ Φ z (Pi.single 2 1)] = 0 := by
    have hv : (![fderiv ℝ Φ z (Pi.single 2 1)] : Fin 1 → Jet2) =
        fun _ ↦ fderiv ℝ Φ z (Pi.single 2 1) := by
      funext i; fin_cases i; rfl
    have hi4bar : invI4 fbar (Φ z) = 0 := (hfbar z hz).2.2.2.2.2.2.2
    rw [hv, baseTheta4_def, omegaForm_apply, Fin.sum_univ_four]
    simp [baseCoframe_apply_vec, hw0, hw1, hi4bar]
  rw [hlhs, hrhs] at hth4
  exact hth4.symm

private theorem contDiff_canonicalL51 (s : ℝ) : ContDiff ℝ ∞ (canonicalL51 s) := by
  have heq : canonicalL51 s = fun y ↦ s * y 2 + y 1 := by
    funext y; rw [canonicalL51_def, pCoord_def, uCoord_def]
  rw [heq]
  exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2)).add
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)

private theorem invI6_canonicalL41_all (a : ℝ → ℝ) (z : Jet2) :
    invI6 (canonicalL41 a) z = 0 := by
  have h1 : invI1 (canonicalL41 a) = 0 := funext (invI1_canonicalL41 a)
  have hj : invJ3 (canonicalL41 a) = fun y ↦ -a (xCoord y) := funext (invJ3_canonicalL41 a)
  have hpj : partialP (invJ3 (canonicalL41 a)) z = 0 := by
    rw [partialP_def, hj]
    exact jet2Partial_of_depends_x (by decide) (fun x ↦ -a x) z
  rw [invI6_def, invI4_canonicalL41, h1, partialQ_zero, hpj]
  simp

private theorem invI8_canonicalL41_all (a : ℝ → ℝ) (z : Jet2) :
    invI8 (canonicalL41 a) z = 0 := by
  have h4 : invI4 (canonicalL41 a) = 0 := funext (invI4_canonicalL41 a)
  simp [invI8_def, h4]

/-- Any smooth third-order ODE point-equivalent on `U` to the five-symmetry canonical form
$L_{5;1}$ satisfies $I_4 = 0$ on `U`. -/
theorem invI4_eq_zero_of_pointEquiv_canonicalL51 {U : Set Jet2} {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {s : ℝ} {φ ψ χ : Jet1 → ℝ}
    (heq : IsPointEquivOn U f (canonicalL51 s) φ ψ χ) :
    ∀ z ∈ U, invI4 f z = 0 := by
  refine invI4_eq_zero_of_pointEquiv hf heq (fun _ _ ↦ ?_)
  exact ⟨(contDiff_canonicalL51 s).contDiffAt, by simp,
    Eventually.of_forall (invI6_canonicalL51 s), Eventually.of_forall (invI8_canonicalL51 s),
    by simp, by simp, by simp, by simp⟩

/-- Any smooth third-order ODE point-equivalent on `U` to a four-symmetry canonical form
$L_{4;1}: \bar{u}''' = \bar{a}(\bar{x})^3 \bar{u}$ with locally smooth non-vanishing coefficient
$\bar{a}$ satisfies $I_4 = 0$ on `U`. -/
theorem invI4_eq_zero_of_pointEquiv_canonicalL41 {U : Set Jet2} {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {abar : ℝ → ℝ} {φ ψ χ : Jet1 → ℝ}
    (heq : IsPointEquivOn U f (canonicalL41 abar) φ ψ χ)
    (ha : ∀ z ∈ U, ContDiffAt ℝ ∞ abar (φ (projJet1 z)) ∧ abar (φ (projJet1 z)) ≠ 0) :
    ∀ z ∈ U, invI4 f z = 0 := by
  refine invI4_eq_zero_of_pointEquiv hf heq (fun y hy ↦ ?_)
  have ha_y : ContDiffAt ℝ ∞ abar (xCoord (prolongContact f (fun w ↦ φ (projJet1 w))
      (fun w ↦ ψ (projJet1 w)) (fun w ↦ χ (projJet1 w)) y)) := (ha y hy).1
  have hne_y : abar (xCoord (prolongContact f (fun w ↦ φ (projJet1 w))
      (fun w ↦ ψ (projJet1 w)) (fun w ↦ χ (projJet1 w)) y)) ≠ 0 := (ha y hy).2
  obtain ⟨hi3, _, _, hi10, hi11, hi12, _, _, _⟩ :=
    vanishing_invariants_canonicalL41_at ha_y hne_y
  exact ⟨contDiffAt_canonicalL41_of_contDiffAt ha_y, hi3,
    Eventually.of_forall (invI6_canonicalL41_all abar),
    Eventually.of_forall (invI8_canonicalL41_all abar),
    hi10, hi11, hi12, invI4_canonicalL41 abar _⟩

/-! ### 3. Obstruction to point linearization and non-vacuity witness -/

/-- If $I_4(f, z) \neq 0$ at some point $z \in U$, then $u''' = f$ cannot be point-equivalent on
`U` to `canonicalL51 s` for any transformation `(φ, ψ, χ)`. -/
theorem not_pointEquivOn_canonicalL51_of_invI4_ne_zero {U : Set Jet2} {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {z : Jet2} (hz : z ∈ U) (hi4 : invI4 f z ≠ 0)
    (s : ℝ) (φ ψ χ : Jet1 → ℝ) :
    ¬ IsPointEquivOn U f (canonicalL51 s) φ ψ χ :=
  fun heq ↦ hi4 (invI4_eq_zero_of_pointEquiv_canonicalL51 hf heq z hz)

/-- If $I_4(f, z) \neq 0$ at some point $z \in U$, then $u''' = f$ cannot be point-equivalent on
`U` to `canonicalL41 abar` for any locally smooth non-vanishing coefficient `abar` and
transformation `(φ, ψ, χ)`. -/
theorem not_pointEquivOn_canonicalL41_of_invI4_ne_zero {U : Set Jet2} {f : Jet2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {z : Jet2} (hz : z ∈ U) (hi4 : invI4 f z ≠ 0)
    {abar : ℝ → ℝ} {φ ψ χ : Jet1 → ℝ}
    (ha : ∀ y ∈ U, ContDiffAt ℝ ∞ abar (φ (projJet1 y)) ∧ abar (φ (projJet1 y)) ≠ 0) :
    ¬ IsPointEquivOn U f (canonicalL41 abar) φ ψ χ :=
  fun heq ↦ hi4 (invI4_eq_zero_of_pointEquiv_canonicalL41 hf heq ha z hz)

/-- Non-vacuity witness for `IsPointEquivOn`: the nontrivial point transformation
$(\bar{x}, \bar{u}, \bar{p}) = (x + 1, 2u, 2p)$ realizes a global point equivalence from
`canonicalL51 s` to itself on `Set.univ`. -/
theorem pointEquiv_canonicalL51_nonempty (s : ℝ) :
    IsPointEquivOn Set.univ (canonicalL51 s) (canonicalL51 s)
      (fun w ↦ w 0 + 1) (fun w ↦ 2 * w 1) (fun w ↦ 2 * w 2) := by
  let φ : Jet1 → ℝ := fun w ↦ w 0 + 1
  let ψ : Jet1 → ℝ := fun w ↦ 2 * w 1
  let χ : Jet1 → ℝ := fun w ↦ 2 * w 2
  let lam : Jet1 → ℝ := fun _ ↦ 2
  let f : Jet2 → ℝ := canonicalL51 s
  let φt : Jet2 → ℝ := fun y ↦ φ (projJet1 y)
  let ψt : Jet2 → ℝ := fun y ↦ ψ (projJet1 y)
  let χt : Jet2 → ℝ := fun y ↦ χ (projJet1 y)
  let Φ : Jet2 → Jet2 := prolongContact f φt ψt χt
  let S : Jet2 → Matrix (Fin 4) (Fin 4) ℝ := prolongContactMat f f φ ψ χ lam
  have hj_φ0 : ∀ w : Jet1, jet1Partial 0 φ w = 1 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ φ (Function.update w 0 (w 0 + t))) = fun t ↦ w 0 + 1 + t := by
      funext t; dsimp only [φ]; rw [Function.update_self]; ring
    rw [jet1Partial_eq_deriv, hfn]
    exact ((hasDerivAt_id (0 : ℝ)).const_add (w 0 + 1)).deriv
  have hj_φ1 : ∀ w : Jet1, jet1Partial 1 φ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ φ (Function.update w 1 (w 1 + t))) = fun _ ↦ w 0 + 1 := by
      funext t; simp [φ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_φ2 : ∀ w : Jet1, jet1Partial 2 φ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ φ (Function.update w 2 (w 2 + t))) = fun _ ↦ w 0 + 1 := by
      funext t; simp [φ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_ψ0 : ∀ w : Jet1, jet1Partial 0 ψ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ ψ (Function.update w 0 (w 0 + t))) = fun _ ↦ 2 * w 1 := by
      funext t; simp [ψ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_ψ1 : ∀ w : Jet1, jet1Partial 1 ψ w = 2 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ ψ (Function.update w 1 (w 1 + t))) = fun t ↦ 2 * w 1 + 2 * t := by
      funext t; dsimp only [ψ]; rw [Function.update_self]; ring
    rw [jet1Partial_eq_deriv, hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * w 1)).congr_deriv
      (mul_one 2)).deriv
  have hj_ψ2 : ∀ w : Jet1, jet1Partial 2 ψ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ ψ (Function.update w 2 (w 2 + t))) = fun _ ↦ 2 * w 1 := by
      funext t; simp [ψ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_χ0 : ∀ w : Jet1, jet1Partial 0 χ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ χ (Function.update w 0 (w 0 + t))) = fun _ ↦ 2 * w 2 := by
      funext t; simp [χ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_χ1 : ∀ w : Jet1, jet1Partial 1 χ w = 0 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ χ (Function.update w 1 (w 1 + t))) = fun _ ↦ 2 * w 2 := by
      funext t; simp [χ]
    rw [jet1Partial_eq_deriv, hfn]; simp
  have hj_χ2 : ∀ w : Jet1, jet1Partial 2 χ w = 2 := fun w ↦ by
    have hfn : (fun t : ℝ ↦ χ (Function.update w 2 (w 2 + t))) = fun t ↦ 2 * w 2 + 2 * t := by
      funext t; dsimp only [χ]; rw [Function.update_self]; ring
    rw [jet1Partial_eq_deriv, hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * w 2)).congr_deriv
      (mul_one 2)).deriv
  have hct : IsContactTransOn Set.univ φ ψ χ lam :=
    { open_domain := isOpen_univ
      smooth_φ := ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).add contDiff_const).contDiffOn
      smooth_ψ := (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)).contDiffOn
      smooth_χ := (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)).contDiffOn
      smooth_lam := contDiffOn_const
      lam_ne_zero := fun _ _ ↦ two_ne_zero
      contact_dx := fun w _ ↦ by simp only [hj_φ0, hj_ψ0, χ, lam]; ring
      contact_du := fun w _ ↦ by simp only [hj_φ1, hj_ψ1, χ, lam]; ring
      contact_dp := fun w _ ↦ by simp only [hj_φ2, hj_ψ2, χ]; ring
      det_ne_zero := fun w _ ↦ by
        let J : Matrix (Fin 3) (Fin 3) ℝ :=
          Matrix.of fun i j : Fin 3 ↦ jet1Partial j (![φ, ψ, χ] i) w
        have hJ : J = !![1, 0, 0; 0, 2, 0; 0, 0, 2] := by
          ext i j
          dsimp only [J]
          fin_cases i
          · change jet1Partial j φ w = _; fin_cases j
            · exact hj_φ0 w
            · exact hj_φ1 w
            · exact hj_φ2 w
          · change jet1Partial j ψ w = _; fin_cases j
            · exact hj_ψ0 w
            · exact hj_ψ1 w
            · exact hj_ψ2 w
          · change jet1Partial j χ w = _; fin_cases j
            · exact hj_χ0 w
            · exact hj_χ1 w
            · exact hj_χ2 w
        change J.det ≠ 0
        rw [hJ, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fin3_vec_two]
        norm_num }
  have hpt : IsPointTransOn Set.univ φ ψ χ lam :=
    ⟨hct, fun w _ ↦ ⟨hj_φ2 w, hj_ψ2 w⟩⟩
  have hφt_eq : φt = fun y ↦ y 0 + 1 := rfl
  have hψt_eq : ψt = fun y ↦ 2 * y 1 := rfl
  have hχt_eq : χt = fun y ↦ 2 * y 2 := rfl
  have hp_φt : ∀ (i : Fin 4) (y : Jet2), jet2Partial i φt y = if i = 0 then 1 else 0 := by
    intro i y
    have h0d : DifferentiableAt ℝ (fun w : Jet2 ↦ w 0) y :=
      (differentiable_apply (0 : Fin 4)).differentiableAt
    have h1d : DifferentiableAt ℝ (fun _ : Jet2 ↦ (1 : ℝ)) y := differentiableAt_const 1
    rw [hφt_eq, jet2Partial_add (diffAt_partial h0d i) (diffAt_partial h1d i),
      jet2Partial_const, add_zero]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  have hp_ψt : ∀ (i : Fin 4) (y : Jet2), jet2Partial i ψt y = if i = 1 then 2 else 0 := by
    intro i y
    rw [hψt_eq, jet2Partial_const_mul]
    by_cases hi : i = 1
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  have hp_χt : ∀ (i : Fin 4) (y : Jet2), jet2Partial i χt y = if i = 2 then 2 else 0 := by
    intro i y
    rw [hχt_eq, jet2Partial_const_mul]
    by_cases hi : i = 2
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  have hp_φt' : ∀ (i : Fin 4) (y : Jet2),
      jet2Partial i (fun w ↦ φ (projJet1 w)) y = if i = 0 then 1 else 0 := hp_φt
  have hp_χt' : ∀ (i : Fin 4) (y : Jet2),
      jet2Partial i (fun w ↦ χ (projJet1 w)) y = if i = 2 then 2 else 0 := hp_χt
  have htd_φt : ∀ y : Jet2, totalDeriv f φt y = 1 := fun y ↦ by
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hp_φt 0, hp_φt 1, hp_φt 2, hp_φt 3]
    simp
  have htd_χt : ∀ y : Jet2, totalDeriv f χt y = 2 * y 3 := fun y ↦ by
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hp_χt 0, hp_χt 1, hp_χt 2, hp_χt 3, qCoord_def]
    simp [mul_comm]
  let η : Jet2 → ℝ := fun y ↦ totalDeriv f χt y / totalDeriv f φt y
  have hη_eq : η = fun y ↦ 2 * y 3 := by
    funext y; dsimp only [η]; rw [htd_χt, htd_φt, div_one]
  have hp_η : ∀ (i : Fin 4) (y : Jet2), jet2Partial i η y = if i = 3 then 2 else 0 := by
    intro i y
    rw [hη_eq, jet2Partial_const_mul]
    by_cases hi : i = 3
    · subst hi; simp
    · simp [hi, jet2Partial_coord_of_ne (Ne.symm hi)]
  have htd_η : ∀ y : Jet2, totalDeriv f η y = 2 * f y := fun y ↦ by
    rw [totalDeriv_def, partialX_def, partialU_def, partialP_def, partialQ_def,
      hp_η 0, hp_η 1, hp_η 2, hp_η 3]
    simp [mul_comm]
  have hΦ_eq : Φ = fun y ↦ ![y 0 + 1, 2 * y 1, 2 * y 2, 2 * y 3] := by
    funext y; ext i
    change prolongContact f φt ψt χt y i = _
    rw [prolongContact_def]
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact congrFun hη_eq y
  have hfbar_eq : ∀ y : Jet2, f (Φ y) = totalDeriv f η y / totalDeriv f φt y := fun y ↦ by
    have hp_val : pCoord ![y 0 + 1, 2 * y 1, 2 * y 2, 2 * y 3] = 2 * y 2 := rfl
    have hu_val : uCoord ![y 0 + 1, 2 * y 1, 2 * y 2, 2 * y 3] = 2 * y 1 := rfl
    rw [hΦ_eq, htd_η, htd_φt, div_one]
    simp only [f, canonicalL51_def, hp_val, hu_val, pCoord_def, uCoord_def]
    ring
  have hf_cd : ContDiff ℝ ∞ f := contDiff_canonicalL51 s
  have hΦ_cd : ContDiffOn ℝ ∞ Φ Set.univ := by
    rw [hΦ_eq, contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).add contDiff_const).contDiffOn
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)).contDiffOn
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2)).contDiffOn
    · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3)).contDiffOn
  have htd_χ_fn : (fun w ↦ totalDeriv f (fun t ↦ χ (projJet1 t)) w) = fun w ↦ 2 * w 3 :=
    funext htd_χt
  have htd_φ_fn : (fun w ↦ totalDeriv f (fun t ↦ φ (projJet1 t)) w) = fun _ ↦ 1 :=
    funext htd_φt
  have hp_2j : ∀ (i : Fin 4) (y : Jet2), jet2Partial i (fun w : Jet2 ↦ 2 * w 3) y =
      if i = 3 then 2 else 0 := fun i y ↦ by
    rw [← hη_eq]; exact hp_η i y
  have hS_const : ∀ y : Jet2, S y = !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1] := by
    intro y
    dsimp only [S]
    rw [prolongContactMat_eq]
    simp only [htd_χ_fn, htd_φ_fn, div_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lam, partialU_def, partialP_def, partialQ_def, hp_φt', hp_χt', hp_2j]
  have hΦ_diff : ∀ z : Jet2, ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y i) z := by
    intro z i
    rw [hΦ_eq]
    fin_cases i
    · exact (differentiable_apply 0).differentiableAt.add (differentiableAt_const _)
    · exact (differentiableAt_const _).mul (differentiable_apply 1).differentiableAt
    · exact (differentiableAt_const _).mul (differentiable_apply 2).differentiableAt
    · exact (differentiableAt_const _).mul (differentiable_apply 3).differentiableAt
  have hdet_Φ : ∀ z : Jet2,
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (fderiv ℝ Φ z).toLinearMap).det ≠ 0 := by
    intro z
    let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (fderiv ℝ Φ z).toLinearMap
    have hM_eq : M = !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := by
      ext i j
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
        Pi.basisFun_repr, fderiv_pi (hΦ_diff z), ContinuousLinearMap.pi_apply,
        ← jet2Partial_eq_fderiv_pt (hΦ_diff z i) j]
      fin_cases i
      · change jet2Partial j φt z = _; rw [hp_φt]; fin_cases j <;> simp
      · change jet2Partial j ψt z = _; rw [hp_ψt]; fin_cases j <;> simp
      · change jet2Partial j χt z = _; rw [hp_χt]; fin_cases j <;> simp
      · change jet2Partial j η z = _; rw [hp_η]; fin_cases j <;> simp
    change M.det ≠ 0
    have h0 : !![(1 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] 0 0 = 1 := rfl
    have h1 : !![(1 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] 1 0 = 0 := rfl
    have h2 : !![(1 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] 2 0 = 0 := rfl
    have h3 : !![(1 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] 3 0 = 0 := rfl
    have hsub : (!![(1 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2].submatrix
        (0 : Fin 4).succAbove (0 : Fin 4).succAbove) = !![2, 0, 0; 0, 2, 0; 0, 0, 2] := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    have hsub_det : (!![(2 : ℝ), 0, 0; 0, 2, 0; 0, 0, 2]).det = 8 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fin3_vec_two]
      norm_num
    rw [hM_eq, Matrix.det_succ_column _ 0, Fin.sum_univ_four]
    simp only [h0, h1, h2, h3, hsub, hsub_det, mul_zero, zero_mul, add_zero]
    norm_num
  refine ⟨Set.univ, lam, S, hpt, fun _ _ ↦ mem_univ _,
    fun y _ ↦ by rw [htd_φt]; exact one_ne_zero, isOpen_univ, hΦ_cd, ?_, ?_, fun z _ ↦ hdet_Φ z,
    ?_⟩
  · intro y _ i j
    have hfn : (fun w ↦ S w i j) =
        fun _ ↦ (!![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 1] :
          Matrix (Fin 4) (Fin 4) ℝ) i j := by
      funext w; rw [hS_const w]
    rw [hfn]; exact contDiffAt_const
  · intro z _
    exact (prolongContact_pullback_baseCoframe hct hf_cd f (mem_univ z)
      (by rw [htd_φt]; exact one_ne_zero) (hfbar_eq z)).2.2.2.1
  · intro z _ i v
    exact (prolongContact_pullback_baseCoframe hct hf_cd f (mem_univ z)
      (by rw [htd_φt]; exact one_ne_zero) (hfbar_eq z)).2.2.2.2 i v

end Papers.arxiv_2605_06704
