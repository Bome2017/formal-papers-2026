module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Mixed-Regularity Slice Calculus for Rescaled Recursive Curves

This module develops a mixed-regularity calculus predicate `SliceSmooth R S f P J` (jointly $C^R$
in $((t_0, h), y) \in P \times J$ with $S$ iterated $y$-derivatives within $J$ each jointly $C^R$ on
$P \times J$) used to prove uniform $C^{n+1}$ coordinate stability of recursive $\mathrm{GIDER}_n$
curves in Section 5 (`\label{lemma:local_stability}`) of Shingyu Leung, *"Geodesic Interpolation on
the Grassmann Manifold: GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».SliceSmooth`: mixed joint/$y$-slice regularity predicate on
  $P \times J$.
* `Papers.«arxiv-2606.16463».sliceSmooth_hadamard_shift_sub`: Hadamard difference factorization
  $f((t_0 + u_1, u_1), y - u_1) - f((t_0, u_1), y) = u_1 \cdot \Delta((t_0, u_1), y)$ preserving
  mixed slice smoothness without dividing by $u_1$.
* `Papers.«arxiv-2606.16463».sliceSmooth_shift`: affine shift invariance
  $((t_0, u_1), y) \mapsto f((t_0 + u_1, u_1), y - u_1)$.
* `Papers.«arxiv-2606.16463».sliceSmooth_comp_contDiffOn`: composition with $C^\infty$ maps on open
  codomain neighborhoods.
* `Papers.«arxiv-2606.16463».sliceSmooth_slice_contDiffOn`,
  `Papers.«arxiv-2606.16463».sliceSmooth_iteratedDerivWithin`: extraction of uniform $C^S$
  regularity and continuous $S$-th slice derivatives on fixed slices.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 5 (`\label{sec:accuracy}`), Lemma 5.2 (`\label{lemma:local_stability}`).
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology unitInterval

noncomputable section

namespace Papers.arxiv_2606_16463

/-- Mixed partial regularity on a product domain `P ×ˢ J`: `f : (ℝ × ℝ) × ℝ → F` is jointly
`C^R` on `P ×ˢ J` and admits `S` iterated `y`-derivatives within `J`, each jointly `C^R` on
`P ×ˢ J`. -/
def SliceSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℕ) : ℕ → ((ℝ × ℝ) × ℝ → F) → Set (ℝ × ℝ) → Set ℝ → Prop
  | 0, f, P, J => ContDiffOn ℝ R f (P ×ˢ J)
  | S + 1, f, P, J =>
      ContDiffOn ℝ R f (P ×ˢ J) ∧
      ∃ fy : (ℝ × ℝ) × ℝ → F,
        SliceSmooth R S fy P J ∧
        ∀ x ∈ P, ∀ y ∈ J, HasDerivWithinAt (fun y' ↦ f (x, y')) (fy (x, y)) J y

/-- Characterization of `SliceSmooth R 0` as joint $C^R$ regularity on `P ×ˢ J`. -/
@[simp]
theorem sliceSmooth_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ} :
    SliceSmooth R 0 f P J ↔ ContDiffOn ℝ R f (P ×ˢ J) := by
  rfl

/-- Characterization of `SliceSmooth R (S + 1)` as joint $C^R$ regularity together with a
`SliceSmooth R S` slice derivative. -/
theorem sliceSmooth_succ_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ} :
    SliceSmooth R (S + 1) f P J ↔
      ContDiffOn ℝ R f (P ×ˢ J) ∧
      ∃ fy : (ℝ × ℝ) × ℝ → F,
        SliceSmooth R S fy P J ∧
        ∀ x ∈ P, ∀ y ∈ J, HasDerivWithinAt (fun y' ↦ f (x, y')) (fy (x, y)) J y := by
  rfl

/-- Joint `C^R` regularity on `P ×ˢ J` extracted from `SliceSmooth R S`. -/
theorem sliceSmooth_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) : ContDiffOn ℝ R f (P ×ˢ J) := by
  cases S with
  | zero => exact hf
  | succ _ => exact hf.1

/-- Monotonicity of `SliceSmooth` in regularity orders `R' ≤ R`, `S' ≤ S` and domains
`P' ⊆ P`, `J' ⊆ J`. -/
theorem sliceSmooth_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R R' S S' : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P P' : Set (ℝ × ℝ)} {J J' : Set ℝ}
    (hf : SliceSmooth R S f P J) (hR : R' ≤ R) (hS : S' ≤ S) (hP : P' ⊆ P) (hJ : J' ⊆ J) :
    SliceSmooth R' S' f P' J' := by
  induction S' generalizing R S f with
  | zero =>
      exact (sliceSmooth_contDiffOn hf).of_le (by exact_mod_cast hR) |>.mono (Set.prod_mono hP hJ)
  | succ S' ih =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hS
      rw [add_comm] at hk
      subst hk
      obtain ⟨hc, fy, hfy, hderiv⟩ := hf
      refine ⟨(hc.of_le (by exact_mod_cast hR)).mono (Set.prod_mono hP hJ), fy,
        ih hfy hR (Nat.le_add_left S' k), fun x hx y hy ↦ (hderiv x (hP hx) y (hJ hy)).mono hJ⟩

/-- Pointwise congruence on `P ×ˢ J` for `SliceSmooth`. -/
theorem sliceSmooth_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f g : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) (heq : ∀ z ∈ P ×ˢ J, g z = f z) :
    SliceSmooth R S g P J := by
  induction S generalizing f g with
  | zero => exact hf.congr heq
  | succ S _ =>
      obtain ⟨hc, fy, hfy, hderiv⟩ := hf
      refine ⟨hc.congr heq, fy, hfy, fun x hx y hy ↦ ?_⟩
      exact (hderiv x hx y hy).congr (fun y' hy' ↦ heq (x, y') ⟨hx, hy'⟩) (heq (x, y) ⟨hx, hy⟩)

/-- Zero constant function has arbitrary `SliceSmooth R S`. -/
theorem sliceSmooth_zero_fn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R S : ℕ) (P : Set (ℝ × ℝ)) (J : Set ℝ) :
    SliceSmooth R S (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : F)) P J := by
  induction S with
  | zero => exact contDiffOn_const
  | succ S ih =>
      exact ⟨contDiffOn_const, fun _ ↦ 0, ih, fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _⟩

/-- Difference of two `SliceSmooth R S` maps. -/
theorem sliceSmooth_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f g : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) (hg : SliceSmooth R S g P J) :
    SliceSmooth R S (fun z ↦ f z - g z) P J := by
  induction S generalizing f g with
  | zero => exact hf.sub hg
  | succ S ih =>
      obtain ⟨hfc, fy, hfy, hfd⟩ := hf
      obtain ⟨hgc, gy, hgy, hgd⟩ := hg
      refine ⟨hfc.sub hgc, fun z ↦ fy z - gy z, ih hfy hgy, fun x hx y hy ↦ ?_⟩
      exact (hfd x hx y hy).sub (hgd x hx y hy)

/-- Sum of two `SliceSmooth R S` maps. -/
theorem sliceSmooth_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f g : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) (hg : SliceSmooth R S g P J) :
    SliceSmooth R S (fun z ↦ f z + g z) P J := by
  have hneg : SliceSmooth R S (fun z ↦ -g z) P J :=
    sliceSmooth_congr (sliceSmooth_sub (sliceSmooth_zero_fn R S P J) hg) fun z _ ↦ by simp
  exact sliceSmooth_congr (sliceSmooth_sub hf hneg) fun z _ ↦ by simp [sub_neg_eq_add]

/-- Product pairing of two `SliceSmooth R S` maps. -/
theorem sliceSmooth_prodMk {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {R S : ℕ} {f₁ : (ℝ × ℝ) × ℝ → F₁} {f₂ : (ℝ × ℝ) × ℝ → F₂}
    {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf₁ : SliceSmooth R S f₁ P J) (hf₂ : SliceSmooth R S f₂ P J) :
    SliceSmooth R S (fun z ↦ (f₁ z, f₂ z)) P J := by
  induction S generalizing f₁ f₂ with
  | zero => exact hf₁.prodMk hf₂
  | succ S ih =>
      obtain ⟨h1c, fy₁, hfy₁, h1d⟩ := hf₁
      obtain ⟨h2c, fy₂, hfy₂, h2d⟩ := hf₂
      refine ⟨h1c.prodMk h2c, fun z ↦ (fy₁ z, fy₂ z), ih hfy₁ hfy₂, fun x hx y hy ↦ ?_⟩
      exact (h1d x hx y hy).prodMk (h2d x hx y hy)

/-- Scalar multiplication by the slice coordinate `y = z.2` preserves `SliceSmooth R S`. -/
theorem sliceSmooth_smul_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) :
    SliceSmooth R S (fun z ↦ z.2 • f z) P J := by
  induction S generalizing f with
  | zero => exact contDiffOn_snd.smul hf
  | succ S ih =>
      have ⟨hfc, fy, hfy, hfd⟩ := hf
      refine ⟨contDiffOn_snd.smul hfc, fun z ↦ f z + z.2 • fy z, ?_, fun x hx y hy ↦ ?_⟩
      · have hfS := sliceSmooth_mono hf le_rfl (Nat.le_succ S) le_rfl le_rfl
        exact sliceSmooth_add hfS (ih hfy)
      · have hy' : HasDerivWithinAt (fun y' : ℝ ↦ y') 1 J y := hasDerivWithinAt_id y J
        change HasDerivWithinAt ((fun y' : ℝ ↦ y') • fun y' ↦ f (x, y'))
          (f (x, y) + y • fy (x, y)) J y
        simpa only [one_smul, add_comm] using hy'.smul (hfd x hx y hy)

/-- Scalar multiplication by a constant preserves `SliceSmooth R S`. -/
theorem sliceSmooth_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} (c : ℝ) {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) :
    SliceSmooth R S (fun z ↦ c • f z) P J := by
  induction S generalizing f with
  | zero => exact contDiffOn_const.smul hf
  | succ S ih =>
      obtain ⟨hfc, fy, hfy, hfd⟩ := hf
      exact ⟨contDiffOn_const.smul hfc, fun z ↦ c • fy z, ih hfy,
        fun x hx y hy ↦ (hfd x hx y hy).const_smul c⟩

/-- Post-composition with a $C^\infty$ map on an open target neighborhood preserves
`SliceSmooth R S`. -/
theorem sliceSmooth_comp_contDiffOn {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R S : ℕ} {H : F → G} {V : Set F} (hV : IsOpen V) (hH : ContDiffOn ℝ ∞ H V)
    {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) (hmap : Set.MapsTo f (P ×ˢ J) V) :
    SliceSmooth R S (fun z ↦ H (f z)) P J := by
  have hRle : (R : WithTop ℕ∞) ≤ ∞ := by simp
  induction S generalizing F H f with
  | zero =>
      exact (hH.of_le hRle).comp hf hmap
  | succ S ih =>
      have ⟨hfc, fy, hfy, hfd⟩ := hf
      have hfS : SliceSmooth R S f P J := sliceSmooth_mono hf le_rfl (Nat.le_succ S) le_rfl le_rfl
      let H₁ : F × F → G := fun p ↦ fderiv ℝ H p.1 p.2
      have hH₁ : ContDiffOn ℝ ∞ H₁ (V ×ˢ Set.univ) :=
        ((hH.fderiv_of_isOpen hV (by simp)).comp contDiffOn_fst
          fun (p : F × F) (hp : p ∈ V ×ˢ Set.univ) ↦ hp.1).clm_apply contDiffOn_snd
      have hpair : SliceSmooth R S (fun z ↦ (f z, fy z)) P J := sliceSmooth_prodMk hfS hfy
      have hmap₁ : Set.MapsTo (fun z ↦ (f z, fy z)) (P ×ˢ J) (V ×ˢ Set.univ) :=
        fun z hz ↦ ⟨hmap hz, Set.mem_univ _⟩
      refine ⟨(hH.of_le hRle).comp hfc hmap, fun z ↦ H₁ (f z, fy z),
        ih (hV.prod isOpen_univ) hH₁ hpair hmap₁, fun x hx y hy ↦ ?_⟩
      have hHat : HasFDerivAt H (fderiv ℝ H (f (x, y))) (f (x, y)) :=
        ((hH.contDiffAt (hV.mem_nhds (hmap ⟨hx, hy⟩))).differentiableAt (by simp)).hasFDerivAt
      exact hHat.comp_hasDerivWithinAt y (hfd x hx y hy)

/-- Shifting `((t₀, u₁), y) ↦ f ((t₀ + u₁, u₁), y - u₁)` preserves `SliceSmooth R S`. -/
theorem sliceSmooth_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P₀ P₁ : Set (ℝ × ℝ)} {J₀ J₁ : Set ℝ}
    (hmaps : ∀ p ∈ P₁, ∀ y ∈ J₁, (p.1 + p.2, p.2) ∈ P₀ ∧ y - p.2 ∈ J₀)
    (hf : SliceSmooth R S f P₀ J₀) :
    SliceSmooth R S (fun z ↦ f ((z.1.1 + z.1.2, z.1.2), z.2 - z.1.2)) P₁ J₁ := by
  have hshift_cd : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦ ((z.1.1 + z.1.2, z.1.2), z.2 - z.1.2)) :=
    (((contDiff_fst.comp contDiff_fst).add (contDiff_snd.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk
      (contDiff_snd.sub (contDiff_snd.comp contDiff_fst))
  induction S generalizing f with
  | zero =>
      exact hf.comp (hshift_cd.contDiffOn.of_le (by simp)) fun (z : (ℝ × ℝ) × ℝ) hz ↦ by
        have hm := hmaps z.1 hz.1 z.2 hz.2
        exact ⟨hm.1, hm.2⟩
  | succ S ih =>
      obtain ⟨hfc, fy, hfy, hfd⟩ := hf
      refine ⟨hfc.comp (hshift_cd.contDiffOn.of_le (by simp)) fun (z : (ℝ × ℝ) × ℝ) hz ↦ ?_,
        fun z ↦ fy ((z.1.1 + z.1.2, z.1.2), z.2 - z.1.2), ih hfy, fun x hx y hy ↦ ?_⟩
      · have hm := hmaps z.1 hz.1 z.2 hz.2
        exact ⟨hm.1, hm.2⟩
      · have hm := hmaps x hx y hy
        have hlin : HasDerivAt (fun y' : ℝ ↦ y' - x.2) 1 y := (hasDerivAt_id' y).sub_const x.2
        have hcomp := (hfd (x.1 + x.2, x.2) hm.1 (y - x.2) hm.2).scomp y hlin.hasDerivWithinAt
          fun y' hy' ↦ (hmaps x hx y' hy').2
        simpa only [Function.comp_def, one_smul] using hcomp

/-- A `SliceSmooth R S` map restricts on every fixed `x ∈ P` and nondegenerate subinterval
`Icc c d ⊆ J` (`c < d`) to a `C^S` univariate function in `y`. -/
theorem sliceSmooth_slice_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hf : SliceSmooth R S f P J) {x : ℝ × ℝ} (hx : x ∈ P) {c d : ℝ} (hcd : c < d)
    (hJsub : Set.Icc c d ⊆ J) :
    ContDiffOn ℝ S (fun y ↦ f (x, y)) (Set.Icc c d) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc c d) := uniqueDiffOn_Icc hcd
  induction S generalizing f with
  | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (sliceSmooth_contDiffOn hf).continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hJsub hy⟩
  | succ S ih =>
      obtain ⟨_, fy, hfy, hfd⟩ := hf
      rw [show ((S + 1 : ℕ) : WithTop ℕ∞) = (S : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin huniq]
      have hderiv : ∀ y ∈ Set.Icc c d,
          HasDerivWithinAt (fun y' ↦ f (x, y')) (fy (x, y)) (Set.Icc c d) y := fun y hy ↦
        (hfd x hx y (hJsub hy)).mono hJsub
      refine ⟨fun y hy ↦ (hderiv y hy).differentiableWithinAt, fun h ↦ (by cases h), ?_⟩
      have heq : Set.EqOn (derivWithin (fun y' ↦ f (x, y')) (Set.Icc c d)) (fun y ↦ fy (x, y))
          (Set.Icc c d) := fun y hy ↦ (hderiv y hy).derivWithin (huniq y hy)
      exact (ih hfy).congr heq

/-- Continuous extension of the `S`-th `y`-slice derivative of a `SliceSmooth R S` map on
`P ×ˢ J` when `J` has `UniqueDiffOn`. -/
theorem sliceSmooth_iteratedDerivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hf : SliceSmooth R S f P J) :
    ∃ g : (ℝ × ℝ) × ℝ → F, ContinuousOn g (P ×ˢ J) ∧
      ∀ x ∈ P, ∀ y ∈ J, iteratedDerivWithin S (fun y' ↦ f (x, y')) J y = g (x, y) := by
  induction S generalizing f with
  | zero =>
      exact ⟨f, hf.continuousOn, fun _ _ _ _ ↦ by simp⟩
  | succ S ih =>
      obtain ⟨_, fy, hfy, hfd⟩ := hf
      obtain ⟨g, hg_cont, hg_eq⟩ := ih hfy
      refine ⟨g, hg_cont, fun x hx y hy ↦ ?_⟩
      rw [iteratedDerivWithin_succ']
      have h_eq : Set.EqOn (derivWithin (fun y' ↦ f (x, y')) J) (fun y' ↦ fy (x, y')) J :=
        fun y' hy' ↦ (hfd x hx y' hy').derivWithin (hJ y' hy')
      rw [iteratedDerivWithin_congr h_eq hy]
      exact hg_eq x hx y hy

private lemma hasDerivWithinAt_schwarz_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Set ℝ} (hA_conv : Convex ℝ A) (hA_uniq : UniqueDiffOn ℝ A)
    (hB_conv : Convex ℝ B)
    {f f₁ f₂ f₂₁ : ℝ → ℝ → F}
    (hf₁ : ∀ a ∈ A, ∀ b ∈ B, HasDerivWithinAt (fun t ↦ f t b) (f₁ a b) A a)
    (hf₂ : ∀ a ∈ A, ∀ b ∈ B, HasDerivWithinAt (fun s ↦ f a s) (f₂ a b) B b)
    (hf₂₁ : ∀ a ∈ A, ∀ b ∈ B, HasDerivWithinAt (fun t ↦ f₂ t b) (f₂₁ a b) A a)
    (hf₂₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f₂₁ p.1 p.2) (A ×ˢ B))
    {a₀ b₀ : ℝ} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) :
    HasDerivWithinAt (fun b ↦ f₁ a₀ b) (f₂₁ a₀ b₀) B b₀ := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont := hf₂₁_cont (a₀, b₀) ⟨ha₀, hb₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hcont ε hε)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds b₀ hδ_pos), self_mem_nhdsWithin]
    with b hb_ball hbB
  have hb_dist : dist b b₀ < δ := by simpa using hb_ball
  let δ' : ℝ := Real.sqrt (δ ^ 2 - (dist b b₀) ^ 2)
  have hδ'_sq : 0 < δ ^ 2 - (dist b b₀) ^ 2 := by
    nlinarith [dist_nonneg (x := b) (y := b₀), hδ_pos, hb_dist]
  have hδ'_pos : 0 < δ' := Real.sqrt_pos.2 hδ'_sq
  have ha_ball_le : ∀ a ∈ A ∩ Metric.ball a₀ δ', ∀ s ∈ B ∩ Set.uIcc b₀ b,
      ‖f₂₁ a s - f₂₁ a₀ b₀‖ ≤ ε := fun a ha s hs ↦ by
    have hs_dist : dist s b₀ ≤ dist b b₀ := by
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total b₀ b with hbb | hbb
      · rw [Set.uIcc_of_le hbb] at hs
        rw [abs_of_nonneg (sub_nonneg.2 hs.2.1), abs_of_nonneg (sub_nonneg.2 hbb)]
        linarith [hs.2.2]
      · rw [Set.uIcc_of_ge hbb] at hs
        rw [abs_of_nonpos (sub_nonpos.2 hs.2.2), abs_of_nonpos (sub_nonpos.2 hbb)]
        linarith [hs.2.1]
    have hprod_dist : dist (a, s) (a₀, b₀) < δ := by
      have ha_dist : dist a a₀ < δ' := ha.2
      have hmax : max (dist a a₀) (dist s b₀) < δ := by
        refine max_lt ?_ (hs_dist.trans_lt hb_dist)
        have hsq : δ' ≤ δ := by
          rw [← Real.sqrt_sq hδ_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (dist b b₀)])
        exact ha_dist.trans_le hsq
      simpa [Prod.dist_eq] using hmax
    have hmem := hδ ⟨hprod_dist, ⟨ha.1, hs.1⟩⟩
    exact (mem_ball_iff_norm.1 hmem).le
  have hD_bound : ∀ a ∈ A ∩ Metric.ball a₀ δ',
      ‖(f a b - f a b₀) - (f a₀ b - f a₀ b₀) - (b - b₀) • (a - a₀) • f₂₁ a₀ b₀‖ ≤
        ε * (|b - b₀| * |a - a₀|) := fun a ha ↦ by
    let φ : ℝ → F := fun s ↦ f a s - f a₀ s - (s - b₀) • ((a - a₀) • f₂₁ a₀ b₀)
    let φ' : ℝ → F := fun s ↦ f₂ a s - f₂ a₀ s - (a - a₀) • f₂₁ a₀ b₀
    have hφ_deriv : ∀ s ∈ B ∩ Set.uIcc b₀ b, HasDerivWithinAt φ (φ' s) (B ∩ Set.uIcc b₀ b) s := by
      intro s hs
      have h1 := (hf₂ a ha.1 s hs.1).mono (Set.inter_subset_left : B ∩ Set.uIcc b₀ b ⊆ B)
      have h2 := (hf₂ a₀ ha₀ s hs.1).mono (Set.inter_subset_left : B ∩ Set.uIcc b₀ b ⊆ B)
      have h3 := (((hasDerivWithinAt_id s (B ∩ Set.uIcc b₀ b)).sub_const b₀).smul_const
        ((a - a₀) • f₂₁ a₀ b₀))
      have hsub : HasDerivWithinAt φ ((f₂ a s - f₂ a₀ s) - (1 : ℝ) • ((a - a₀) • f₂₁ a₀ b₀))
          (B ∩ Set.uIcc b₀ b) s := (h1.sub h2).sub h3
      rwa [one_smul] at hsub
    have hφ'_bound : ∀ s ∈ B ∩ Set.uIcc b₀ b, ‖φ' s‖ ≤ ε * |a - a₀| := fun s hs ↦ by
      let ψ : ℝ → F := fun t ↦ f₂ t s - t • f₂₁ a₀ b₀
      let ψ' : ℝ → F := fun t ↦ f₂₁ t s - f₂₁ a₀ b₀
      have hψ_deriv : ∀ t ∈ segment ℝ a₀ a, HasDerivWithinAt ψ (ψ' t) (segment ℝ a₀ a) t := by
        intro t ht
        have htA : t ∈ A := hA_conv.segment_subset ha₀ ha.1 ht
        have hA_seg : segment ℝ a₀ a ⊆ A := hA_conv.segment_subset ha₀ ha.1
        exact ((hf₂₁ t htA s hs.1).mono hA_seg).sub ((hasDerivWithinAt_id t _).smul_const _
          |>.congr_deriv (by simp))
      have hψ'_bound : ∀ t ∈ segment ℝ a₀ a, ‖ψ' t‖ ≤ ε := fun t ht ↦ by
        have htA : t ∈ A := hA_conv.segment_subset ha₀ ha.1 ht
        have ht_ball : t ∈ Metric.ball a₀ δ' :=
          (convex_ball a₀ δ').segment_subset (Metric.mem_ball_self hδ'_pos) ha.2 ht
        exact ha_ball_le t ⟨htA, ht_ball⟩ s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ'_bound
        (convex_segment a₀ a) (left_mem_segment ℝ a₀ a) (right_mem_segment ℝ a₀ a)
      have heq : ψ a - ψ a₀ = φ' s := by
        dsimp only [ψ, φ']
        rw [sub_smul]
        abel
      rw [heq, Real.norm_eq_abs] at hmvt
      exact hmvt
    have hBS : Convex ℝ (B ∩ Set.uIcc b₀ b) := hB_conv.inter (convex_uIcc b₀ b)
    have hb₀_mem : b₀ ∈ B ∩ Set.uIcc b₀ b := ⟨hb₀, Set.left_mem_uIcc⟩
    have hb_mem : b ∈ B ∩ Set.uIcc b₀ b := ⟨hbB, Set.right_mem_uIcc⟩
    have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ'_bound hBS
      hb₀_mem hb_mem
    have heq2 : φ b - φ b₀ =
        (f a b - f a b₀) - (f a₀ b - f a₀ b₀) - (b - b₀) • (a - a₀) • f₂₁ a₀ b₀ := by
      dsimp only [φ]
      rw [sub_self, zero_smul, sub_zero]
      abel
    rw [heq2, Real.norm_eq_abs] at hmvt2
    linarith [hmvt2, show (ε * |a - a₀|) * |b - b₀| = ε * (|b - b₀| * |a - a₀|) by ring]
  have hlim : Filter.Tendsto
      (fun a ↦ ‖(a - a₀)⁻¹ • ((f a b - f a b₀) - (f a₀ b - f a₀ b₀)) - (b - b₀) • f₂₁ a₀ b₀‖)
      (𝓝[A \ {a₀}] a₀) (𝓝 ‖f₁ a₀ b - f₁ a₀ b₀ - (b - b₀) • f₂₁ a₀ b₀‖) := by
    have h1 : HasDerivWithinAt (fun a ↦ f a b - f a b₀) (f₁ a₀ b - f₁ a₀ b₀) A a₀ :=
      (hf₁ a₀ ha₀ b hbB).sub (hf₁ a₀ ha₀ b₀ hb₀)
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 h1
    have hsub : Filter.Tendsto (fun a ↦ slope (fun t ↦ f t b - f t b₀) a₀ a - (b - b₀) • f₂₁ a₀ b₀)
        (𝓝[A \ {a₀}] a₀) (𝓝 (f₁ a₀ b - f₁ a₀ b₀ - (b - b₀) • f₂₁ a₀ b₀)) :=
      hslope.sub tendsto_const_nhds
    refine (hsub.norm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a _
    simp [slope_def_module]
  have hle : ∀ᶠ a in 𝓝[A \ {a₀}] a₀,
      ‖(a - a₀)⁻¹ • ((f a b - f a b₀) - (f a₀ b - f a₀ b₀)) - (b - b₀) • f₂₁ a₀ b₀‖ ≤
        ε * |b - b₀| := by
    filter_upwards [nhdsWithin_mono _ Set.sdiff_subset (nhdsWithin_le_nhds
        (Metric.ball_mem_nhds a₀ hδ'_pos)), self_mem_nhdsWithin] with a ha_ball ha_diff
    have ha_ne : a - a₀ ≠ 0 := sub_ne_zero.2 ha_diff.2
    have hD := hD_bound a ⟨ha_diff.1, ha_ball⟩
    have hrew : (a - a₀)⁻¹ • ((f a b - f a b₀) - (f a₀ b - f a₀ b₀)) - (b - b₀) • f₂₁ a₀ b₀ =
        (a - a₀)⁻¹ • ((f a b - f a b₀) - (f a₀ b - f a₀ b₀) - (b - b₀) • (a - a₀) • f₂₁ a₀ b₀) := by
      simp only [smul_sub, smul_smul]
      rw [show (a - a₀)⁻¹ * ((b - b₀) * (a - a₀)) = b - b₀ by field_simp [ha_ne]]
    rw [hrew, norm_smul, norm_inv, Real.norm_eq_abs]
    calc |a - a₀|⁻¹ * ‖(f a b - f a b₀) - (f a₀ b - f a₀ b₀) - (b - b₀) • (a - a₀) • f₂₁ a₀ b₀‖
        ≤ |a - a₀|⁻¹ * (ε * (|b - b₀| * |a - a₀|)) :=
          mul_le_mul_of_nonneg_left hD (inv_nonneg.2 (abs_nonneg _))
      _ = ε * |b - b₀| := by
          have ha_abs : |a - a₀| ≠ 0 := abs_ne_zero.2 ha_ne
          field_simp [ha_abs]
  have hne : (𝓝[A \ {a₀}] a₀).NeBot := accPt_principal_iff_nhdsWithin.1 (hA_uniq a₀ ha₀).accPt
  have hfinal := le_of_tendsto hlim hle
  simpa only [Real.norm_eq_abs] using hfinal

/-- Partial `t₀`-derivative `∂_{t₀} f = D f ((1, 0), 0)` preserves `SliceSmooth`, decreasing `R + 1`
to `R` while retaining all `S` `y`-slice derivatives. -/
theorem sliceSmooth_partialT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hP_conv : Convex ℝ P) (hP_uniq : UniqueDiffOn ℝ P)
    (hP_slice : ∀ p ∈ P, UniqueDiffOn ℝ {t : ℝ | (t, p.2) ∈ P})
    (hJ_conv : Convex ℝ J) (hJ_uniq : UniqueDiffOn ℝ J)
    (hf : SliceSmooth (R + 1) S f P J) :
    SliceSmooth R S (fun z ↦ fderivWithin ℝ f (P ×ˢ J) z ((1, 0), 0)) P J := by
  have hleR : (R : WithTop ℕ∞) + 1 ≤ ((R + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  induction S generalizing f with
  | zero =>
      exact (hf.fderivWithin (hP_uniq.prod hJ_uniq) hleR).clm_apply contDiffOn_const
  | succ S ih =>
      obtain ⟨hfc, fy, hfy, hfd⟩ := hf
      have hfd_t : SliceSmooth R 0 (fun z ↦ fderivWithin ℝ f (P ×ˢ J) z ((1, 0), 0)) P J :=
        (hfc.fderivWithin (hP_uniq.prod hJ_uniq) hleR).clm_apply contDiffOn_const
      refine ⟨hfd_t, fun z ↦ fderivWithin ℝ fy (P ×ˢ J) z ((1, 0), 0), ih hfy, fun x hx y hy ↦ ?_⟩
      obtain ⟨t₀, u₁⟩ := x
      let A : Set ℝ := {t : ℝ | (t, u₁) ∈ P}
      have hA_conv : Convex ℝ A := by
        intro t₁ ht₁ t₂ ht₂ a b ha hb hab
        have hpt := hP_conv ht₁ ht₂ ha hb hab
        have hu : a * u₁ + b * u₁ = u₁ := by linear_combination u₁ * hab
        change (a * t₁ + b * t₂, u₁) ∈ P
        simpa [hu] using hpt
      have hA_uniq : UniqueDiffOn ℝ A := hP_slice (t₀, u₁) hx
      have hfy_c : ContinuousOn (fun p : ℝ × ℝ ↦ fderivWithin ℝ fy (P ×ˢ J) ((p.1, u₁), p.2)
          ((1, 0), 0)) (A ×ˢ J) := by
        have hc := ((sliceSmooth_contDiffOn hfy).fderivWithin (hP_uniq.prod hJ_uniq)
          hleR).continuousOn.clm_apply (continuousOn_const (c := (((1 : ℝ), (0 : ℝ)), (0 : ℝ))))
        refine hc.comp (Continuous.continuousOn ?_) fun p hp ↦ ⟨hp.1, hp.2⟩
        exact (continuous_fst.prodMk continuous_const).prodMk continuous_snd
      have hf_diffT : ∀ a ∈ A, ∀ b ∈ J,
          HasDerivWithinAt (fun t ↦ f ((t, u₁), b))
            (fderivWithin ℝ f (P ×ˢ J) ((a, u₁), b) ((1, 0), 0)) A a := fun a ha b hb ↦ by
        have hfw := ((hfc.differentiableOn (by simp)) ((a, u₁), b) ⟨ha, hb⟩).hasFDerivWithinAt
        have hline : HasDerivAt (fun t : ℝ ↦ ((t, u₁), b)) ((1, 0), 0) a :=
          (((hasDerivAt_id a).prodMk (hasDerivAt_const a u₁)).prodMk (hasDerivAt_const a b))
        exact hfw.comp_hasDerivWithinAt a hline.hasDerivWithinAt
          fun (t : ℝ) (ht : t ∈ A) ↦ Set.mk_mem_prod ht hb
      have hfy_diffT : ∀ a ∈ A, ∀ b ∈ J,
          HasDerivWithinAt (fun t ↦ fy ((t, u₁), b))
            (fderivWithin ℝ fy (P ×ˢ J) ((a, u₁), b) ((1, 0), 0)) A a := fun a ha b hb ↦ by
        have hfw := (((sliceSmooth_contDiffOn hfy).differentiableOn (by simp)) ((a, u₁), b)
          ⟨ha, hb⟩).hasFDerivWithinAt
        have hline : HasDerivAt (fun t : ℝ ↦ ((t, u₁), b)) ((1, 0), 0) a :=
          (((hasDerivAt_id a).prodMk (hasDerivAt_const a u₁)).prodMk (hasDerivAt_const a b))
        exact hfw.comp_hasDerivWithinAt a hline.hasDerivWithinAt
          fun (t : ℝ) (ht : t ∈ A) ↦ Set.mk_mem_prod ht hb
      exact hasDerivWithinAt_schwarz_Icc hA_conv hA_uniq hJ_conv hf_diffT
        (fun a ha b hb ↦ hfd (a, u₁) ha b hb) hfy_diffT hfy_c hx hy

/-- Parametric moving-shift integration `∫ θ in 0..1, f ((t₀ + θ u₁, u₁), y - θ u₁) dθ` preserves
`SliceSmooth R S`. -/
theorem sliceSmooth_shift_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P₀ P₁ : Set (ℝ × ℝ)} {J₀ : Set ℝ} {a₁ b₁ : ℝ}
    (hy₁ : a₁ < b₁) (hP₁_conv : Convex ℝ P₁) (hP₁_uniq : UniqueDiffOn ℝ P₁)
    (hmaps : ∀ p ∈ P₁, ∀ y ∈ Set.Icc a₁ b₁, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + θ * p.2, p.2) ∈ P₀ ∧ y - θ * p.2 ∈ J₀)
    (hf : SliceSmooth R S f P₀ J₀) :
    SliceSmooth R S (fun z ↦ ∫ θ in (0 : ℝ)..1,
      f ((z.1.1 + θ * z.1.2, z.1.2), z.2 - θ * z.1.2)) P₁ (Set.Icc a₁ b₁) := by
  let J₁ : Set ℝ := Set.Icc a₁ b₁
  have hJ₁_conv : Convex ℝ J₁ := convex_Icc a₁ b₁
  have hJ₁_uniq : UniqueDiffOn ℝ J₁ := uniqueDiffOn_Icc hy₁
  have hshift_cd : ∀ {g : (ℝ × ℝ) × ℝ → F}, ContDiffOn ℝ R g (P₀ ×ˢ J₀) →
      ContDiffOn ℝ R (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
        g ((z.1.1.1 + z.2 * z.1.1.2, z.1.1.2), z.1.2 - z.2 * z.1.1.2))
        ((P₁ ×ˢ J₁) ×ˢ Set.Icc (0 : ℝ) 1) := fun {g} hg ↦ by
    have hmap_cd : ContDiff ℝ ∞ (fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
        ((z.1.1.1 + z.2 * z.1.1.2, z.1.1.2), z.1.2 - z.2 * z.1.1.2)) :=
      (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).add
        (contDiff_snd.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).prodMk
        (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).prodMk
        ((contDiff_snd.comp contDiff_fst).sub
          (contDiff_snd.mul (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))
    exact hg.comp (hmap_cd.contDiffOn.of_le (by simp)) fun z hz ↦ by
      have hm := hmaps z.1.1 hz.1.1 z.1.2 hz.1.2 z.2 hz.2
      exact ⟨hm.1, hm.2⟩
  have h1_int : Integrable (fun _ : unitInterval ↦ (1 : ℝ)) volume :=
    (continuous_const : Continuous (fun _ : unitInterval ↦ (1 : ℝ)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcontR : ∀ {g : (ℝ × ℝ) × ℝ → F}, ContDiffOn ℝ R g (P₀ ×ˢ J₀) →
      ContDiffOn ℝ R (fun z ↦ ∫ θ in (0 : ℝ)..1,
        g ((z.1.1 + θ * z.1.2, z.1.2), z.2 - θ * z.1.2)) (P₁ ×ˢ J₁) := fun {g} hg ↦ by
    have hres := (hP₁_conv.prod hJ₁_conv).contDiffOn_integral_smul_of_contDiffOn
      (μ := (volume : Measure I)) (ι := Subtype.val)
      (F := fun z : ((ℝ × ℝ) × ℝ) × ℝ ↦
        g ((z.1.1.1 + z.2 * z.1.1.2, z.1.1.2), z.1.2 - z.2 * z.1.1.2))
      h1_int continuous_subtype_val (hP₁_uniq.prod hJ₁_uniq)
      ((hP₁_uniq.prod hJ₁_uniq).prod (uniqueDiffOn_Icc zero_lt_one))
      (hshift_cd hg) fun z hz θ ↦ ⟨hz, θ.2⟩
    refine hres.congr fun z _ ↦ ?_
    simp_rw [one_smul]
    exact TauCeti.intervalIntegral_eq_integral_unitInterval
      (fun θ ↦ g ((z.1.1 + θ * z.1.2, z.1.2), z.2 - θ * z.1.2))
  induction S generalizing f with
  | zero => exact hcontR hf
  | succ S ih =>
      obtain ⟨hfc, fy, hfy, hfd⟩ := hf
      refine ⟨hcontR hfc, fun z ↦ ∫ θ in (0 : ℝ)..1,
        fy ((z.1.1 + θ * z.1.2, z.1.2), z.2 - θ * z.1.2), ih hfy, fun x hx y hy ↦ ?_⟩
      let F_θ : ℝ → ℝ → F := fun θ y' ↦ f ((x.1 + θ * x.2, x.2), y' - θ * x.2)
      let Ft_θ : ℝ → ℝ → F := fun θ y' ↦ fy ((x.1 + θ * x.2, x.2), y' - θ * x.2)
      have hmap_slice : ContinuousOn (fun p : ℝ × ℝ ↦ ((x.1 + p.1 * x.2, x.2), p.2 - p.1 * x.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ J₁) :=
        ((continuous_const.add (continuous_fst.mul continuous_const)).prodMk
          continuous_const).continuousOn.prodMk
          (continuous_snd.continuousOn.sub (continuous_fst.mul continuous_const).continuousOn)
      have hmaps_pair : Set.MapsTo (fun p : ℝ × ℝ ↦ ((x.1 + p.1 * x.2, x.2), p.2 - p.1 * x.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ J₁) (P₀ ×ˢ J₀) := fun p hp ↦
        ⟨(hmaps x hx p.2 hp.2 p.1 hp.1).1, (hmaps x hx p.2 hp.2 p.1 hp.1).2⟩
      have hF_cont : ContinuousOn (Function.uncurry F_θ) (Set.Icc (0 : ℝ) 1 ×ˢ J₁) :=
        hfc.continuousOn.comp hmap_slice hmaps_pair
      have hFt_cont : ContinuousOn (Function.uncurry Ft_θ) (Set.Icc (0 : ℝ) 1 ×ˢ J₁) :=
        (sliceSmooth_contDiffOn hfy).continuousOn.comp hmap_slice hmaps_pair
      have hderiv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ J₁,
          HasDerivWithinAt (fun τ ↦ F_θ θ τ) (Ft_θ θ y') J₁ y' := fun θ hθ y' hy' ↦ by
        have hm := hmaps x hx y' hy' θ hθ
        have hlin : HasDerivAt (fun τ : ℝ ↦ τ - θ * x.2) 1 y' :=
          (hasDerivAt_id' y').sub_const (θ * x.2)
        have hcomp := (hfd (x.1 + θ * x.2, x.2) hm.1 (y' - θ * x.2) hm.2).scomp y'
          hlin.hasDerivWithinAt fun τ hτ ↦ (hmaps x hx τ hτ θ hθ).2
        simpa only [Function.comp_def, one_smul, F_θ, Ft_θ] using hcomp
      have hres := intervalIntegral.hasDerivWithinAt_integral_smul_of_continuousOn
        (r := fun _ ↦ (0 : ℝ)) (s := fun _ ↦ (1 : ℝ)) (A := 0) (B := 1)
        (t₁ := a₁) (t₂ := b₁) (t₀ := y) (r' := 0) (s' := 0)
        hF_cont hFt_cont hderiv hy
        (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
        (Filter.Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
        (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_const _ _ _)
      simpa only [zero_smul, sub_self, zero_add, F_θ, Ft_θ] using hres

/-- **Hadamard shift difference factorization**: if `f` is `SliceSmooth (R + 1) (S + 1)` on
`P₀ ×ˢ J₀`, then `f ((t₀ + u₁, u₁), y - u₁) - f ((t₀, u₁), y) = u₁ • Δ ((t₀, u₁), y)` for a
`SliceSmooth R S` map `Δ` on `P₁ ×ˢ [a₁, b₁]`, avoiding any division by `u₁`. -/
theorem sliceSmooth_hadamard_shift_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {R S : ℕ} {f : (ℝ × ℝ) × ℝ → F} {P₀ P₁ : Set (ℝ × ℝ)} {J₀ : Set ℝ} {a₁ b₁ : ℝ}
    (hy₁ : a₁ < b₁) (hP₀_conv : Convex ℝ P₀) (hP₀_uniq : UniqueDiffOn ℝ P₀)
    (hP₀_slice : ∀ p ∈ P₀, UniqueDiffOn ℝ {t : ℝ | (t, p.2) ∈ P₀})
    (hJ₀_conv : Convex ℝ J₀) (hJ₀_uniq : UniqueDiffOn ℝ J₀)
    (hP₁_conv : Convex ℝ P₁) (hP₁_uniq : UniqueDiffOn ℝ P₁)
    (hmaps : ∀ p ∈ P₁, ∀ y ∈ Set.Icc a₁ b₁, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + θ * p.2, p.2) ∈ P₀ ∧ y - θ * p.2 ∈ J₀)
    (hf : SliceSmooth (R + 1) (S + 1) f P₀ J₀) :
    ∃ Δ : (ℝ × ℝ) × ℝ → F, SliceSmooth R S Δ P₁ (Set.Icc a₁ b₁) ∧
      ∀ p ∈ P₁, ∀ y ∈ Set.Icc a₁ b₁,
        f ((p.1 + p.2, p.2), y - p.2) - f (p, y) = p.2 • Δ (p, y) := by
  have hft : SliceSmooth R S (fun z ↦ fderivWithin ℝ f (P₀ ×ˢ J₀) z ((1, 0), 0)) P₀ J₀ :=
    sliceSmooth_partialT hP₀_conv hP₀_uniq hP₀_slice hJ₀_conv hJ₀_uniq
      (sliceSmooth_mono hf le_rfl (Nat.le_succ S) le_rfl le_rfl)
  obtain ⟨hfc, fy, hfy, hfd⟩ := hf
  have hfy' : SliceSmooth R S fy P₀ J₀ := sliceSmooth_mono hfy (Nat.le_succ R) le_rfl le_rfl le_rfl
  let g : (ℝ × ℝ) × ℝ → F := fun z ↦ fderivWithin ℝ f (P₀ ×ˢ J₀) z ((1, 0), 0) - fy z
  have hg : SliceSmooth R S g P₀ J₀ := sliceSmooth_sub hft hfy'
  let Δ : (ℝ × ℝ) × ℝ → F := fun z ↦
    ∫ θ in (0 : ℝ)..1, g ((z.1.1 + θ * z.1.2, z.1.2), z.2 - θ * z.1.2)
  refine ⟨Δ, sliceSmooth_shift_integral hy₁ hP₁_conv hP₁_uniq hmaps hg, fun p hp y hy ↦ ?_⟩
  let φ : ℝ → F := fun θ ↦ f ((p.1 + θ * p.2, p.2), y - θ * p.2)
  let φ' : ℝ → F := fun θ ↦ p.2 • g ((p.1 + θ * p.2, p.2), y - θ * p.2)
  have hmap_c : ContinuousOn (fun θ : ℝ ↦ ((p.1 + θ * p.2, p.2), y - θ * p.2))
      (Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.add (continuous_id.mul continuous_const)).prodMk
      continuous_const).prodMk (continuous_const.sub (continuous_id.mul continuous_const)))
      |>.continuousOn
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    hfc.continuousOn.comp hmap_c fun θ hθ ↦ ⟨(hmaps p hp y hy θ hθ).1, (hmaps p hp y hy θ hθ).2⟩
  have hφ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' θ) (Set.Icc (0 : ℝ) 1) θ := by
    intro θ hθ
    have hm := hmaps p hp y hy θ hθ
    have hfw := ((hfc.differentiableOn (by simp)) ((p.1 + θ * p.2, p.2), y - θ * p.2)
      ⟨hm.1, hm.2⟩).hasFDerivWithinAt
    have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + s * p.2) p.2 θ := by
      simpa using ((hasDerivAt_id θ).mul_const p.2).const_add p.1
    have h2 : HasDerivAt (fun _ : ℝ ↦ p.2) 0 θ := hasDerivAt_const θ p.2
    have h3 : HasDerivAt (fun s : ℝ ↦ y - s * p.2) (-p.2) θ := by
      simpa using ((hasDerivAt_id θ).mul_const p.2).const_sub y
    have hline : HasDerivAt (fun s : ℝ ↦ ((p.1 + s * p.2, p.2), y - s * p.2))
        ((p.2, 0), -p.2) θ :=
      (h1.prodMk h2).prodMk h3
    have hcomp := hfw.comp_hasDerivWithinAt θ hline.hasDerivWithinAt
      fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) ↦
        Set.mk_mem_prod (hmaps p hp y hy s hs).1 (hmaps p hp y hy s hs).2
    have hD_split : fderivWithin ℝ f (P₀ ×ˢ J₀) ((p.1 + θ * p.2, p.2), y - θ * p.2)
        ((p.2, 0), -p.2) = φ' θ := by
      let L := fderivWithin ℝ f (P₀ ×ˢ J₀) ((p.1 + θ * p.2, p.2), y - θ * p.2)
      have hvec : ((p.2, (0 : ℝ)), -p.2) =
          p.2 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) - p.2 • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
        ext <;> simp
      have hy_val : L ((0, 0), 1) = fy ((p.1 + θ * p.2, p.2), y - θ * p.2) := by
        have hc_pt : HasDerivAt (fun _ : ℝ ↦ (p.1 + θ * p.2, p.2)) (0 : ℝ × ℝ)
            (y - θ * p.2) := hasDerivAt_const _ _
        have hid_pt : HasDerivAt (fun s : ℝ ↦ s) 1 (y - θ * p.2) :=
          hasDerivAt_id (y - θ * p.2)
        have hline_y : HasDerivAt (fun s : ℝ ↦ ((p.1 + θ * p.2, p.2), s)) ((0, 0), 1)
            (y - θ * p.2) := hc_pt.prodMk hid_pt
        have hdy : HasDerivWithinAt (fun s : ℝ ↦ f ((p.1 + θ * p.2, p.2), s))
            (L ((0, 0), 1)) J₀ (y - θ * p.2) :=
          hfw.comp_hasDerivWithinAt (y - θ * p.2) hline_y.hasDerivWithinAt
            fun (s : ℝ) (hs : s ∈ J₀) ↦ Set.mk_mem_prod hm.1 hs
        exact UniqueDiffWithinAt.eq_deriv J₀ (hJ₀_uniq _ hm.2) hdy
          (hfd (p.1 + θ * p.2, p.2) hm.1 (y - θ * p.2) hm.2)
      change L ((p.2, 0), -p.2) = φ' θ
      rw [hvec, L.map_sub, L.map_smul, L.map_smul, hy_val, ← smul_sub]
    rwa [hD_split] at hcomp
  have hφ'_cont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.smul ((sliceSmooth_contDiffOn hg).continuousOn.comp hmap_c
      fun θ hθ ↦ ⟨(hmaps p hp y hy θ hθ).1, (hmaps p hp y hy θ hθ).2⟩)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hφ_cont
    (fun θ hθ ↦ (hφ_deriv θ (Set.Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2))
    (hφ'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hφ0 : φ 0 = f (p, y) := by simp [φ]
  have hφ1 : φ 1 = f ((p.1 + p.2, p.2), y - p.2) := by simp [φ]
  have hsmul_int : (∫ θ in (0 : ℝ)..1, φ' θ) = p.2 • Δ (p, y) := by
    simp only [φ', Δ, intervalIntegral.integral_smul]
  rw [hφ0, hφ1, hsmul_int] at hint
  exact hint.symm

end Papers.arxiv_2606_16463
