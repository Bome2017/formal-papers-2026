module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illia E. Rohozhkin, "Invariants of the
   Colored Braid Groupoid", arXiv:2606.20473, https://arxiv.org/abs/2606.20473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20473.ColoredBraidGroupoid
public import Papers.arxiv_2606_20473.SmoothBraids
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.Homotopy.Path

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Topological Colored Braid Groupoid and Artin Half-Twist Homotopies

Formalization of `TopologicalColoredBraid`, `SmoothBraid.refl`, `SmoothBraid.sigma`, Artin
half-twist homotopies (`elemTwistPath_comm`, `elemTwistPath_braid`), and `braidToPath`
(`main-en.tex` Sections 1.1 and 1.3).

## Source correspondence

- `main-en.tex` Sections 1.1 (`L90--114`) and 1.3 (`L127--147`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20473

open CategoryTheory Topology PaperLib.Topology
open scoped ContDiff

/-! ### 1. Topological Colored Braid Groupoid -/

/-- Topological colored braid groupoid (`main-en.tex` Section 1.3) at basepoint `p₀`. -/
@[ext]
structure TopologicalColoredBraid {n : ℕ}
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) where
  /-- Permutation indexing the orbit configuration `perm • p₀`. -/
  perm : Equiv.Perm (Fin n)

namespace TopologicalColoredBraid

/-- The ordered configuration `σ.perm • p₀` represented by object `σ`. -/
def config {n : ℕ} {p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    (σ : TopologicalColoredBraid p₀) :
    OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n) := σ.perm • p₀

lemma config_def {n : ℕ} {p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)}
    (σ : TopologicalColoredBraid p₀) : σ.config = σ.perm • p₀ := by unfold config; rfl

/-- Groupoid structure on `TopologicalColoredBraid p₀`. -/
noncomputable instance instGroupoid {n : ℕ}
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    Groupoid (TopologicalColoredBraid p₀) where
  Hom σ τ := Path.Homotopic.Quotient σ.config τ.config
  id σ := Path.Homotopic.Quotient.refl σ.config
  comp p q := p.trans q
  id_comp p := Path.Homotopic.Quotient.refl_trans p
  comp_id p := Path.Homotopic.Quotient.trans_refl p
  assoc p q r := Path.Homotopic.Quotient.trans_assoc p q r
  inv p := p.symm
  inv_comp p := Path.Homotopic.Quotient.symm_trans p
  comp_inv p := Path.Homotopic.Quotient.trans_symm p

/-- Inclusion of `TopologicalColoredBraid p₀` into `FundamentalGroupoid`. -/
def toFundamentalGroupoid {n : ℕ}
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    TopologicalColoredBraid p₀ ⥤
      FundamentalGroupoid (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) where
  obj σ := FundamentalGroupoid.mk σ.config
  map p := FundamentalGroupoid.fromPath p
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `toFundamentalGroupoid p₀` is fully faithful. -/
def toFundamentalGroupoid_fullyFaithful {n : ℕ}
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    (toFundamentalGroupoid p₀).FullyFaithful where
  preimage p := p
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Basepoint-change groupoid functor induced by a path `α : Path p₀ q₀`. -/
noncomputable def transportTopologicalColoredBraid {n : ℕ}
    {p₀ q₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)} (α : Path p₀ q₀) :
    TopologicalColoredBraid q₀ ⥤ TopologicalColoredBraid p₀ where
  obj σ := ⟨σ.perm⟩
  map {σ τ} γ := ((quotSmul σ.perm (Path.Homotopic.Quotient.mk α)).trans γ).trans
    (quotSmul τ.perm (Path.Homotopic.Quotient.mk α)).symm
  map_id σ := by
    change ((quotSmul σ.perm (Path.Homotopic.Quotient.mk α)).trans
      (Path.Homotopic.Quotient.refl (σ.perm • q₀))).trans
      (quotSmul σ.perm (Path.Homotopic.Quotient.mk α)).symm =
      Path.Homotopic.Quotient.refl (σ.perm • p₀)
    rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  map_comp {σ τ ρ} γ₁ γ₂ := by
    let q : ∀ π : Equiv.Perm (Fin n), Path.Homotopic.Quotient (π • p₀) (π • q₀) :=
      fun π ↦ quotSmul π (Path.Homotopic.Quotient.mk α)
    let f₁ : Path.Homotopic.Quotient (σ.perm • q₀) (τ.perm • q₀) := γ₁
    let f₂ : Path.Homotopic.Quotient (τ.perm • q₀) (ρ.perm • q₀) := γ₂
    change ((q σ.perm).trans (f₁.trans f₂)).trans (q ρ.perm).symm =
      (((q σ.perm).trans f₁).trans (q τ.perm).symm).trans
        (((q τ.perm).trans f₂).trans (q ρ.perm).symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (q τ.perm).symm (q τ.perm),
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end TopologicalColoredBraid

/-! ### 2. Half-Twist Curves and Elementary Smooth Braids -/

section HalfTwistPlane

/-- Planar curve at time `t` executing the half-twist between strands `i` and `i + 1`. -/
noncomputable def halfTwistPlanePt (n : ℕ) (i : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  if k = TauCeti.BraidGroup.strand i then
    planePt ((i : ℝ) + 3 / 2 - 1 / 2 * Real.cos (Real.pi * t)) (1 / 2 * Real.sin (Real.pi * t))
  else if k = TauCeti.BraidGroup.strandSucc i then
    planePt ((i : ℝ) + 3 / 2 + 1 / 2 * Real.cos (Real.pi * t))
      (-(1 / 2 * Real.sin (Real.pi * t)))
  else planePt ((k : ℝ) + 1) 0

lemma halfTwistPlanePt_def (n : ℕ) (i : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    halfTwistPlanePt n i t k =
      if k = TauCeti.BraidGroup.strand i then
        planePt ((i : ℝ) + 3 / 2 - 1 / 2 * Real.cos (Real.pi * t))
          (1 / 2 * Real.sin (Real.pi * t))
      else if k = TauCeti.BraidGroup.strandSucc i then
        planePt ((i : ℝ) + 3 / 2 + 1 / 2 * Real.cos (Real.pi * t))
          (-(1 / 2 * Real.sin (Real.pi * t)))
      else planePt ((k : ℝ) + 1) 0 := by unfold halfTwistPlanePt; rfl

@[fun_prop]
lemma halfTwistPlanePt_continuous (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    Continuous (fun t ↦ halfTwistPlanePt n i t k) := by
  rw [show (fun t ↦ halfTwistPlanePt n i t k) = _ from funext (halfTwistPlanePt_def n i · k)]
  split_ifs <;> exact continuous_planePt (by fun_prop) (by fun_prop)

@[simp] lemma halfTwistPlanePt_zero (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    halfTwistPlanePt n i 0 k = planePt ((k : ℝ) + 1) 0 := by
  rw [halfTwistPlanePt_def]; split_ifs with h1 h2
  · subst h1; simp [TauCeti.BraidGroup.val_strand]; ring_nf
  · subst h2; simp [TauCeti.BraidGroup.val_strandSucc]; ring_nf
  · rfl

@[simp] lemma halfTwistPlanePt_one (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    halfTwistPlanePt n i 1 k = planePt ((TauCeti.BraidGroup.transposition i k : ℝ) + 1) 0 := by
  rw [halfTwistPlanePt_def]; split_ifs with h1 h2
  · subst h1; simp [TauCeti.BraidGroup.transposition_apply_strand,
      TauCeti.BraidGroup.val_strandSucc]; ring_nf
  · subst h2; simp [TauCeti.BraidGroup.transposition_apply_strandSucc,
      TauCeti.BraidGroup.val_strand]; ring_nf
  · rw [TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma halfTwistPlanePt_x_mem_Icc (n : ℕ) (i : Fin (n - 1)) (t : ℝ) {k : Fin n}
    (hk : k = TauCeti.BraidGroup.strand i ∨ k = TauCeti.BraidGroup.strandSucc i) :
    halfTwistPlanePt n i t k 0 ∈ Set.Icc ((i : ℝ) + 1) ((i : ℝ) + 2) := by
  have hcos : -1 ≤ Real.cos (Real.pi * t) ∧ Real.cos (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [halfTwistPlanePt_def]; rcases hk with rfl | rfl
  · simp only [↓reduceIte, planePt_zero]; exact ⟨by linarith, by linarith⟩
  · simp only [(TauCeti.BraidGroup.strand_ne_strandSucc i).symm, ↓reduceIte, planePt_zero]
    exact ⟨by linarith, by linarith⟩

private lemma halfTwistPlanePt_x_outside (n : ℕ) (i : Fin (n - 1)) (t : ℝ) {k : Fin n}
    (hk1 : k ≠ TauCeti.BraidGroup.strand i) (hk2 : k ≠ TauCeti.BraidGroup.strandSucc i) :
    halfTwistPlanePt n i t k 0 = (k : ℝ) + 1 ∧
      ((k : ℝ) + 1 ≤ (i : ℝ) ∨ (i : ℝ) + 3 ≤ (k : ℝ) + 1) := by
  refine ⟨by rw [halfTwistPlanePt_def]; simp [hk1, hk2], ?_⟩
  have hkt : (k : ℕ) ≠ i ∧ (k : ℕ) ≠ i + 1 :=
    ⟨fun h ↦ hk1 (Fin.ext (by rw [TauCeti.BraidGroup.val_strand]; exact h)),
     fun h ↦ hk2 (Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact h))⟩
  rcases Nat.lt_or_gt_of_ne hkt.1 with hklt | hkgt
  · left; exact_mod_cast hklt
  · right; exact_mod_cast (by omega : i + 3 ≤ (k : ℕ) + 1)

private lemma sin_cos_circle_ne {t : ℝ} (h0 : Real.cos t = 0) (h1 : Real.sin t = 0) : False := by
  have hsc := Real.sin_sq_add_cos_sq t; nlinarith

lemma halfTwistPlanePt_injective (n : ℕ) (i : Fin (n - 1)) (t : ℝ) :
    Function.Injective (halfTwistPlanePt n i t) := fun j k heq ↦ by
  by_contra hjk
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hmem_out : ∀ {a b : Fin n},
      (a = TauCeti.BraidGroup.strand i ∨ a = TauCeti.BraidGroup.strandSucc i) →
      ¬ (b = TauCeti.BraidGroup.strand i ∨ b = TauCeti.BraidGroup.strandSucc i) →
      halfTwistPlanePt n i t a 0 ≠ halfTwistPlanePt n i t b 0 := fun ha hb h0 ↦ by
    have hmx := halfTwistPlanePt_x_mem_Icc n i t ha
    obtain ⟨hxb, hxb_out⟩ := halfTwistPlanePt_x_outside n i t (not_or.mp hb).1 (not_or.mp hb).2
    rw [h0, hxb] at hmx; rcases hxb_out with hle | hge <;> linarith [hmx.1, hmx.2]
  by_cases hj : j = TauCeti.BraidGroup.strand i ∨ j = TauCeti.BraidGroup.strandSucc i <;>
    by_cases hk : k = TauCeti.BraidGroup.strand i ∨ k = TauCeti.BraidGroup.strandSucc i
  · rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · exact hjk rfl
    · rw [halfTwistPlanePt_def, halfTwistPlanePt_def] at hx hy
      simp only [↓reduceIte, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm,
        planePt_zero, planePt_one] at hx hy; exact sin_cos_circle_ne (by linarith) (by linarith)
    · rw [halfTwistPlanePt_def, halfTwistPlanePt_def] at hx hy
      simp only [↓reduceIte, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm,
        planePt_zero, planePt_one] at hx hy; exact sin_cos_circle_ne (by linarith) (by linarith)
    · exact hjk rfl
  · exact absurd hx (hmem_out hj hk)
  · exact absurd hx.symm (hmem_out hk hj)
  · obtain ⟨hxj, _⟩ := halfTwistPlanePt_x_outside n i t (not_or.mp hj).1 (not_or.mp hj).2
    obtain ⟨hxk, _⟩ := halfTwistPlanePt_x_outside n i t (not_or.mp hk).1 (not_or.mp hk).2
    rw [hxj, hxk] at hx; exact hjk (Fin.ext (by exact_mod_cast (by linarith : (j : ℝ) = k)))

end HalfTwistPlane

namespace SmoothBraid

/-- The trivial (identity) smooth braid on `n` strands. -/
noncomputable def refl (n : ℕ) : SmoothBraid n where
  strand i t := spacePt ((i : ℝ) + 1) 0 (1 - t)
  perm := 1
  smooth _ := contDiff_spacePt contDiff_const contDiff_const (contDiff_const.sub contDiff_id)
  disjoint i j hij _ _ _ _ h := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp only [spacePt_zero] at h0
    exact hij (Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = j)))
  start_eq _ := by simp
  end_eq _ := by simp
  z_deriv_neg i t _ := by
    have hd : HasDerivAt (fun s : ℝ ↦ spacePt ((i : ℝ) + 1) 0 (1 - s) 2) (-1) t := by
      simp only [spacePt_two]; exact (hasDerivAt_id' t).const_sub 1
    rw [hd.deriv]; norm_num

@[simp] lemma refl_perm (n : ℕ) : (refl n).perm = 1 := by unfold refl; rfl

/-- The elementary Artin smooth half-twist braid `σ_i` crossing strand `i` over `i + 1`. -/
noncomputable def sigma (n : ℕ) (i : Fin (n - 1)) : SmoothBraid n where
  strand k t := spacePt (halfTwistPlanePt n i t k 0) (halfTwistPlanePt n i t k 1) (1 - t)
  perm := TauCeti.BraidGroup.transposition i
  smooth k := by
    have hcos : ContDiff ℝ ∞ (fun t ↦ 1 / 2 * Real.cos (Real.pi * t)) :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    have hsin : ContDiff ℝ ∞ (fun t ↦ 1 / 2 * Real.sin (Real.pi * t)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    by_cases h1 : k = TauCeti.BraidGroup.strand i
    · rw [show (fun t ↦ spacePt (halfTwistPlanePt n i t k 0) (halfTwistPlanePt n i t k 1)
          (1 - t)) = fun t ↦ spacePt ((i : ℝ) + 3 / 2 - 1 / 2 * Real.cos (Real.pi * t))
          (1 / 2 * Real.sin (Real.pi * t)) (1 - t) from
        funext fun t ↦ by rw [halfTwistPlanePt_def]; simp [h1]]
      exact contDiff_spacePt (contDiff_const.sub hcos) hsin (contDiff_const.sub contDiff_id)
    · by_cases h2 : k = TauCeti.BraidGroup.strandSucc i
      · rw [show (fun t ↦ spacePt (halfTwistPlanePt n i t k 0) (halfTwistPlanePt n i t k 1)
            (1 - t)) = fun t ↦ spacePt ((i : ℝ) + 3 / 2 + 1 / 2 * Real.cos (Real.pi * t))
            (-(1 / 2 * Real.sin (Real.pi * t))) (1 - t) from funext fun t ↦ by
          rw [halfTwistPlanePt_def]; simp [h2, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm]]
        exact contDiff_spacePt (contDiff_const.add hcos) hsin.neg (contDiff_const.sub contDiff_id)
      · rw [show (fun t ↦ spacePt (halfTwistPlanePt n i t k 0) (halfTwistPlanePt n i t k 1)
            (1 - t)) = fun t ↦ spacePt ((k : ℝ) + 1) 0 (1 - t) from
          funext fun t ↦ by rw [halfTwistPlanePt_def]; simp [h1, h2]]
        exact contDiff_spacePt contDiff_const contDiff_const (contDiff_const.sub contDiff_id)
  disjoint j k hjk t _ s _ heq := by
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq; simp only [spacePt_two] at hz
    obtain rfl : t = s := by linarith
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
    simp only [spacePt_zero, spacePt_one] at hx hy
    exact hjk (halfTwistPlanePt_injective n i t (by ext m; fin_cases m <;> [exact hx; exact hy]))
  start_eq k := by simp only [halfTwistPlanePt_zero, planePt_zero, planePt_one, sub_zero]
  end_eq k := by simp only [halfTwistPlanePt_one, planePt_zero, planePt_one, sub_self]
  z_deriv_neg k t _ := by
    have hfun : (fun s : ℝ ↦ spacePt (halfTwistPlanePt n i s k 0)
        (halfTwistPlanePt n i s k 1) (1 - s) 2) = fun s ↦ 1 - s := by ext s; simp
    rw [hfun, ((hasDerivAt_id' t).const_sub 1).deriv]; norm_num

@[simp] lemma sigma_perm (n : ℕ) (i : Fin (n - 1)) :
    (sigma n i).perm = TauCeti.BraidGroup.transposition i := by unfold sigma; rfl

@[simp] lemma sigma_strand (n : ℕ) (i : Fin (n - 1)) (k : Fin n) (t : ℝ) :
    (sigma n i).strand k t =
      spacePt (halfTwistPlanePt n i t k 0) (halfTwistPlanePt n i t k 1) (1 - t) := by
  unfold sigma; rfl

end SmoothBraid

/-! ### 3. Bounding Box, Elementary Half-Twist Paths, and Artin Relations -/

section ArtinHomotopies

/-- Rectangular planar strip `[1, n] × [-1, 1]` containing `stdConfig n` and all half-twists. -/
def boxSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Set.Icc (1 : ℝ) (n : ℝ) ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1}

lemma mem_boxSet_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ boxSet n ↔ v 0 ∈ Set.Icc (1 : ℝ) (n : ℝ) ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold boxSet; rfl

/-- Ordered configuration space of `n` distinct points inside `boxSet n`. -/
abbrev BoxConfig (n : ℕ) : Type := OrderedConfigurationSpace (↥(boxSet n)) (Fin n)

lemma planePt_mem_boxSet {n : ℕ} {x y : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (n : ℝ))
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) : planePt x y ∈ boxSet n :=
  mem_boxSet_iff.mpr (by simp [hx, hy])

private lemma halfTwistPlanePt_mem_boxSet (n : ℕ) (i : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    halfTwistPlanePt n i t k ∈ boxSet n := by
  have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
    have := k.isLt; exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n)
  have hi_le : (i : ℝ) + 2 ≤ (n : ℝ) := by
    have := i.isLt; exact_mod_cast (by omega : (i : ℕ) + 2 ≤ n)
  have hsin : -1 ≤ Real.sin (Real.pi * t) ∧ Real.sin (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  by_cases h1 : k = TauCeti.BraidGroup.strand i
  · have hx := halfTwistPlanePt_x_mem_Icc n i t (Or.inl h1)
    refine mem_boxSet_iff.mpr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rw [halfTwistPlanePt_def]; simp only [h1, ↓reduceIte, planePt_one]; constructor <;> linarith
  · by_cases h2 : k = TauCeti.BraidGroup.strandSucc i
    · have hx := halfTwistPlanePt_x_mem_Icc n i t (Or.inr h2)
      refine mem_boxSet_iff.mpr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      rw [halfTwistPlanePt_def]
      simp only [(TauCeti.BraidGroup.strand_ne_strandSucc i).symm, h2, ↓reduceIte, planePt_one]
      constructor <;> linarith
    · rw [halfTwistPlanePt_def]; simp only [h1, h2, ↓reduceIte]
      exact planePt_mem_boxSet ⟨le_add_of_nonneg_left (Nat.cast_nonneg _), hk_le⟩
        ⟨by norm_num, by norm_num⟩

/-- Standard collinear basepoint configuration inside `boxSet n`. -/
noncomputable def stdBoxConfig (n : ℕ) : BoxConfig n where
  toFun k := ⟨stdConfig n k, by
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
      have := k.isLt; exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n)
    rw [stdConfig_apply]
    exact planePt_mem_boxSet ⟨le_add_of_nonneg_left (Nat.cast_nonneg _), hk_le⟩
      ⟨by norm_num, by norm_num⟩⟩
  injective' _ _ h := (stdConfig n).injective (congrArg Subtype.val h)

@[simp] lemma stdBoxConfig_apply (n : ℕ) (k : Fin n) :
    (stdBoxConfig n k : EuclideanSpace ℝ (Fin 2)) = stdConfig n k := by unfold stdBoxConfig; rfl

lemma mapOfEmbedding_val_stdBoxConfig (n : ℕ) :
    OrderedConfigurationSpace.mapOfEmbedding IsEmbedding.subtypeVal (stdBoxConfig n) =
      stdConfig n := by ext k; simp

private lemma transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i :=
  inv_eq_iff_mul_eq_one.mpr (TauCeti.BraidGroup.transposition_mul_self i)

/-- Elementary Artin half-twist path inside the bounding box `BoxConfig n`. -/
noncomputable def elemTwistBoxPath {n : ℕ} (i : Fin (n - 1)) :
    Path (stdBoxConfig n) (TauCeti.BraidGroup.transposition i • stdBoxConfig n) where
  toFun u :=
    { toFun := fun k ↦ ⟨halfTwistPlanePt n i u k, halfTwistPlanePt_mem_boxSet n i u k⟩
      injective' := fun _ _ hab ↦ halfTwistPlanePt_injective n i u (congrArg Subtype.val hab) }
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro k
    exact Continuous.subtype_mk (by fun_prop) _
  source' := by ext k m; simp
  target' := by ext k m; simp [OrderedConfigurationSpace.perm_smul_apply, transposition_inv]

@[simp] lemma elemTwistBoxPath_apply {n : ℕ} (i : Fin (n - 1)) (u : unitInterval) (k : Fin n) :
    (elemTwistBoxPath i u k : EuclideanSpace ℝ (Fin 2)) = halfTwistPlanePt n i u k := by
  unfold elemTwistBoxPath; rfl

/-- Elementary Artin half-twist path in `OrderedConfigurationSpace ℝ² (Fin n)`. -/
noncomputable def elemTwistPath {n : ℕ} (i : Fin (n - 1)) :
    Path (stdConfig n) (TauCeti.BraidGroup.transposition i • stdConfig n) :=
  ((elemTwistBoxPath i).map
    (OrderedConfigurationSpace.mapOfEmbedding (I := Fin n) IsEmbedding.subtypeVal).continuous).cast
    (mapOfEmbedding_val_stdBoxConfig n).symm
    (by ext k; simp [OrderedConfigurationSpace.perm_smul_apply])

/-- `elemTwistPath i` coincides with the cross-section path of `SmoothBraid.sigma n i`. -/
theorem elemTwistPath_eq_sigma_toConfigPath {n : ℕ} (i : Fin (n - 1)) :
    elemTwistPath i = (SmoothBraid.sigma n i).toConfigPath.cast rfl
      (by rw [SmoothBraid.sigma_perm, transposition_inv]) := by
  ext u k m
  have hz : (SmoothBraid.sigma n i).zHomeomorph k u = u := Subtype.ext <|
    ((SmoothBraid.sigma n i).zCoord_strictAntiOn k).injOn
      ((SmoothBraid.sigma n i).zHomeomorph k u).2 u.2
      (((SmoothBraid.sigma n i).zCoord_zHomeomorph k u).trans
        (by simp [SmoothBraid.zCoord_def]))
  rw [elemTwistPath, Path.cast_coe, Path.cast_coe, Path.map_coe, Function.comp_apply,
    OrderedConfigurationSpace.mapOfEmbedding_apply, SmoothBraid.toConfigPath_apply, hz]
  fin_cases m <;> simp

private noncomputable def commPlanePt (n : ℕ) (i j : Fin (n - 1)) (t₁ t₂ : ℝ) (k : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  if k = TauCeti.BraidGroup.strand i ∨ k = TauCeti.BraidGroup.strandSucc i then
    halfTwistPlanePt n i t₁ k else halfTwistPlanePt n j t₂ k

private lemma commPlanePt_injective {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (t₁ t₂ : ℝ) :
    Function.Injective (commPlanePt n i j t₁ t₂) := by
  have hcross : ∀ {a' b' : Fin n},
      (a' = TauCeti.BraidGroup.strand i ∨ a' = TauCeti.BraidGroup.strandSucc i) →
      ¬ (b' = TauCeti.BraidGroup.strand i ∨ b' = TauCeti.BraidGroup.strandSucc i) →
      halfTwistPlanePt n i t₁ a' 0 ≠ halfTwistPlanePt n j t₂ b' 0 := fun {a' b'} ha hb heq ↦ by
    have hxa := halfTwistPlanePt_x_mem_Icc n i t₁ ha
    by_cases hbj : b' = TauCeti.BraidGroup.strand j ∨ b' = TauCeti.BraidGroup.strandSucc j
    · have hxb := halfTwistPlanePt_x_mem_Icc n j t₂ hbj
      rcases h with hij | hji
      · exact absurd (by exact_mod_cast hij : (i : ℝ) + 2 ≤ j) (by linarith [hxa.2, hxb.1])
      · exact absurd (by exact_mod_cast hji : (j : ℝ) + 2 ≤ i) (by linarith [hxa.1, hxb.2])
    · push Not at hbj
      have hxbj := (halfTwistPlanePt_x_outside n j t₂ hbj.1 hbj.2).1
      have hbn : (b' : ℕ) ≠ i ∧ (b' : ℕ) ≠ i + 1 :=
        ⟨fun hn ↦ hb (Or.inl (Fin.ext (by rw [TauCeti.BraidGroup.val_strand]; exact hn))),
         fun hn ↦ hb (Or.inr (Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc]; exact hn)))⟩
      rw [heq, hxbj] at hxa; rcases Nat.lt_or_gt_of_ne hbn.1 with hlt | hgt
      · exact absurd (by exact_mod_cast hlt : (b' : ℝ) + 1 ≤ i) (by linarith [hxa.1])
      · exact absurd (by exact_mod_cast (by omega : i + 3 ≤ (b' : ℕ) + 1) : (i : ℝ) + 3 ≤ b' + 1)
          (by linarith [hxa.2])
  intro a b hab
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
  by_cases ha : a = TauCeti.BraidGroup.strand i ∨ a = TauCeti.BraidGroup.strandSucc i <;>
    by_cases hb : b = TauCeti.BraidGroup.strand i ∨ b = TauCeti.BraidGroup.strandSucc i
  · simp only [commPlanePt, ha, hb, ↓reduceIte] at hab; exact halfTwistPlanePt_injective n i t₁ hab
  · exact absurd (by simpa [commPlanePt, ha, hb] using hx) (hcross ha hb)
  · exact absurd (by simpa [commPlanePt, ha, hb] using hx.symm) (hcross hb ha)
  · simp only [commPlanePt, ha, hb, ↓reduceIte] at hab; exact halfTwistPlanePt_injective n j t₂ hab

private lemma path_trans_comm_of_square {X : Type*} [TopologicalSpace X] {a b c d : X}
    (K : unitInterval × unitInterval → X) (hK : Continuous K)
    (p01 : Path a b) (p11 : Path b d) (p02 : Path a c) (p12 : Path c d)
    (h01 : ∀ t, K (0, t) = p02 t) (h11 : ∀ t, K (1, t) = p11 t)
    (h02 : ∀ t, K (t, 0) = p01 t) (h12 : ∀ t, K (t, 1) = p12 t) :
    (p01.trans p11).Homotopic (p02.trans p12) := by
  let p0 : unitInterval → unitInterval := fun u ↦ clampUnit (2 * (u : ℝ))
  let p1 : unitInterval → unitInterval := fun u ↦ clampUnit (2 * (u : ℝ) - 1)
  let mix (s u : unitInterval) (f g : unitInterval → unitInterval) : unitInterval :=
    ⟨(1 - (s : ℝ)) * (f u : ℝ) + (s : ℝ) * (g u : ℝ), by
      constructor <;> nlinarith [s.2.1, s.2.2, (f u).2.1, (f u).2.2, (g u).2.1, (g u).2.2]⟩
  have hmem0 (u : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) : p0 u =
      ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ ∧ p1 u = 0 :=
    ⟨clampUnit_of_mem ⟨by linarith [u.2.1], by linarith⟩, clampUnit_of_le_zero (by linarith)⟩
  have hmem1 (u : unitInterval) (hu : ¬ (u : ℝ) ≤ 1 / 2) : p0 u = 1 ∧ p1 u =
      ⟨2 * (u : ℝ) - 1, by linarith [not_le.mp hu], by linarith [u.2.2]⟩ :=
    ⟨clampUnit_of_one_le (by linarith [not_le.mp hu]),
      clampUnit_of_mem ⟨by linarith [not_le.mp hu], by linarith [u.2.2]⟩⟩
  refine Path.homotopic_of_continuous_square
    (fun su ↦ K (mix su.1 su.2 p0 p1, mix su.1 su.2 p1 p0))
    (hK.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
      (Continuous.subtype_mk (by fun_prop) _)))
    (fun u ↦ by
      rw [show mix 0 u p0 p1 = p0 u from Subtype.ext (by simp [mix]),
        show mix 0 u p1 p0 = p1 u from Subtype.ext (by simp [mix])]
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · rw [(hmem0 u hu).1, (hmem0 u hu).2, h02, Path.trans_apply_of_eq_two_mul p01 p11
          ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ rfl]
      · rw [(hmem1 u hu).1, (hmem1 u hu).2, h11, Path.trans_apply_of_eq_two_mul_sub_one p01 p11
          ⟨2 * (u : ℝ) - 1, by linarith [not_le.mp hu], by linarith [u.2.2]⟩ rfl])
    (fun u ↦ by
      rw [show mix 1 u p0 p1 = p1 u from Subtype.ext (by simp [mix]),
        show mix 1 u p1 p0 = p0 u from Subtype.ext (by simp [mix])]
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · rw [(hmem0 u hu).1, (hmem0 u hu).2, h01, Path.trans_apply_of_eq_two_mul p02 p12
          ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ rfl]
      · rw [(hmem1 u hu).1, (hmem1 u hu).2, h12, Path.trans_apply_of_eq_two_mul_sub_one p02 p12
          ⟨2 * (u : ℝ) - 1, by linarith [not_le.mp hu], by linarith [u.2.2]⟩ rfl])
    (fun s ↦ by
      have h0a : p0 0 = 0 := by simp [p0]
      have h1a : p1 0 = 0 := clampUnit_of_le_zero (by norm_num)
      rw [show mix s 0 p0 p1 = 0 from Subtype.ext (by simp [mix, h0a, h1a]),
        show mix s 0 p1 p0 = 0 from Subtype.ext (by simp [mix, h0a, h1a]), h02, p01.source])
    (fun s ↦ by
      have h0b : p0 1 = 1 := clampUnit_of_one_le (by norm_num)
      have h1b : p1 1 = 1 := by norm_num [p1]
      rw [show mix s 1 p0 p1 = 1 from Subtype.ext (by simp [mix, h0b, h1b]),
        show mix s 1 p1 p0 = 1 from Subtype.ext (by simp [mix, h0b, h1b]), h12, p12.target])

private lemma elemTwistBoxPath_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    ((elemTwistBoxPath i).trans ((elemTwistBoxPath j).map
      (continuous_const_smul (TauCeti.BraidGroup.transposition i)))).Homotopic
      (((elemTwistBoxPath j).trans ((elemTwistBoxPath i).map
        (continuous_const_smul (TauCeti.BraidGroup.transposition j)))).cast rfl (by
          rw [← mul_smul, ← mul_smul,
            TauCeti.BraidGroup.transposition_mul_transposition_comm h])) := by
  have hnodup := TauCeti.BraidGroup.nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hnodup
  let K : unitInterval × unitInterval → BoxConfig n := fun p ↦
    { toFun := fun k ↦ ⟨commPlanePt n i j p.1 p.2 k, by
        unfold commPlanePt; split_ifs <;> exact halfTwistPlanePt_mem_boxSet n _ _ k⟩
      injective' := fun _ _ hab ↦ commPlanePt_injective h p.1 p.2 (congrArg Subtype.val hab) }
  have hK_cont : Continuous K := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro k
    refine Continuous.subtype_mk ?_ _; unfold commPlanePt; split_ifs <;> fun_prop
  have heq : TauCeti.BraidGroup.transposition i • TauCeti.BraidGroup.transposition j •
      stdBoxConfig n = TauCeti.BraidGroup.transposition j •
      TauCeti.BraidGroup.transposition i • stdBoxConfig n := by
    rw [← mul_smul, ← mul_smul, TauCeti.BraidGroup.transposition_mul_transposition_comm h]
  refine path_trans_comm_of_square K hK_cont (elemTwistBoxPath i)
    ((elemTwistBoxPath j).map (continuous_const_smul _)) (elemTwistBoxPath j)
    (((elemTwistBoxPath i).map (continuous_const_smul _)).cast rfl heq) ?_ ?_ ?_ ?_
  · intro t₂; ext k m; change commPlanePt n i j 0 t₂ k m = halfTwistPlanePt n j t₂ k m
    rw [commPlanePt]; split_ifs with hk
    · have hnj : k ≠ TauCeti.BraidGroup.strand j ∧ k ≠ TauCeti.BraidGroup.strandSucc j := by
        rcases hk with rfl | rfl <;> exact ⟨fun h' ↦ by simp_all, fun h' ↦ by simp_all⟩
      rw [halfTwistPlanePt_zero, halfTwistPlanePt_def]; simp [hnj.1, hnj.2]
    · rfl
  · intro t₂; ext k m
    rw [Path.map_coe, Function.comp_apply, OrderedConfigurationSpace.perm_smul_apply,
      transposition_inv]
    change commPlanePt n i j 1 t₂ k m =
      halfTwistPlanePt n j t₂ (TauCeti.BraidGroup.transposition i k) m
    rw [commPlanePt]; split_ifs with hk
    · have hsw : TauCeti.BraidGroup.transposition i k ≠ TauCeti.BraidGroup.strand j ∧
          TauCeti.BraidGroup.transposition i k ≠ TauCeti.BraidGroup.strandSucc j := by
        rcases hk with rfl | rfl <;>
          simp only [TauCeti.BraidGroup.transposition_apply_strand,
            TauCeti.BraidGroup.transposition_apply_strandSucc] <;>
          exact ⟨fun h' ↦ by simp_all, fun h' ↦ by simp_all⟩
      rw [halfTwistPlanePt_one, halfTwistPlanePt_def]; simp [hsw.1, hsw.2]
    · rw [TauCeti.BraidGroup.transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne (mt Or.inl hk) (mt Or.inr hk)]
  · intro t₁; ext k m; change commPlanePt n i j t₁ 0 k m = halfTwistPlanePt n i t₁ k m
    rw [commPlanePt]; split_ifs with hk
    · rfl
    · rw [halfTwistPlanePt_zero, halfTwistPlanePt_def]; simp [mt Or.inl hk, mt Or.inr hk]
  · intro t₁; ext k m
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply,
      OrderedConfigurationSpace.perm_smul_apply, transposition_inv]
    change commPlanePt n i j t₁ 1 k m =
      halfTwistPlanePt n i t₁ (TauCeti.BraidGroup.transposition j k) m
    rw [commPlanePt]; split_ifs with hk
    · have hfix : TauCeti.BraidGroup.transposition j k = k := by
        rw [TauCeti.BraidGroup.transposition_eq_swap]
        apply Equiv.swap_apply_of_ne_of_ne <;> rcases hk with rfl | rfl <;> intro h' <;> simp_all
      rw [hfix]
    · have hsw : TauCeti.BraidGroup.transposition j k ≠ TauCeti.BraidGroup.strand i ∧
          TauCeti.BraidGroup.transposition j k ≠ TauCeti.BraidGroup.strandSucc i := by
        rw [TauCeti.BraidGroup.transposition_eq_swap]
        by_cases hj : k = TauCeti.BraidGroup.strand j ∨ k = TauCeti.BraidGroup.strandSucc j
        · rcases hj with rfl | rfl <;>
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
            exact ⟨fun h' ↦ by simp_all, fun h' ↦ by simp_all⟩
        · rw [Equiv.swap_apply_of_ne_of_ne (mt Or.inl hj) (mt Or.inr hj)]
          exact ⟨mt Or.inl hk, mt Or.inr hk⟩
      rw [halfTwistPlanePt_one, halfTwistPlanePt_def]; simp [hsw.1, hsw.2]

private def box3Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 ∈ Set.Icc (-1 : ℝ) 1}

private abbrev SubConfig3 : Type := OrderedConfigurationSpace (↥box3Set) (Fin 3)

private lemma planePt_mem_box3 {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) : planePt x y ∈ box3Set := by
  simp only [box3Set, Set.mem_ofPred_eq, planePt_zero, planePt_one]; exact ⟨hx, hy⟩

private lemma convex_box3 {s : unitInterval} {v w : ↥box3Set} :
    (1 - (s : ℝ)) • v.1 + (s : ℝ) • w.1 ∈ box3Set := by
  have hs0 := s.2.1; have hs1 := s.2.2
  have hv1 := v.2.1; have hv2 := v.2.2; have hw1 := w.2.1; have hw2 := w.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [hv1.1, hv1.2, hv2.1, hv2.2, hw1.1, hw1.2, hw2.1, hw2.2]

private lemma fin3_inj_of {f : Fin 3 → ↥box3Set}
    (h01 : (f 0).1 ≠ (f 1).1) (h02 : (f 0).1 ≠ (f 2).1) (h12 : (f 1).1 ≠ (f 2).1) :
    Function.Injective f := fun a b hab ↦ by
  have h := congrArg Subtype.val hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h h01 | exact absurd h h02 | exact absurd h h12 |
      exact absurd h.symm h01 | exact absurd h.symm h02 | exact absurd h.symm h12

private noncomputable def base3 : SubConfig3 where
  toFun k := ⟨planePt ((k : ℝ) - 1) 0, planePt_mem_box3
    ⟨by fin_cases k <;> norm_num, by fin_cases k <;> norm_num⟩ ⟨by norm_num, by norm_num⟩⟩
  injective' := fin3_inj_of
    (fun h ↦ by have := congrArg (· 0) h; simp [planePt_zero] at this)
    (fun h ↦ by have := congrArg (· 0) h; simp [planePt_zero] at this; norm_num at this)
    (fun h ↦ by have := congrArg (· 0) h; simp [planePt_zero] at this; norm_num at this)

private lemma base3_apply (k : Fin 3) : (base3 k).1 = planePt ((k : ℝ) - 1) 0 := rfl
private lemma base3_0 : (base3 0).1 = planePt (-1) 0 := by simp [base3_apply]
private lemma base3_1 : (base3 1).1 = planePt 0 0 := by simp [base3_apply]
private lemma base3_2 : (base3 2).1 = planePt 1 0 := by
  rw [base3_apply]; exact congrArg (planePt · 0) (by norm_num)

private noncomputable def s0Pt (t : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt (-1 / 2 - 1 / 2 * Real.cos (Real.pi * t)) (1 / 2 * Real.sin (Real.pi * t))
  | 1 => planePt (-1 / 2 + 1 / 2 * Real.cos (Real.pi * t)) (-(1 / 2 * Real.sin (Real.pi * t)))
  | 2 => planePt 1 0

private lemma s0Pt_mem_box3 (t : ℝ) (k : Fin 3) : s0Pt t k ∈ box3Set := by
  have hc : -1 ≤ Real.cos (Real.pi * t) ∧ Real.cos (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hs : -1 ≤ Real.sin (Real.pi * t) ∧ Real.sin (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  fin_cases k <;> simp only [s0Pt] <;>
    exact planePt_mem_box3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

private noncomputable def rotPt (t : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => planePt (-Real.cos (Real.pi * t)) (Real.sin (Real.pi * t))
  | 1 => planePt 0 0
  | 2 => planePt (Real.cos (Real.pi * t)) (-Real.sin (Real.pi * t))

private lemma rotPt_mem_box3 (t : ℝ) (k : Fin 3) : rotPt t k ∈ box3Set := by
  have hc : -1 ≤ Real.cos (Real.pi * t) ∧ Real.cos (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hs : -1 ≤ Real.sin (Real.pi * t) ∧ Real.sin (Real.pi * t) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  fin_cases k <;> simp only [rotPt] <;>
    exact planePt_mem_box3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

private noncomputable def s0Path : Path base3 (Equiv.swap (0 : Fin 3) 1 • base3) where
  toFun u := ⟨fun k ↦ ⟨s0Pt u k, s0Pt_mem_box3 u k⟩, fin3_inj_of
    (fun h ↦ sin_cos_circle_ne (by have := congrArg (· 0) h; simp [s0Pt] at this; linarith)
      (by have := congrArg (· 1) h; simp [s0Pt] at this; linarith))
    (fun h ↦ by have := congrArg (· 0) h; simp [s0Pt] at this
                linarith [Real.neg_one_le_cos (Real.pi * u), Real.cos_le_one (Real.pi * u)])
    (fun h ↦ by have := congrArg (· 0) h; simp [s0Pt] at this
                linarith [Real.neg_one_le_cos (Real.pi * u), Real.cos_le_one (Real.pi * u)])⟩
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro k
    fin_cases k <;> exact Continuous.subtype_mk (continuous_planePt (by fun_prop) (by fun_prop)) _
  source' := by
    ext k m; change s0Pt 0 k m = (base3 k).1 m
    fin_cases k <;> fin_cases m <;> simp [s0Pt, base3_0, base3_1, base3_2]; all_goals norm_num
  target' := by
    ext k m; rw [OrderedConfigurationSpace.perm_smul_apply]
    change s0Pt 1 k m = (base3 ((Equiv.swap (0 : Fin 3) 1)⁻¹ k)).1 m
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    fin_cases k <;> fin_cases m <;> simp [s0Pt, h2, base3_0, base3_1, base3_2]; all_goals norm_num

private noncomputable def rotPath : Path base3 (Equiv.swap (0 : Fin 3) 2 • base3) where
  toFun u := ⟨fun k ↦ ⟨rotPt u k, rotPt_mem_box3 u k⟩, fin3_inj_of
    (fun h ↦ sin_cos_circle_ne (by have := congrArg (· 0) h; simp [rotPt] at this; linarith)
      (by have := congrArg (· 1) h; simp [rotPt] at this; linarith))
    (fun h ↦ sin_cos_circle_ne (by have := congrArg (· 0) h; simp [rotPt] at this; linarith)
      (by have := congrArg (· 1) h; simp [rotPt] at this; linarith))
    (fun h ↦ sin_cos_circle_ne (by have := congrArg (· 0) h; simp [rotPt] at this; linarith)
      (by have := congrArg (· 1) h; simp [rotPt] at this; linarith))⟩
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro k
    fin_cases k <;> exact Continuous.subtype_mk (continuous_planePt (by fun_prop) (by fun_prop)) _
  source' := by
    ext k m; change rotPt 0 k m = (base3 k).1 m
    fin_cases k <;> fin_cases m <;> simp [rotPt, base3_0, base3_1, base3_2]
  target' := by
    ext k m; rw [OrderedConfigurationSpace.perm_smul_apply]
    change rotPt 1 k m = (base3 ((Equiv.swap (0 : Fin 3) 2)⁻¹ k)).1 m
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    fin_cases k <;> fin_cases m <;> simp [rotPt, h1, base3_0, base3_1, base3_2]

private lemma s0Path_val (u : unitInterval) (k : Fin 3) : (s0Path u k).1 = s0Pt u k := rfl
private lemma rotPath_val (u : unitInterval) (k : Fin 3) : (rotPath u k).1 = rotPt u k := rfl

private noncomputable def negBox3 : ↥box3Set ≃ₜ ↥box3Set where
  toFun v := ⟨-v.1, ⟨⟨by simp; linarith [v.2.1.2], by simp; linarith [v.2.1.1]⟩,
    ⟨by simp; linarith [v.2.2.2], by simp; linarith [v.2.2.1]⟩⟩⟩
  invFun v := ⟨-v.1, ⟨⟨by simp; linarith [v.2.1.2], by simp; linarith [v.2.1.1]⟩,
    ⟨by simp; linarith [v.2.2.2], by simp; linarith [v.2.2.1]⟩⟩⟩
  left_inv v := Subtype.ext (neg_neg v.1)
  right_inv v := Subtype.ext (neg_neg v.1)
  continuous_toFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

private noncomputable def invSym : SubConfig3 ≃ₜ SubConfig3 :=
  (OrderedConfigurationSpace.congrHomeomorph negBox3).trans
    (OrderedConfigurationSpace.reindexHomeomorph (Equiv.swap (0 : Fin 3) 2))

private lemma invSym_apply (q : SubConfig3) (k : Fin 3) :
    (invSym q k).1 = -(q (Equiv.swap (0 : Fin 3) 2 k)).1 := by
  simp [invSym, OrderedConfigurationSpace.reindexHomeomorph_apply,
    OrderedConfigurationSpace.reindex_apply, OrderedConfigurationSpace.congrHomeomorph_apply,
    negBox3]

private lemma invSym_smul (τ : Equiv.Perm (Fin 3)) (q : SubConfig3) :
    invSym (τ • q) = (Equiv.swap 0 2 * τ * Equiv.swap 0 2) • invSym q := by
  ext k m; simp [invSym_apply, OrderedConfigurationSpace.perm_smul_apply, mul_assoc]

private lemma invSym_base3 : invSym base3 = base3 := by
  ext k m; rw [invSym_apply]
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  fin_cases k <;> fin_cases m <;> simp [h1, base3_0, base3_1, base3_2]

private noncomputable def s1Path : Path base3 (Equiv.swap (1 : Fin 3) 2 • base3) :=
  (s0Path.map invSym.continuous).cast invSym_base3.symm (by
    rw [invSym_smul, invSym_base3]
    have hsw : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 1 2 := by
      decide
    rw [hsw])

private lemma s1Path_val (u : unitInterval) (k : Fin 3) :
    (s1Path u k).1 = -(s0Pt u (Equiv.swap (0 : Fin 3) 2 k)) := by
  simp [s1Path, invSym_apply, s0Path_val]

private lemma invSym_rot (u : unitInterval) : invSym (rotPath u) = rotPath u := by
  ext k m; rw [invSym_apply, rotPath_val, rotPath_val]
  have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  fin_cases k <;> fin_cases m <;> simp [rotPt, h1]

private noncomputable def p23Path :
    Path (Equiv.swap (0 : Fin 3) 1 • base3) (Equiv.swap (0 : Fin 3) 2 • base3) :=
  ((s1Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1))).trans
    ((s0Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))).cast
      (mul_smul _ _ _).symm (mul_smul _ _ _).symm)).cast rfl (by
    rw [← mul_smul, ← mul_smul]
    have hsw : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 0 2 := by
      decide
    rw [hsw])

private noncomputable def lhs3Path : Path base3 (Equiv.swap (0 : Fin 3) 2 • base3) :=
  s0Path.trans p23Path

private lemma lhs3Path_val_le (u : unitInterval) (hu : (u : ℝ) ≤ 1 / 2) (k : Fin 3) :
    (lhs3Path u k).1 = s0Pt (2 * u) k := by
  rw [lhs3Path, Path.trans_apply_of_eq_two_mul s0Path p23Path
    ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ rfl]; rfl

private lemma lhs3Path_val_mid (u : unitInterval) (hu1 : ¬ (u : ℝ) ≤ 1 / 2)
    (hu2 : (u : ℝ) ≤ 3 / 4) (k : Fin 3) :
    (lhs3Path u k).1 = -(s0Pt (4 * u - 2) (Equiv.swap (0 : Fin 3) 2 (Equiv.swap 0 1 k))) := by
  let v : unitInterval := ⟨2 * (u : ℝ) - 1, by linarith [not_le.mp hu1], by linarith [u.2.2]⟩
  let w : unitInterval := ⟨4 * (u : ℝ) - 2, by linarith [not_le.mp hu1], by linarith⟩
  have h1 := Path.trans_apply_of_eq_two_mul_sub_one s0Path p23Path v rfl
  have h2 := Path.trans_apply_of_eq_two_mul (u := v)
    (s1Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1)))
    ((s0Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))).cast
      (mul_smul _ _ _).symm (mul_smul _ _ _).symm) w (by dsimp [v, w]; ring)
  change ((s0Path.trans p23Path) u k).1 = _
  rw [h1, p23Path, Path.cast_coe, h2]
  simp [Path.map_coe, OrderedConfigurationSpace.perm_smul_apply, s1Path_val, w]

private lemma lhs3Path_val_gt (u : unitInterval) (hu2 : ¬ (u : ℝ) ≤ 3 / 4) (k : Fin 3) :
    (lhs3Path u k).1 = s0Pt (4 * u - 3)
      (((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ : Equiv.Perm (Fin 3)) k) := by
  let v : unitInterval := ⟨2 * (u : ℝ) - 1, by linarith [not_le.mp hu2], by linarith [u.2.2]⟩
  let w : unitInterval := ⟨4 * (u : ℝ) - 3, by linarith [not_le.mp hu2], by linarith [u.2.2]⟩
  have h1 := Path.trans_apply_of_eq_two_mul_sub_one s0Path p23Path v rfl
  have h2 := Path.trans_apply_of_eq_two_mul_sub_one (u := v)
    (s1Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1)))
    ((s0Path.map (continuous_const_smul (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2))).cast
      (mul_smul _ _ _).symm (mul_smul _ _ _).symm) w (by dsimp [v, w]; ring)
  change ((s0Path.trans p23Path) u k).1 = _
  rw [h1, p23Path, Path.cast_coe, h2]
  simp [Path.map_coe, OrderedConfigurationSpace.perm_smul_apply, s0Path_val, w]

private lemma lhs3_homotopic_rotPath :
    (Path.Homotopic.Quotient.mk s0Path).trans
      (quotSmul (Equiv.swap (0 : Fin 3) 1)
        ((Path.Homotopic.Quotient.mk s1Path).trans
          (quotSmul (Equiv.swap (1 : Fin 3) 2) (Path.Homotopic.Quotient.mk s0Path)))) =
      (Path.Homotopic.Quotient.mk rotPath).cast rfl (by
        rw [← mul_smul, ← mul_smul]
        have hsw : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 0 2 := by
          decide
        rw [hsw]) := by
  let Hfun (s u : unitInterval) (k : Fin 3) : ↥box3Set :=
    ⟨(1 - (s : ℝ)) • (lhs3Path u k).1 + (s : ℝ) • (rotPath u k).1, convex_box3⟩
  have hsw_01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hsw_01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hsw_01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hsw_02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have hsw_02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have hsw_02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have Hinj : ∀ s u : unitInterval, Function.Injective (Hfun s u) := fun s u ↦ by
    rcases eq_or_lt_of_le s.2.1 with hs0 | hspos
    · have hs0' : s = 0 := Subtype.ext hs0.symm
      exact fun a b hab ↦ (lhs3Path u).injective (Subtype.ext (by
        simpa [Hfun, hs0'] using congrArg Subtype.val hab))
    rcases eq_or_lt_of_le u.2.1 with hu0 | hupos
    · have hu0' : u = 0 := Subtype.ext hu0.symm; subst hu0'
      exact fun a b hab ↦ base3.injective (Subtype.ext (by
        have hv : ∀ k, (Hfun s 0 k).1 = (base3 k).1 := fun k ↦ by
          dsimp [Hfun]; rw [lhs3Path.source, rotPath.source, ← add_smul]; simp
        simpa [hv] using congrArg Subtype.val hab))
    rcases eq_or_lt_of_le u.2.2 with hu1' | hult
    · have hu1'' : u = 1 := Subtype.ext hu1'; subst hu1''
      exact fun a b hab ↦ (Equiv.swap (0 : Fin 3) 2 • base3).injective (Subtype.ext (by
        have hv : ∀ k, (Hfun s 1 k).1 = ((Equiv.swap (0 : Fin 3) 2 • base3) k).1 := fun k ↦ by
          dsimp [Hfun]; rw [lhs3Path.target, rotPath.target, ← add_smul]; simp
        simpa [hv] using congrArg Subtype.val hab))
    have hs1 := s.2.2
    have hsin_u : 0 < Real.sin (Real.pi * (u : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hupos) (by nlinarith [Real.pi_pos, hult])
    have hs0y : 0 < s * Real.sin (Real.pi * u) := mul_pos hspos hsin_u
    by_cases hu1 : (u : ℝ) ≤ 1 / 2
    · have hL := lhs3Path_val_le u hu1
      have hsin2 : 0 ≤ Real.sin (Real.pi * (2 * (u : ℝ))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith [u.2.1]))
          (by nlinarith [Real.pi_pos, hu1])
      have hcos_u : 0 ≤ Real.cos (Real.pi * (u : ℝ)) := Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, u.2.1], by nlinarith [Real.pi_pos, hu1]⟩
      have hcos2 := Real.cos_le_one (Real.pi * (2 * (u : ℝ)))
      have h1s0 : 0 ≤ (1 - (s : ℝ)) * (1 / 2 * Real.sin (Real.pi * (2 * u))) :=
        mul_nonneg (sub_nonneg.mpr hs1) (mul_nonneg (by norm_num) hsin2)
      refine fin3_inj_of ?_ ?_ ?_
      · intro h; have hy := congrArg (· 1) h; simp [Hfun, hL, rotPath_val, s0Pt, rotPt] at hy
        linarith
      · intro h; have hy := congrArg (· 1) h; simp [Hfun, hL, rotPath_val, s0Pt, rotPt] at hy
        linarith
      · intro h; have hx := congrArg (· 0) h; have hy := congrArg (· 1) h
        rcases eq_or_lt_of_le hs1 with hs1' | hslt
        · simp [Hfun, hL, rotPath_val, s0Pt, rotPt, hs1'] at hy; linarith
        · have h1 : (1 - (s : ℝ)) * (-1 / 2 + 1 / 2 * Real.cos (Real.pi * (2 * u))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (by linarith)
          have h2 : 0 < (1 - (s : ℝ)) * 1 + (s : ℝ) * Real.cos (Real.pi * u) :=
            add_pos_of_pos_of_nonneg (by linarith [sub_pos.mpr hslt])
              (mul_nonneg hspos.le hcos_u)
          simp [Hfun, hL, rotPath_val, s0Pt, rotPt] at hx
          linarith
    · by_cases hu2 : (u : ℝ) ≤ 3 / 4
      · have hL := lhs3Path_val_mid u hu1 hu2
        have hsin4 : 0 ≤ Real.sin (Real.pi * (4 * (u : ℝ) - 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (by linarith [not_le.mp hu1]))
            (by nlinarith [Real.pi_pos, hu2])
        have h1s0 : 0 ≤ (1 - (s : ℝ)) * (1 / 2 * Real.sin (Real.pi * (4 * u - 2))) :=
          mul_nonneg (sub_nonneg.mpr hs1) (mul_nonneg (by norm_num) hsin4)
        refine fin3_inj_of ?_ ?_ ?_ <;> intro h <;> have hy := congrArg (· 1) h <;>
          simp [Hfun, hL, rotPath_val, s0Pt, rotPt, hsw_01_0, hsw_01_1, hsw_01_2,
            hsw_02_0, hsw_02_1, hsw_02_2] at hy <;> linarith
      · have hL := lhs3Path_val_gt u hu2
        have hcos_u : Real.cos (Real.pi * (u : ℝ)) < 0 := by
          rw [← Real.cos_pi_div_two]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos, u.2.2]) (by nlinarith [Real.pi_pos, not_le.mp hu2])
        have hcos4 := Real.neg_one_le_cos (Real.pi * (4 * (u : ℝ) - 3))
        have hsin4 : 0 ≤ Real.sin (Real.pi * (4 * (u : ℝ) - 3)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg Real.pi_pos.le (by linarith [not_le.mp hu2]))
            (by nlinarith [Real.pi_pos, u.2.2])
        have h1s0 : 0 ≤ (1 - (s : ℝ)) * (1 / 2 * Real.sin (Real.pi * (4 * u - 3))) :=
          mul_nonneg (sub_nonneg.mpr hs1) (mul_nonneg (by norm_num) hsin4)
        have h1sx : (1 - (s : ℝ)) * (-1 / 2 - 1 / 2 * Real.cos (Real.pi * (4 * u - 3))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs1) (by linarith)
        have hs0x : s * Real.cos (Real.pi * u) < 0 := mul_neg_of_pos_of_neg hspos hcos_u
        have hinv0 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 0 = 2 :=
          by decide
        have hinv1 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 1 = 0 :=
          by decide
        have hinv2 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ : Equiv.Perm (Fin 3)) 2 = 1 :=
          by decide
        have hL0 : (lhs3Path u 0).1 = s0Pt (4 * u - 3) 2 := by rw [hL 0, hinv0]
        have hL1 : (lhs3Path u 1).1 = s0Pt (4 * u - 3) 0 := by rw [hL 1, hinv1]
        have hL2 : (lhs3Path u 2).1 = s0Pt (4 * u - 3) 1 := by rw [hL 2, hinv2]
        refine fin3_inj_of ?_ ?_ ?_
        · intro h; have hx := congrArg (· 0) h
          simp [Hfun, hL0, hL1, rotPath_val, s0Pt, rotPt] at hx; linarith [hs1, hs0x, h1sx]
        · intro h; have hy := congrArg (· 1) h
          simp [Hfun, hL0, hL2, rotPath_val, s0Pt, rotPt] at hy; linarith
        · intro h; have hy := congrArg (· 1) h
          simp [Hfun, hL1, hL2, rotPath_val, s0Pt, rotPt] at hy; linarith
  have h1 : lhs3Path.Homotopic rotPath :=
    Path.homotopic_of_continuous_square (fun su ↦ ⟨Hfun su.1 su.2, Hinj su.1 su.2⟩)
      (by
        rw [OrderedConfigurationSpace.continuous_iff]; intro k
        refine Continuous.subtype_mk (Continuous.add
          (Continuous.smul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
            (continuous_subtype_val.comp ((OrderedConfigurationSpace.continuous_eval k).comp
              (lhs3Path.continuous.comp continuous_snd))))
          (Continuous.smul (continuous_subtype_val.comp continuous_fst)
            (continuous_subtype_val.comp ((OrderedConfigurationSpace.continuous_eval k).comp
              (rotPath.continuous.comp continuous_snd))))) _)
      (fun u ↦ by ext k m; simp [Hfun]) (fun u ↦ by ext k m; simp [Hfun])
      (fun s ↦ by ext k m; simp [Hfun, lhs3Path.source, rotPath.source]; ring)
      (fun s ↦ by ext k m; simp [Hfun, lhs3Path.target, rotPath.target]; ring)
  have hq : Path.Homotopic.Quotient.mk lhs3Path = Path.Homotopic.Quotient.mk rotPath :=
    Path.Homotopic.Quotient.eq.mpr h1
  have hlhs_eq : (Path.Homotopic.Quotient.mk s0Path).trans
      (quotSmul (Equiv.swap (0 : Fin 3) 1)
        ((Path.Homotopic.Quotient.mk s1Path).trans
          (quotSmul (Equiv.swap (1 : Fin 3) 2) (Path.Homotopic.Quotient.mk s0Path)))) =
      (Path.Homotopic.Quotient.mk lhs3Path).cast rfl (by
        rw [← mul_smul, ← mul_smul]
        have hsw : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 0 2 := by
          decide
        rw [hsw]) := by
    rw [quotSmul_trans, quotSmul_quotSmul, quotSmul_def, quotSmul_def]
    simp only [lhs3Path, p23Path, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans]
    exact congrArg Path.Homotopic.Quotient.mk (by ext u k m; simp [Path.trans_apply])
  rw [hlhs_eq, hq]

private noncomputable def shiftBox3 {n : ℕ} (i : Fin (n - 2)) (v : ↥box3Set) : ↥(boxSet n) :=
  ⟨planePt (v.1 0 + ((i : ℝ) + 2)) (v.1 1), by
    have hi : (i : ℝ) + 3 ≤ (n : ℝ) := by
      have := i.isLt; exact_mod_cast (by omega : (i : ℕ) + 3 ≤ n)
    exact planePt_mem_boxSet ⟨by linarith [v.2.1.1, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ i)],
      by linarith [v.2.1.2]⟩ v.2.2⟩

@[simp] private lemma shiftBox3_coe {n : ℕ} (i : Fin (n - 2)) (v : ↥box3Set) :
    (shiftBox3 i v : EuclideanSpace ℝ (Fin 2)) = planePt (v.1 0 + ((i : ℝ) + 2)) (v.1 1) := rfl

private noncomputable def lift3Fun {n : ℕ} (i : Fin (n - 2)) (q : SubConfig3) (k : Fin n) :
    ↥(boxSet n) :=
  if hk : (i : ℕ) ≤ k ∧ (k : ℕ) ≤ (i : ℕ) + 2 then
    shiftBox3 i (q ⟨(k : ℕ) - i, by omega⟩)
  else ⟨planePt ((k : ℝ) + 1) 0, by
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) := by
      have := k.isLt; exact_mod_cast (by omega : (k : ℕ) + 1 ≤ n)
    exact planePt_mem_boxSet ⟨le_add_of_nonneg_left (Nat.cast_nonneg _), hk'⟩
      ⟨by norm_num, by norm_num⟩⟩

private lemma lift3_inj {n : ℕ} (i : Fin (n - 2)) (q : SubConfig3) :
    Function.Injective (lift3Fun i q) := fun a b hab ↦ by
  have hshift_inj : ∀ c d : Fin 3, shiftBox3 i (q c) = shiftBox3 i (q d) → c = d :=
    fun c d hcd ↦ q.injective (Subtype.ext <| by
      ext m; fin_cases m
      · have h0 := congrArg (fun v : ↥(boxSet n) ↦ v.1 0) hcd
        simp only [shiftBox3, planePt_zero] at h0; change (q c).1 0 = (q d).1 0; linarith
      · have h1 := congrArg (fun v : ↥(boxSet n) ↦ v.1 1) hcd
        simp only [shiftBox3, planePt_one] at h1; exact h1)
  have hcross : ∀ v : ↥box3Set, ∀ y : Fin n, ¬ ((i : ℕ) ≤ y ∧ (y : ℕ) ≤ (i : ℕ) + 2) →
      (shiftBox3 i v).1 0 ≠ (y : ℝ) + 1 := fun v y hy heq ↦ by
    have hx0 := v.2.1; simp only [shiftBox3, planePt_zero] at heq
    rcases Nat.lt_or_ge (y : ℕ) i with hlt | hge
    · have : (y : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
      linarith [hx0.1]
    · have : (i : ℝ) + 4 ≤ (y : ℝ) + 1 := by exact_mod_cast (by omega : (i : ℕ) + 4 ≤ y + 1)
      linarith [hx0.2]
  have hx := congrArg (fun v : ↥(boxSet n) ↦ v.1 0) hab
  unfold lift3Fun at hab hx; split_ifs at hab hx with ha hb hb'
  · have hfin := congrArg Fin.val (hshift_inj _ _ hab); dsimp at hfin; exact Fin.ext (by omega)
  · simp only [planePt_zero] at hx; exact absurd hx (hcross _ b hb)
  · simp only [planePt_zero] at hx; exact absurd hx.symm (hcross _ a ha)
  · simp only [planePt_zero] at hx; exact Fin.ext (by exact_mod_cast (by linarith : (a : ℝ) = b))

private noncomputable def lift3 {n : ℕ} (i : Fin (n - 2)) : C(SubConfig3, BoxConfig n) where
  toFun q := ⟨lift3Fun i q, lift3_inj i q⟩
  continuous_toFun := by
    rw [OrderedConfigurationSpace.continuous_iff]; intro k; refine Continuous.subtype_mk ?_ _
    change Continuous (fun q : SubConfig3 ↦ (lift3Fun i q k).1)
    dsimp only [lift3Fun]; split_ifs
    · exact continuous_planePt
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (OrderedConfigurationSpace.continuous_eval _))).add
          continuous_const)
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (OrderedConfigurationSpace.continuous_eval _)))
    · exact continuous_const

private lemma lift3_apply {n : ℕ} (i : Fin (n - 2)) (q : SubConfig3) (k : Fin n) :
    lift3 i q k = lift3Fun i q k := rfl

private lemma lift3_base {n : ℕ} (i : Fin (n - 2)) : lift3 i base3 = stdBoxConfig n := by
  ext k m; simp only [lift3_apply, lift3Fun, shiftBox3, stdBoxConfig_apply, stdConfig_apply]
  split_ifs with hk
  · have hcast : ((⟨(k : ℕ) - i, by omega⟩ : Fin 3) : ℝ) = (k : ℝ) - i := by
      rw [← Nat.cast_sub hk.1]
    fin_cases m
    · simp [base3_apply, hcast, planePt_zero]; ring
    · simp [base3_apply, planePt_one]
  · rfl

private lemma lift3_smul_01 {n : ℕ} {i : Fin (n - 1)} (i3 : Fin (n - 2)) (hi : (i : ℕ) = i3)
    (q : SubConfig3) :
    lift3 i3 (Equiv.swap (0 : Fin 3) 1 • q) =
      (TauCeti.BraidGroup.transposition i)⁻¹ • lift3 i3 q := by
  ext k : 1; apply Subtype.ext
  rw [lift3_apply, OrderedConfigurationSpace.perm_smul_apply, inv_inv, lift3_apply]
  dsimp only [lift3Fun]
  have hv := TauCeti.BraidGroup.val_transposition_apply i k
  split_ifs with h1 h2 h2
  · rw [OrderedConfigurationSpace.perm_smul_apply, Equiv.swap_inv]
    refine congrArg (fun x : Fin 3 ↦ (shiftBox3 i3 (q x)).1) ?_
    let a : Fin 3 := ⟨(k : ℕ) - i3, by omega⟩
    change Equiv.swap (0 : Fin 3) 1 a = ⟨(TauCeti.BraidGroup.transposition i k : ℕ) - i3, by omega⟩
    rcases (by omega : (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2) with hk | hk | hk
    · have ha : a = 0 := Fin.ext (by dsimp [a]; omega)
      have hv0 : (TauCeti.BraidGroup.transposition i k : ℕ) = i + 1 := by simpa [hk] using hv
      rw [ha, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide]; exact Fin.ext (by dsimp; omega)
    · have ha : a = 1 := Fin.ext (by dsimp [a]; omega)
      have hv1 : (TauCeti.BraidGroup.transposition i k : ℕ) = i := by split_ifs at hv <;> omega
      rw [ha, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; exact Fin.ext (by dsimp; omega)
    · have ha : a = 2 := Fin.ext (by dsimp [a]; omega)
      have hv2 : (TauCeti.BraidGroup.transposition i k : ℕ) = i + 2 := by split_ifs at hv <;> omega
      rw [ha, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; exact Fin.ext (by dsimp; omega)
  · exfalso; split_ifs at hv <;> omega
  · exfalso; split_ifs at hv <;> omega
  · have hfix : (TauCeti.BraidGroup.transposition i k : ℕ) = k := by split_ifs at hv <;> omega
    ext m; fin_cases m <;> simp [planePt_zero, planePt_one, hfix]

private lemma lift3_smul_12 {n : ℕ} {j : Fin (n - 1)} (i3 : Fin (n - 2)) (hj : (j : ℕ) = i3 + 1)
    (q : SubConfig3) :
    lift3 i3 (Equiv.swap (1 : Fin 3) 2 • q) =
      (TauCeti.BraidGroup.transposition j)⁻¹ • lift3 i3 q := by
  ext k : 1; apply Subtype.ext
  rw [lift3_apply, OrderedConfigurationSpace.perm_smul_apply, inv_inv, lift3_apply]
  dsimp only [lift3Fun]
  have hv := TauCeti.BraidGroup.val_transposition_apply j k
  split_ifs with h1 h2 h2
  · rw [OrderedConfigurationSpace.perm_smul_apply, Equiv.swap_inv]
    refine congrArg (fun x : Fin 3 ↦ (shiftBox3 i3 (q x)).1) ?_
    let a : Fin 3 := ⟨(k : ℕ) - i3, by omega⟩
    change Equiv.swap (1 : Fin 3) 2 a = ⟨(TauCeti.BraidGroup.transposition j k : ℕ) - i3, by omega⟩
    rcases (by omega : (k : ℕ) = i3 ∨ (k : ℕ) = i3 + 1 ∨ (k : ℕ) = i3 + 2) with hk | hk | hk
    · have ha : a = 0 := Fin.ext (by dsimp [a]; omega)
      have hv0 : (TauCeti.BraidGroup.transposition j k : ℕ) = i3 := by split_ifs at hv <;> omega
      rw [ha, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; exact Fin.ext (by dsimp; omega)
    · have ha : a = 1 := Fin.ext (by dsimp [a]; omega)
      have hv1 : (TauCeti.BraidGroup.transposition j k : ℕ) = i3 + 2 := by split_ifs at hv <;> omega
      rw [ha, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]; exact Fin.ext (by dsimp; omega)
    · have ha : a = 2 := Fin.ext (by dsimp [a]; omega)
      have hv2 : (TauCeti.BraidGroup.transposition j k : ℕ) = i3 + 1 := by split_ifs at hv <;> omega
      rw [ha, show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide]; exact Fin.ext (by dsimp; omega)
  · exfalso; split_ifs at hv <;> omega
  · exfalso; split_ifs at hv <;> omega
  · have hfix : (TauCeti.BraidGroup.transposition j k : ℕ) = k := by split_ifs at hv <;> omega
    ext m; fin_cases m <;> simp [planePt_zero, planePt_one, hfix]

private lemma quot_eq_cast_of_cast_eq {X : Type*} [TopologicalSpace X]
    {a a' b₁ b₂ c : X} {ha : a' = a} {hb₁ : c = b₁} {hb₂ : c = b₂}
    {p : Path.Homotopic.Quotient a b₁} {q : Path.Homotopic.Quotient a b₂}
    (h : p.cast ha hb₁ = q.cast ha hb₂) : p = q.cast rfl (hb₁.symm.trans hb₂) := by
  subst ha hb₁; simpa using h

private lemma quotSmul_congr_perm {X : Type*} [TopologicalSpace X] {I : Type*}
    {σ τ : Equiv.Perm I} (h : σ = τ) {a b : OrderedConfigurationSpace X I}
    (γ : Path.Homotopic.Quotient a b) :
    quotSmul σ γ = (quotSmul τ γ).cast (by rw [h]) (by rw [h]) := by
  subst h; simp

private noncomputable def qTwistBox {n : ℕ} (i : Fin (n - 1)) :
    Path.Homotopic.Quotient (stdBoxConfig n)
      ((TauCeti.BraidGroup.transposition i)⁻¹ • stdBoxConfig n) :=
  Path.Homotopic.Quotient.mk ((elemTwistBoxPath i).cast rfl (by rw [transposition_inv]))

private lemma qTwistBox_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    (qTwistBox i).trans (quotSmul (TauCeti.BraidGroup.transposition i)⁻¹ (qTwistBox j)) =
      ((qTwistBox j).trans (quotSmul (TauCeti.BraidGroup.transposition j)⁻¹ (qTwistBox i))).cast
        rfl (by rw [← mul_smul, ← mul_smul, transposition_inv, transposition_inv,
          TauCeti.BraidGroup.transposition_mul_transposition_comm h]) := by
  have h1 := Path.Homotopic.Quotient.eq.mpr (elemTwistBoxPath_comm h)
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans] at h1
  simp only [qTwistBox, Path.Homotopic.Quotient.mk_cast,
    quotSmul_congr_perm (transposition_inv i), quotSmul_congr_perm (transposition_inv j),
    quotSmul_cast, trans_cast_cast, Path.Homotopic.Quotient.cast_cast]
  have hm1 : quotSmul (TauCeti.BraidGroup.transposition i)
      (Path.Homotopic.Quotient.mk (elemTwistBoxPath j)) = Path.Homotopic.Quotient.mk
        ((elemTwistBoxPath j).map
          (continuous_const_smul (TauCeti.BraidGroup.transposition i))) := by
    rw [quotSmul_def, ← Path.Homotopic.Quotient.mk_map]
  have hm2 : quotSmul (TauCeti.BraidGroup.transposition j)
      (Path.Homotopic.Quotient.mk (elemTwistBoxPath i)) = Path.Homotopic.Quotient.mk
        ((elemTwistBoxPath i).map
          (continuous_const_smul (TauCeti.BraidGroup.transposition j))) := by
    rw [quotSmul_def, ← Path.Homotopic.Quotient.mk_map]
  rw [hm1, hm2, h1, Path.Homotopic.Quotient.cast_cast]

private lemma qTwistBox_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (qTwistBox i).trans (quotSmul (TauCeti.BraidGroup.transposition i)⁻¹
      ((qTwistBox j).trans (quotSmul (TauCeti.BraidGroup.transposition j)⁻¹ (qTwistBox i)))) =
      ((qTwistBox j).trans (quotSmul (TauCeti.BraidGroup.transposition j)⁻¹
        ((qTwistBox i).trans (quotSmul (TauCeti.BraidGroup.transposition i)⁻¹
          (qTwistBox j))))).cast rfl (by
        simp only [← mul_smul, transposition_inv]
        rw [← mul_assoc, TauCeti.BraidGroup.transposition_braid h, mul_assoc]) := by
  suffices hfwd : ∀ {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j),
      (qTwistBox i).trans (quotSmul (TauCeti.BraidGroup.transposition i)⁻¹
        ((qTwistBox j).trans (quotSmul (TauCeti.BraidGroup.transposition j)⁻¹ (qTwistBox i)))) =
        ((qTwistBox j).trans (quotSmul (TauCeti.BraidGroup.transposition j)⁻¹
          ((qTwistBox i).trans (quotSmul (TauCeti.BraidGroup.transposition i)⁻¹
            (qTwistBox j))))).cast rfl (by
          simp only [← mul_smul, transposition_inv]
          rw [← mul_assoc, TauCeti.BraidGroup.transposition_braid (Or.inl hij), mul_assoc]) by
    rcases h with hij | hji
    · exact hfwd hij
    · exact quot_cast_eq_iff.mp (hfwd hji).symm
  intro i j hij
  let i3 : Fin (n - 2) := ⟨i, by have := j.isLt; omega⟩
  have hi3 : (i3 : ℕ) = i := rfl
  let q0 := Path.Homotopic.Quotient.mk s0Path
  let q1 := Path.Homotopic.Quotient.mk s1Path
  let qR := Path.Homotopic.Quotient.mk rotPath
  let invMap : C(SubConfig3, SubConfig3) := ⟨invSym, invSym.continuous⟩
  have hsw1 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 = Equiv.swap 0 2 := by
    decide
  have hsw2 : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 * Equiv.swap 0 2 = Equiv.swap 1 2 := by
    decide
  have hsw3 : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 * Equiv.swap 0 2 = Equiv.swap 0 1 := by
    decide
  have hsw4 : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 =
      Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  have hlhs : q0.trans (quotSmul (Equiv.swap 0 1) (q1.trans (quotSmul (Equiv.swap 1 2) q0))) =
      qR.cast rfl (by rw [← mul_smul, ← mul_smul, hsw1]) := lhs3_homotopic_rotPath
  have hrhs : q1.trans (quotSmul (Equiv.swap 1 2) (q0.trans (quotSmul (Equiv.swap 0 1) q1))) =
      qR.cast rfl (by rw [← mul_smul, ← mul_smul, ← hsw4, hsw1]) := by
    have hmap := congrArg (fun x ↦ Path.Homotopic.Quotient.map x invMap) hlhs
    have hi0 : q0.map invMap = q1.cast invSym_base3 (by
        change invSym (Equiv.swap 0 1 • base3) = Equiv.swap 1 2 • base3
        rw [invSym_smul, invSym_base3, hsw2]) := by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg Path.Homotopic.Quotient.mk (by ext u k m; rfl)
    have hi1 : q1.map invMap = q0.cast invSym_base3 (by
        change invSym (Equiv.swap 1 2 • base3) = Equiv.swap 0 1 • base3
        rw [invSym_smul, invSym_base3, hsw3]) := by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      refine congrArg Path.Homotopic.Quotient.mk (by
        ext u k m; change (invSym (s1Path u) k).1 m = (s0Path u k).1 m
        rw [invSym_apply, s1Path_val, s0Path_val]
        simp [Equiv.swap_apply_self])
    have hir : qR.map invMap = qR.cast invSym_base3 (by
        change invSym (Equiv.swap 0 2 • base3) = Equiv.swap 0 2 • base3
        rw [invSym_smul, invSym_base3]; have : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 2 *
          Equiv.swap 0 2 = Equiv.swap 0 2 := by decide
        rw [this]) := by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg Path.Homotopic.Quotient.mk
        (by ext u k m; exact congrArg (fun q : SubConfig3 ↦ (q k).1 m) (invSym_rot u))
    have hsm1 : ∀ q : SubConfig3,
        invMap (Equiv.swap (0 : Fin 3) 1 • q) = Equiv.swap (1 : Fin 3) 2 • invMap q := by
      intro q; dsimp [invMap]; exact (invSym_smul _ q).trans (by rw [hsw2])
    have hsm2 : ∀ q : SubConfig3,
        invMap (Equiv.swap (1 : Fin 3) 2 • q) = Equiv.swap (0 : Fin 3) 1 • invMap q := by
      intro q; dsimp [invMap]; exact (invSym_smul _ q).trans (by rw [hsw3])
    rw [Path.Homotopic.Quotient.map_cast, quot_map_trans,
      map_quotSmul invMap (Equiv.swap 0 1) (Equiv.swap 1 2) hsm1, quot_map_trans,
      map_quotSmul invMap (Equiv.swap 1 2) (Equiv.swap 0 1) hsm2,
      hi0, hi1, hir] at hmap
    simp only [quotSmul_cast, trans_cast_cast, Path.Homotopic.Quotient.cast_cast] at hmap
    exact quot_eq_cast_of_cast_eq hmap
  have hL3 : q0.trans (quotSmul (Equiv.swap 0 1) (q1.trans (quotSmul (Equiv.swap 1 2) q0))) =
      (q1.trans (quotSmul (Equiv.swap 1 2) (q0.trans (quotSmul (Equiv.swap 0 1) q1)))).cast rfl
        (by rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, hsw4]) := by
    rw [hlhs, hrhs, Path.Homotopic.Quotient.cast_cast]
  have hne_s : ∀ a : Fin (n - 1), ∀ k : Fin n, (k : ℕ) ≠ a →
      k ≠ TauCeti.BraidGroup.strand a :=
    fun a k hne h ↦ hne (by rw [← TauCeti.BraidGroup.val_strand a, h])
  have hne_ss : ∀ a : Fin (n - 1), ∀ k : Fin n, (k : ℕ) ≠ a + 1 →
      k ≠ TauCeti.BraidGroup.strandSucc a :=
    fun a k hne h ↦ hne (by rw [← TauCeti.BraidGroup.val_strandSucc a, h])
  have hlift_s0 : q0.map (lift3 i3) = (qTwistBox i).cast (lift3_base i3) (by
      rw [lift3_smul_01 i3 rfl, lift3_base i3]) := by
    rw [qTwistBox, Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.cast_cast, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (by
      ext u k m
      change (lift3 i3 (s0Path u) k).1 m = halfTwistPlanePt n i u k m
      simp only [lift3_apply, lift3Fun]
      split_ifs with hk
      · rw [shiftBox3_coe, s0Path_val, halfTwistPlanePt_def]
        rcases (by omega : (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2) with h0 | h1 | h2
        · have hk0 : k = TauCeti.BraidGroup.strand i :=
            Fin.ext (by simp [TauCeti.BraidGroup.val_strand, h0])
          have hidx : (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
          rw [hidx]; simp only [hk0, ↓reduceIte, s0Pt, hi3]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
        · have hk1 : k = TauCeti.BraidGroup.strandSucc i :=
            Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc, h1])
          have hidx : (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
          rw [hidx]
          simp only [hk1, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm, ↓reduceIte, s0Pt, hi3]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
        · have hidx : (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
          rw [hidx]; simp only [hne_s i k (by omega), hne_ss i k (by omega), ↓reduceIte, s0Pt, hi3,
            show (k : ℝ) = i + 2 from by exact_mod_cast h2]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
      · change planePt ((k : ℝ) + 1) 0 m = halfTwistPlanePt n i u k m
        rw [halfTwistPlanePt_def]
        simp [hne_s i k (by omega), hne_ss i k (by omega)])
  have hlift_s1 : q1.map (lift3 i3) = (qTwistBox j).cast (lift3_base i3) (by
      rw [lift3_smul_12 i3 hij.symm, lift3_base i3]) := by
    rw [qTwistBox, Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_map,
      Path.Homotopic.Quotient.cast_cast, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg Path.Homotopic.Quotient.mk (by
      ext u k m
      change (lift3 i3 (s1Path u) k).1 m = halfTwistPlanePt n j u k m
      simp only [lift3_apply, lift3Fun]
      split_ifs with hk
      · rw [shiftBox3_coe, s1Path_val, PiLp.neg_apply, halfTwistPlanePt_def]
        rcases (by omega : (k : ℕ) = i ∨ (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2) with h0 | h1 | h2
        · have hidx : Equiv.swap (0 : Fin 3) 2 ⟨(k : ℕ) - i3, by omega⟩ = 2 := by
            rw [show (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 0 from Fin.ext (by dsimp; omega)]; decide
          rw [hidx]; simp only [hne_s j k (by omega), hne_ss j k (by omega), ↓reduceIte, s0Pt, hi3,
            show (k : ℝ) = i from by exact_mod_cast h0]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
        · have heq : k = TauCeti.BraidGroup.strand j :=
            Fin.ext (by simp [TauCeti.BraidGroup.val_strand, hij, h1])
          have hidx : Equiv.swap (0 : Fin 3) 2 ⟨(k : ℕ) - i3, by omega⟩ = 1 := by
            rw [show (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 1 from Fin.ext (by dsimp; omega)]; decide
          rw [hidx]; simp only [heq, ↓reduceIte, s0Pt, hi3,
            show (j : ℝ) = i + 1 from by exact_mod_cast hij.symm]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
        · have heq : k = TauCeti.BraidGroup.strandSucc j :=
            Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc, hij, h2])
          have hidx : Equiv.swap (0 : Fin 3) 2 ⟨(k : ℕ) - i3, by omega⟩ = 0 := by
            rw [show (⟨(k : ℕ) - i3, by omega⟩ : Fin 3) = 2 from Fin.ext (by dsimp; omega)]; decide
          rw [hidx]; simp only [heq, (TauCeti.BraidGroup.strand_ne_strandSucc j).symm, ↓reduceIte,
            s0Pt, hi3, show (j : ℝ) = i + 1 from by exact_mod_cast hij.symm]
          fin_cases m
          · simp [planePt_zero]; ring
          · simp [planePt_one]
      · change planePt ((k : ℝ) + 1) 0 m = halfTwistPlanePt n j u k m
        rw [halfTwistPlanePt_def]
        simp [hne_s j k (by omega), hne_ss j k (by omega)])
  have hmapL := congrArg (fun x ↦ Path.Homotopic.Quotient.map x (lift3 i3)) hL3
  rw [Path.Homotopic.Quotient.map_cast, quot_map_trans,
    map_quotSmul (lift3 i3) (Equiv.swap 0 1) _ (lift3_smul_01 i3 rfl), quot_map_trans,
    map_quotSmul (lift3 i3) (Equiv.swap 1 2) _ (lift3_smul_12 i3 hij.symm),
    quot_map_trans,
    map_quotSmul (lift3 i3) (Equiv.swap 1 2) _ (lift3_smul_12 i3 hij.symm), quot_map_trans,
    map_quotSmul (lift3 i3) (Equiv.swap 0 1) _ (lift3_smul_01 i3 rfl),
    hlift_s0, hlift_s1] at hmapL
  simp only [quotSmul_cast, trans_cast_cast, Path.Homotopic.Quotient.cast_cast] at hmapL
  exact quot_eq_cast_of_cast_eq hmapL

private lemma qTwistBox_map_val {n : ℕ} (k : Fin (n - 1)) :
    (qTwistBox k).map
        (OrderedConfigurationSpace.mapOfEmbedding (I := Fin n) IsEmbedding.subtypeVal) =
      (Path.Homotopic.Quotient.mk (elemTwistPath k)).cast (mapOfEmbedding_val_stdBoxConfig n)
        (by rw [mapOfEmbedding_smul, mapOfEmbedding_val_stdBoxConfig, transposition_inv]) := by
  simp only [elemTwistPath, qTwistBox, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]; rfl

/-- Artin commutation homotopy in `OrderedConfigurationSpace ℝ² (Fin n)` for `|i - j| ≥ 2`. -/
theorem elemTwistPath_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    ((elemTwistPath i).trans ((elemTwistPath j).map
      (continuous_const_smul (TauCeti.BraidGroup.transposition i)))).Homotopic
      (((elemTwistPath j).trans ((elemTwistPath i).map
        (continuous_const_smul (TauCeti.BraidGroup.transposition j)))).cast
        rfl (by rw [← mul_smul, ← mul_smul,
          TauCeti.BraidGroup.transposition_mul_transposition_comm h])) := by
  have hm := congrArg (fun x ↦ Path.Homotopic.Quotient.map x
    (OrderedConfigurationSpace.mapOfEmbedding (I := Fin n) IsEmbedding.subtypeVal))
    (qTwistBox_comm h)
  rw [Path.Homotopic.Quotient.map_cast, quot_map_trans, quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q),
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q),
    qTwistBox_map_val, qTwistBox_map_val] at hm
  simp only [quotSmul_congr_perm (transposition_inv i), quotSmul_congr_perm (transposition_inv j),
    quotSmul_cast, trans_cast_cast, Path.Homotopic.Quotient.cast_cast] at hm
  have hm' := quot_eq_cast_of_cast_eq hm
  exact Path.Homotopic.Quotient.eq.mp (by
    simpa only [quotSmul_def, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast] using hm')

/-- Artin Yang-Baxter braid homotopy in `OrderedConfigurationSpace ℝ² (Fin n)` for `|i - j| = 1`. -/
theorem elemTwistPath_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (((elemTwistPath i).trans ((elemTwistPath j).map
        (continuous_const_smul (TauCeti.BraidGroup.transposition i)))).trans
      (((elemTwistPath i).map (continuous_const_smul
        (TauCeti.BraidGroup.transposition i * TauCeti.BraidGroup.transposition j))).cast
        (mul_smul _ _ _).symm (mul_smul _ _ _).symm)).Homotopic
      ((((elemTwistPath j).trans ((elemTwistPath i).map
          (continuous_const_smul (TauCeti.BraidGroup.transposition j)))).trans
        (((elemTwistPath j).map (continuous_const_smul
          (TauCeti.BraidGroup.transposition j * TauCeti.BraidGroup.transposition i))).cast
          (mul_smul _ _ _).symm (mul_smul _ _ _).symm)).cast rfl (by
        simp only [← mul_smul]; rw [← mul_assoc, TauCeti.BraidGroup.transposition_braid h,
          mul_assoc])) := by
  have hm := congrArg (fun x ↦ Path.Homotopic.Quotient.map x
    (OrderedConfigurationSpace.mapOfEmbedding (I := Fin n) IsEmbedding.subtypeVal))
    (qTwistBox_braid h)
  rw [Path.Homotopic.Quotient.map_cast, quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q), quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q),
    quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q), quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul IsEmbedding.subtypeVal _ q),
    qTwistBox_map_val, qTwistBox_map_val] at hm
  simp only [quotSmul_congr_perm (transposition_inv i), quotSmul_congr_perm (transposition_inv j),
    quotSmul_cast, quotSmul_trans, quotSmul_quotSmul,
    trans_cast_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.trans_assoc] at hm
  have hm' := quot_eq_cast_of_cast_eq hm
  exact Path.Homotopic.Quotient.eq.mp (by
    simpa only [quotSmul_def, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans] using hm')

private abbrev LoopPairInv {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : Type _ :=
  Σ τ : Equiv.Perm (Fin n), Path.Homotopic.Quotient p₀ (τ⁻¹ • p₀)

private lemma loopPairInv_ext {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} {x y : LoopPairInv p₀}
    (h1 : x.1 = y.1) (h2 : x.2.cast rfl (by rw [h1]) = y.2) : x = y := by
  rcases x with ⟨τ₁, α₁⟩; rcases y with ⟨τ₂, α₂⟩
  dsimp at h1 h2; subst h1; simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at h2; subst h2; rfl

private lemma loopPairInv_snd_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} {x y : LoopPairInv p₀} (h : x = y) :
    x.2 = y.2.cast rfl (by rw [h]) := by subst h; simp

private noncomputable abbrev lpiOne {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : LoopPairInv p₀ :=
  ⟨1, (Path.Homotopic.Quotient.refl p₀).cast rfl (by simp)⟩

private noncomputable abbrev lpiMul {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} (x y : LoopPairInv p₀) : LoopPairInv p₀ :=
  ⟨x.1 * y.1, (y.2.trans (quotSmul y.1⁻¹ x.2)).cast rfl (by rw [mul_inv_rev, mul_smul])⟩

private noncomputable abbrev lpiInv {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} (x : LoopPairInv p₀) : LoopPairInv p₀ :=
  ⟨x.1⁻¹, (quotSmul x.1 x.2.symm).cast (by simp) (by simp)⟩

private lemma trans_cast_mid' {X : Type*} [TopologicalSpace X] {a b b' c : X}
    (γ₁ : Path.Homotopic.Quotient a b) (γ₂ : Path.Homotopic.Quotient b' c) (hb : b' = b) :
    (γ₁.cast rfl hb).trans γ₂ = γ₁.trans (γ₂.cast hb.symm rfl) := by
  subst hb; simp

private lemma trans_cast_right' {X : Type*} [TopologicalSpace X] {a b b' c c' : X}
    (p : Path.Homotopic.Quotient a b') (q : Path.Homotopic.Quotient b c)
    (hb : b' = b) (hc : c' = c) :
    p.trans (q.cast hb hc) = (p.trans (q.cast hb rfl)).cast rfl hc := by
  subst hb hc; simp

private lemma trans_cast_cast' {X : Type*} [TopologicalSpace X]
    {a a' b₁ b₂ b' c c' : X} (ha : a' = a) (hb₁ : b' = b₁) (hb₂ : b' = b₂) (hc : c' = c)
    (p : Path.Homotopic.Quotient a b₁) (q : Path.Homotopic.Quotient b₂ c) :
    (p.cast ha hb₁).trans (q.cast hb₂ hc) =
      (p.trans (q.cast (hb₁.symm.trans hb₂) rfl)).cast ha hc := by
  subst ha hb₁ hb₂ hc; simp

private lemma lpi_mul_assoc_aux {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (x y z : LoopPairInv p₀) :
    lpiMul (lpiMul x y) z = lpiMul x (lpiMul y z) := by
  rcases x with ⟨τ₁, α₁⟩; rcases y with ⟨τ₂, α₂⟩; rcases z with ⟨τ₃, α₃⟩
  refine loopPairInv_ext (mul_assoc τ₁ τ₂ τ₃) ?_
  simp only [quotSmul_congr_perm (mul_inv_rev τ₂ τ₃), quotSmul_cast, quotSmul_trans,
    quotSmul_quotSmul, trans_cast_right, trans_cast_cast', Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.trans_assoc]
  rw [trans_cast_right' (quotSmul τ₃⁻¹ α₂), trans_cast_right, Path.Homotopic.Quotient.cast_cast]

private lemma lpi_one_mul_aux {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (x : LoopPairInv p₀) :
    lpiMul (lpiOne p₀) x = x := by
  rcases x with ⟨τ, α⟩
  refine loopPairInv_ext (one_mul τ) ?_
  simp only [quotSmul_cast, quotSmul_refl, trans_cast_right, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma lpi_mul_one_aux {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (x : LoopPairInv p₀) :
    lpiMul x (lpiOne p₀) = x := by
  rcases x with ⟨τ, α⟩
  refine loopPairInv_ext (mul_one τ) ?_
  simp only [quotSmul_congr_perm inv_one, quot_cast_eq_iff.mp (quotSmul_one α),
    Path.Homotopic.Quotient.cast_cast, trans_cast_cast,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.cast_rfl_rfl]

private lemma lpi_inv_mul_aux {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) (x : LoopPairInv p₀) :
    lpiMul (lpiInv x) x = lpiOne p₀ := by
  rcases x with ⟨τ, α⟩
  refine loopPairInv_ext (inv_mul_cancel τ) ?_
  simp only [quotSmul_cast, quotSmul_quotSmul]
  rw [quotSmul_congr_perm (inv_mul_cancel τ), quot_cast_eq_iff.mp (quotSmul_one α.symm)]
  simp only [Path.Homotopic.Quotient.cast_cast, trans_cast_right,
    Path.Homotopic.Quotient.trans_symm]

private noncomputable instance instGroupLoopPairInv {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : Group (LoopPairInv p₀) where
  one := lpiOne p₀
  mul := lpiMul
  inv := lpiInv
  mul_assoc := lpi_mul_assoc_aux p₀
  one_mul := lpi_one_mul_aux p₀
  mul_one := lpi_mul_one_aux p₀
  inv_mul_cancel := lpi_inv_mul_aux p₀

@[simp] private lemma lpi_one_fst {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) : (1 : LoopPairInv p₀).1 = 1 := rfl
@[simp] private lemma lpi_one_snd {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p₀ : OrderedConfigurationSpace X (Fin n)) :
    (1 : LoopPairInv p₀).2 = (Path.Homotopic.Quotient.refl p₀).cast rfl (by simp) := rfl
@[simp] private lemma lpi_mul_fst {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} (x y : LoopPairInv p₀) :
    (x * y).1 = x.1 * y.1 := rfl
@[simp] private lemma lpi_mul_snd {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p₀ : OrderedConfigurationSpace X (Fin n)} (x y : LoopPairInv p₀) :
    (x * y).2 = (y.2.trans (quotSmul y.1⁻¹ x.2)).cast rfl
      (by change (x.1 * y.1)⁻¹ • p₀ = _; rw [mul_inv_rev, mul_smul]) := rfl

private noncomputable def braidToLoopPairBox (n : ℕ) :
    TauCeti.BraidGroup n →* LoopPairInv (stdBoxConfig n) :=
  TauCeti.BraidGroup.lift (fun i ↦ ⟨TauCeti.BraidGroup.transposition i, qTwistBox i⟩)
    (fun {i j} h ↦ by
      let gi : LoopPairInv (stdBoxConfig n) := ⟨TauCeti.BraidGroup.transposition i, qTwistBox i⟩
      let gj : LoopPairInv (stdBoxConfig n) := ⟨TauCeti.BraidGroup.transposition j, qTwistBox j⟩
      change lpiMul gi gj = lpiMul gj gi
      refine loopPairInv_ext (TauCeti.BraidGroup.transposition_mul_transposition_comm h) ?_
      dsimp only [lpiMul, gi, gj]
      rw [qTwistBox_comm h]; simp only [Path.Homotopic.Quotient.cast_cast])
    (fun {i j} h ↦ by
      let gi : LoopPairInv (stdBoxConfig n) := ⟨TauCeti.BraidGroup.transposition i, qTwistBox i⟩
      let gj : LoopPairInv (stdBoxConfig n) := ⟨TauCeti.BraidGroup.transposition j, qTwistBox j⟩
      change lpiMul (lpiMul gi gj) gi = lpiMul (lpiMul gj gi) gj
      refine loopPairInv_ext (TauCeti.BraidGroup.transposition_braid h) ?_
      have hb := qTwistBox_braid h
      simp only [quotSmul_cast, quotSmul_trans, quotSmul_quotSmul, trans_cast_right,
        Path.Homotopic.Quotient.cast_cast, ← Path.Homotopic.Quotient.trans_assoc] at hb ⊢
      rw [hb, Path.Homotopic.Quotient.cast_cast])

private lemma fst_braidToLoopPairBox (n : ℕ) (b : TauCeti.BraidGroup n) :
    (braidToLoopPairBox n b).1 = TauCeti.BraidGroup.permHom n b := by
  let fstHom : LoopPairInv (stdBoxConfig n) →* Equiv.Perm (Fin n) :=
    { toFun := Sigma.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have heq : fstHom.comp (braidToLoopPairBox n) = TauCeti.BraidGroup.permHom n := by
    apply TauCeti.BraidGroup.hom_ext; intro i
    change fstHom (braidToLoopPairBox n (TauCeti.BraidGroup.sigma i)) = _
    rw [braidToLoopPairBox, TauCeti.BraidGroup.lift_sigma]
    exact (TauCeti.BraidGroup.permHom_sigma i).symm
  exact DFunLike.congr_fun heq b

/-- Homotopy class of paths in `OrderedConfigurationSpace Y (Fin n)` induced by a braid `b`
along any embedding `e : ↥(boxSet n) → Y` mapping `stdBoxConfig n` to `p₀`. -/
noncomputable def braidToPath {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {e : ↥(boxSet n) → Y} (he : IsEmbedding e) (p₀ : OrderedConfigurationSpace Y (Fin n))
    (hp₀ : OrderedConfigurationSpace.mapOfEmbedding he (stdBoxConfig n) = p₀)
    (b : TauCeti.BraidGroup n) :
    Path.Homotopic.Quotient p₀ ((TauCeti.BraidGroup.permHom n b)⁻¹ • p₀) :=
  ((braidToLoopPairBox n b).2.map (OrderedConfigurationSpace.mapOfEmbedding he)).cast hp₀.symm
    (by rw [← hp₀, ← fst_braidToLoopPairBox n b, mapOfEmbedding_smul])

lemma braidToPath_one {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {e : ↥(boxSet n) → Y} (he : IsEmbedding e) (p₀ : OrderedConfigurationSpace Y (Fin n))
    (hp₀ : OrderedConfigurationSpace.mapOfEmbedding he (stdBoxConfig n) = p₀) :
    braidToPath he p₀ hp₀ 1 = (Path.Homotopic.Quotient.refl p₀).cast rfl (by simp) := by
  subst hp₀
  have h1 := loopPairInv_snd_eq (map_one (braidToLoopPairBox n))
  simp only [lpi_one_snd] at h1
  simp only [braidToPath, h1, Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast]
  rfl

lemma braidToPath_mul {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {e : ↥(boxSet n) → Y} (he : IsEmbedding e) (p₀ : OrderedConfigurationSpace Y (Fin n))
    (hp₀ : OrderedConfigurationSpace.mapOfEmbedding he (stdBoxConfig n) = p₀)
    (b₂ b₁ : TauCeti.BraidGroup n) :
    braidToPath he p₀ hp₀ (b₂ * b₁) =
      ((braidToPath he p₀ hp₀ b₁).trans
        (quotSmul (TauCeti.BraidGroup.permHom n b₁)⁻¹ (braidToPath he p₀ hp₀ b₂))).cast rfl
        (by rw [map_mul, mul_inv_rev, mul_smul]) := by
  subst hp₀
  have hsnd := loopPairInv_snd_eq (map_mul (braidToLoopPairBox n) b₂ b₁)
  simp only [lpi_mul_snd, Path.Homotopic.Quotient.cast_cast] at hsnd
  simp only [braidToPath]
  rw [hsnd, Path.Homotopic.Quotient.map_cast, quot_map_trans,
    map_quotSmul _ _ _ (fun q ↦ mapOfEmbedding_smul he _ q)]
  have hfst : (braidToLoopPairBox n b₁).1 = TauCeti.BraidGroup.permHom n b₁ :=
    fst_braidToLoopPairBox n b₁
  rw [quotSmul_congr_perm (congrArg Inv.inv hfst)]
  simp only [quotSmul_cast, trans_cast_mid', Path.Homotopic.Quotient.cast_cast]
  conv_lhs => rw [trans_cast_right']
  conv_rhs => rw [trans_cast_right']
  simp only [Path.Homotopic.Quotient.cast_cast]

lemma braidToPath_sigma {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {e : ↥(boxSet n) → Y} (he : IsEmbedding e) (p₀ : OrderedConfigurationSpace Y (Fin n))
    (hp₀ : OrderedConfigurationSpace.mapOfEmbedding he (stdBoxConfig n) = p₀)
    (i : Fin (n - 1)) :
    braidToPath he p₀ hp₀ (TauCeti.BraidGroup.sigma i) =
      ((Path.Homotopic.Quotient.mk (elemTwistBoxPath i)).map
        (OrderedConfigurationSpace.mapOfEmbedding he)).cast hp₀.symm (by
          rw [← hp₀, TauCeti.BraidGroup.permHom_sigma, mapOfEmbedding_smul,
            inv_eq_iff_mul_eq_one.mpr (TauCeti.BraidGroup.transposition_mul_self i)]) := by
  subst hp₀
  have hl : braidToLoopPairBox n (TauCeti.BraidGroup.sigma i) =
      ⟨TauCeti.BraidGroup.transposition i, qTwistBox i⟩ := by
    rw [braidToLoopPairBox, TauCeti.BraidGroup.lift_sigma]
  have hs := loopPairInv_snd_eq hl
  simp only [braidToPath, hs, qTwistBox, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_map]
  rfl

end ArtinHomotopies

end Papers.arxiv_2606_20473
