module

/- Source paper attribution (adapted work):
Adapted as an AI-generated Lean 4 formalization (with formalization modifications) from:
Eva Kopecká and Luděk Zajíček, "The Fréchet derivative is in the first Baire class",
arXiv:2608.02233 (v1, arXiv:2608.02233v1), https://arxiv.org/abs/2608.02233v1.
Copyright © 2026 Eva Kopecká and Luděk Zajíček. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
Section 5 disclaimer of warranties; no endorsement by the original authors is implied). -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Quantitative Fréchet Approximation Sets and Derivative Oscillation Bounds

This module formalizes the foundational quantitative linear-approximation and Fréchet-derivative
oscillation estimates of Eva Kopecká and Luděk Zajíček, *The Fréchet derivative is in the first
Baire class* (`arXiv:2608.02233v1`, Section 1):

1. **Three-epsilon secant bound from basepoint linear approximation**: if a map $f$ satisfies
   $\|f(c + h) - f(c) - A(h)\| \le \varepsilon \|h\|$ whenever $c + h \in S$ and $\|h\| < \delta$,
   then for any $x, y \in S$ with $\|x - c\| < \delta$, $\|y - c\| < \delta$, and
   $\|x - c\| \le \|x - y\|$, one has $\|f(y) - f(x) - A(y - x)\| \le 3\varepsilon \|y - x\|$.
2. **Differentiability locus $D$ and quantitative approximation sets $A_{n,m}$**: for a map
   $f : X \to Y$ on a set $G \subseteq X$, the differentiability set $D$ of points $x \in G$ where
   $f$ is Fréchet differentiable within $G$, together with the sets $A_{n,m}$
   ($n, m \in \mathbb{N}^+$) where the open ball $B(x, 1/m)$ is contained in $G$ and the
   first-order Fréchet remainder on $B(x, 1/m)$ has norm at most $\frac{1}{n} \|y - x\|$; when $G$
   is open, $D = \bigcup_{m \in \mathbb{N}^+} A_{n,m}$ for every $n \in \mathbb{N}^+$ and
   $A_{n,m} \subseteq A_{n,m^*}$ whenever $m \le m^*$.
3. **Local derivative distance and oscillation bounds**: for $x_1, x_2 \in A_{n,k}$ at distance
   less than $\frac{1}{2k}$, the operator norm of $f'(x_1) - f'(x_2)$ is at most $\frac{4}{n}$;
   consequently, on any open subset $U \subseteq X$ of extended diameter strictly less than
   $\frac{1}{2m}$ (for an open domain $G$), the extended diameter (oscillation) of the image of
   $D \cap U \cap \overline{A_{n,m}}$ under $f'$ is at most $\frac{12}{n}$.

## Main declarations

- `FrechetBaireOne.norm_sub_linear_le_three_mul`,
  `FrechetBaireOne.norm_sub_linear_le_three_mul_univ`,
  `FrechetBaireOne.norm_sub_linear_le_three_mul_subtype`: three-epsilon secant remainder estimate
  from a basepoint linear approximation on a subset, on the whole space, and on a subtype domain.
- `FrechetBaireOne.differentiabilitySet`: the locus $D = \{x \in G : f \text{ is Fréchet
  differentiable within } G \text{ at } x\}$ (`FrechetBaireOne.differentiabilitySet_def`,
  `FrechetBaireOne.mem_differentiabilitySet_iff`, `FrechetBaireOne.differentiabilitySet_subset`,
  `FrechetBaireOne.differentiableAt_of_mem_differentiabilitySet`,
  `FrechetBaireOne.fderivWithin_eq_fderiv_of_mem_differentiabilitySet`,
  `FrechetBaireOne.differentiabilitySet_eq_of_isOpen`,
  `FrechetBaireOne.differentiabilitySet_eq_self_of_differentiableOn`).
- `FrechetBaireOne.approxDiffSet`: the quantitative Fréchet approximation sets $A_{n,m}$ for
  $n, m \in \mathbb{N}^+$ (`FrechetBaireOne.approxDiffSet_def`,
  `FrechetBaireOne.mem_approxDiffSet_iff`,
  `FrechetBaireOne.approxDiffSet_subset_differentiabilitySet`,
  `FrechetBaireOne.approxDiffSet_subset_set`, `FrechetBaireOne.approxDiffSet_eq_of_isOpen`).
- `FrechetBaireOne.differentiabilitySet_eq_iUnion_approxDiffSet`: exhaustion
  $D = \bigcup_{m \in \mathbb{N}^+} A_{n,m}$ for open $G \subseteq X$.
- `FrechetBaireOne.approxDiffSet_mono`: monotonicity $A_{n,m} \subseteq A_{n,m^*}$ for
  $m \le m^*$.
- `FrechetBaireOne.norm_fderivWithin_sub_le_of_mem_approxDiffSet`,
  `FrechetBaireOne.norm_fderiv_sub_le_of_mem_approxDiffSet`: operator-norm bound
  $\|f'(x_1) - f'(x_2)\| \le 4/n$ for $x_1, x_2 \in A_{n,k}$ with $\|x_1 - x_2\| < 1/(2k)$.
- `FrechetBaireOne.norm_fderivWithin_sub_le_twelve_div_of_isOpen`,
  `FrechetBaireOne.norm_fderiv_sub_le_twelve_div_of_isOpen`,
  `FrechetBaireOne.ediam_image_fderivWithin_le_of_isOpen`,
  `FrechetBaireOne.ediam_image_fderiv_le_of_isOpen`: pairwise operator-norm bound and
  extended-diameter oscillation bound $\mathrm{diam}(f'(D \cap U \cap \overline{A_{n,m}})) \le
  12/n$ for open $G, U \subseteq X$ with $\mathrm{diam}(U) < 1/(2m)$.

## Source correspondence

- Lemma 1.1 (`\label{zah}`, `FrechB1.tex:171-185`):
  `FrechetBaireOne.norm_sub_linear_le_three_mul`,
  `FrechetBaireOne.norm_sub_linear_le_three_mul_univ`,
  `FrechetBaireOne.norm_sub_linear_le_three_mul_subtype`.
- Equation (1.1) (`\label{D}`, `FrechB1.tex:193-195`):
  `FrechetBaireOne.differentiabilitySet`, `FrechetBaireOne.differentiabilitySet_eq_of_isOpen`,
  `FrechetBaireOne.differentiabilitySet_eq_self_of_differentiableOn`.
- Equation (1.2) (`\label{ank}`, `FrechB1.tex:197-199`):
  `FrechetBaireOne.approxDiffSet`, `FrechetBaireOne.approxDiffSet_eq_of_isOpen`.
- Equation (1.3) (`\label{danm}`, `FrechB1.tex:207-209`):
  `FrechetBaireOne.differentiabilitySet_eq_iUnion_approxDiffSet`.
- Equation (1.4) (`\label{anm}`, `FrechB1.tex:211-213`):
  `FrechetBaireOne.approxDiffSet_mono`.
- Lemma 1.2 (i) (`\label{osc}`, `FrechB1.tex:218-220, 227-247`):
  `FrechetBaireOne.norm_fderivWithin_sub_le_of_mem_approxDiffSet`,
  `FrechetBaireOne.norm_fderiv_sub_le_of_mem_approxDiffSet`.
- Lemma 1.2 (ii) (`\label{osc}`, `FrechB1.tex:221-224, 248-255`):
  `FrechetBaireOne.norm_fderivWithin_sub_le_twelve_div_of_isOpen`,
  `FrechetBaireOne.norm_fderiv_sub_le_twelve_div_of_isOpen`,
  `FrechetBaireOne.ediam_image_fderivWithin_le_of_isOpen`,
  `FrechetBaireOne.ediam_image_fderiv_le_of_isOpen`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace FrechetBaireOne

/-! ### Three-epsilon secant estimate from basepoint linear approximation -/

section LinearApprox

/-- If a map `f : X → Y` between real seminormed spaces is approximated near `c` along a subset
`S ⊆ X` by an `ℝ`-linear map `A : X →ₗ[ℝ] Y` with relative error `ε > 0` at scale `δ`, then any
two points `x, y ∈ S` within `δ` of `c` satisfying `‖x - c‖ ≤ ‖x - y‖` satisfy
`‖f y - f x - A (y - x)‖ ≤ 3 * ε * ‖y - x‖`. -/
theorem norm_sub_linear_le_three_mul
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {f : X → Y} {A : X →ₗ[ℝ] Y} {c x y : X} {ε δ : ℝ}
    (hε : 0 < ε) (hxS : x ∈ S) (hyS : y ∈ S)
    (hf : ∀ h : X, c + h ∈ S → ‖h‖ < δ → ‖f (c + h) - f c - A h‖ ≤ ε * ‖h‖)
    (hx : ‖x - c‖ < δ) (hy : ‖y - c‖ < δ) (hxy : ‖x - c‖ ≤ ‖x - y‖) :
    ‖f y - f x - A (y - x)‖ ≤ 3 * ε * ‖y - x‖ := by
  have hx_est : ‖f x - f c - A (x - c)‖ ≤ ε * ‖x - c‖ := by
    simpa only [add_sub_cancel] using hf (x - c) (by simpa only [add_sub_cancel] using hxS) hx
  have hy_est : ‖f y - f c - A (y - c)‖ ≤ ε * ‖y - c‖ := by
    simpa only [add_sub_cancel] using hf (y - c) (by simpa only [add_sub_cancel] using hyS) hy
  have hxy' : ‖x - c‖ ≤ ‖y - x‖ := by
    rwa [norm_sub_rev x y] at hxy
  have hyc : ‖y - c‖ ≤ ‖y - x‖ + ‖x - c‖ := norm_sub_le_norm_sub_add_norm_sub y x c
  have hsum : ‖x - c‖ + ‖y - c‖ ≤ 3 * ‖y - x‖ := by
    linarith
  have hsplit : f y - f x - A (y - x) = (f y - f c - A (y - c)) - (f x - f c - A (x - c)) := by
    have hA : A (y - x) = A (y - c) - A (x - c) := by
      rw [← sub_sub_sub_cancel_right y x c, map_sub]
    rw [hA]
    abel
  calc
    ‖f y - f x - A (y - x)‖
      = ‖(f y - f c - A (y - c)) - (f x - f c - A (x - c))‖ := by rw [hsplit]
    _ ≤ ‖f y - f c - A (y - c)‖ + ‖f x - f c - A (x - c)‖ := norm_sub_le _ _
    _ ≤ ε * ‖y - c‖ + ε * ‖x - c‖ := add_le_add hy_est hx_est
    _ = ε * (‖x - c‖ + ‖y - c‖) := by ring
    _ ≤ ε * (3 * ‖y - x‖) := mul_le_mul_of_nonneg_left hsum hε.le
    _ = 3 * ε * ‖y - x‖ := by ring

/-- Whole-space specialization of `FrechetBaireOne.norm_sub_linear_le_three_mul`: if `f : X → Y`
is approximated near `c` on the ball of radius `δ` by an `ℝ`-linear map `A : X →ₗ[ℝ] Y` with
relative error `ε > 0`, then `‖x - c‖ < δ`, `‖y - c‖ < δ`, and `‖x - c‖ ≤ ‖x - y‖` imply
`‖f y - f x - A (y - x)‖ ≤ 3 * ε * ‖y - x‖`. -/
theorem norm_sub_linear_le_three_mul_univ
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {A : X →ₗ[ℝ] Y} {c x y : X} {ε δ : ℝ}
    (hε : 0 < ε)
    (hf : ∀ h : X, ‖h‖ < δ → ‖f (c + h) - f c - A h‖ ≤ ε * ‖h‖)
    (hx : ‖x - c‖ < δ) (hy : ‖y - c‖ < δ) (hxy : ‖x - c‖ ≤ ‖x - y‖) :
    ‖f y - f x - A (y - x)‖ ≤ 3 * ε * ‖y - x‖ :=
  norm_sub_linear_le_three_mul hε (mem_univ x) (mem_univ y) (fun h _ hh ↦ hf h hh) hx hy hxy

/-- Subtype-domain version of `FrechetBaireOne.norm_sub_linear_le_three_mul` for a map `f : S → Y`
defined directly on a subset `S : Set X` containing `c`. -/
theorem norm_sub_linear_le_three_mul_subtype
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {f : S → Y} {A : X →ₗ[ℝ] Y} {c : X} (hc : c ∈ S) {x y : S} {ε δ : ℝ}
    (hε : 0 < ε)
    (hf : ∀ (h : X) (hch : c + h ∈ S), ‖h‖ < δ → ‖f ⟨c + h, hch⟩ - f ⟨c, hc⟩ - A h‖ ≤ ε * ‖h‖)
    (hx : ‖(x : X) - c‖ < δ) (hy : ‖(y : X) - c‖ < δ)
    (hxy : ‖(x : X) - c‖ ≤ ‖(x : X) - (y : X)‖) :
    ‖f y - f x - A ((y : X) - (x : X))‖ ≤ 3 * ε * ‖(y : X) - (x : X)‖ := by
  classical
  let g : X → Y := fun z ↦ if hz : z ∈ S then f ⟨z, hz⟩ else 0
  have hg : ∀ h : X, c + h ∈ S → ‖h‖ < δ → ‖g (c + h) - g c - A h‖ ≤ ε * ‖h‖ := by
    intro h hch hh
    simpa only [g, hch, hc, ↓reduceDIte] using hf h hch hh
  simpa only [g, x.2, y.2, ↓reduceDIte] using
    norm_sub_linear_le_three_mul hε x.2 y.2 hg hx hy hxy

end LinearApprox

/-! ### Differentiability locus $D$ and quantitative Fréchet approximation sets $A_{n,m}$ -/

section ApproxDiffSet

/-- The subset `D ⊆ G` of points `x ∈ G` at which `f : X → Y` is Fréchet differentiable within
`G`. When `G` is open, this coincides with `{x ∈ G | DifferentiableAt ℝ f x}` while depending only
on the values of `f` on `G`. -/
def differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) : Set X :=
  {x ∈ G | DifferentiableWithinAt ℝ f G x}

/-- Definitional equation for `FrechetBaireOne.differentiabilitySet`. -/
theorem differentiabilitySet_def
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) :
    differentiabilitySet f G = {x ∈ G | DifferentiableWithinAt ℝ f G x} := by
  rfl

@[simp, grind =]
theorem mem_differentiabilitySet_iff
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {G : Set X} {x : X} :
    x ∈ differentiabilitySet f G ↔ x ∈ G ∧ DifferentiableWithinAt ℝ f G x := by
  rfl

/-- Every point of `differentiabilitySet f G` belongs to `G`. -/
theorem differentiabilitySet_subset
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) :
    differentiabilitySet f G ⊆ G :=
  fun _ hx ↦ (mem_differentiabilitySet_iff.mp hx).1

/-- On an open set `G`, membership in `differentiabilitySet f G` yields Fréchet differentiability
at `x`. -/
theorem differentiableAt_of_mem_differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {x : X}
    (hx : x ∈ differentiabilitySet f G) :
    DifferentiableAt ℝ f x := by
  rcases mem_differentiabilitySet_iff.mp hx with ⟨hxG, hdiff⟩
  exact hdiff.differentiableAt (hG.mem_nhds hxG)

/-- On an open set `G`, `fderivWithin ℝ f G x` agrees with `fderiv ℝ f x` at every point of
`differentiabilitySet f G`. -/
theorem fderivWithin_eq_fderiv_of_mem_differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {x : X}
    (hx : x ∈ differentiabilitySet f G) :
    fderivWithin ℝ f G x = fderiv ℝ f x :=
  fderivWithin_of_isOpen hG (differentiabilitySet_subset f G hx)

/-- When `G` is open, `differentiabilitySet f G` equals `{x ∈ G | DifferentiableAt ℝ f x}`. -/
theorem differentiabilitySet_eq_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) :
    differentiabilitySet f G = {x ∈ G | DifferentiableAt ℝ f x} := by
  ext x
  simp only [mem_differentiabilitySet_iff, mem_sep_iff]
  exact and_congr_right fun hxG ↦
    ⟨fun h ↦ h.differentiableAt (hG.mem_nhds hxG), fun h ↦ h.differentiableWithinAt⟩

/-- If `f` is Fréchet differentiable on `G` (`DifferentiableOn ℝ f G`), then
`differentiabilitySet f G = G`. -/
theorem differentiabilitySet_eq_self_of_differentiableOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {G : Set X} (hf : DifferentiableOn ℝ f G) :
    differentiabilitySet f G = G := by
  ext x
  simp only [mem_differentiabilitySet_iff, and_iff_left_iff_imp]
  exact fun hxG ↦ hf x hxG

/-- Quantitative Fréchet approximation set $A_{n,m}$ ($n, m \in \mathbb{N}^+$) consisting of all
`x ∈ differentiabilitySet f G` such that `Metric.ball x (1 / m) ⊆ G` and
`‖f y - f x - fderivWithin ℝ f G x (y - x)‖ ≤ (1 / n) * ‖y - x‖` whenever `‖y - x‖ < 1 / m`. -/
def approxDiffSet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) (n m : ℕ+) : Set X :=
  {x ∈ differentiabilitySet f G |
    Metric.ball x (1 / (m : ℝ)) ⊆ G ∧
      ∀ y : X, ‖y - x‖ < 1 / (m : ℝ) →
        ‖f y - f x - fderivWithin ℝ f G x (y - x)‖ ≤ (1 / (n : ℝ)) * ‖y - x‖}

/-- Definitional equation for `FrechetBaireOne.approxDiffSet`. -/
theorem approxDiffSet_def
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) (n m : ℕ+) :
    approxDiffSet f G n m =
      {x ∈ differentiabilitySet f G |
        Metric.ball x (1 / (m : ℝ)) ⊆ G ∧
          ∀ y : X, ‖y - x‖ < 1 / (m : ℝ) →
            ‖f y - f x - fderivWithin ℝ f G x (y - x)‖ ≤ (1 / (n : ℝ)) * ‖y - x‖} := by
  rfl

@[simp, grind =]
theorem mem_approxDiffSet_iff
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {G : Set X} {n m : ℕ+} {x : X} :
    x ∈ approxDiffSet f G n m ↔
      x ∈ differentiabilitySet f G ∧
        Metric.ball x (1 / (m : ℝ)) ⊆ G ∧
          ∀ y : X, ‖y - x‖ < 1 / (m : ℝ) →
            ‖f y - f x - fderivWithin ℝ f G x (y - x)‖ ≤ (1 / (n : ℝ)) * ‖y - x‖ := by
  simp only [approxDiffSet_def, mem_sep_iff]

/-- Every quantitative approximation set `approxDiffSet f G n m` is contained in
`differentiabilitySet f G`. -/
theorem approxDiffSet_subset_differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) (n m : ℕ+) :
    approxDiffSet f G n m ⊆ differentiabilitySet f G :=
  fun _ hx ↦ (mem_approxDiffSet_iff.mp hx).1

/-- Every quantitative approximation set `approxDiffSet f G n m` is contained in `G`. -/
theorem approxDiffSet_subset_set
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) (n m : ℕ+) :
    approxDiffSet f G n m ⊆ G :=
  (approxDiffSet_subset_differentiabilitySet f G n m).trans (differentiabilitySet_subset f G)

/-- Characterization of `approxDiffSet f G n m` in terms of `DifferentiableAt` and `fderiv` when
`G` is open. -/
theorem approxDiffSet_eq_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) (n m : ℕ+) :
    approxDiffSet f G n m =
      {x ∈ G | DifferentiableAt ℝ f x ∧
        Metric.ball x (1 / (m : ℝ)) ⊆ G ∧
          ∀ y : X, ‖y - x‖ < 1 / (m : ℝ) →
            ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ (1 / (n : ℝ)) * ‖y - x‖} := by
  ext x
  rw [mem_approxDiffSet_iff, differentiabilitySet_eq_of_isOpen hG f]
  simp only [mem_sep_iff]
  refine ⟨fun ⟨⟨hxG, hdiff⟩, hball, hest⟩ ↦ ⟨hxG, hdiff, hball, ?_⟩,
    fun ⟨hxG, hdiff, hball, hest⟩ ↦ ⟨⟨hxG, hdiff⟩, hball, ?_⟩⟩
  · rwa [fderivWithin_of_isOpen hG hxG] at hest
  · rwa [fderivWithin_of_isOpen hG hxG]

/-- When `G ⊆ X` is open, for each `n : ℕ+` the differentiability set `differentiabilitySet f G`
is the countable union of `approxDiffSet f G n m` over all `m : ℕ+`. -/
theorem differentiabilitySet_eq_iUnion_approxDiffSet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) (n : ℕ+) :
    differentiabilitySet f G = ⋃ m : ℕ+, approxDiffSet f G n m := by
  refine Subset.antisymm (fun x hxD ↦ ?_) (iUnion_subset fun m ↦
    approxDiffSet_subset_differentiabilitySet f G n m)
  have hxG : x ∈ G := differentiabilitySet_subset f G hxD
  have hdiffAt : DifferentiableAt ℝ f x := differentiableAt_of_mem_differentiabilitySet hG hxD
  have hfderiv : fderivWithin ℝ f G x = fderiv ℝ f x :=
    fderivWithin_eq_fderiv_of_mem_differentiabilitySet hG hxD
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hnhds : ∀ᶠ y in 𝓝 x,
      y ∈ G ∧ ‖f y - f x - fderivWithin ℝ f G x (y - x)‖ ≤ (1 / (n : ℝ)) * ‖y - x‖ := by
    filter_upwards [hG.mem_nhds hxG, hdiffAt.hasFDerivAt.isLittleO.bound hn_pos] with y hyG hy_est
    exact ⟨hyG, by simpa only [hfderiv] using hy_est⟩
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  let m : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
  have hδ_inv_lt : δ⁻¹ < (m : ℝ) := by
    have hk_le : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    exact hk.trans hk_le
  have hm_lt_δ : 1 / (m : ℝ) < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ_pos hδ_inv_lt
  refine mem_iUnion.mpr ⟨m, mem_approxDiffSet_iff.mpr ⟨hxD, ?_, ?_⟩⟩
  · intro y hy
    exact (hδ (Metric.ball_subset_ball hm_lt_δ.le hy)).1
  · intro y hy
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hy.trans hm_lt_δ
    exact (hδ hy_ball).2

/-- Monotonicity of `approxDiffSet f G n m` in the radius parameter `m`: if `m ≤ mStar`, then
`approxDiffSet f G n m ⊆ approxDiffSet f G n mStar`. -/
theorem approxDiffSet_mono
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (G : Set X) {n m mStar : ℕ+} (hm : m ≤ mStar) :
    approxDiffSet f G n m ⊆ approxDiffSet f G n mStar := by
  intro x hx
  rcases mem_approxDiffSet_iff.mp hx with ⟨hxD, hball, hest⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.pos
  have hm_le : (m : ℝ) ≤ (mStar : ℝ) := by exact_mod_cast hm
  have hrad : 1 / (mStar : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hm_le
  exact mem_approxDiffSet_iff.mpr
    ⟨hxD, (Metric.ball_subset_ball hrad).trans hball, fun y hy ↦ hest y (hy.trans_le hrad)⟩

end ApproxDiffSet

/-! ### Local distance and oscillation bounds for the Fréchet derivative -/

section OscillationBounds

/-- If `x₁, x₂ ∈ approxDiffSet f G n k` satisfy `‖x₁ - x₂‖ < 1 / (2 * k)`, then the operator norm
of `fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂` is at most `4 / n`. -/
theorem norm_fderivWithin_sub_le_of_mem_approxDiffSet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {G : Set X} {n k : ℕ+} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ approxDiffSet f G n k) (hx₂ : x₂ ∈ approxDiffSet f G n k)
    (hdist : ‖x₁ - x₂‖ < 1 / (2 * (k : ℝ))) :
    ‖fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂‖ ≤ 4 / (n : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  by_cases hw : w = 0
  · simp [hw]
  · rcases mem_approxDiffSet_iff.mp hx₁ with ⟨_, _, hest₁⟩
    rcases mem_approxDiffSet_iff.mp hx₂ with ⟨hx₂D, hball₂, hest₂⟩
    have hx₂G : x₂ ∈ G := differentiabilitySet_subset f G hx₂D
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.pos
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    let r : ℝ := 1 / (2 * (k : ℝ))
    have hr_pos : 0 < r := by positivity
    have hr_sum : r + r = 1 / (k : ℝ) := by
      dsimp only [r]
      field_simp
      ring
    have hr_lt : r < 1 / (k : ℝ) := by linarith
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let v : X := ‖w‖⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hw_ne]
    let y : X := x₂ + r • v
    have hy_sub : y - x₂ = r • v := add_sub_cancel_left x₂ (r • v)
    have hrv_norm : ‖r • v‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hv_norm, mul_one]
    have hyx₂_norm : ‖y - x₂‖ = r := by
      rw [hy_sub, hrv_norm]
    have hyG : y ∈ G := by
      apply hball₂
      rw [Metric.mem_ball, dist_eq_norm, hyx₂_norm]
      exact hr_lt
    have hest_x₂ : ‖f y - f x₂ - fderivWithin ℝ f G x₂ (r • v)‖ ≤ (1 / (n : ℝ)) * r := by
      have h := hest₂ y (hyx₂_norm.trans_lt hr_lt)
      rwa [hy_sub, hrv_norm] at h
    have hx₂x₁_lt : ‖x₂ - x₁‖ < 1 / (k : ℝ) := by
      rw [norm_sub_rev]
      exact hdist.trans hr_lt
    have hyx₁_lt : ‖y - x₁‖ < 1 / (k : ℝ) := by
      have htri : ‖y - x₁‖ ≤ r + ‖x₁ - x₂‖ := by
        calc
          ‖y - x₁‖ ≤ ‖y - x₂‖ + ‖x₂ - x₁‖ := norm_sub_le_norm_sub_add_norm_sub y x₂ x₁
          _ = r + ‖x₁ - x₂‖ := by rw [hyx₂_norm, norm_sub_rev x₂ x₁]
      have hlt_r : ‖x₁ - x₂‖ < r := hdist
      linarith
    have hx₂_le_xy : ‖x₂ - x₁‖ ≤ ‖x₂ - y‖ := by
      rw [norm_sub_rev x₂ x₁, norm_sub_rev x₂ y, hyx₂_norm]
      exact hdist.le
    have hf₁ : ∀ h : X, x₁ + h ∈ G → ‖h‖ < 1 / (k : ℝ) →
        ‖f (x₁ + h) - f x₁ - (fderivWithin ℝ f G x₁).toLinearMap h‖ ≤
          (1 / (n : ℝ)) * ‖h‖ := by
      intro h _ hh
      simpa only [add_sub_cancel_left, ContinuousLinearMap.coe_coe] using
        hest₁ (x₁ + h) (by simpa only [add_sub_cancel_left] using hh)
    have hest_x₁ : ‖f y - f x₂ - fderivWithin ℝ f G x₁ (r • v)‖ ≤ 3 * (1 / (n : ℝ)) * r := by
      have h := norm_sub_linear_le_three_mul hn_pos hx₂G hyG hf₁ hx₂x₁_lt hyx₁_lt hx₂_le_xy
      simpa only [ContinuousLinearMap.coe_coe, hy_sub, hrv_norm] using h
    have hdiff_rv :
        ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) (r • v)‖ ≤ (4 / (n : ℝ)) * r := by
      have hsplit :
          (fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) (r • v) =
            (f y - f x₂ - fderivWithin ℝ f G x₂ (r • v)) -
              (f y - f x₂ - fderivWithin ℝ f G x₁ (r • v)) := by
        simp only [sub_apply]
        abel
      calc
        ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) (r • v)‖
          = ‖(f y - f x₂ - fderivWithin ℝ f G x₂ (r • v)) -
              (f y - f x₂ - fderivWithin ℝ f G x₁ (r • v))‖ := by rw [hsplit]
        _ ≤ ‖f y - f x₂ - fderivWithin ℝ f G x₂ (r • v)‖ +
              ‖f y - f x₂ - fderivWithin ℝ f G x₁ (r • v)‖ := norm_sub_le _ _
        _ ≤ (1 / (n : ℝ)) * r + 3 * (1 / (n : ℝ)) * r := add_le_add hest_x₂ hest_x₁
        _ = (4 / (n : ℝ)) * r := by ring
    have hv_bound : ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) v‖ ≤ 4 / (n : ℝ) := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le] at hdiff_rv
      exact le_of_mul_le_mul_left (by linarith) hr_pos
    have hw_eq : w = ‖w‖ • v := (smul_inv_smul₀ hw_ne w).symm
    calc
      ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) w‖
        = ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) (‖w‖ • v)‖ := by rw [← hw_eq]
      _ = ‖w‖ * ‖(fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂) v‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
      _ ≤ ‖w‖ * (4 / (n : ℝ)) := mul_le_mul_of_nonneg_left hv_bound (norm_nonneg w)
      _ = (4 / (n : ℝ)) * ‖w‖ := mul_comm _ _

/-- Open-domain specialization of `FrechetBaireOne.norm_fderivWithin_sub_le_of_mem_approxDiffSet`
stated in terms of `fderiv ℝ f`. -/
theorem norm_fderiv_sub_le_of_mem_approxDiffSet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {n k : ℕ+} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ approxDiffSet f G n k) (hx₂ : x₂ ∈ approxDiffSet f G n k)
    (hdist : ‖x₁ - x₂‖ < 1 / (2 * (k : ℝ))) :
    ‖fderiv ℝ f x₁ - fderiv ℝ f x₂‖ ≤ 4 / (n : ℝ) := by
  rw [← fderivWithin_of_isOpen hG (approxDiffSet_subset_set f G n k hx₁),
    ← fderivWithin_of_isOpen hG (approxDiffSet_subset_set f G n k hx₂)]
  exact norm_fderivWithin_sub_le_of_mem_approxDiffSet hx₁ hx₂ hdist

/-- Helper: every point `z ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)` (with
`G` and `U` open) admits an approximant `x ∈ approxDiffSet f G n m ∩ U` whose derivative within `G`
differs from that at `z` by at most `4 / n` in operator norm. -/
private lemma exists_mem_approxDiffSet_inter_norm_fderivWithin_sub_le
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {n m : ℕ+}
    {U : Set X} (hU : IsOpen U) {z : X}
    (hz : z ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)) :
    ∃ x ∈ approxDiffSet f G n m ∩ U,
      ‖fderivWithin ℝ f G x - fderivWithin ℝ f G z‖ ≤ 4 / (n : ℝ) := by
  rcases hz with ⟨⟨hzD, hzU⟩, hzCl⟩
  rw [differentiabilitySet_eq_iUnion_approxDiffSet hG f n, mem_iUnion] at hzD
  rcases hzD with ⟨k₀, hzk₀⟩
  let k : ℕ+ := max m k₀
  have hzk : z ∈ approxDiffSet f G n k := approxDiffSet_mono f G (le_max_right m k₀) hzk₀
  have hk_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hV_open : IsOpen (U ∩ Metric.ball z (1 / (2 * (k : ℝ)))) :=
    hU.inter Metric.isOpen_ball
  have hzV : z ∈ U ∩ Metric.ball z (1 / (2 * (k : ℝ))) :=
    ⟨hzU, Metric.mem_ball_self hk_pos⟩
  rcases mem_closure_iff.mp hzCl _ hV_open hzV with ⟨x, ⟨hxU, hx_ball⟩, hx_m⟩
  have hxk : x ∈ approxDiffSet f G n k := approxDiffSet_mono f G (le_max_left m k₀) hx_m
  rw [Metric.mem_ball, dist_eq_norm] at hx_ball
  exact ⟨x, ⟨hx_m, hxU⟩, norm_fderivWithin_sub_le_of_mem_approxDiffSet hxk hzk hx_ball⟩

/-- Pairwise operator-norm oscillation bound on
`differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)` for open sets `G, U ⊆ X` with
`Metric.ediam U < ENNReal.ofReal (1 / (2 * m))`. -/
theorem norm_fderivWithin_sub_le_twelve_div_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {n m : ℕ+}
    {U : Set X} (hU : IsOpen U)
    (hdiam : Metric.ediam U < ENNReal.ofReal (1 / (2 * (m : ℝ))))
    {z₁ z₂ : X}
    (hz₁ : z₁ ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m))
    (hz₂ : z₂ ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)) :
    ‖fderivWithin ℝ f G z₁ - fderivWithin ℝ f G z₂‖ ≤ 12 / (n : ℝ) := by
  obtain ⟨x₁, ⟨hx₁m, hx₁U⟩, hx₁z₁⟩ :=
    exists_mem_approxDiffSet_inter_norm_fderivWithin_sub_le hG hU hz₁
  obtain ⟨x₂, ⟨hx₂m, hx₂U⟩, hx₂z₂⟩ :=
    exists_mem_approxDiffSet_inter_norm_fderivWithin_sub_le hG hU hz₂
  have hed : edist x₁ x₂ < ENNReal.ofReal (1 / (2 * (m : ℝ))) :=
    (Metric.edist_le_ediam_of_mem hx₁U hx₂U).trans_lt hdiam
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hed
  have hx₁x₂ : ‖fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂‖ ≤ 4 / (n : ℝ) :=
    norm_fderivWithin_sub_le_of_mem_approxDiffSet hx₁m hx₂m hed
  have hz₁x₁ : ‖fderivWithin ℝ f G z₁ - fderivWithin ℝ f G x₁‖ ≤ 4 / (n : ℝ) := by
    rwa [norm_sub_rev]
  calc
    ‖fderivWithin ℝ f G z₁ - fderivWithin ℝ f G z₂‖
      ≤ ‖fderivWithin ℝ f G z₁ - fderivWithin ℝ f G x₁‖ +
          ‖fderivWithin ℝ f G x₁ - fderivWithin ℝ f G z₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖fderivWithin ℝ f G z₁ - fderivWithin ℝ f G x₁‖ +
          (‖fderivWithin ℝ f G x₁ - fderivWithin ℝ f G x₂‖ +
            ‖fderivWithin ℝ f G x₂ - fderivWithin ℝ f G z₂‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ 4 / (n : ℝ) + (4 / (n : ℝ) + 4 / (n : ℝ)) :=
        add_le_add hz₁x₁ (add_le_add hx₁x₂ hx₂z₂)
    _ = 12 / (n : ℝ) := by ring

/-- Open-domain `fderiv` version of
`FrechetBaireOne.norm_fderivWithin_sub_le_twelve_div_of_isOpen`. -/
theorem norm_fderiv_sub_le_twelve_div_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) {f : X → Y} {n m : ℕ+}
    {U : Set X} (hU : IsOpen U)
    (hdiam : Metric.ediam U < ENNReal.ofReal (1 / (2 * (m : ℝ))))
    {z₁ z₂ : X}
    (hz₁ : z₁ ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m))
    (hz₂ : z₂ ∈ differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)) :
    ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ 12 / (n : ℝ) := by
  rw [← fderivWithin_eq_fderiv_of_mem_differentiabilitySet hG hz₁.1.1,
    ← fderivWithin_eq_fderiv_of_mem_differentiabilitySet hG hz₂.1.1]
  exact norm_fderivWithin_sub_le_twelve_div_of_isOpen hG hU hdiam hz₁ hz₂

/-- If `G ⊆ X` and `U ⊆ X` are open and `Metric.ediam U < ENNReal.ofReal (1 / (2 * m))`, then the
extended diameter (oscillation) of the image of
`differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)` under `fderivWithin ℝ f G` is at
most `ENNReal.ofReal (12 / n)`. -/
theorem ediam_image_fderivWithin_le_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) (n m : ℕ+)
    {U : Set X} (hU : IsOpen U)
    (hdiam : Metric.ediam U < ENNReal.ofReal (1 / (2 * (m : ℝ)))) :
    Metric.ediam ((fderivWithin ℝ f G) ''
      (differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m))) ≤
      ENNReal.ofReal (12 / (n : ℝ)) := by
  rw [Metric.ediam_image_le_iff]
  intro z₁ hz₁ z₂ hz₂
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal
    (norm_fderivWithin_sub_le_twelve_div_of_isOpen hG hU hdiam hz₁ hz₂)

/-- Open-domain `fderiv` version of `FrechetBaireOne.ediam_image_fderivWithin_le_of_isOpen`: if
`G ⊆ X` and `U ⊆ X` are open and `Metric.ediam U < ENNReal.ofReal (1 / (2 * m))`, then the
extended diameter (oscillation) of the image of
`differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)` under `fderiv ℝ f` is at most
`ENNReal.ofReal (12 / n)`. -/
theorem ediam_image_fderiv_le_of_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) (n m : ℕ+)
    {U : Set X} (hU : IsOpen U)
    (hdiam : Metric.ediam U < ENNReal.ofReal (1 / (2 * (m : ℝ)))) :
    Metric.ediam ((fderiv ℝ f) ''
      (differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m))) ≤
      ENNReal.ofReal (12 / (n : ℝ)) := by
  have himg :
      (fderiv ℝ f) '' (differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)) =
        (fderivWithin ℝ f G) ''
          (differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m)) :=
    image_congr fun z hz ↦ (fderivWithin_eq_fderiv_of_mem_differentiabilitySet hG hz.1.1).symm
  rw [himg]
  exact ediam_image_fderivWithin_le_of_isOpen hG f n m hU hdiam

end OscillationBounds

end FrechetBaireOne
