module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Coordinate Spaces, Characteristic Rays, and Multi-Index Jets

This module defines the Euclidean coordinate spaces $\mathbb{R}^{N+1}$ and $\mathbb{R}^{N+2}$ in
characteristic $(t, s, \overline{x}, \overline{y})$ and split $(x, y)$ variables, the
characteristic hyperplane and ray parameterizations, multi-index partial derivatives, $k$-jet
maximum seminorms, and the symbol polynomial $P^\beta$ from `arXiv:2605.05839`.

## Main declarations

- `Papers.arxiv_2605_05839.InitSpace`, `Papers.arxiv_2605_05839.CharSpacetime`,
  `Papers.arxiv_2605_05839.Spacetime`: Euclidean spaces $\mathbb{R}^{1+(d+n)}$,
  $\mathbb{R}^{2+(d+n)}$, and $\mathbb{R}^{(d+1)+(n+1)}$.
- `Papers.arxiv_2605_05839.charToSpacetime`, `Papers.arxiv_2605_05839.spacetimeToChar`:
  coordinate transformations $x_0 = t + s$, $y_0 = t - s$ and their inverse.
- `Papers.arxiv_2605_05839.charHyperplane`, `Papers.arxiv_2605_05839.charRay`: characteristic
  hyperplane $\{x_0 + y_0 = 0\}$ and characteristic line $(X + \tau\theta, Y + \tau\omega)$.
- `Papers.arxiv_2605_05839.multiPartialDeriv`, `Papers.arxiv_2605_05839.distMultiPartialDeriv`,
  `Papers.arxiv_2605_05839.jetMaxNorm`, `Papers.arxiv_2605_05839.symbolPoly`: classical and
  distributional multi-index derivatives $\partial^\beta$, $k$-jet seminorm $|\cdot|_{\xi,\eta,k}$,
  and polynomial $P^\beta$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Coordinates and transformation `\label{uv}`, `\label{xy-tending}`
    (lines 68–73, 146–205): `InitSpace`, `CharSpacetime`, `Spacetime`, `charToSpacetime`,
    `spacetimeToChar`, `charHyperplane`, `charRay`.
  - Multi-index partial derivatives, $P^\beta$, and $|\cdot|_{\xi,\eta,k}$ (lines 220–227,
    629–638): `coordPartial`, `multiPartialDeriv`, `distMultiPartialDeriv`, `jetMaxNorm`,
    `symbolPoly`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace SchwartzMap Topology

/-- Transverse spatial vector space $\mathbb{R}^d$ for $\overline{x}$ and $\overline{\xi}$. -/
abbrev BarX (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Transverse spatial vector space $\mathbb{R}^n$ for $\overline{y}$ and $\overline{\eta}$. -/
abbrev BarY (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- First split Euclidean block $\mathbb{R}^{d+1}$ for $x = (x_0, \overline{x})$ and $\xi$. -/
abbrev SpaceX (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- Second split Euclidean block $\mathbb{R}^{n+1}$ for $y = (y_0, \overline{y})$ and $\eta$. -/
abbrev SpaceY (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- Unit sphere $S^d \subset \mathbb{R}^{d+1}$. -/
abbrev SphereX (d : ℕ) : Type := Metric.sphere (0 : SpaceX d) 1

/-- Unit sphere $S^n \subset \mathbb{R}^{n+1}$. -/
abbrev SphereY (n : ℕ) : Type := Metric.sphere (0 : SpaceY n) 1

/-- Product manifold $\Sigma = S^d \times S^n$. -/
abbrev SigmaManifold (d n : ℕ) : Type := SphereX d × SphereY n

/-- Initial-hyperplane space $\mathbb{R}^{1 + (d + n)}$ for $(s, \overline{x}, \overline{y})$ and
$(\lambda, \overline{\xi}, \overline{\eta})$. -/
abbrev InitSpace (d n : ℕ) : Type := EuclideanSpace ℝ (Fin (1 + (d + n)))

/-- Characteristic spacetime $\mathbb{R}^{2 + (d + n)}$ for $(t, s, \overline{x}, \overline{y})$. -/
abbrev CharSpacetime (d n : ℕ) : Type := EuclideanSpace ℝ (Fin (2 + (d + n)))

/-- Split spacetime $\mathbb{R}^{(d+1)+(n+1)}$ for $(x, y)$ and $(\xi, \eta)$. -/
abbrev Spacetime (d n : ℕ) : Type := EuclideanSpace ℝ (Fin ((d + 1) + (n + 1)))

/-- Initial coordinate $x_0 \in \mathbb{R}$ of a vector $x \in \mathbb{R}^{m+1}$. -/
def headCoord {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := x 0

/-- Transverse coordinate block $\overline{x} \in \mathbb{R}^m$ of $x \in \mathbb{R}^{m+1}$. -/
def tailCoords {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ x i.succ)

/-- Assembly $(x_0, \overline{x}) \in \mathbb{R}^{m+1}$ from $x_0 \in \mathbb{R}$ and
$\overline{x} \in \mathbb{R}^m$. -/
def consCoords {m : ℕ} (x₀ : ℝ) (xBar : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons x₀ xBar.ofLp)

theorem headCoord_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : headCoord x = x 0 := by rfl

theorem tailCoords_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoords x = WithLp.toLp 2 (fun i ↦ x i.succ) := by rfl

theorem consCoords_def {m : ℕ} (x₀ : ℝ) (xBar : EuclideanSpace ℝ (Fin m)) :
    consCoords x₀ xBar = WithLp.toLp 2 (Fin.cons x₀ xBar.ofLp) := by rfl

@[simp]
theorem headCoord_consCoords {m : ℕ} (x₀ : ℝ) (xBar : EuclideanSpace ℝ (Fin m)) :
    headCoord (consCoords x₀ xBar) = x₀ := by rfl

@[simp]
theorem tailCoords_consCoords {m : ℕ} (x₀ : ℝ) (xBar : EuclideanSpace ℝ (Fin m)) :
    tailCoords (consCoords x₀ xBar) = xBar := by ext i; rfl

@[simp]
theorem consCoords_headCoord_tailCoords {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    consCoords (headCoord x) (tailCoords x) = x := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp]
theorem headCoord_zero {m : ℕ} : headCoord (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by rfl

@[simp]
theorem tailCoords_zero {m : ℕ} : tailCoords (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
  ext i; rfl

@[simp]
theorem headCoord_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    headCoord (x + y) = headCoord x + headCoord y := by rfl

@[simp]
theorem headCoord_sub {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    headCoord (x - y) = headCoord x - headCoord y := by rfl

@[simp]
theorem headCoord_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    headCoord (-x) = -headCoord x := by rfl

@[simp]
theorem headCoord_smul {m : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    headCoord (r • x) = r * headCoord x := by rfl

@[simp]
theorem tailCoords_add {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoords (x + y) = tailCoords x + tailCoords y := by ext i; rfl

@[simp]
theorem tailCoords_sub {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoords (x - y) = tailCoords x - tailCoords y := by ext i; rfl

@[simp]
theorem tailCoords_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoords (-x) = -tailCoords x := by ext i; rfl

@[simp]
theorem tailCoords_smul {m : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailCoords (r • x) = r • tailCoords x := by ext i; rfl

theorem inner_eq_headCoord_add_tailCoords {m : ℕ} (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, y⟫_ℝ = headCoord x * headCoord y + ⟪tailCoords x, tailCoords y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_succ, headCoord, tailCoords, mul_comm]

theorem norm_sq_eq_headCoord_add_tailCoords {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = headCoord x ^ 2 + ‖tailCoords x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_headCoord_add_tailCoords, real_inner_self_eq_norm_sq]
  ring

/-- First block projection $x \in \mathbb{R}^{d+1}$ from $z = (x, y) \in \mathbb{R}^{N+2}$. -/
def fstX {d n : ℕ} (z : Spacetime d n) : SpaceX d :=
  WithLp.toLp 2 (fun i ↦ z (Fin.castAdd (n + 1) i))

/-- Second block projection $y \in \mathbb{R}^{n+1}$ from $z = (x, y) \in \mathbb{R}^{N+2}$. -/
def sndY {d n : ℕ} (z : Spacetime d n) : SpaceY n :=
  WithLp.toLp 2 (fun j ↦ z (Fin.natAdd (d + 1) j))

/-- Pair constructor $(x, y) \in \mathbb{R}^{(d+1)+(n+1)}$ from $x \in \mathbb{R}^{d+1}$ and
$y \in \mathbb{R}^{n+1}$. -/
def mkXY {d n : ℕ} (x : SpaceX d) (y : SpaceY n) : Spacetime d n :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

theorem fstX_def {d n : ℕ} (z : Spacetime d n) :
    fstX z = WithLp.toLp 2 (fun i ↦ z (Fin.castAdd (n + 1) i)) := by rfl

theorem sndY_def {d n : ℕ} (z : Spacetime d n) :
    sndY z = WithLp.toLp 2 (fun j ↦ z (Fin.natAdd (d + 1) j)) := by rfl

theorem mkXY_def {d n : ℕ} (x : SpaceX d) (y : SpaceY n) :
    mkXY x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := by rfl

@[simp]
theorem fstX_mkXY {d n : ℕ} (x : SpaceX d) (y : SpaceY n) : fstX (mkXY x y) = x := by
  ext i; simp [fstX, mkXY]

@[simp]
theorem sndY_mkXY {d n : ℕ} (x : SpaceX d) (y : SpaceY n) : sndY (mkXY x y) = y := by
  ext j; simp [sndY, mkXY]

@[simp]
theorem mkXY_fstX_sndY {d n : ℕ} (z : Spacetime d n) : mkXY (fstX z) (sndY z) = z := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [mkXY, fstX]
  · simp [mkXY, sndY]

@[simp]
theorem mkXY_zero_zero {d n : ℕ} : mkXY (0 : SpaceX d) (0 : SpaceY n) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [mkXY]

@[simp]
theorem fstX_zero {d n : ℕ} : fstX (0 : Spacetime d n) = 0 := by ext i; rfl

@[simp]
theorem sndY_zero {d n : ℕ} : sndY (0 : Spacetime d n) = 0 := by ext j; rfl

@[simp]
theorem fstX_add {d n : ℕ} (z w : Spacetime d n) : fstX (z + w) = fstX z + fstX w := by
  ext i; rfl

@[simp]
theorem sndY_add {d n : ℕ} (z w : Spacetime d n) : sndY (z + w) = sndY z + sndY w := by
  ext j; rfl

@[simp]
theorem fstX_sub {d n : ℕ} (z w : Spacetime d n) : fstX (z - w) = fstX z - fstX w := by
  ext i; rfl

@[simp]
theorem sndY_sub {d n : ℕ} (z w : Spacetime d n) : sndY (z - w) = sndY z - sndY w := by
  ext j; rfl

@[simp]
theorem fstX_neg {d n : ℕ} (z : Spacetime d n) : fstX (-z) = -fstX z := by ext i; rfl

@[simp]
theorem sndY_neg {d n : ℕ} (z : Spacetime d n) : sndY (-z) = -sndY z := by ext j; rfl

@[simp]
theorem fstX_smul {d n : ℕ} (r : ℝ) (z : Spacetime d n) : fstX (r • z) = r • fstX z := by
  ext i; rfl

@[simp]
theorem sndY_smul {d n : ℕ} (r : ℝ) (z : Spacetime d n) : sndY (r • z) = r • sndY z := by
  ext j; rfl

theorem mkXY_add {d n : ℕ} (x₁ x₂ : SpaceX d) (y₁ y₂ : SpaceY n) :
    mkXY (x₁ + x₂) (y₁ + y₂) = mkXY x₁ y₁ + mkXY x₂ y₂ := by
  rw [← mkXY_fstX_sndY (mkXY x₁ y₁ + mkXY x₂ y₂)]; simp

theorem mkXY_smul {d n : ℕ} (r : ℝ) (x : SpaceX d) (y : SpaceY n) :
    mkXY (r • x) (r • y) = r • mkXY x y := by
  rw [← mkXY_fstX_sndY (r • mkXY x y)]; simp

theorem inner_spacetime_eq {d n : ℕ} (z w : Spacetime d n) :
    ⟪z, w⟫_ℝ = ⟪fstX z, fstX w⟫_ℝ + ⟪sndY z, sndY w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_add, fstX, sndY]

theorem norm_sq_spacetime_eq {d n : ℕ} (z : Spacetime d n) :
    ‖z‖ ^ 2 = ‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_spacetime_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

@[simp]
theorem inner_mkXY {d n : ℕ} (x₁ x₂ : SpaceX d) (y₁ y₂ : SpaceY n) :
    ⟪mkXY x₁ y₁, mkXY x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [inner_spacetime_eq]; simp

@[simp]
theorem norm_sq_mkXY {d n : ℕ} (x : SpaceX d) (y : SpaceY n) :
    ‖mkXY x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_spacetime_eq]; simp

/-- First scalar coordinate $s$ (or $\lambda$) of $w \in \mathbb{R}^{1+(d+n)}$. -/
def initS {d n : ℕ} (w : InitSpace d n) : ℝ := w (Fin.castAdd (d + n) 0)

/-- $\mathbb{R}^d$ block $\overline{x}$ (or $\overline{\xi}$) of $w \in \mathbb{R}^{1+(d+n)}$. -/
def initBarX {d n : ℕ} (w : InitSpace d n) : BarX d :=
  WithLp.toLp 2 (fun i ↦ w (Fin.natAdd 1 (Fin.castAdd n i)))

/-- $\mathbb{R}^n$ block $\overline{y}$ (or $\overline{\eta}$) of $w \in \mathbb{R}^{1+(d+n)}$. -/
def initBarY {d n : ℕ} (w : InitSpace d n) : BarY n :=
  WithLp.toLp 2 (fun j ↦ w (Fin.natAdd 1 (Fin.natAdd d j)))

/-- Assembly $(s, \overline{x}, \overline{y}) \in \mathbb{R}^{1+(d+n)}$. -/
def mkInit {d n : ℕ} (s : ℝ) (xBar : BarX d) (yBar : BarY n) : InitSpace d n :=
  WithLp.toLp 2 (Fin.append ![s] (Fin.append xBar.ofLp yBar.ofLp))

theorem initS_def {d n : ℕ} (w : InitSpace d n) : initS w = w (Fin.castAdd (d + n) 0) := by rfl

theorem initBarX_def {d n : ℕ} (w : InitSpace d n) :
    initBarX w = WithLp.toLp 2 (fun i ↦ w (Fin.natAdd 1 (Fin.castAdd n i))) := by rfl

theorem initBarY_def {d n : ℕ} (w : InitSpace d n) :
    initBarY w = WithLp.toLp 2 (fun j ↦ w (Fin.natAdd 1 (Fin.natAdd d j))) := by rfl

theorem mkInit_def {d n : ℕ} (s : ℝ) (xBar : BarX d) (yBar : BarY n) :
    mkInit s xBar yBar = WithLp.toLp 2 (Fin.append ![s] (Fin.append xBar.ofLp yBar.ofLp)) := by rfl

@[simp]
theorem initS_mkInit {d n : ℕ} (s : ℝ) (xBar : BarX d) (yBar : BarY n) :
    initS (mkInit s xBar yBar) = s := by simp [initS, mkInit]

@[simp]
theorem initBarX_mkInit {d n : ℕ} (s : ℝ) (xBar : BarX d) (yBar : BarY n) :
    initBarX (mkInit s xBar yBar) = xBar := by ext i; simp [initBarX, mkInit]

@[simp]
theorem initBarY_mkInit {d n : ℕ} (s : ℝ) (xBar : BarX d) (yBar : BarY n) :
    initBarY (mkInit s xBar yBar) = yBar := by ext j; simp [initBarY, mkInit]

@[simp]
theorem mkInit_eta {d n : ℕ} (w : InitSpace d n) :
    mkInit (initS w) (initBarX w) (initBarY w) = w := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a; simp [mkInit, initS]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
    · simp [mkInit, initBarX]
    · simp [mkInit, initBarY]

theorem inner_initSpace_eq {d n : ℕ} (w u : InitSpace d n) :
    ⟪w, u⟫_ℝ = initS w * initS u + ⟪initBarX w, initBarX u⟫_ℝ + ⟪initBarY w, initBarY u⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_add, Fin.sum_univ_one, initS, initBarX, initBarY, mul_comm]
  ring

theorem norm_sq_initSpace_eq {d n : ℕ} (w : InitSpace d n) :
    ‖w‖ ^ 2 = initS w ^ 2 + ‖initBarX w‖ ^ 2 + ‖initBarY w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_initSpace_eq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Time coordinate $t \in \mathbb{R}$ of $q = (t, s, \overline{x}, \overline{y})$. -/
def charT {d n : ℕ} (q : CharSpacetime d n) : ℝ := q (Fin.castAdd (d + n) 0)

/-- Characteristic coordinate $s \in \mathbb{R}$ of $q = (t, s, \overline{x}, \overline{y})$. -/
def charS {d n : ℕ} (q : CharSpacetime d n) : ℝ := q (Fin.castAdd (d + n) 1)

/-- $\mathbb{R}^d$ block $\overline{x}$ of $q = (t, s, \overline{x}, \overline{y})$. -/
def charBarX {d n : ℕ} (q : CharSpacetime d n) : BarX d :=
  WithLp.toLp 2 (fun i ↦ q (Fin.natAdd 2 (Fin.castAdd n i)))

/-- $\mathbb{R}^n$ block $\overline{y}$ of $q = (t, s, \overline{x}, \overline{y})$. -/
def charBarY {d n : ℕ} (q : CharSpacetime d n) : BarY n :=
  WithLp.toLp 2 (fun j ↦ q (Fin.natAdd 2 (Fin.natAdd d j)))

/-- Spatial slice $(s, \overline{x}, \overline{y}) \in \mathbb{R}^{1+(d+n)}$ of $q$. -/
def charSlice {d n : ℕ} (q : CharSpacetime d n) : InitSpace d n :=
  mkInit (charS q) (charBarX q) (charBarY q)

/-- Assembly $(t, w) \in \mathbb{R}^{2+(d+n)}$ from $t \in \mathbb{R}$ and
$w = (s, \overline{x}, \overline{y}) \in \mathbb{R}^{1+(d+n)}$. -/
def mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) : CharSpacetime d n :=
  WithLp.toLp 2 (Fin.append ![t, initS w] (Fin.append (initBarX w).ofLp (initBarY w).ofLp))

theorem charT_def {d n : ℕ} (q : CharSpacetime d n) :
    charT q = q (Fin.castAdd (d + n) 0) := by rfl

theorem charS_def {d n : ℕ} (q : CharSpacetime d n) :
    charS q = q (Fin.castAdd (d + n) 1) := by rfl

theorem charSlice_def {d n : ℕ} (q : CharSpacetime d n) :
    charSlice q = mkInit (charS q) (charBarX q) (charBarY q) := by rfl

theorem mkChar_def {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    mkChar t w =
      WithLp.toLp 2 (Fin.append ![t, initS w]
        (Fin.append (initBarX w).ofLp (initBarY w).ofLp)) := by rfl

@[simp]
theorem charT_mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) : charT (mkChar t w) = t := by
  simp [charT, mkChar]

@[simp]
theorem charS_mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) : charS (mkChar t w) = initS w := by
  simp [charS, mkChar]

@[simp]
theorem charBarX_mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charBarX (mkChar t w) = initBarX w := by ext i; simp [charBarX, mkChar]

@[simp]
theorem charBarY_mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charBarY (mkChar t w) = initBarY w := by ext j; simp [charBarY, mkChar]

@[simp]
theorem charSlice_mkChar {d n : ℕ} (t : ℝ) (w : InitSpace d n) :
    charSlice (mkChar t w) = w := by simp [charSlice]

@[simp]
theorem mkChar_charT_charSlice {d n : ℕ} (q : CharSpacetime d n) :
    mkChar (charT q) (charSlice q) = q := by
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · fin_cases a <;> simp [mkChar, charSlice, charT, charS]
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) b
    · simp [mkChar, charSlice, charBarX]
    · simp [mkChar, charSlice, charBarY]

/-- Characteristic-to-split coordinate map $(t, s, \overline{x}, \overline{y}) \mapsto (x, y)$ with
$x_0 = t + s$ and $y_0 = t - s$. -/
def charToSpacetime {d n : ℕ} (q : CharSpacetime d n) : Spacetime d n :=
  mkXY (consCoords (charT q + charS q) (charBarX q))
    (consCoords (charT q - charS q) (charBarY q))

/-- Split-to-characteristic coordinate map $(x, y) \mapsto (t, s, \overline{x}, \overline{y})$ with
$t = (x_0 + y_0)/2$ and $s = (x_0 - y_0)/2$. -/
def spacetimeToChar {d n : ℕ} (z : Spacetime d n) : CharSpacetime d n :=
  mkChar ((headCoord (fstX z) + headCoord (sndY z)) / 2)
    (mkInit ((headCoord (fstX z) - headCoord (sndY z)) / 2)
      (tailCoords (fstX z)) (tailCoords (sndY z)))

theorem charToSpacetime_def {d n : ℕ} (q : CharSpacetime d n) :
    charToSpacetime q = mkXY (consCoords (charT q + charS q) (charBarX q))
      (consCoords (charT q - charS q) (charBarY q)) := by rfl

theorem spacetimeToChar_def {d n : ℕ} (z : Spacetime d n) :
    spacetimeToChar z = mkChar ((headCoord (fstX z) + headCoord (sndY z)) / 2)
      (mkInit ((headCoord (fstX z) - headCoord (sndY z)) / 2)
        (tailCoords (fstX z)) (tailCoords (sndY z))) := by rfl

@[simp]
theorem spacetimeToChar_charToSpacetime {d n : ℕ} (q : CharSpacetime d n) :
    spacetimeToChar (charToSpacetime q) = q := by
  have h1 : (charT q + charS q + (charT q - charS q)) / 2 = charT q := by ring
  have h2 : (charT q + charS q - (charT q - charS q)) / 2 = charS q := by ring
  simp only [spacetimeToChar, charToSpacetime, fstX_mkXY, sndY_mkXY, headCoord_consCoords,
    tailCoords_consCoords, h1, h2]
  exact mkChar_charT_charSlice q

@[simp]
theorem charToSpacetime_spacetimeToChar {d n : ℕ} (z : Spacetime d n) :
    charToSpacetime (spacetimeToChar z) = z := by
  have h1 : (headCoord (fstX z) + headCoord (sndY z)) / 2 +
      (headCoord (fstX z) - headCoord (sndY z)) / 2 = headCoord (fstX z) := by ring
  have h2 : (headCoord (fstX z) + headCoord (sndY z)) / 2 -
      (headCoord (fstX z) - headCoord (sndY z)) / 2 = headCoord (sndY z) := by ring
  simp [charToSpacetime, spacetimeToChar, h1, h2]

/-- Characteristic hyperplane $\{(x, y) \in \mathbb{R}^{N+2} \mid x_0 + y_0 = 0\}$. -/
def charHyperplane (d n : ℕ) : Set (Spacetime d n) :=
  {z | headCoord (fstX z) + headCoord (sndY z) = 0}

theorem charHyperplane_def (d n : ℕ) :
    charHyperplane d n = {z | headCoord (fstX z) + headCoord (sndY z) = 0} := by rfl

@[simp]
theorem mem_charHyperplane_iff {d n : ℕ} {z : Spacetime d n} :
    z ∈ charHyperplane d n ↔ headCoord (fstX z) + headCoord (sndY z) = 0 := Iff.rfl

/-- Characteristic line parameterization $(X + \tau\theta, Y + \tau\omega)$ in
$\mathbb{R}^{(d+1)+(n+1)}$. -/
def charRay {d n : ℕ} (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    (τ : ℝ) : Spacetime d n :=
  mkXY (X + τ • (θ : SpaceX d)) (Y + τ • (om : SpaceY n))

theorem charRay_def {d n : ℕ} (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    (τ : ℝ) :
    charRay X Y θ om τ = mkXY (X + τ • (θ : SpaceX d)) (Y + τ • (om : SpaceY n)) := by rfl

@[simp]
theorem fstX_charRay {d n : ℕ} (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    (τ : ℝ) : fstX (charRay X Y θ om τ) = X + τ • (θ : SpaceX d) := by simp [charRay]

@[simp]
theorem sndY_charRay {d n : ℕ} (X : SpaceX d) (Y : SpaceY n) (θ : SphereX d) (om : SphereY n)
    (τ : ℝ) : sndY (charRay X Y θ om τ) = Y + τ • (om : SpaceY n) := by simp [charRay]

/-- Coordinate partial derivative $\partial_{z_i} f(z)$ on $\mathbb{R}^m$. -/
def coordPartial {m : ℕ} (i : Fin m) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (z : EuclideanSpace ℝ (Fin m)) : ℂ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

theorem coordPartial_def {m : ℕ} (i : Fin m) (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (z : EuclideanSpace ℝ (Fin m)) :
    coordPartial i f z = fderiv ℝ f z (EuclideanSpace.single i 1) := by rfl

/-- Multi-index partial derivative $\partial^\alpha f = \partial_{z_0}^{\alpha_0} \cdots
\partial_{z_{m-1}}^{\alpha_{m-1}} f$ on $\mathbb{R}^m$. -/
def multiPartialDeriv {m : ℕ} (α : MultiIndex m)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) : EuclideanSpace ℝ (Fin m) → ℂ :=
  Fin.foldr m (fun i g ↦ (coordPartial i)^[α i] g) f

theorem multiPartialDeriv_def {m : ℕ} (α : MultiIndex m)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    multiPartialDeriv α f = Fin.foldr m (fun i g ↦ (coordPartial i)^[α i] g) f := by rfl

@[simp]
theorem multiPartialDeriv_zero {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    multiPartialDeriv (0 : MultiIndex m) f = f := by
  have h : ∀ k (hk : k ≤ m),
      Fin.foldr k (fun i g ↦ (coordPartial ⟨i.1, i.2.trans_le hk⟩)^[(0 : MultiIndex m)
        ⟨i.1, i.2.trans_le hk⟩] g) f = f := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Fin.foldr_succ, Pi.zero_apply, Function.iterate_zero, id_eq]
      exact ih (Nat.le_of_succ_le hk)
  simpa [multiPartialDeriv] using h m le_rfl

/-- Distributional multi-index partial derivative $\partial^\alpha T$ on
$\mathcal{S}'(\mathbb{R}^m, \mathbb{C})$. -/
def distMultiPartialDeriv {m : ℕ} (α : MultiIndex m)
    (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  Fin.foldr m (fun i S ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] S) T

theorem distMultiPartialDeriv_def {m : ℕ} (α : MultiIndex m)
    (T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    distMultiPartialDeriv α T =
      Fin.foldr m (fun i S ↦ (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)))^[α i] S) T :=
  by rfl

/-- Finite index set $\{\alpha \in \mathbb{N}^m \mid |\alpha| \le k\}$ used in $|f|_{z, k}$. -/
def jetIndexFinset (m k : ℕ) : Finset (MultiIndex m) :=
  (MultiIndex.iicFinset (fun _ : Fin m ↦ k)).filter (fun α ↦ α.degree ≤ k)

theorem zero_mem_jetIndexFinset (m k : ℕ) : (0 : MultiIndex m) ∈ jetIndexFinset m k := by
  simp [jetIndexFinset, MultiIndex.mem_iicFinset_iff]

theorem mem_jetIndexFinset_iff {m k : ℕ} {α : MultiIndex m} :
    α ∈ jetIndexFinset m k ↔ α.degree ≤ k := by
  simp only [jetIndexFinset, Finset.mem_filter, MultiIndex.mem_iicFinset_iff, MultiIndex.le_iff,
    and_iff_right_iff_imp]
  exact fun h i ↦ (α.apply_le_degree i).trans h

theorem jetIndexFinset_nonempty (m k : ℕ) : (jetIndexFinset m k).Nonempty :=
  ⟨0, zero_mem_jetIndexFinset m k⟩

/-- Pointwise $k$-jet maximum seminorm
$|f|_{z, k} = \max_{|\alpha| \le k} |\partial^\alpha f(z)|$. -/
def jetMaxNorm {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (z : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  (jetIndexFinset m k).sup' (jetIndexFinset_nonempty m k) (fun α ↦ ‖multiPartialDeriv α f z‖)

theorem jetMaxNorm_def {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (z : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    jetMaxNorm f z k =
      (jetIndexFinset m k).sup' (jetIndexFinset_nonempty m k)
        (fun α ↦ ‖multiPartialDeriv α f z‖) := by rfl

theorem norm_multiPartialDeriv_le_jetMaxNorm {m k : ℕ} {α : MultiIndex m} (hα : α.degree ≤ k)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) (z : EuclideanSpace ℝ (Fin m)) :
    ‖multiPartialDeriv α f z‖ ≤ jetMaxNorm f z k := by
  exact Finset.le_sup' (fun β ↦ ‖multiPartialDeriv β f z‖) (mem_jetIndexFinset_iff.mpr hα)

theorem jetMaxNorm_le_iff {m k : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℂ}
    {z : EuclideanSpace ℝ (Fin m)} {B : ℝ} :
    jetMaxNorm f z k ≤ B ↔ ∀ α : MultiIndex m, α.degree ≤ k → ‖multiPartialDeriv α f z‖ ≤ B := by
  rw [jetMaxNorm_def, Finset.sup'_le_iff]
  simp only [mem_jetIndexFinset_iff]

theorem jetMaxNorm_nonneg {m k : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℂ)
    (z : EuclideanSpace ℝ (Fin m)) : 0 ≤ jetMaxNorm f z k := by
  have h0 : (0 : MultiIndex m).degree ≤ k := by rw [MultiIndex.degree_zero]; exact Nat.zero_le k
  exact (norm_nonneg _).trans (norm_multiPartialDeriv_le_jetMaxNorm h0 f z)

/-- Symbol polynomial $P^\beta(\xi, \eta) = \prod_{a=0}^d (i \xi_a)^{\beta_a}
\prod_{b=0}^n (-i \eta_b)^{\beta_{d+1+b}}$. -/
def symbolPoly {d n : ℕ} (β : MultiIndex ((d + 1) + (n + 1)))
    (ξ : SpaceX d) (η : SpaceY n) : ℂ :=
  (∏ a : Fin (d + 1), (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a)) *
    (∏ b : Fin (n + 1), (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b))

theorem symbolPoly_def {d n : ℕ} (β : MultiIndex ((d + 1) + (n + 1)))
    (ξ : SpaceX d) (η : SpaceY n) :
    symbolPoly β ξ η =
      (∏ a : Fin (d + 1), (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a)) *
        (∏ b : Fin (n + 1), (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b)) := by rfl

@[simp]
theorem symbolPoly_zero {d n : ℕ} (ξ : SpaceX d) (η : SpaceY n) :
    symbolPoly (0 : MultiIndex ((d + 1) + (n + 1))) ξ η = 1 := by simp [symbolPoly]

theorem symbolPoly_smul {d n : ℕ} (β : MultiIndex ((d + 1) + (n + 1))) (r : ℝ)
    (ξ : SpaceX d) (η : SpaceY n) :
    symbolPoly β (r • ξ) (r • η) = (r : ℂ) ^ β.degree * symbolPoly β ξ η := by
  simp only [symbolPoly, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have h1 : ∏ a : Fin (d + 1), (Complex.I * ((r : ℂ) * (ξ a : ℂ))) ^ β (Fin.castAdd (n + 1) a) =
      (∏ a : Fin (d + 1), (r : ℂ) ^ β (Fin.castAdd (n + 1) a)) *
        ∏ a : Fin (d + 1), (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← mul_pow]; ring_nf
  have h2 : ∏ b : Fin (n + 1), (-Complex.I * ((r : ℂ) * (η b : ℂ))) ^ β (Fin.natAdd (d + 1) b) =
      (∏ b : Fin (n + 1), (r : ℂ) ^ β (Fin.natAdd (d + 1) b)) *
        ∏ b : Fin (n + 1), (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [← mul_pow]; ring_nf
  have hdeg : (∏ a : Fin (d + 1), (r : ℂ) ^ β (Fin.castAdd (n + 1) a)) *
      (∏ b : Fin (n + 1), (r : ℂ) ^ β (Fin.natAdd (d + 1) b)) = (r : ℂ) ^ β.degree := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add,
      MultiIndex.degree_def, Fin.sum_univ_add (a := d + 1) (b := n + 1)]
  rw [h1, h2]
  calc ((∏ a, (r : ℂ) ^ β (Fin.castAdd (n + 1) a)) *
          ∏ a, (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a)) *
        ((∏ b, (r : ℂ) ^ β (Fin.natAdd (d + 1) b)) *
          ∏ b, (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b))
      = ((∏ a, (r : ℂ) ^ β (Fin.castAdd (n + 1) a)) *
          (∏ b, (r : ℂ) ^ β (Fin.natAdd (d + 1) b))) *
        ((∏ a, (Complex.I * (ξ a : ℂ)) ^ β (Fin.castAdd (n + 1) a)) *
          ∏ b, (-Complex.I * (η b : ℂ)) ^ β (Fin.natAdd (d + 1) b)) := by ring
    _ = (r : ℂ) ^ β.degree * symbolPoly β ξ η := by rw [hdeg, symbolPoly]

end Papers.arxiv_2605_05839

end
