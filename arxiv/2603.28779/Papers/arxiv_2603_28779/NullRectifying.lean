module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Hazel Diken, "A generalisation
   of g-rectifying and g-normal curves in Lorentzian n-space", arXiv:2603.28779,
   https://arxiv.org/abs/2603.28779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28779.LorentzianFrenet

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Null $g$-Rectifying Curves in Lorentzian $n$-Space

This module formalizes Subsection 3.1 (equations `(3.24a)`–`(3.34)` and Theorem 3) of Almaz and
Diken (*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian $n$-Space*,
`arXiv:2603.28779`) for pseudo-arc-length null curves $\xi : I \to L^{r+2}$ ($n = r + 2 \ge 3$),
proved under standard Lean axioms with exact repaired formulas:

* **Null $g$-rectifying curves (`IsNullGRectifying`)**: $\xi$ is a null $g$-rectifying curve
  (with respect to a $g$-position vector field $\xi_g$) if $\langle \xi_g(s), N_\xi(s) \rangle = 0$
  for all $s \in I$, giving the frame decomposition
  $\xi_g(s) = w_0^r(s)\,T_\xi(s) + \xi_g^{rN}(s)$ (`(3.31)`).
* **Null-frame differential system (`(3.26a)`–`(3.26f)` & `(3.27a)`–`(3.27e)`)**:
  - Along any $g$-position field, $\frac{d}{ds}\langle \xi_g(s), T_\xi(s) \rangle =
    \langle \xi_g(s), N_\xi(s) \rangle$ (`(3.26c)`). Hence for a null $g$-rectifying curve on a
    convex interval $I$, $w_1^r(s) = c_1$ is **constant** (repairing `(3.27b)` $w_1^r = s + c_1$).
  - On open $I$, $w_0^r(s) = \kappa_1(s)\,w_1^r(s) = c_1 \kappa_1(s)$ (`(3.26b)`).
  - For $r \ge 2$, $w_2^r(s) = (w_0^{r\prime}(s) - g(s)) / \kappa_2(s) =
    (c_1 \kappa_1'(s) - g(s)) / \kappa_2(s)$ (`(3.26a)`, repairing `(3.27c)`).
  - Higher binormal ODEs `(3.26d)`–`(3.26f)`, algebraic recursion `(3.27e)` / `(3.33)`, and
    integral representation `(3.27d)` / `(3.34)` for the last binormal coordinate.
* **Repaired square-norm law (`nullGRectifying_sqNorm_eq`)**: on an open convex interval $I$ with
  primitive $G' = g$, $\langle \xi_g(s), \xi_g(s) \rangle = 2 c_1 G(s) + C_0$ and
  $\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = 2 c_1 G(s) + C_0 - 2 c_1^2 \kappa_1(s)$, both
  reducing to the constant $C_0$ when $c_1 = 0$.
* **Theorem 3 (`theorem3_null_gRectifying` & converses)**: full forward characterization together
  with converses from constant $\langle \xi_g, T_\xi \rangle = c_1$ (and equivalence on open
  convex $I$), from the repaired square-norm law, from the tangential and second binormal
  projections, and from the rectifying frame decomposition.

## Main declarations

* `Papers.arxiv_2603_28779.IsNullGRectifying`
* `Papers.arxiv_2603_28779.nullTangentialCoord`,
  `Papers.arxiv_2603_28779.nullFirstBinormalCoord`,
  `Papers.arxiv_2603_28779.nullBinormalCoord`,
  `Papers.arxiv_2603_28779.nullNormalPart`
* `Papers.arxiv_2603_28779.nullFirstBinormalCoord_hasDerivAt`,
  `Papers.arxiv_2603_28779.nullFirstBinormalCoord_const`
* `Papers.arxiv_2603_28779.nullTangentialCoord_eq`,
  `Papers.arxiv_2603_28779.nullTangentialCoord_hasDerivAt`,
  `Papers.arxiv_2603_28779.nullSecondBinormal_eq`
* `Papers.arxiv_2603_28779.nullHigherBinormalCoord_hasDerivAt`,
  `Papers.arxiv_2603_28779.nullHigherBinormal_eq`,
  `Papers.arxiv_2603_28779.nullLastBinormal_hasDerivAt`,
  `Papers.arxiv_2603_28779.nullLastBinormal_eq_integral`
* `Papers.arxiv_2603_28779.nullGRectifying_sqNorm_eq`
* `Papers.arxiv_2603_28779.theorem3_null_gRectifying`,
  `Papers.arxiv_2603_28779.theorem3_converse_of_firstBinormal_const`,
  `Papers.arxiv_2603_28779.isNullGRectifying_iff_firstBinormal_const`,
  `Papers.arxiv_2603_28779.theorem3_converse_of_sqNorm`,
  `Papers.arxiv_2603_28779.theorem3_converse_of_tangential_and_secondBinormal`,
  `Papers.arxiv_2603_28779.theorem3_converse_of_decomp`

## Source correspondence

* Subsection 3.1, `(3.25)`–`(3.26f)`: `nullFirstBinormalCoord_hasDerivAt`,
  `nullTangentialCoord_eq`, `nullTangentialCoord_hasDerivAt`,
  `nullHigherBinormalCoord_hasDerivAt`, `nullLastBinormal_hasDerivAt`.
* Subsection 3.1, `(3.27a)`–`(3.27e)` & `(3.31)`–`(3.34)`: `nullGRectifying_decomp`,
  `nullFirstBinormalCoord_const`, `nullSecondBinormal_eq`, `nullHigherBinormal_eq`,
  `nullLastBinormal_eq_integral`, `nullGRectifying_sqNorm_eq`.
* Subsection 3.1, Theorem 3: `theorem3_null_gRectifying`,
  `theorem3_converse_of_firstBinormal_const`, `isNullGRectifying_iff_firstBinormal_const`,
  `theorem3_converse_of_sqNorm`, `theorem3_converse_of_tangential_and_secondBinormal`,
  `theorem3_converse_of_decomp`.
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2603_28779

/-! ### Definitions and Frame Decompositions -/

section DefinitionsAndDecompositions

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- A pseudo-arc-length null curve `ξ : I → L^{r+2}` is a **null $g$-rectifying curve** (with
respect to a $g$-position vector field `ξg`) if `ξg(s)` lies in the rectifying subspace
orthogonal to the unit spacelike principal normal $N_\xi(s)$ for all `s ∈ I`, i.e.,
$\langle \xi_g(s), N_\xi(s) \rangle = 0$. -/
def IsNullGRectifying (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) : Prop :=
  ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = 0

@[simp]
theorem isNullGRectifying_iff (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    IsNullGRectifying F ξg ↔ ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = 0 :=
  Iff.rfl

/-- Tangential coordinate $w_0^r(s) = \langle \xi_g(s), B_0^\xi(s) \rangle$ (the coefficient of
$T_\xi(s)$ in `NullFrenetFrame.coord_decomp`, since $\langle T_\xi, B_0^\xi \rangle = 1$). -/
noncomputable def nullTangentialCoord (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : ℝ :=
  TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)

theorem nullTangentialCoord_def (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    nullTangentialCoord F ξg = fun s ↦ TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by
  rfl

@[simp]
theorem nullTangentialCoord_apply (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    nullTangentialCoord F ξg s = TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by
  rfl

/-- First binormal coordinate $w_1^r(s) = \langle \xi_g(s), T_\xi(s) \rangle$ (the coefficient of
the null binormal $B_0^\xi(s) = B_1^\xi(s)$ in `NullFrenetFrame.coord_decomp`). -/
noncomputable def nullFirstBinormalCoord (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : ℝ :=
  TauCeti.lorentzForm (ξg s) (F.T s)

theorem nullFirstBinormalCoord_def (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    nullFirstBinormalCoord F ξg = fun s ↦ TauCeti.lorentzForm (ξg s) (F.T s) := by
  rfl

@[simp]
theorem nullFirstBinormalCoord_apply (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    nullFirstBinormalCoord F ξg s = TauCeti.lorentzForm (ξg s) (F.T s) := by
  rfl

/-- Unified binormal coordinate $w_{i+1}^r(s)$ for $i \in \mathrm{Fin}\,r$: equals
$\langle \xi_g(s), T_\xi(s) \rangle$ at $i = 0$ and $\langle \xi_g(s), B_i^\xi(s) \rangle$ for
$i \ge 1$, matching `NullFrenetFrame.coord_decomp` and
`NullFrenetFrame.lorentzSqNorm_linearComb`. -/
noncomputable def nullBinormalCoord (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (i : Fin r) (s : ℝ) : ℝ :=
  if i.1 = 0 then TauCeti.lorentzForm (ξg s) (F.T s)
  else TauCeti.lorentzForm (ξg s) (F.B i s)

@[simp]
theorem nullBinormalCoord_zero (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    nullBinormalCoord F ξg ⟨0, F.hr⟩ s = TauCeti.lorentzForm (ξg s) (F.T s) := by
  simp [nullBinormalCoord]

@[simp]
theorem nullBinormalCoord_of_ne_zero (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) {i : Fin r} (hi : i.1 ≠ 0) (s : ℝ) :
    nullBinormalCoord F ξg i s = TauCeti.lorentzForm (ξg s) (F.B i s) := by
  simp [nullBinormalCoord, hi]

/-- Normal (binormal-span) component
$\xi_g^{rN}(s) = \sum_{i=0}^{r-1} w_{i+1}^r(s)\,B_i^\xi(s)$ of $\xi_g$ (`(3.31)`). -/
noncomputable def nullNormalPart (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : LorentzSpace (r + 1) :=
  ∑ i : Fin r, nullBinormalCoord F ξg i s • F.B i s

theorem nullNormalPart_def (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    nullNormalPart F ξg = fun s ↦ ∑ i : Fin r, nullBinormalCoord F ξg i s • F.B i s := by
  rfl

@[simp]
theorem nullNormalPart_apply (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    nullNormalPart F ξg s = ∑ i : Fin r, nullBinormalCoord F ξg i s • F.B i s := by
  rfl

/-- Any null $g$-rectifying curve decomposes in the null Frenet frame as
$\xi_g(s) = w_0^r(s)\,T_\xi(s) + \xi_g^{rN}(s)$ (`(3.31)`). -/
theorem nullGRectifying_decomp (F : NullFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hrect : IsNullGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    ξg s = nullTangentialCoord F ξg s • F.T s + nullNormalPart F ξg s := by
  have hdec := F.coord_decomp hs (ξg s)
  rw [hrect s hs, zero_smul, add_zero] at hdec
  have hsplit : nullNormalPart F ξg s =
      TauCeti.lorentzForm (ξg s) (F.T s) • F.B ⟨0, F.hr⟩ s +
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
        TauCeti.lorentzForm (ξg s) (F.B i s) • F.B i s := by
    rw [nullNormalPart_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ i.1 = 0)]
    have hfilt0 : Finset.univ.filter (fun i : Fin r ↦ i.1 = 0) = {⟨0, F.hr⟩} := by
      ext i
      simp [Fin.ext_iff]
    rw [hfilt0, Finset.sum_singleton, nullBinormalCoord_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [nullBinormalCoord_of_ne_zero F ξg (Finset.mem_filter.mp hi).2 s]
  rw [hdec, hsplit, nullTangentialCoord_apply, add_assoc]

/-- Lorentzian square norm of a null $g$-rectifying curve expanded in null-frame coordinates:
$\langle \xi_g(s), \xi_g(s) \rangle = 2 w_0^r(s) w_1^r(s) + \sum_{i \ge 1} (w_{i+1}^r(s))^2$. -/
theorem nullGRectifying_sqNorm (F : NullFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hrect : IsNullGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (ξg s) =
      2 * nullTangentialCoord F ξg s * nullFirstBinormalCoord F ξg s +
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
          nullBinormalCoord F ξg i s ^ 2 := by
  have hdec := nullGRectifying_decomp F hrect hs
  have hsq := F.lorentzSqNorm_linearComb hs (nullTangentialCoord F ξg s) 0
    (fun i ↦ nullBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, add_zero] at hsq
  rw [nullNormalPart_apply] at hdec
  rw [← hdec] at hsq
  simpa only [nullBinormalCoord_zero, nullFirstBinormalCoord_apply, zero_pow two_ne_zero,
    add_zero] using hsq

/-- Lorentzian square norm of the binormal component $\xi_g^{rN}(s)$:
$\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = \sum_{i \ge 1} (w_{i+1}^r(s))^2$. -/
theorem nullNormalPart_sqNorm (F : NullFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.1 ≠ 0),
        nullBinormalCoord F ξg i s ^ 2 := by
  have hsq := F.lorentzSqNorm_linearComb hs 0 0 (fun i ↦ nullBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, zero_smul, add_zero, zero_add] at hsq
  rw [nullNormalPart_apply, hsq]
  ring

/-- Algebraic relation between the total Lorentzian square norm and the normal-part square norm
along a null $g$-rectifying curve:
$\langle \xi_g(s), \xi_g(s) \rangle = 2 w_0^r(s) w_1^r(s) +
\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle$. -/
theorem nullGRectifying_sqNorm_eq_add_normalPart (F : NullFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hrect : IsNullGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (ξg s) =
      2 * nullTangentialCoord F ξg s * nullFirstBinormalCoord F ξg s +
        TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) := by
  rw [nullGRectifying_sqNorm F hrect hs, nullNormalPart_sqNorm F ξg hs]

end DefinitionsAndDecompositions

/-! ### Null Frenet Differential System and Repaired Square-Norm Law -/

section DifferentialSystem

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- Along a $g$-position vector field $\xi_g$ of a null curve $\xi$,
$\xi_g'(s) = g(s)\,T_\xi(s)$. -/
theorem nullGPositionField_hasDerivAt_T (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt ξg (g s • F.T s) s := by
  have hT : deriv ξ s = F.T s := (F.null_speed s hs).1.deriv
  simpa only [hT] using (isGPositionField_iff I ξ g ξg).mp hg s hs

/-- Equation `(3.26c)`: along **any** $g$-position vector field of a null curve $\xi$,
$\frac{d}{ds}\langle \xi_g(s), T_\xi(s) \rangle = \langle \xi_g(s), N_\xi(s) \rangle$. -/
theorem nullFirstBinormalCoord_hasDerivAt (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (nullFirstBinormalCoord F ξg) (TauCeti.lorentzForm (ξg s) (F.N s)) s := by
  have hd := hasDerivAt_lorentzForm (nullGPositionField_hasDerivAt_T F hg hs) (F.deriv_T s hs)
  rw [nullFirstBinormalCoord_def]
  refine hd.congr_deriv ?_
  simp only [map_smul, smul_apply, smul_eq_mul, (F.null_speed s hs).2.1, mul_zero, zero_add]

/-- Repaired equation `(3.27b)`: along a null $g$-rectifying curve on a convex interval $I$,
$(w_1^r)'(s) = 0$, so $w_1^r(s) = \langle \xi_g(s), T_\xi(s) \rangle$ is **constant**
(repairing the paper's $w_1^r = s + c_1$). -/
theorem nullFirstBinormalCoord_const (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hI : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) :
    nullFirstBinormalCoord F ξg s = nullFirstBinormalCoord F ξg s₀ := by
  refine eq_const_of_hasDerivAt_zero hI ?_ hs hs₀
  intro t ht
  simpa only [hrect t ht] using nullFirstBinormalCoord_hasDerivAt F hg ht

/-- Equation `(3.26b)`: on an open interval $I$, differentiating
$\langle \xi_g(s), N_\xi(s) \rangle = 0$ yields
$w_0^r(s) = \kappa_1(s)\,w_1^r(s)$. -/
theorem nullTangentialCoord_eq (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hI : IsOpen I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    nullTangentialCoord F ξg s = F.kappa1 s * nullFirstBinormalCoord F ξg s := by
  have hd := hasDerivAt_lorentzForm (nullGPositionField_hasDerivAt_T F hg hs) (F.deriv_N s hs)
  have hzero : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.N t)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun t ht ↦ hrect t ht)
  have hderiv_eq : TauCeti.lorentzForm (g s • F.T s) (F.N s) +
      TauCeti.lorentzForm (ξg s) (F.kappa1 s • F.T s - F.B ⟨0, F.hr⟩ s) = 0 :=
    hd.unique hzero
  simp only [map_sub, map_smul, smul_apply, smul_eq_mul, F.ortho_TN s hs, mul_zero,
    zero_add] at hderiv_eq
  rw [nullTangentialCoord_apply, nullFirstBinormalCoord_apply]
  linarith

/-- Equation `(3.26a)`: along a null $g$-rectifying curve, differentiating
$w_0^r(s) = \langle \xi_g(s), B_0^\xi(s) \rangle$ yields
$(w_0^r)'(s) = g(s) + \kappa_2(s)\,w_2^r(s)$ (for $r \ge 2$, and $(w_0^r)'(s) = g(s)$ for
$r = 1$). -/
theorem nullTangentialCoord_hasDerivAt (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsNullGRectifying F ξg) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (nullTangentialCoord F ξg)
      (g s + if h1 : 1 < r then F.kappa2 s * nullBinormalCoord F ξg ⟨1, h1⟩ s else 0) s := by
  have hd := hasDerivAt_lorentzForm (nullGPositionField_hasDerivAt_T F hg hs)
    (F.deriv_B ⟨0, F.hr⟩ s hs)
  rw [nullTangentialCoord_def]
  refine hd.congr_deriv ?_
  have hTB0 : TauCeti.lorentzForm (g s • F.T s) (F.B ⟨0, F.hr⟩ s) = g s := by
    simp only [map_smul, smul_apply, smul_eq_mul, F.inner_TB0 s hs, mul_one]
  rw [hTB0]
  congr 1
  simp only [↓reduceDIte, map_add, map_smul, smul_eq_mul, hrect s hs, mul_zero, zero_add]
  split_ifs with h1
  · simp only [map_smul, smul_eq_mul]
    rw [nullBinormalCoord_of_ne_zero F ξg (by simp : (⟨1, h1⟩ : Fin r).1 ≠ 0) s]
  · simp only [map_zero]

/-- Solving `(3.26a)` for the second binormal coordinate when $r \ge 2$:
$w_2^r(s) = \langle \xi_g(s), B_1^\xi(s) \rangle =
\frac{(w_0^r)'(s) - g(s)}{\kappa_2(s)}$. -/
theorem nullSecondBinormal_eq (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    nullBinormalCoord F ξg ⟨1, hr2⟩ s =
      (deriv (nullTangentialCoord F ξg) s - g s) / F.kappa2 s := by
  have hderiv := (nullTangentialCoord_hasDerivAt F hg hrect hs).deriv
  simp only [hr2, ↓reduceDIte] at hderiv
  rw [eq_div_iff (F.kappa2_ne s hs)]
  linarith

/-- Repaired equation `(3.27c)`: on an open convex interval $I$ with $r \ge 2$, if $\kappa_1$ has
derivative $\kappa_1'$ at $s \in I$, then
$w_2^r(s) = \frac{c_1 \kappa_1'(s) - g(s)}{\kappa_2(s)}$ where
$c_1 = \langle \xi_g(s_0), T_\xi(s_0) \rangle$. -/
theorem nullSecondBinormal_eq_of_kappa1_hasDerivAt (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    {s₀ s κ₁' : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I) (hκ1 : HasDerivAt F.kappa1 κ₁' s) :
    nullBinormalCoord F ξg ⟨1, hr2⟩ s =
      (nullFirstBinormalCoord F ξg s₀ * κ₁' - g s) / F.kappa2 s := by
  have hw0_eq : ∀ t ∈ I,
      nullTangentialCoord F ξg t = nullFirstBinormalCoord F ξg s₀ * F.kappa1 t := by
    intro t ht
    rw [nullTangentialCoord_eq F hI_open hg hrect ht,
      nullFirstBinormalCoord_const F hI_conv hg hrect hs₀ ht, mul_comm]
  have hd_w0 : HasDerivAt (nullTangentialCoord F ξg) (nullFirstBinormalCoord F ξg s₀ * κ₁') s :=
    (hκ1.const_mul (nullFirstBinormalCoord F ξg s₀)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hw0_eq t ht)
  rw [nullSecondBinormal_eq F hr2 hg hrect hs, hd_w0.deriv]

/-- Equations `(3.26d)`–`(3.26f)`: derivative ODE system for the higher binormal coordinates
$w_{i+1}^r(s) = \langle \xi_g(s), B_i^\xi(s) \rangle$ ($i \ge 1$) along any $g$-position vector
field of a null curve $\xi$. -/
theorem nullHigherBinormalCoord_hasDerivAt (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (i : Fin r) (hi0 : 0 < i.1) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (nullBinormalCoord F ξg i)
      (if h1 : i.1 = 1 then
        -F.kappa2 s * nullFirstBinormalCoord F ξg s +
          (if h2 : 2 < r then
            F.kappaB ⟨0, by omega⟩ s * nullBinormalCoord F ξg ⟨2, h2⟩ s
           else 0)
       else
        -F.kappaB ⟨i.1 - 2, by omega⟩ s * nullBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s +
          (if hnext : i.1 + 1 < r then
            F.kappaB ⟨i.1 - 1, by omega⟩ s * nullBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s
           else 0)) s := by
  have hi_ne : i.1 ≠ 0 := by omega
  have hfun : nullBinormalCoord F ξg i = fun t ↦ TauCeti.lorentzForm (ξg t) (F.B i t) := by
    funext t
    exact nullBinormalCoord_of_ne_zero F ξg hi_ne t
  rw [hfun]
  have hd := hasDerivAt_lorentzForm (nullGPositionField_hasDerivAt_T F hg hs) (F.deriv_B i s hs)
  refine hd.congr_deriv ?_
  have hTBi : TauCeti.lorentzForm (g s • F.T s) (F.B i s) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, F.ortho_TB_succ i hi_ne s hs, mul_zero]
  rw [hTBi, zero_add]
  simp only [hi_ne, ↓reduceDIte]
  by_cases h1 : i.1 = 1
  · simp only [h1, ↓reduceDIte, map_add, map_smul, smul_eq_mul, nullFirstBinormalCoord_apply]
    congr 1
    by_cases h2 : 2 < r
    · simp only [h2, ↓reduceDIte, map_smul, smul_eq_mul]
      rw [nullBinormalCoord_of_ne_zero F ξg (by simp : (⟨2, h2⟩ : Fin r).1 ≠ 0) s]
    · simp only [h2, ↓reduceDIte, map_zero]
  · simp only [h1, ↓reduceDIte, map_add, map_smul, smul_eq_mul]
    rw [nullBinormalCoord_of_ne_zero F ξg (by simp; omega : (⟨i.1 - 1, by omega⟩ : Fin r).1 ≠ 0) s]
    congr 1
    by_cases hnext : i.1 + 1 < r
    · simp only [hnext, ↓reduceDIte, map_smul, smul_eq_mul]
      rw [nullBinormalCoord_of_ne_zero F ξg
        (by simp : (⟨i.1 + 1, hnext⟩ : Fin r).1 ≠ 0) s]
    · simp only [hnext, ↓reduceDIte, map_zero]

/-- Equations `(3.27e)` and `(3.33)`: solving `(3.26d)`–`(3.26e)` for the next binormal
coordinate $w_{i+2}^r(s) = \langle \xi_g(s), B_{i+1}^\xi(s) \rangle$ when $0 < i$ and
$i + 1 < r$. -/
theorem nullHigherBinormal_eq (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (i : Fin r) (hi0 : 0 < i.1) (hnext : i.1 + 1 < r) {s : ℝ} (hs : s ∈ I) :
    nullBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s =
      (deriv (nullBinormalCoord F ξg i) s +
        (if i.1 = 1 then
          F.kappa2 s * nullFirstBinormalCoord F ξg s
         else
          F.kappaB ⟨i.1 - 2, by omega⟩ s *
            nullBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s)) /
        F.kappaB ⟨i.1 - 1, by omega⟩ s := by
  have hderiv := (nullHigherBinormalCoord_hasDerivAt F hg i hi0 hs).deriv
  have hkne : F.kappaB ⟨i.1 - 1, by omega⟩ s ≠ 0 := F.kappaB_ne ⟨i.1 - 1, by omega⟩ s hs
  rw [eq_div_iff hkne]
  by_cases h1 : i.1 = 1
  · have h2 : 2 < r := by omega
    have hidx_k : (⟨0, by omega⟩ : Fin (r - 2)) = ⟨i.1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx_b : (⟨2, h2⟩ : Fin r) = ⟨i.1 + 1, hnext⟩ :=
      Fin.ext (by dsimp; omega)
    simp only [h1, h2, ↓reduceDIte] at hderiv
    rw [hidx_k, hidx_b] at hderiv
    simp only [h1, ↓reduceIte]
    have hidx_k1 : (⟨i.1 - 1, by omega⟩ : Fin (r - 2)) = ⟨1 - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx_b1 : (⟨i.1 + 1, hnext⟩ : Fin r) = ⟨1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx_k1, hidx_b1] at hderiv
    linarith
  · simp only [h1, hnext, ↓reduceDIte, ↓reduceIte] at hderiv ⊢
    linarith

/-- Equation `(3.26f)`: derivative of the last binormal coordinate
$w_r^r(s) = \langle \xi_g(s), B_{r-1}^\xi(s) \rangle$ when $r \ge 2$ (`n ≥ 4`). -/
theorem nullLastBinormal_hasDerivAt (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (nullBinormalCoord F ξg ⟨r - 1, by omega⟩)
      (-(if hr3 : r = 2 then
          F.kappa2 s * nullFirstBinormalCoord F ξg s
         else
          F.kappaB ⟨r - 3, by omega⟩ s * nullBinormalCoord F ξg ⟨r - 2, by omega⟩ s)) s := by
  have hd := nullHigherBinormalCoord_hasDerivAt F hg ⟨r - 1, by omega⟩ (by simp; omega) hs
  refine hd.congr_deriv ?_
  by_cases hr3 : r = 2
  · subst hr3
    simp only [Nat.reduceSub, ↓reduceDIte, Nat.lt_irrefl, add_zero, neg_mul]
  · have hnot1 : (⟨r - 1, by omega⟩ : Fin r).1 ≠ 1 := by simp; omega
    have hnotnext : ¬ (⟨r - 1, by omega⟩ : Fin r).1 + 1 < r := by simp; omega
    simp only [hnot1, hr3, hnotnext, ↓reduceDIte, add_zero, neg_mul]
    have hidx_k : (⟨(⟨r - 1, by omega⟩ : Fin r).1 - 2, by omega⟩ : Fin (r - 2)) =
        ⟨r - 3, by omega⟩ := Fin.ext (by simp; omega)
    have hidx_b : (⟨(⟨r - 1, by omega⟩ : Fin r).1 - 1, by omega⟩ : Fin r) =
        ⟨r - 2, by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx_k, hidx_b]

/-- Equations `(3.27d)` and `(3.34)`: integral representation of the last binormal coordinate
$w_r^r(s) = w_r^r(s_0) - \int_{s_0}^s \kappa_{n-2}(t)\,w_{n-3}^r(t)\,dt$ on a convex interval
$I$ when $r \ge 2$ (`n ≥ 4`). -/
theorem nullLastBinormal_eq_integral (F : NullFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r) (hI : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I)
    (hint : IntervalIntegrable
      (fun t ↦ if hr3 : r = 2 then
          F.kappa2 t * nullFirstBinormalCoord F ξg t
        else
          F.kappaB ⟨r - 3, by omega⟩ t * nullBinormalCoord F ξg ⟨r - 2, by omega⟩ t)
      volume s₀ s) :
    nullBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
      nullBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
        ∫ t in s₀..s,
          (if hr3 : r = 2 then
            F.kappa2 t * nullFirstBinormalCoord F ξg t
           else
            F.kappaB ⟨r - 3, by omega⟩ t * nullBinormalCoord F ξg ⟨r - 2, by omega⟩ t) := by
  have hsub : uIcc s₀ s ⊆ I := hI.ordConnected.uIcc_subset hs₀ hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ nullLastBinormal_hasDerivAt F hr2 hg (hsub ht)) hint.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- **Repaired square-norm law**: on an open convex interval $I$ with primitive $G$
($G'(s) = g(s)$) and basepoint $s_0 \in I$, along a null $g$-rectifying curve there exist
constants $c_1 = \langle \xi_g(s_0), T_\xi(s_0) \rangle$ and
$C_0 = \langle \xi_g(s_0), \xi_g(s_0) \rangle - 2 c_1 G(s_0)$ such that for all $s \in I$:
1. $\langle \xi_g(s), T_\xi(s) \rangle = c_1$,
2. $\langle \xi_g(s), \xi_g(s) \rangle = 2 c_1 G(s) + C_0$,
3. $\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = 2 c_1 G(s) + C_0 - 2 c_1^2 \kappa_1(s)$. -/
theorem nullGRectifying_sqNorm_eq (F : NullFrenetFrame r I ξ) {g G : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ c₁ C₀ : ℝ,
      c₁ = TauCeti.lorentzForm (ξg s₀) (F.T s₀) ∧
      C₀ = TauCeti.lorentzForm (ξg s₀) (ξg s₀) - 2 * c₁ * G s₀ ∧
      ∀ s ∈ I,
        TauCeti.lorentzForm (ξg s) (F.T s) = c₁ ∧
        TauCeti.lorentzForm (ξg s) (ξg s) = 2 * c₁ * G s + C₀ ∧
        TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
          2 * c₁ * G s + C₀ - 2 * c₁ ^ 2 * F.kappa1 s := by
  let c₁ : ℝ := TauCeti.lorentzForm (ξg s₀) (F.T s₀)
  let C₀ : ℝ := TauCeti.lorentzForm (ξg s₀) (ξg s₀) - 2 * c₁ * G s₀
  have hc₁ : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = c₁ := fun s hs ↦
    nullFirstBinormalCoord_const F hI_conv hg hrect hs₀ hs
  have hdiff_zero : ∀ s ∈ I,
      HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t) - 2 * c₁ * G t) 0 s := by
    intro s hs
    have hnorm := hasDerivAt_lorentzSqNorm (nullGPositionField_hasDerivAt_T F hg hs)
    have hG2 := (hG s hs).const_mul (2 * c₁)
    refine (hnorm.sub hG2).congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s),
      hc₁ s hs]
    ring
  refine ⟨c₁, C₀, rfl, rfl, fun s hs ↦ ?_⟩
  have hsq_eq : TauCeti.lorentzForm (ξg s) (ξg s) = 2 * c₁ * G s + C₀ := by
    have hconst := eq_const_of_hasDerivAt_zero hI_conv hdiff_zero hs hs₀
    dsimp only [C₀]
    linarith
  have hN_eq : TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
      2 * c₁ * G s + C₀ - 2 * c₁ ^ 2 * F.kappa1 s := by
    have hrel := nullGRectifying_sqNorm_eq_add_normalPart F hrect hs
    have hw0 := nullTangentialCoord_eq F hI_open hg hrect hs
    rw [hw0, nullFirstBinormalCoord_apply, hc₁ s hs, hsq_eq] at hrel
    linarith
  exact ⟨hc₁ s hs, hsq_eq, hN_eq⟩

/-- Corollary of `nullGRectifying_sqNorm_eq`: when $c_1 = \langle \xi_g(s_0), T_\xi(s_0) \rangle
= 0$, both the total square norm $\langle \xi_g(s), \xi_g(s) \rangle$ and the normal-part square
norm $\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle$ are constant (equal to
$C_0 = \langle \xi_g(s_0), \xi_g(s_0) \rangle$), and the tangential coordinate vanishes. -/
theorem nullGRectifying_sqNorm_const_of_firstBinormal_zero (F : NullFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hc₀ : TauCeti.lorentzForm (ξg s₀) (F.T s₀) = 0) :
    ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (F.T s) = 0 ∧
      nullTangentialCoord F ξg s = 0 ∧
      TauCeti.lorentzForm (ξg s) (ξg s) = TauCeti.lorentzForm (ξg s₀) (ξg s₀) ∧
      TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
        TauCeti.lorentzForm (ξg s₀) (ξg s₀) := by
  have hc₁ : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = 0 := fun s hs ↦ by
    have h := nullFirstBinormalCoord_const F hI_conv hg hrect hs₀ hs
    simpa only [nullFirstBinormalCoord_apply, hc₀] using h
  have hnorm_zero : ∀ s ∈ I, HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t)) 0 s := by
    intro s hs
    refine (hasDerivAt_lorentzSqNorm (nullGPositionField_hasDerivAt_T F hg hs)).congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s),
      hc₁ s hs, mul_zero]
  intro s hs
  have hw0 : nullTangentialCoord F ξg s = 0 := by
    rw [nullTangentialCoord_eq F hI_open hg hrect hs, nullFirstBinormalCoord_apply, hc₁ s hs,
      mul_zero]
  have hsq : TauCeti.lorentzForm (ξg s) (ξg s) = TauCeti.lorentzForm (ξg s₀) (ξg s₀) :=
    eq_const_of_hasDerivAt_zero hI_conv hnorm_zero hs hs₀
  have hN : TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
      TauCeti.lorentzForm (ξg s₀) (ξg s₀) := by
    have hrel := nullGRectifying_sqNorm_eq_add_normalPart F hrect hs
    rw [hw0, hsq] at hrel
    linarith
  exact ⟨hc₁ s hs, hw0, hsq, hN⟩

end DifferentialSystem

/-! ### Theorem 3: Characterization of Null $g$-Rectifying Curves -/

section Theorem3

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- **Theorem 3 (Forward direction, Almaz–Diken `arXiv:2603.28779`, Subsection 3.1, repaired)**:
If $\xi$ is a pseudo-arc-length null $g$-rectifying curve on an open convex interval $I$ with
primitive $G$ ($G' = g$) and basepoint $s_0 \in I$, then there exist constants $c_1, C_0 \in
\mathbb{R}$ such that for all $s \in I$:
1. $\langle \xi_g(s), \xi_g(s) \rangle = 2 c_1 G(s) + C_0$ (repaired `(1)`),
2. $\langle \xi_g(s), B_0^\xi(s) \rangle = c_1 \kappa_1(s)$ (repaired `(2)`),
3. $\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = 2 c_1 G(s) + C_0 - 2 c_1^2 \kappa_1(s)$
   (repaired `(3)`),
4. the binormal projections satisfy $\langle \xi_g(s), T_\xi(s) \rangle = c_1$,
   $w_2^r(s) = ((w_0^r)'(s) - g(s)) / \kappa_2(s)$ for $r \ge 2$, the higher binormal recursion
   `(3.33)`, and the last binormal ODE `(3.26f)` (repaired `(4)`),
5. $\xi_g(s) = (c_1 \kappa_1(s))\,T_\xi(s) + \sum_{i=0}^{r-1} w_{i+1}^r(s)\,B_i^\xi(s)$
   (repaired `(5)`). -/
theorem theorem3_null_gRectifying (F : NullFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsNullGRectifying F ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ c₁ C₀ : ℝ, ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (ξg s) = 2 * c₁ * G s + C₀ ∧
      TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = c₁ * F.kappa1 s ∧
      TauCeti.lorentzForm (nullNormalPart F ξg s) (nullNormalPart F ξg s) =
        2 * c₁ * G s + C₀ - 2 * c₁ ^ 2 * F.kappa1 s ∧
      TauCeti.lorentzForm (ξg s) (F.T s) = c₁ ∧
      (∀ (hr2 : 1 < r),
        TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) =
          (deriv (nullTangentialCoord F ξg) s - g s) / F.kappa2 s) ∧
      (∀ (i : Fin r) (hi0 : 0 < i.1) (hnext : i.1 + 1 < r),
        TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
          (deriv (nullBinormalCoord F ξg i) s +
            (if i.1 = 1 then
              F.kappa2 s * c₁
             else
              F.kappaB ⟨i.1 - 2, by omega⟩ s *
                nullBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s)) /
            F.kappaB ⟨i.1 - 1, by omega⟩ s) ∧
      (∀ (hr2 : 1 < r),
        HasDerivAt (nullBinormalCoord F ξg ⟨r - 1, by omega⟩)
          (-(if hr3 : r = 2 then
              F.kappa2 s * c₁
             else
              F.kappaB ⟨r - 3, by omega⟩ s *
                nullBinormalCoord F ξg ⟨r - 2, by omega⟩ s)) s) ∧
      ξg s = (c₁ * F.kappa1 s) • F.T s + ∑ i : Fin r, nullBinormalCoord F ξg i s • F.B i s := by
  obtain ⟨c₁, C₀, _, _, hlaw⟩ := nullGRectifying_sqNorm_eq F hI_open hI_conv hg hrect hG hs₀
  refine ⟨c₁, C₀, fun s hs ↦ ?_⟩
  obtain ⟨hT, hsq, hN⟩ := hlaw s hs
  have hB0 : TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = c₁ * F.kappa1 s := by
    have hw0 := nullTangentialCoord_eq F hI_open hg hrect hs
    rw [nullTangentialCoord_apply, nullFirstBinormalCoord_apply, hT, mul_comm] at hw0
    exact hw0
  have hB1 : ∀ (hr2 : 1 < r),
      TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) =
        (deriv (nullTangentialCoord F ξg) s - g s) / F.kappa2 s := by
    intro hr2
    have h := nullSecondBinormal_eq F hr2 hg hrect hs
    rwa [nullBinormalCoord_of_ne_zero F ξg (by simp : (⟨1, hr2⟩ : Fin r).1 ≠ 0) s] at h
  have hBhi : ∀ (i : Fin r) (hi0 : 0 < i.1) (hnext : i.1 + 1 < r),
      TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
        (deriv (nullBinormalCoord F ξg i) s +
          (if i.1 = 1 then
            F.kappa2 s * c₁
           else
            F.kappaB ⟨i.1 - 2, by omega⟩ s *
              nullBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s)) /
          F.kappaB ⟨i.1 - 1, by omega⟩ s := by
    intro i hi0 hnext
    have h := nullHigherBinormal_eq F hg i hi0 hnext hs
    rw [nullBinormalCoord_of_ne_zero F ξg (by simp : (⟨i.1 + 1, hnext⟩ : Fin r).1 ≠ 0) s,
      nullFirstBinormalCoord_apply, hT] at h
    exact h
  have hBlast : ∀ (hr2 : 1 < r),
      HasDerivAt (nullBinormalCoord F ξg ⟨r - 1, by omega⟩)
        (-(if hr3 : r = 2 then
            F.kappa2 s * c₁
           else
            F.kappaB ⟨r - 3, by omega⟩ s *
              nullBinormalCoord F ξg ⟨r - 2, by omega⟩ s)) s := by
    intro hr2
    have h := nullLastBinormal_hasDerivAt F hr2 hg hs
    rwa [nullFirstBinormalCoord_apply, hT] at h
  have hdec : ξg s = (c₁ * F.kappa1 s) • F.T s +
      ∑ i : Fin r, nullBinormalCoord F ξg i s • F.B i s := by
    rw [nullGRectifying_decomp F hrect hs, nullTangentialCoord_apply, hB0, nullNormalPart_apply]
  exact ⟨hsq, hB0, hN, hT, hB1, hBhi, hBlast, hdec⟩

/-- **Theorem 3 (Converse from constant first binormal coordinate)**: if
$\langle \xi_g(s), T_\xi(s) \rangle = c_1$ is constant on an open interval $I$, then $\xi$ is a
null $g$-rectifying curve. -/
theorem theorem3_converse_of_firstBinormal_const (F : NullFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {c₁ : ℝ}
    (hI_open : IsOpen I) (hg : IsGPositionField I ξ g ξg)
    (hconst : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = c₁) :
    IsNullGRectifying F ξg := by
  intro s hs
  have hd := nullFirstBinormalCoord_hasDerivAt F hg hs
  have hzero : HasDerivAt (nullFirstBinormalCoord F ξg) 0 s :=
    (hasDerivAt_const s c₁).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ by
        rw [nullFirstBinormalCoord_apply, hconst t ht])
  exact hd.unique hzero

/-- **Characterization of null $g$-rectifying curves on an open convex interval**: along a
$g$-position vector field on an open convex interval $I$, $\xi$ is a null $g$-rectifying curve
if and only if $\langle \xi_g(s), T_\xi(s) \rangle$ is constant on $I$. -/
theorem isNullGRectifying_iff_firstBinormal_const (F : NullFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg) :
    IsNullGRectifying F ξg ↔ ∃ c₁ : ℝ, ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = c₁ := by
  constructor
  · intro hrect
    rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, fun _ hs ↦ False.elim hs⟩
    · refine ⟨nullFirstBinormalCoord F ξg s₀, fun s hs ↦ ?_⟩
      exact nullFirstBinormalCoord_const F hI_conv hg hrect hs₀ hs
  · rintro ⟨c₁, hconst⟩
    exact theorem3_converse_of_firstBinormal_const F hI_open hg hconst

/-- **Theorem 3 (Converse from repaired square-norm law `(1)`)**: if
$\langle \xi_g(s), \xi_g(s) \rangle = 2 c_1 G(s) + C_0$ on an open interval $I$ where
$G'(s) = g(s)$ and $g(s) \neq 0$, then $\xi$ is a null $g$-rectifying curve. -/
theorem theorem3_converse_of_sqNorm (F : NullFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {c₁ C₀ : ℝ}
    (hI_open : IsOpen I) (hg : IsGPositionField I ξ g ξg)
    (hg_ne : ∀ s ∈ I, g s ≠ 0) (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    (hsq : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = 2 * c₁ * G s + C₀) :
    IsNullGRectifying F ξg := by
  have hconst : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = c₁ := by
    intro s hs
    have hd1 := hasDerivAt_lorentzSqNorm (nullGPositionField_hasDerivAt_T F hg hs)
    have hd2 := ((hG s hs).const_mul (2 * c₁)).add_const C₀
    have heq : 2 * TauCeti.lorentzForm (g s • F.T s) (ξg s) = 2 * c₁ * g s :=
      hd1.unique (hd2.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hsq t ht))
    simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s)] at heq
    have hfac : g s * (TauCeti.lorentzForm (ξg s) (F.T s) - c₁) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hg_ne s hs))
  exact theorem3_converse_of_firstBinormal_const F hI_open hg hconst

/-- **Theorem 3 (Converse from tangential and second binormal projections `(2)` + `(4)`)**:
if $r \ge 2$ (`n ≥ 4`), $\langle \xi_g(s), B_0^\xi(s) \rangle = c_1 \kappa_1(s)$, $\kappa_1$ has
derivative $\kappa_1'(s)$, and
$\langle \xi_g(s), B_1^\xi(s) \rangle = (c_1 \kappa_1'(s) - g(s)) / \kappa_2(s)$ on an open
interval $I$, then $\xi$ is a null $g$-rectifying curve. -/
theorem theorem3_converse_of_tangential_and_secondBinormal (F : NullFrenetFrame r I ξ)
    {g κ₁' : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {c₁ : ℝ}
    (hr2 : 1 < r) (hI_open : IsOpen I) (hg : IsGPositionField I ξ g ξg)
    (hκ1 : ∀ s ∈ I, HasDerivAt F.kappa1 (κ₁' s) s)
    (hB0 : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = c₁ * F.kappa1 s)
    (hB1 : ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) = (c₁ * κ₁' s - g s) / F.kappa2 s) :
    IsNullGRectifying F ξg := by
  intro s hs
  have hd := hasDerivAt_lorentzForm (nullGPositionField_hasDerivAt_T F hg hs)
    (F.deriv_B ⟨0, F.hr⟩ s hs)
  have hd_rhs : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.B ⟨0, F.hr⟩ t))
      (c₁ * κ₁' s) s :=
    ((hκ1 s hs).const_mul c₁).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hB0 t ht)
  have heq := hd.unique hd_rhs
  simp only [↓reduceDIte, hr2, map_add, map_smul, smul_apply, smul_eq_mul,
    F.inner_TB0 s hs, mul_one, hB1 s hs] at heq
  have hmul_div : F.kappa2 s * ((c₁ * κ₁' s - g s) / F.kappa2 s) = c₁ * κ₁' s - g s :=
    mul_div_cancel₀ _ (F.kappa2_ne s hs)
  rw [hmul_div] at heq
  have hprod : F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.N s) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (F.kappa1_ne s hs)

/-- **Theorem 3 (Converse from rectifying frame decomposition `(5)`)**: if $\xi_g(s)$ expands in
the rectifying span $\{T_\xi(s), B_0^\xi(s), \dots, B_{r-1}^\xi(s)\}$ for all $s \in I$, then
$\xi$ is a null $g$-rectifying curve. -/
theorem theorem3_converse_of_decomp (F : NullFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (w₀ : ℝ → ℝ) (w : Fin r → ℝ → ℝ)
    (hdecomp : ∀ s ∈ I, ξg s = w₀ s • F.T s + ∑ i : Fin r, w i s • F.B i s) :
    IsNullGRectifying F ξg := by
  intro s hs
  rw [hdecomp s hs]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply,
    F.ortho_TN s hs, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TauCeti.lorentzForm_comm, F.ortho_NB i s hs, mul_zero]

end Theorem3

end Papers.arxiv_2603_28779
