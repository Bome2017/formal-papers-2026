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
# Spacelike $g$-Rectifying Curves in Lorentzian $n$-Space

This module formalizes Section 3 (Definition 3, equations `(3.1)`–`(3.13)`, and Theorem 1) of
Almaz and Diken (*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian
$n$-Space*, `arXiv:2603.28779`) for unit-speed spacelike curves $\xi : I \to L^{r+2}$
($n = r + 2 \ge 3$), proved under standard Lean axioms:

* **Definition 3 (`IsSpacelikeGRectifying`)**: $\xi$ is a spacelike $g$-rectifying curve (with
  respect to a $g$-position vector field $\xi_g$) if $\xi_g(s)$ lies in the rectifying
  subspace $\mathrm{span}\{T_\xi(s), B_1^\xi(s), \dots, B_{n-2}^\xi(s)\}$ for all
  $s \in I$, equivalently $\langle \xi_g(s), N_\xi(s) \rangle = 0$ (equation `(3.1)`).
* **Frenet-frame differential system (`(3.3)`–`(3.6)` & `(3.10)`–`(3.13)`)**: derivation of
  $w_0^{r\prime}(s) = g(s)$, $\kappa_1 w_0^r = \varepsilon_1 \varepsilon_2 \kappa_2 w_1^r$,
  the binormal ODE chain `(3.4b)`–`(3.4d)`, explicit binormal formulas for $B_1^\xi$,
  $B_{i+1}^\xi$, and $B_{r-1}^\xi$, and constancy of the binormal quadratic form
  $\sum_{i=0}^{r-1} \varepsilon_{i+2} (w_{i+1}^r)^2 = C$ (`(3.6)`).
* **Theorem 1 (`theorem1_spacelike_gRectifying` & converses)**: full forward and converse
  characterization via the Lorentzian square norm $\langle \xi_g^r, \xi_g^r \rangle = G(s)^2 + C$,
  tangential projection $\langle \xi_g^r, T_\xi \rangle = G(s)$, constant normal-component norm
  `(3.9)`, binormal projections `(3.10)`–`(3.13)`, and rectifying decomposition `(3.1)` / `(3.8)`.

## Main declarations

* `Papers.arxiv_2603_28779.IsSpacelikeGRectifying`
* `Papers.arxiv_2603_28779.spacelikeTangentialCoord`
* `Papers.arxiv_2603_28779.spacelikeNormalCoord`
* `Papers.arxiv_2603_28779.spacelikeBinormalCoord`
* `Papers.arxiv_2603_28779.spacelikeNormalPart`
* `Papers.arxiv_2603_28779.spacelikeTangentialCoord_hasDerivAt`
* `Papers.arxiv_2603_28779.spacelikeFirstBinormalCoord_eq`
* `Papers.arxiv_2603_28779.spacelikeBinormalCoord_hasDerivAt`
* `Papers.arxiv_2603_28779.spacelikeSecondBinormal_eq`
* `Papers.arxiv_2603_28779.spacelikeHigherBinormal_eq`
* `Papers.arxiv_2603_28779.spacelikeLastBinormal_hasDerivAt`
* `Papers.arxiv_2603_28779.spacelikeLastBinormal_eq_integral`
* `Papers.arxiv_2603_28779.spacelikeNormalPart_sqNorm_const`
* `Papers.arxiv_2603_28779.theorem1_spacelike_gRectifying`
* `Papers.arxiv_2603_28779.theorem1_converse_of_tangential`
* `Papers.arxiv_2603_28779.theorem1_converse_of_sqNorm`
* `Papers.arxiv_2603_28779.theorem1_converse_of_normalComponent_sqNorm`
* `Papers.arxiv_2603_28779.theorem1_converse_of_binormal`
* `Papers.arxiv_2603_28779.theorem1_converse_of_decomp`

## Source correspondence

* Section 3, Definition 3 & `(3.1)`: `IsSpacelikeGRectifying`, `spacelikeGRectifying_decomp`.
* Section 3, `(3.3)`–`(3.6)` & `(3.10)`–`(3.13)`: `spacelikeTangentialCoord_hasDerivAt`,
  `spacelikeFirstBinormalCoord_eq`, `spacelikeBinormalCoord_hasDerivAt`,
  `spacelikeSecondBinormal_eq`, `spacelikeHigherBinormal_eq`,
  `spacelikeLastBinormal_hasDerivAt`, `spacelikeLastBinormal_eq_integral`,
  `spacelikeNormalPart_sqNorm_const`.
* Section 3, Theorem 1 & `(3.7)`–`(3.13)`: `theorem1_spacelike_gRectifying`,
  `theorem1_converse_of_tangential`, `theorem1_converse_of_sqNorm`,
  `theorem1_converse_of_normalComponent_sqNorm`, `theorem1_converse_of_binormal`,
  `theorem1_converse_of_decomp`.
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2603_28779

section DefinitionsAndODEs

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- Definition 3 (`arXiv:2603.28779`, Section 3): a unit-speed spacelike curve
`ξ : I → L^{r+2}` is a **spacelike $g$-rectifying curve** (with respect to a $g$-position vector
field `ξg`) if `ξg(s)` lies in the rectifying subspace orthogonal to $N_\xi(s)$ for all `s ∈ I`,
i.e., $\langle \xi_g(s), N_\xi(s) \rangle = 0$ (`(3.1)`). -/
def IsSpacelikeGRectifying (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) : Prop :=
  ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = 0

@[simp]
theorem isSpacelikeGRectifying_iff (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    IsSpacelikeGRectifying F ξg ↔ ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = 0 :=
  Iff.rfl

/-- Tangential coordinate $w_0^r(s) = \langle \xi_g(s), T_\xi(s) \rangle$ along a spacelike
Frenet frame (`(3.1)`). -/
noncomputable def spacelikeTangentialCoord (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : ℝ :=
  TauCeti.lorentzForm (ξg s) (F.T s)

@[simp]
theorem spacelikeTangentialCoord_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    spacelikeTangentialCoord F ξg s = TauCeti.lorentzForm (ξg s) (F.T s) := by
  rfl

/-- Principal normal coordinate $\varepsilon_1 \langle \xi_g(s), N_\xi(s) \rangle$ along a
spacelike Frenet frame. -/
noncomputable def spacelikeNormalCoord (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : ℝ :=
  F.sigN * TauCeti.lorentzForm (ξg s) (F.N s)

@[simp]
theorem spacelikeNormalCoord_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    spacelikeNormalCoord F ξg s = F.sigN * TauCeti.lorentzForm (ξg s) (F.N s) := by
  rfl

/-- Binormal coordinate $w_{i+1}^r(s) = \varepsilon_{i+2} \langle \xi_g(s), B_i^\xi(s) \rangle$
for $i \in \mathrm{Fin}\,r$ (`(3.1)`, `(3.10)`). -/
noncomputable def spacelikeBinormalCoord (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (i : Fin r) (s : ℝ) : ℝ :=
  F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s)

@[simp]
theorem spacelikeBinormalCoord_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (i : Fin r) (s : ℝ) :
    spacelikeBinormalCoord F ξg i s = F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s) := by
  rfl

/-- Binormal (rectifying-complement) component
$\xi_g^{rN}(s) = \sum_{i=0}^{r-1} w_{i+1}^r(s)\,B_i^\xi(s)$ of $\xi_g$ (`(3.8)`). -/
noncomputable def spacelikeNormalPart (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : LorentzSpace (r + 1) :=
  ∑ i : Fin r, spacelikeBinormalCoord F ξg i s • F.B i s

@[simp]
theorem spacelikeNormalPart_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    spacelikeNormalPart F ξg s =
      ∑ i : Fin r, (F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s)) • F.B i s := by
  rfl

/-- Expansion of `spacelikeNormalPart` in terms of `spacelikeBinormalCoord`. -/
theorem spacelikeNormalPart_eq_sum (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    spacelikeNormalPart F ξg s =
      ∑ i : Fin r, spacelikeBinormalCoord F ξg i s • F.B i s := by
  rfl

/-- Equation `(3.1)` / `(3.8)`: any spacelike $g$-rectifying curve decomposes in the rectifying
frame as $\xi_g(s) = w_0^r(s)\,T_\xi(s) + \xi_g^{rN}(s)$. -/
theorem spacelikeGRectifying_decomp (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hrect : IsSpacelikeGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    ξg s = spacelikeTangentialCoord F ξg s • F.T s + spacelikeNormalPart F ξg s := by
  have hdec := F.coord_decomp hs (ξg s)
  rw [hrect s hs, mul_zero, zero_smul, add_zero] at hdec
  exact hdec

/-- Lorentzian square norm of a spacelike $g$-rectifying curve expanded in frame coordinates
(`(3.7)`). -/
theorem spacelikeGRectifying_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hrect : IsSpacelikeGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (ξg s) =
      spacelikeTangentialCoord F ξg s ^ 2 +
        ∑ i : Fin r, F.sigB i * spacelikeBinormalCoord F ξg i s ^ 2 := by
  have hdec := spacelikeGRectifying_decomp F hrect hs
  rw [spacelikeNormalPart_eq_sum] at hdec
  have hsq := F.lorentzSqNorm_linearComb hs (spacelikeTangentialCoord F ξg s) 0
    (fun i ↦ spacelikeBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, add_zero, ← hdec] at hsq
  simpa only [sq, mul_zero, add_zero] using hsq

/-- Lorentzian square norm of the binormal component $\xi_g^{rN}(s)$ (`(3.9)`). -/
theorem spacelikeNormalPart_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (spacelikeNormalPart F ξg s) (spacelikeNormalPart F ξg s) =
      ∑ i : Fin r, F.sigB i * spacelikeBinormalCoord F ξg i s ^ 2 := by
  have hsq := F.lorentzSqNorm_linearComb hs 0 0 (fun i ↦ spacelikeBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, zero_smul, add_zero, zero_add] at hsq
  rw [spacelikeNormalPart_eq_sum, hsq]
  ring

/-- Along a $g$-position vector field $\xi_g$, $\xi_g'(s) = g(s)\,T_\xi(s)$. -/
theorem gPositionField_hasDerivAt_T (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt ξg (g s • F.T s) s := by
  have hT : deriv ξ s = F.T s := (F.unit_speed s hs).1.deriv
  simpa only [hT] using (isGPositionField_iff I ξ g ξg).mp hg s hs

/-- Equation `(3.3)`: along a spacelike $g$-rectifying curve, $w_0^{r\prime}(s) = g(s)$. -/
theorem spacelikeTangentialCoord_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (spacelikeTangentialCoord F ξg) (g s) s := by
  have hd := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs) (F.deriv_T s hs)
  refine hd.congr_deriv ?_
  simp only [map_smul, smul_apply, smul_eq_mul, (F.unit_speed s hs).2, mul_one,
    hrect s hs, mul_zero, add_zero]

/-- Equations `(3.4a)` and `(3.5b)`: on an open interval $I$, a spacelike $g$-rectifying curve
satisfies $\kappa_1(s)\,w_0^r(s) - \varepsilon_1 \varepsilon_2 \kappa_2(s)\,w_1^r(s) = 0$, i.e.,
$w_1^r(s) = \frac{\kappa_1(s)}{\varepsilon_1 \varepsilon_2 \kappa_2(s)}\,w_0^r(s)$. -/
theorem spacelikeFirstBinormalCoord_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg) (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) :
    F.kappa1 s * spacelikeTangentialCoord F ξg s -
        F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
          spacelikeBinormalCoord F ξg ⟨0, F.hr⟩ s = 0 ∧
      spacelikeBinormalCoord F ξg ⟨0, F.hr⟩ s =
        (F.kappa1 s / (F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) *
          spacelikeTangentialCoord F ξg s := by
  have hd := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs) (F.deriv_N s hs)
  have hzero : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.N t)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun t ht ↦ hrect t ht)
  have hderiv_eq : TauCeti.lorentzForm (g s • F.T s) (F.N s) +
      TauCeti.lorentzForm (ξg s)
        ((-F.sigN * F.kappa1 s) • F.T s + F.kappa2 s • F.B ⟨0, F.hr⟩ s) = 0 :=
    hd.unique hzero
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, F.ortho_TN s hs, mul_zero,
    zero_add] at hderiv_eq
  have hrel : -F.sigN * (F.kappa1 s * spacelikeTangentialCoord F ξg s -
      F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
        spacelikeBinormalCoord F ξg ⟨0, F.hr⟩ s) = 0 := by
    simp only [spacelikeTangentialCoord_apply, spacelikeBinormalCoord_apply]
    have hB0 : TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
        F.sigB ⟨0, F.hr⟩ *
          (F.sigB ⟨0, F.hr⟩ * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)) := by
      calc TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)
          = F.sigB ⟨0, F.hr⟩ ^ 2 * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by
            rw [F.sigB_sq ⟨0, F.hr⟩, one_mul]
        _ = F.sigB ⟨0, F.hr⟩ *
              (F.sigB ⟨0, F.hr⟩ * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)) := by
            ring
    have hN2 : F.sigN ^ 2 = 1 := F.sigN_sq
    calc -F.sigN * (F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) -
            F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
              (F.sigB ⟨0, F.hr⟩ * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)))
        = -F.sigN * F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) +
            F.sigN ^ 2 * F.kappa2 s *
              (F.sigB ⟨0, F.hr⟩ * (F.sigB ⟨0, F.hr⟩ *
                TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s))) := by ring
      _ = -F.sigN * F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) +
            F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by
            rw [hN2, one_mul, ← hB0]
      _ = 0 := hderiv_eq
  have heq0 : F.kappa1 s * spacelikeTangentialCoord F ξg s -
      F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
        spacelikeBinormalCoord F ξg ⟨0, F.hr⟩ s = 0 :=
    (mul_eq_zero.mp hrel).resolve_left (neg_ne_zero.mpr F.sigN_ne_zero)
  refine ⟨heq0, ?_⟩
  have hden : F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s ≠ 0 :=
    mul_ne_zero (mul_ne_zero F.sigN_ne_zero (F.sigB_ne_zero ⟨0, F.hr⟩)) (F.kappa2_ne s hs)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linarith

/-- Equations `(3.4b)`–`(3.4d)`: derivative ODE system for the binormal coordinates
$w_{i+1}^r(s)$ along a spacelike $g$-rectifying curve. -/
theorem spacelikeBinormalCoord_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg) (i : Fin r) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (spacelikeBinormalCoord F ξg i)
      ((if h0 : i.1 = 0 then 0
        else -F.kappaB ⟨i.1 - 1, by omega⟩ s *
          spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) +
       (if hlast : i.1 + 1 < r then
          F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ * F.kappaB ⟨i.1, by omega⟩ s *
            spacelikeBinormalCoord F ξg ⟨i.1 + 1, hlast⟩ s
        else 0)) s := by
  have hd0 : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.B i t)) _ s :=
    hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs) (F.deriv_B i s hs)
  have hd := hd0.const_mul (F.sigB i)
  refine hd.congr_deriv ?_
  have hTB : TauCeti.lorentzForm (g s • F.T s) (F.B i s) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, F.ortho_TB i s hs, mul_zero]
  rw [hTB, zero_add]
  have h1 : F.sigB i * TauCeti.lorentzForm (ξg s)
      (if h0 : i.1 = 0 then (-F.sigN * F.sigB i * F.kappa2 s) • F.N s
       else (-F.sigB ⟨i.1 - 1, by omega⟩ * F.sigB i *
         F.kappaB ⟨i.1 - 1, by omega⟩ s) • F.B ⟨i.1 - 1, by omega⟩ s) =
      if h0 : i.1 = 0 then 0
      else -F.kappaB ⟨i.1 - 1, by omega⟩ s *
        spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s := by
    split_ifs with h0
    · simp only [map_smul, smul_eq_mul, hrect s hs, mul_zero]
    · simp only [map_smul, smul_eq_mul, spacelikeBinormalCoord_apply]
      have hsq : F.sigB i ^ 2 = 1 := F.sigB_sq i
      calc F.sigB i * (-F.sigB ⟨i.1 - 1, by omega⟩ * F.sigB i *
              F.kappaB ⟨i.1 - 1, by omega⟩ s *
              TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 - 1, by omega⟩ s))
          = -F.sigB i ^ 2 * F.kappaB ⟨i.1 - 1, by omega⟩ s *
              (F.sigB ⟨i.1 - 1, by omega⟩ *
                TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 - 1, by omega⟩ s)) := by ring
        _ = -F.kappaB ⟨i.1 - 1, by omega⟩ s *
              (F.sigB ⟨i.1 - 1, by omega⟩ *
                TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 - 1, by omega⟩ s)) := by
            rw [hsq, neg_one_mul]
  have h2 : F.sigB i * TauCeti.lorentzForm (ξg s)
      (if hlast : i.1 + 1 < r then
        F.kappaB ⟨i.1, by omega⟩ s • F.B ⟨i.1 + 1, hlast⟩ s
       else 0) =
      if hlast : i.1 + 1 < r then
        F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ * F.kappaB ⟨i.1, by omega⟩ s *
          spacelikeBinormalCoord F ξg ⟨i.1 + 1, hlast⟩ s
      else 0 := by
    split_ifs with hlast
    · simp only [map_smul, smul_eq_mul, spacelikeBinormalCoord_apply]
      have hsq : F.sigB ⟨i.1 + 1, hlast⟩ ^ 2 = 1 := F.sigB_sq ⟨i.1 + 1, hlast⟩
      calc F.sigB i * (F.kappaB ⟨i.1, by omega⟩ s *
              TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s))
          = F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ ^ 2 * F.kappaB ⟨i.1, by omega⟩ s *
              TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s) := by
            rw [hsq, mul_one]; ring
        _ = F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ * F.kappaB ⟨i.1, by omega⟩ s *
              (F.sigB ⟨i.1 + 1, hlast⟩ *
                TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s)) := by ring
    · simp only [map_zero, mul_zero]
  simp only [map_add, mul_add, h1, h2]

/-- Equations `(3.5c)` and `(3.11)` for the second binormal $B_1^\xi$ (`n ≥ 4`, i.e., `1 < r`):
on an open interval $I$ where $w_0^r(u) = G(u)$,
$\langle \xi_g(s), B_1^\xi(s) \rangle = \frac{1}{\varepsilon_1 \kappa_3(s)}
\left(\frac{\kappa_1}{\kappa_2} G\right)'(s)$ and
$w_2^r(s) = \frac{1}{\varepsilon_1 \varepsilon_3 \kappa_3(s)}
\left(\frac{\kappa_1}{\kappa_2} G\right)'(s)$. -/
theorem spacelikeSecondBinormal_eq (F : SpacelikeFrenetFrame r I ξ) {g G : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsSpacelikeGRectifying F ξg)
    (hI : IsOpen I) (hw0 : ∀ u ∈ I, spacelikeTangentialCoord F ξg u = G u)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) =
        (1 / (F.sigN * F.kappaB ⟨0, by omega⟩ s)) *
          deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s ∧
      spacelikeBinormalCoord F ξg ⟨1, hr2⟩ s =
        (1 / (F.sigN * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s)) *
          deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s := by
  have hdB0 : HasDerivAt (fun u ↦ TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u))
      (F.kappaB ⟨0, by omega⟩ s * TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s)) s := by
    have hd := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs)
      (F.deriv_B ⟨0, F.hr⟩ s hs)
    refine hd.congr_deriv ?_
    simp only [↓reduceDIte, hr2, map_add, map_smul, smul_apply, smul_eq_mul,
      F.ortho_TB ⟨0, F.hr⟩ s hs, hrect s hs, mul_zero, zero_add]
  have hd_scaled : HasDerivAt (fun u ↦ F.sigN * TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u))
      (F.sigN * (F.kappaB ⟨0, by omega⟩ s * TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s))) s :=
    hdB0.const_mul F.sigN
  have hrel_on : ∀ u ∈ I,
      F.sigN * TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u) =
        (F.kappa1 u / F.kappa2 u) * G u := by
    intro u hu
    have hb0 := (spacelikeFirstBinormalCoord_eq F hg hrect hI hu).2
    rw [hw0 u hu, spacelikeBinormalCoord_apply] at hb0
    have hN2 : F.sigN ^ 2 = 1 := F.sigN_sq
    have hB2 : F.sigB ⟨0, F.hr⟩ ^ 2 = 1 := F.sigB_sq ⟨0, F.hr⟩
    have hNne : F.sigN ≠ 0 := F.sigN_ne_zero
    have hBne : F.sigB ⟨0, F.hr⟩ ≠ 0 := F.sigB_ne_zero ⟨0, F.hr⟩
    have hk2 : F.kappa2 u ≠ 0 := F.kappa2_ne u hu
    calc F.sigN * TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u)
        = F.sigN * F.sigB ⟨0, F.hr⟩ ^ 2 *
            TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u) := by rw [hB2, mul_one]
      _ = F.sigN * F.sigB ⟨0, F.hr⟩ *
            (F.sigB ⟨0, F.hr⟩ * TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u)) := by ring
      _ = F.sigN * F.sigB ⟨0, F.hr⟩ *
            ((F.kappa1 u / (F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 u)) * G u) := by rw [hb0]
      _ = (F.kappa1 u / F.kappa2 u) * G u := by
            field_simp [hNne, hBne, hk2]
  have hd_expr : HasDerivAt (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u)
      (F.sigN * (F.kappaB ⟨0, by omega⟩ s * TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s))) s :=
    hd_scaled.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun u hu ↦ (hrel_on u hu).symm)
  have hderiv := hd_expr.deriv
  have hNne : F.sigN ≠ 0 := F.sigN_ne_zero
  have hB1ne : F.sigB ⟨1, hr2⟩ ≠ 0 := F.sigB_ne_zero ⟨1, hr2⟩
  have hk3 : F.kappaB ⟨0, by omega⟩ s ≠ 0 := F.kappaB_ne ⟨0, by omega⟩ s hs
  have hB1 : TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) =
      (1 / (F.sigN * F.kappaB ⟨0, by omega⟩ s)) *
        deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s := by
    rw [hderiv]
    field_simp [hNne, hk3]
  have hw2 : spacelikeBinormalCoord F ξg ⟨1, hr2⟩ s =
      (1 / (F.sigN * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s)) *
        deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s := by
    rw [spacelikeBinormalCoord_apply, hB1]
    have hsq : F.sigB ⟨1, hr2⟩ ^ 2 = 1 := F.sigB_sq ⟨1, hr2⟩
    calc F.sigB ⟨1, hr2⟩ * ((1 / (F.sigN * F.kappaB ⟨0, by omega⟩ s)) *
            deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s)
        = (F.sigB ⟨1, hr2⟩ ^ 2 / (F.sigN * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s)) *
            deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s := by
          field_simp [hNne, hB1ne, hk3]
      _ = (1 / (F.sigN * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s)) *
            deriv (fun u ↦ (F.kappa1 u / F.kappa2 u) * G u) s := by rw [hsq]
  exact ⟨hB1, hw2⟩

/-- Equations `(3.13)` and `(3.5e)` for intermediate binormals $B_{i+1}^\xi$
(`0 < i.1` and `i.1 + 1 < r`):
$\langle \xi_g(s), B_{i+1}^\xi(s) \rangle = \frac{1}{\varepsilon_{i+2}\kappa_{i+3}(s)}
(w_{i+1}^{r\prime}(s) + \kappa_{i+2}(s)\,w_i^r(s))$ and
$w_{i+2}^r(s) = \frac{1}{\varepsilon_{i+2}\varepsilon_{i+3}\kappa_{i+3}(s)}
(w_{i+1}^{r\prime}(s) + \kappa_{i+2}(s)\,w_i^r(s))$. -/
theorem spacelikeHigherBinormal_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg)
    (i : Fin r) (hi0 : 0 < i.1) (hnext : i.1 + 1 < r) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
        (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
          (deriv (spacelikeBinormalCoord F ξg i) s +
            F.kappaB ⟨i.1 - 1, by omega⟩ s *
              spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) ∧
      spacelikeBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s =
        (1 / (F.sigB i * F.sigB ⟨i.1 + 1, hnext⟩ * F.kappaB ⟨i.1, by omega⟩ s)) *
          (deriv (spacelikeBinormalCoord F ξg i) s +
            F.kappaB ⟨i.1 - 1, by omega⟩ s *
              spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
  have hd := (spacelikeBinormalCoord_hasDerivAt F hg hrect i hs).deriv
  have hi_ne : i.1 ≠ 0 := Nat.ne_of_gt hi0
  simp only [hi_ne, ↓reduceDIte, hnext] at hd
  have hsi := F.sigB_ne_zero i
  have hsnext := F.sigB_ne_zero ⟨i.1 + 1, hnext⟩
  have hk := F.kappaB_ne ⟨i.1, by omega⟩ s hs
  have hw : spacelikeBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s =
      (1 / (F.sigB i * F.sigB ⟨i.1 + 1, hnext⟩ * F.kappaB ⟨i.1, by omega⟩ s)) *
        (deriv (spacelikeBinormalCoord F ξg i) s +
          F.kappaB ⟨i.1 - 1, by omega⟩ s *
            spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
    rw [hd]
    field_simp [hsi, hsnext, hk]
    ring
  have hB : TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
      (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
        (deriv (spacelikeBinormalCoord F ξg i) s +
          F.kappaB ⟨i.1 - 1, by omega⟩ s *
            spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
    have hsq : F.sigB ⟨i.1 + 1, hnext⟩ ^ 2 = 1 := F.sigB_sq ⟨i.1 + 1, hnext⟩
    calc TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s)
        = F.sigB ⟨i.1 + 1, hnext⟩ ^ 2 *
            TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) := by rw [hsq, one_mul]
      _ = F.sigB ⟨i.1 + 1, hnext⟩ * spacelikeBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s := by
          rw [spacelikeBinormalCoord_apply]; ring
      _ = (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
            (deriv (spacelikeBinormalCoord F ξg i) s +
              F.kappaB ⟨i.1 - 1, by omega⟩ s *
                spacelikeBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
          rw [hw]
          field_simp [hsi, hsnext, hk]
  exact ⟨hB, hw⟩

/-- Equation `(3.4d)` for the last binormal $B_{r-1}^\xi$ (`n ≥ 4`, i.e., `1 < r`):
$w_r^{r\prime}(s) = -\kappa_{r+1}(s)\,w_{r-1}^r(s)$. -/
theorem spacelikeLastBinormal_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsSpacelikeGRectifying F ξg)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩)
      (-F.kappaB ⟨r - 2, by omega⟩ s *
        spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ s) s := by
  have hd := spacelikeBinormalCoord_hasDerivAt F hg hrect ⟨r - 1, by omega⟩ hs
  refine hd.congr_deriv ?_
  have hne : r - 1 ≠ 0 := by omega
  have hnot : ¬ (r - 1 + 1 < r) := by omega
  simp only [hne, hnot, ↓reduceDIte, add_zero]
  have hsub : r - 1 - 1 = r - 2 := by omega
  simp only [hsub]

/-- Equations `(3.5d)` and `(3.12)` for the last binormal $B_{r-1}^\xi$ (`1 < r`): on a convex
interval $I$, integrating `(3.4d)` from $s_0$ to $s$ gives
$w_r^r(s) = w_r^r(s_0) - \int_{s_0}^s \kappa_{r+1}(u)\,w_{r-1}^r(u)\,du$ and
$\langle \xi_g(s), B_{r-1}^\xi(s) \rangle = \langle \xi_g(s_0), B_{r-1}^\xi(s_0) \rangle
- \varepsilon_{r+1} \int_{s_0}^s \kappa_{r+1}(u)\,w_{r-1}^r(u)\,du$. -/
theorem spacelikeLastBinormal_eq_integral (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hrect : IsSpacelikeGRectifying F ξg)
    (hI : Convex ℝ I) {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I)
    (hint : IntervalIntegrable
      (fun u ↦ F.kappaB ⟨r - 2, by omega⟩ u *
        spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) volume s₀ s) :
    spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
        spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
          ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
            spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u ∧
      TauCeti.lorentzForm (ξg s) (F.B ⟨r - 1, by omega⟩ s) =
        TauCeti.lorentzForm (ξg s₀) (F.B ⟨r - 1, by omega⟩ s₀) -
          F.sigB ⟨r - 1, by omega⟩ *
            ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
              spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
  have hsub : uIcc s₀ s ⊆ I := hI.ordConnected.uIcc_subset hs₀ hs
  have hint_neg : IntervalIntegrable
      (fun u ↦ -F.kappaB ⟨r - 2, by omega⟩ u *
        spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) volume s₀ s := by
    have hfun : (fun u ↦ -F.kappaB ⟨r - 2, by omega⟩ u *
          spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) =
        -(fun u ↦ F.kappaB ⟨r - 2, by omega⟩ u *
          spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) :=
      funext fun u ↦ neg_mul _ _
    rw [hfun]
    exact hint.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ spacelikeLastBinormal_hasDerivAt F hr2 hg hrect (hsub hu)) hint_neg
  have hneg : (∫ u in s₀..s, -(F.kappaB ⟨r - 2, by omega⟩ u *
        spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u)) =
      -(∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
        spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) :=
    intervalIntegral.integral_neg
  have hw : spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
      spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
        ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
          spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
    have hftc' : -(∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
          spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u) =
        spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s -
          spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ := by
      simpa only [neg_mul, hneg] using hftc
    linarith
  have hB : TauCeti.lorentzForm (ξg s) (F.B ⟨r - 1, by omega⟩ s) =
      TauCeti.lorentzForm (ξg s₀) (F.B ⟨r - 1, by omega⟩ s₀) -
        F.sigB ⟨r - 1, by omega⟩ *
          ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
            spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
    have hsq : F.sigB ⟨r - 1, by omega⟩ ^ 2 = 1 := F.sigB_sq ⟨r - 1, by omega⟩
    have hmul : F.sigB ⟨r - 1, by omega⟩ * spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
        F.sigB ⟨r - 1, by omega⟩ * spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
          F.sigB ⟨r - 1, by omega⟩ *
            ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
              spacelikeBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
      rw [hw]; ring
    have heval : ∀ t : ℝ, F.sigB ⟨r - 1, by omega⟩ *
        spacelikeBinormalCoord F ξg ⟨r - 1, by omega⟩ t =
        TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := fun t ↦ by
      rw [spacelikeBinormalCoord_apply]
      calc F.sigB ⟨r - 1, by omega⟩ * (F.sigB ⟨r - 1, by omega⟩ *
              TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t))
          = F.sigB ⟨r - 1, by omega⟩ ^ 2 *
              TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := by ring
        _ = TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := by rw [hsq, one_mul]
    simpa only [heval] using hmul
  exact ⟨hw, hB⟩

/-- Equations `(3.6)` and `(3.9)`: along a spacelike $g$-rectifying curve on a convex interval
$I$, the binormal Lorentzian quadratic form $\sum_{i=0}^{r-1} \varepsilon_{i+2} (w_{i+1}^r(s))^2$
(the square norm of $\xi_g^{rN}(s)$) is constant. -/
theorem spacelikeNormalPart_sqNorm_const (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg) (hI : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ C : ℝ, ∀ s ∈ I,
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s) (spacelikeNormalPart F ξg s) = C ∧
        ∑ i : Fin r, F.sigB i * spacelikeBinormalCoord F ξg i s ^ 2 = C := by
  let q : ℝ → ℝ :=
    fun s ↦ TauCeti.lorentzForm (ξg s) (ξg s) - spacelikeTangentialCoord F ξg s ^ 2
  have hq_deriv : ∀ s ∈ I, HasDerivAt q 0 s := by
    intro s hs
    have hnorm := hasDerivAt_lorentzSqNorm (gPositionField_hasDerivAt_T F hg hs)
    have hTξg : TauCeti.lorentzForm (g s • F.T s) (ξg s) =
        g s * spacelikeTangentialCoord F ξg s := by
      simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s),
        spacelikeTangentialCoord_apply]
    rw [hTξg] at hnorm
    have hw0 := (spacelikeTangentialCoord_hasDerivAt F hg hrect hs).pow 2
    have hsub := hnorm.sub hw0
    refine hsub.congr_deriv ?_
    ring
  refine ⟨q s₀, fun s hs ↦ ?_⟩
  have hqs : q s = q s₀ := eq_const_of_hasDerivAt_zero hI hq_deriv hs hs₀
  have hsum_eq : ∑ i : Fin r, F.sigB i * spacelikeBinormalCoord F ξg i s ^ 2 = q s := by
    have hsq := spacelikeGRectifying_sqNorm F hrect hs
    dsimp only [q]
    linarith
  rw [spacelikeNormalPart_sqNorm F ξg hs, hsum_eq, hqs]
  exact ⟨rfl, rfl⟩

end DefinitionsAndODEs

/-! ### Theorem 1: Characterization of Spacelike $g$-Rectifying Curves -/

section Theorem1

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- **Theorem 1 (Forward direction, Almaz–Diken `arXiv:2603.28779`, Section 3)**:
If $\xi$ is a unit-speed spacelike $g$-rectifying curve on an open convex interval $I$ and $G$ is
a primitive of $g$ normalized at $s_0 \in I$ by $G(s_0) = \langle \xi_g(s_0), T_\xi(s_0) \rangle$,
then there exists a constant $C \in \mathbb{R}$ such that for all $s \in I$:
1. $\langle \xi_g(s), \xi_g(s) \rangle = G(s)^2 + C$ (corrected `(3.7)`),
2. $\langle \xi_g(s), T_\xi(s) \rangle = G(s)$,
3. $\langle \xi_g^{rN}(s), \xi_g^{rN}(s) \rangle = C$ (`(3.9)`),
4. the binormal inner products satisfy `(3.10)`–`(3.13)` (in particular
   $\langle \xi_g(s), B_0^\xi(s) \rangle = \frac{\kappa_1(s)}{\varepsilon_1 \kappa_2(s)}\,G(s)$
   and $\langle \xi_g(s), B_i^\xi(s) \rangle = \varepsilon_{i+2}\,w_{i+1}^r(s)$),
5. $\xi_g(s) = G(s)\,T_\xi(s) + \sum_{i=0}^{r-1} w_{i+1}^r(s)\,B_i^\xi(s)$ (`(3.1)` / `(3.8)`). -/
theorem theorem1_spacelike_gRectifying (F : SpacelikeFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg)
    (hrect : IsSpacelikeGRectifying F ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hG₀ : G s₀ = TauCeti.lorentzForm (ξg s₀) (F.T s₀)) :
    ∃ C : ℝ, ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (ξg s) = G s ^ 2 + C ∧
      TauCeti.lorentzForm (ξg s) (F.T s) = G s ∧
      TauCeti.lorentzForm (spacelikeNormalPart F ξg s) (spacelikeNormalPart F ξg s) = C ∧
      TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
        (F.kappa1 s / (F.sigN * F.kappa2 s)) * G s ∧
      (∀ i : Fin r, TauCeti.lorentzForm (ξg s) (F.B i s) =
        F.sigB i * spacelikeBinormalCoord F ξg i s) ∧
      ξg s = G s • F.T s + ∑ i : Fin r, spacelikeBinormalCoord F ξg i s • F.B i s := by
  have hw0_eq : ∀ s ∈ I, spacelikeTangentialCoord F ξg s = G s := by
    intro s hs
    have hdiff : ∀ t ∈ I, HasDerivAt (fun u ↦ spacelikeTangentialCoord F ξg u - G u) 0 t := by
      intro t ht
      have hsub := (spacelikeTangentialCoord_hasDerivAt F hg hrect ht).sub (hG t ht)
      exact hsub.congr_deriv (sub_self (g t))
    have hconst := eq_const_of_hasDerivAt_zero hI_conv hdiff hs hs₀
    simp only [spacelikeTangentialCoord_apply] at hconst ⊢
    linarith
  obtain ⟨C, hC⟩ := spacelikeNormalPart_sqNorm_const F hg hrect hI_conv hs₀
  refine ⟨C, fun s hs ↦ ?_⟩
  have h1 : TauCeti.lorentzForm (ξg s) (ξg s) = G s ^ 2 + C := by
    rw [spacelikeGRectifying_sqNorm F hrect hs, hw0_eq s hs, (hC s hs).2]
  have h2 : TauCeti.lorentzForm (ξg s) (F.T s) = G s := hw0_eq s hs
  have h3 : TauCeti.lorentzForm (spacelikeNormalPart F ξg s) (spacelikeNormalPart F ξg s) = C :=
    (hC s hs).1
  have h4a : TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
      (F.kappa1 s / (F.sigN * F.kappa2 s)) * G s := by
    have hb0 := (spacelikeFirstBinormalCoord_eq F hg hrect hI_open hs).2
    rw [hw0_eq s hs] at hb0
    have hsq : F.sigB ⟨0, F.hr⟩ ^ 2 = 1 := F.sigB_sq ⟨0, F.hr⟩
    calc TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)
        = F.sigB ⟨0, F.hr⟩ ^ 2 * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by
          rw [hsq, one_mul]
      _ = F.sigB ⟨0, F.hr⟩ * spacelikeBinormalCoord F ξg ⟨0, F.hr⟩ s := by
          rw [spacelikeBinormalCoord_apply]; ring
      _ = F.sigB ⟨0, F.hr⟩ * ((F.kappa1 s / (F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) * G s) := by
          rw [hb0]
      _ = (F.kappa1 s / (F.sigN * F.kappa2 s)) * G s := by
          have hbne := F.sigB_ne_zero ⟨0, F.hr⟩
          field_simp [hbne]
  have h4b : ∀ i : Fin r, TauCeti.lorentzForm (ξg s) (F.B i s) =
      F.sigB i * spacelikeBinormalCoord F ξg i s := by
    intro i
    rw [spacelikeBinormalCoord_apply]
    have hsq : F.sigB i ^ 2 = 1 := F.sigB_sq i
    calc TauCeti.lorentzForm (ξg s) (F.B i s)
        = F.sigB i ^ 2 * TauCeti.lorentzForm (ξg s) (F.B i s) := by rw [hsq, one_mul]
      _ = F.sigB i * (F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s)) := by ring
  have h5 : ξg s = G s • F.T s + ∑ i : Fin r, spacelikeBinormalCoord F ξg i s • F.B i s := by
    rw [spacelikeGRectifying_decomp F hrect hs, hw0_eq s hs, spacelikeNormalPart_eq_sum]
  exact ⟨h1, h2, h3, h4a, h4b, h5⟩

/-- **Theorem 1 (Converse from tangential projection `(2)`)**: if
$\langle \xi_g(s), T_\xi(s) \rangle = G(s)$ on an open interval $I$ where $G'(s) = g(s)$ and
$\kappa_1(s) \neq 0$, then $\xi$ is a spacelike $g$-rectifying curve. -/
theorem theorem1_converse_of_tangential (F : SpacelikeFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    (htang : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = G s) :
    IsSpacelikeGRectifying F ξg := by
  intro s hs
  have hd := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs) (F.deriv_T s hs)
  have heq : TauCeti.lorentzForm (g s • F.T s) (F.T s) +
      TauCeti.lorentzForm (ξg s) (F.kappa1 s • F.N s) = g s := by
    refine hd.unique ((hG s hs).congr_of_eventuallyEq ?_)
    exact Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ htang t ht
  simp only [map_smul, smul_apply, smul_eq_mul, (F.unit_speed s hs).2, mul_one] at heq
  have hprod : F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.N s) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (F.kappa1_ne s hs)

/-- **Theorem 1 (Converse from square norm `(1)`)**: if on an open interval $I$,
$\langle \xi_g(s), \xi_g(s) \rangle = G(s)^2 + C$ with $G'(s) = g(s)$ and $g(s) \neq 0$ (which
forces $\langle \xi_g(s), T_\xi(s) \rangle = G(s)$), then $\xi$ is a spacelike $g$-rectifying
curve. -/
theorem theorem1_converse_of_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    {g G : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {C : ℝ}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hg_ne : ∀ s ∈ I, g s ≠ 0)
    (hG : ∀ s ∈ I, HasDerivAt G (g s) s)
    (hsq : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = G s ^ 2 + C) :
    IsSpacelikeGRectifying F ξg := by
  have htang : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = G s := by
    intro s hs
    have hd1 := hasDerivAt_lorentzSqNorm (gPositionField_hasDerivAt_T F hg hs)
    have hd2 : HasDerivAt (fun t ↦ G t ^ 2 + C) (2 * G s * g s) s := by
      refine (((hG s hs).pow 2).add_const C).congr_deriv ?_
      ring
    have heq : 2 * TauCeti.lorentzForm (g s • F.T s) (ξg s) = 2 * G s * g s :=
      hd1.unique (hd2.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hsq t ht))
    simp only [map_smul, smul_apply, smul_eq_mul,
      TauCeti.lorentzForm_comm (F.T s) (ξg s)] at heq
    have hfac : g s * (TauCeti.lorentzForm (ξg s) (F.T s) - G s) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hg_ne s hs))
  exact theorem1_converse_of_tangential F hI_open hg hG htang

/-- **Theorem 1 (Converse from normal-component square norm `(3)`)**: if on an open interval $I$,
the $T^\perp$-component $\xi_g(s) - \langle \xi_g(s), T_\xi(s) \rangle T_\xi(s)$ has constant
Lorentzian square norm $C$ and $\langle \xi_g(s), T_\xi(s) \rangle \neq 0$, then $\xi$ is a
spacelike $g$-rectifying curve. -/
theorem theorem1_converse_of_normalComponent_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {C : ℝ}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (htang_ne : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) ≠ 0)
    (hperp_sq : ∀ s ∈ I,
      TauCeti.lorentzForm
        (ξg s - TauCeti.lorentzForm (ξg s) (F.T s) • F.T s)
        (ξg s - TauCeti.lorentzForm (ξg s) (F.T s) • F.T s) = C) :
    IsSpacelikeGRectifying F ξg := by
  intro s hs
  have hdiff_eq : ∀ t ∈ I,
      TauCeti.lorentzForm (ξg t) (ξg t) - TauCeti.lorentzForm (ξg t) (F.T t) ^ 2 = C := by
    intro t ht
    have h := hperp_sq t ht
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
      TauCeti.lorentzForm_comm (F.T t) (ξg t), (F.unit_speed t ht).2] at h
    linarith
  have hd_sq := hasDerivAt_lorentzSqNorm (gPositionField_hasDerivAt_T F hg hs)
  have hd_T := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs) (F.deriv_T s hs)
  have hd_lhs : HasDerivAt
      (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t) - TauCeti.lorentzForm (ξg t) (F.T t) ^ 2)
      (-2 * F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) *
        TauCeti.lorentzForm (ξg s) (F.N s)) s := by
    refine (hd_sq.sub (hd_T.pow 2)).congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s),
      (F.unit_speed s hs).2]
    ring
  have hd_zero : HasDerivAt
      (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t) - TauCeti.lorentzForm (ξg t) (F.T t) ^ 2)
      0 s :=
    (hasDerivAt_const s C).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hdiff_eq t ht)
  have heq : -2 * F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) *
      TauCeti.lorentzForm (ξg s) (F.N s) = 0 :=
    hd_lhs.unique hd_zero
  have hcoeff : -2 * F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.T s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (F.kappa1_ne s hs)) (htang_ne s hs)
  exact (mul_eq_zero.mp heq).resolve_left hcoeff

/-- **Theorem 1 (Converse from binormal components `(4)`)**: if $r \ge 2$ (`n ≥ 4`),
$\langle \xi_g(s), B_0^\xi(s) \rangle = \varepsilon_2 q(s)$ and
$\langle \xi_g(s), B_1^\xi(s) \rangle = \varepsilon_3 q_2(s)$ on an open interval $I$ where
$q'(s) = \varepsilon_2 \varepsilon_3 \kappa_3(s) q_2(s)$, then
$\langle \xi_g(s), N_\xi(s) \rangle = 0$ and $\xi$ is a spacelike $g$-rectifying curve. -/
theorem theorem1_converse_of_binormal (F : SpacelikeFrenetFrame r I ξ)
    {g q q₂ : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hr2 : 1 < r) (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hq : ∀ s ∈ I,
      HasDerivAt q (F.sigB ⟨0, F.hr⟩ * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s) s)
    (hB0 : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = F.sigB ⟨0, F.hr⟩ * q s)
    (hB1 : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) = F.sigB ⟨1, hr2⟩ * q₂ s) :
    IsSpacelikeGRectifying F ξg := by
  intro s hs
  have hd := hasDerivAt_lorentzForm (gPositionField_hasDerivAt_T F hg hs)
    (F.deriv_B ⟨0, F.hr⟩ s hs)
  have hd_rhs := (hq s hs).const_mul (F.sigB ⟨0, F.hr⟩)
  have heq : TauCeti.lorentzForm (g s • F.T s) (F.B ⟨0, F.hr⟩ s) +
      TauCeti.lorentzForm (ξg s)
        ((-F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s) • F.N s +
          F.kappaB ⟨0, by omega⟩ s • F.B ⟨1, hr2⟩ s) =
      F.sigB ⟨0, F.hr⟩ *
        (F.sigB ⟨0, F.hr⟩ * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s) := by
    have hd_b0 : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.B ⟨0, F.hr⟩ t))
        (F.sigB ⟨0, F.hr⟩ *
          (F.sigB ⟨0, F.hr⟩ * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s)) s :=
      hd_rhs.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hB0 t ht)
    have huniq := hd.unique hd_b0
    simp only [↓reduceDIte, hr2] at huniq
    exact huniq
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, F.ortho_TB ⟨0, F.hr⟩ s hs,
    mul_zero, zero_add, hB1 s hs] at heq
  have hcancel : -F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
      TauCeti.lorentzForm (ξg s) (F.N s) = 0 := by
    calc -F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.N s)
        = (-F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.N s) +
            F.kappaB ⟨0, by omega⟩ s * (F.sigB ⟨1, hr2⟩ * q₂ s)) -
            F.sigB ⟨0, F.hr⟩ ^ 2 * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s := by
          rw [F.sigB_sq ⟨0, F.hr⟩, one_mul]; ring
      _ = F.sigB ⟨0, F.hr⟩ *
            (F.sigB ⟨0, F.hr⟩ * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s) -
            F.sigB ⟨0, F.hr⟩ ^ 2 * F.sigB ⟨1, hr2⟩ * F.kappaB ⟨0, by omega⟩ s * q₂ s := by
          rw [heq]
      _ = 0 := by ring
  have hcoeff : -F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr F.sigN_ne_zero) (F.sigB_ne_zero ⟨0, F.hr⟩))
      (F.kappa2_ne s hs)
  exact (mul_eq_zero.mp hcancel).resolve_left hcoeff

/-- **Theorem 1 (Converse from rectifying-frame decomposition `(5)`)**: if `ξg(s)` expands in the
rectifying subspace spanned by `{T(s), B_0(s), ..., B_{r-1}(s)}` for all `s ∈ I`, then `ξ` is a
spacelike $g$-rectifying curve. -/
theorem theorem1_converse_of_decomp (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} {a : ℝ → ℝ} {b : Fin r → ℝ → ℝ}
    (hdecomp : ∀ s ∈ I, ξg s = a s • F.T s + ∑ i : Fin r, b i s • F.B i s) :
    IsSpacelikeGRectifying F ξg := by
  intro s hs
  rw [hdecomp s hs]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply,
    F.ortho_TN s hs, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TauCeti.lorentzForm_comm (F.B i s) (F.N s), F.ortho_NB i s hs, mul_zero]

end Theorem1

end Papers.arxiv_2603_28779
