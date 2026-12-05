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
# Spacelike $g$-Normal Curves in Lorentzian $n$-Space

This module formalizes Section 4 (Definition 4, equations `(4.1)`–`(4.12)`, and Theorem 4) of
Almaz and Diken (*A Generalization of $g$-rectifying curves and $g$-normal curves in Lorentzian
$n$-Space*, `arXiv:2603.28779`) for unit-speed spacelike curves $\xi : I \to L^{r+2}$
($n = r + 2 \ge 3$), proved under standard Lean axioms with exact repaired signs and causal
indicators:

* **Definition 4 (`IsSpacelikeGNormal`)**: $\xi$ is a spacelike $g$-normal curve (with respect to
  a $g$-position vector field $\xi_g$) if $\xi_g(s)$ lies in the normal subspace $T_\xi(s)^\perp$,
  i.e., $\langle \xi_g(s), T_\xi(s) \rangle = 0$ for all $s \in I$ (equation `(4.1)`).
* **Normal-frame differential system (`(4.3a)`–`(4.3e)` & `(4.4)`–`(4.12)`)**: derivation of
  $-\varepsilon_1 \kappa_1 \vartheta = g$, $\vartheta' = \varepsilon_1 \varepsilon_2 \kappa_2
  \mu_1$, the binormal ODE chain `(4.3c)`–`(4.3e)`, the repaired projections
  $\langle \xi_g, N_\xi \rangle = -g/\kappa_1$,
  $\langle \xi_g, B_0^\xi \rangle = \frac{1}{\kappa_2}(-g/\kappa_1)'$,
  the higher binormal formulas for $B_1^\xi$, $B_{i+1}^\xi$, and $B_{r-1}^\xi$, and the
  conservation of the total Lorentzian square norm $\langle \xi_g, \xi_g \rangle = C$ yielding
  $\langle \xi_g^{nB}, \xi_g^{nB} \rangle = C - \varepsilon_1 (g/\kappa_1)^2$.
* **Theorem 4 (`theorem4_spacelike_gNormal` & converses)**: full forward characterization and
  converses from constant total square norm, from the normal and first binormal projections, from
  the normal projection and binormal-part square norm, and from the normal-frame decomposition.

## Main declarations

* `Papers.arxiv_2603_28779.IsSpacelikeGNormal`
* `Papers.arxiv_2603_28779.normalPrincipalCoord`
* `Papers.arxiv_2603_28779.normalBinormalCoord`
* `Papers.arxiv_2603_28779.spacelikeBinormalPart`
* `Papers.arxiv_2603_28779.normalPrincipalCoord_eq`
* `Papers.arxiv_2603_28779.normalPrincipalCoord_hasDerivAt`
* `Papers.arxiv_2603_28779.normalBinormalCoord_hasDerivAt`
* `Papers.arxiv_2603_28779.spacelikeGNormal_sqNorm_const`
* `Papers.arxiv_2603_28779.theorem4_spacelike_gNormal`
* `Papers.arxiv_2603_28779.theorem4_converse_of_sqNorm_const`
* `Papers.arxiv_2603_28779.theorem4_converse_of_normal_and_firstBinormal`
* `Papers.arxiv_2603_28779.theorem4_converse_of_binormalPart_sqNorm`

## Source correspondence

* Section 4, Definition 4 & `(4.1)`: `IsSpacelikeGNormal`, `spacelikeGNormal_decomp`,
  `spacelikeGNormal_sqNorm`.
* Section 4, `(4.3a)`–`(4.3e)` & `(4.4a)`–`(4.4e)`: `normalPrincipalCoord_eq`,
  `normalPrincipalCoord_hasDerivAt`, `normalFirstBinormal_eq`, `normalBinormalCoord_hasDerivAt`,
  `normalSecondBinormal_eq`, `normalHigherBinormal_eq`, `normalLastBinormal_hasDerivAt`,
  `normalLastBinormal_eq_integral`.
* Section 4, `(4.5)`–`(4.8)`: `spacelikeGNormal_sqNorm_const`, `spacelikeBinormalPart_sqNorm`.
* Section 4, Theorem 4 & `(4.9)`–`(4.12)`: `theorem4_spacelike_gNormal`,
  `theorem4_converse_of_sqNorm_const`, `theorem4_converse_of_normal_and_firstBinormal`,
  `theorem4_converse_of_binormalPart_sqNorm`, `theorem4_converse_of_decomp`.
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2603_28779

section DefinitionsAndODEs

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- Definition 4 (`arXiv:2603.28779`, Section 4): a unit-speed spacelike curve
`ξ : I → L^{r+2}` is a **spacelike $g$-normal curve** (with respect to a $g$-position vector
field `ξg`) if `ξg(s)` lies in the normal subspace orthogonal to $T_\xi(s)$ for all `s ∈ I`,
i.e., $\langle \xi_g(s), T_\xi(s) \rangle = 0$ (`(4.1)`). -/
def IsSpacelikeGNormal (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) : Prop :=
  ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = 0

@[simp]
theorem isSpacelikeGNormal_iff (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) :
    IsSpacelikeGNormal F ξg ↔ ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.T s) = 0 :=
  Iff.rfl

/-- Principal normal coordinate $\vartheta(s) = \varepsilon_1 \langle \xi_g(s), N_\xi(s) \rangle$
along a spacelike Frenet frame (`(4.1)`). -/
noncomputable def normalPrincipalCoord (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : ℝ :=
  F.sigN * TauCeti.lorentzForm (ξg s) (F.N s)

@[simp]
theorem normalPrincipalCoord_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    normalPrincipalCoord F ξg s = F.sigN * TauCeti.lorentzForm (ξg s) (F.N s) := by
  rfl

/-- Binormal coordinate $\mu_{i+1}(s) = \varepsilon_{i+2} \langle \xi_g(s), B_i^\xi(s) \rangle$
for $i \in \mathrm{Fin}\,r$ (`(4.1)`). -/
noncomputable def normalBinormalCoord (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (i : Fin r) (s : ℝ) : ℝ :=
  F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s)

@[simp]
theorem normalBinormalCoord_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (i : Fin r) (s : ℝ) :
    normalBinormalCoord F ξg i s = F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s) := by
  rfl

/-- Binormal component $\xi_g^{nB}(s) = \sum_{i=0}^{r-1} \mu_{i+1}(s)\,B_i^\xi(s)$ of a
$g$-position vector field (`(4.7)`). -/
noncomputable def spacelikeBinormalPart (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) : LorentzSpace (r + 1) :=
  ∑ i : Fin r, normalBinormalCoord F ξg i s • F.B i s

theorem spacelikeBinormalPart_apply (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) (s : ℝ) :
    spacelikeBinormalPart F ξg s = ∑ i : Fin r, normalBinormalCoord F ξg i s • F.B i s := by
  rfl

private lemma hasDerivAt_gPos_T (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt ξg (g s • F.T s) s := by
  have hT : deriv ξ s = F.T s := (F.unit_speed s hs).1.deriv
  simpa only [hT] using (isGPositionField_iff I ξ g ξg).mp hg s hs

/-- Equation `(4.1)` / `(4.7)`: any spacelike $g$-normal curve decomposes in the normal frame as
$\xi_g(s) = \vartheta(s)\,N_\xi(s) + \xi_g^{nB}(s)$. -/
theorem spacelikeGNormal_decomp (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hnorm : IsSpacelikeGNormal F ξg)
    {s : ℝ} (hs : s ∈ I) :
    ξg s = normalPrincipalCoord F ξg s • F.N s + spacelikeBinormalPart F ξg s := by
  have hdec := F.coord_decomp hs (ξg s)
  rw [hnorm s hs, zero_smul, zero_add] at hdec
  exact hdec

/-- Lorentzian square norm of a spacelike $g$-normal curve expanded in normal-frame coordinates. -/
theorem spacelikeGNormal_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} (hnorm : IsSpacelikeGNormal F ξg)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (ξg s) =
      F.sigN * normalPrincipalCoord F ξg s ^ 2 +
        ∑ i : Fin r, F.sigB i * normalBinormalCoord F ξg i s ^ 2 := by
  have hdec := spacelikeGNormal_decomp F hnorm hs
  rw [spacelikeBinormalPart_apply] at hdec
  have hsq := F.lorentzSqNorm_linearComb hs 0 (normalPrincipalCoord F ξg s)
    (fun i ↦ normalBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, zero_add] at hsq
  rw [← hdec] at hsq
  simpa only [sq, zero_mul, zero_add] using hsq

/-- Lorentzian square norm of the binormal component $\xi_g^{nB}(s)$ (`(4.8)`). -/
theorem spacelikeBinormalPart_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (spacelikeBinormalPart F ξg s) (spacelikeBinormalPart F ξg s) =
      ∑ i : Fin r, F.sigB i * normalBinormalCoord F ξg i s ^ 2 := by
  have hsq := F.lorentzSqNorm_linearComb hs 0 0 (fun i ↦ normalBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [zero_smul, zero_smul, add_zero, zero_add] at hsq
  rw [spacelikeBinormalPart_apply, hsq]
  ring

private lemma spacelike_sqNorm_decomp (F : SpacelikeFrenetFrame r I ξ)
    (ξg : ℝ → LorentzSpace (r + 1)) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (ξg s) =
      TauCeti.lorentzForm (ξg s) (F.T s) ^ 2 +
        F.sigN * normalPrincipalCoord F ξg s ^ 2 +
        TauCeti.lorentzForm (spacelikeBinormalPart F ξg s) (spacelikeBinormalPart F ξg s) := by
  have hdec := F.coord_decomp hs (ξg s)
  simp only [← normalPrincipalCoord_apply, ← normalBinormalCoord_apply] at hdec
  have hsq := F.lorentzSqNorm_linearComb hs (TauCeti.lorentzForm (ξg s) (F.T s))
    (normalPrincipalCoord F ξg s) (fun i ↦ normalBinormalCoord F ξg i s)
  dsimp only at hsq
  rw [← hdec] at hsq
  rw [hsq, spacelikeBinormalPart_sqNorm F ξg hs]

/-- Equations `(4.3a)` and `(4.4a)` (with repaired sign for Theorem 4(2)): on an open interval $I$,
a spacelike $g$-normal curve satisfies $-\varepsilon_1 \kappa_1(s)\,\vartheta(s) = g(s)$,
$\vartheta(s) = -\frac{g(s)}{\varepsilon_1 \kappa_1(s)}$, and
$\langle \xi_g(s), N_\xi(s) \rangle = -\frac{g(s)}{\kappa_1(s)}$. -/
theorem normalPrincipalCoord_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg) (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) :
    -F.sigN * F.kappa1 s * normalPrincipalCoord F ξg s = g s ∧
      normalPrincipalCoord F ξg s = -(g s) / (F.sigN * F.kappa1 s) ∧
      TauCeti.lorentzForm (ξg s) (F.N s) = -(g s) / F.kappa1 s := by
  have hd := hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_T s hs)
  have hzero : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.T t)) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun t ht ↦ hnorm t ht)
  have hderiv_eq : TauCeti.lorentzForm (g s • F.T s) (F.T s) +
      TauCeti.lorentzForm (ξg s) (F.kappa1 s • F.N s) = 0 :=
    hd.unique hzero
  simp only [map_smul, smul_apply, smul_eq_mul, (F.unit_speed s hs).2, mul_one] at hderiv_eq
  have hN : TauCeti.lorentzForm (ξg s) (F.N s) = -(g s) / F.kappa1 s := by
    rw [eq_div_iff (F.kappa1_ne s hs)]
    linarith
  have hϑ_rel : -F.sigN * F.kappa1 s * normalPrincipalCoord F ξg s = g s := by
    rw [normalPrincipalCoord_apply]
    have hsq : F.sigN ^ 2 = 1 := F.sigN_sq
    calc -F.sigN * F.kappa1 s * (F.sigN * TauCeti.lorentzForm (ξg s) (F.N s))
        = -F.sigN ^ 2 * (F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.N s)) := by ring
      _ = -(F.kappa1 s * TauCeti.lorentzForm (ξg s) (F.N s)) := by rw [hsq, neg_one_mul]
      _ = g s := by linarith
  have hϑ_eq : normalPrincipalCoord F ξg s = -(g s) / (F.sigN * F.kappa1 s) := by
    rw [eq_div_iff (mul_ne_zero F.sigN_ne_zero (F.kappa1_ne s hs))]
    linarith
  exact ⟨hϑ_rel, hϑ_eq, hN⟩

/-- Equation `(4.3b)`: along a spacelike $g$-normal curve,
$\vartheta'(s) = \varepsilon_1 \varepsilon_2 \kappa_2(s)\,\mu_1(s)$. -/
theorem normalPrincipalCoord_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (normalPrincipalCoord F ξg)
      (F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s * normalBinormalCoord F ξg ⟨0, F.hr⟩ s) s := by
  have hd0 : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.N t)) _ s :=
    hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_N s hs)
  have hd := hd0.const_mul F.sigN
  refine hd.congr_deriv ?_
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, F.ortho_TN s hs, hnorm s hs,
    mul_zero, zero_add, normalBinormalCoord_apply]
  have hsq : F.sigB ⟨0, F.hr⟩ ^ 2 = 1 := F.sigB_sq ⟨0, F.hr⟩
  calc F.sigN * (F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s))
      = F.sigN * F.sigB ⟨0, F.hr⟩ ^ 2 * F.kappa2 s *
          TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) := by rw [hsq]; ring
    _ = F.sigN * F.sigB ⟨0, F.hr⟩ * F.kappa2 s *
          (F.sigB ⟨0, F.hr⟩ * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)) := by ring

/-- Repaired derivative identity underlying `(4.4b)` and `(4.9)`: on an open interval $I$, the
function $u \mapsto -g(u)/\kappa_1(u)$ is differentiable at $s \in I$ with derivative
$\kappa_2(s)\,\langle \xi_g(s), B_0^\xi(s) \rangle$ (with exact $\varepsilon_1$-cancellation). -/
theorem normalFirstBinormal_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg) (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun u ↦ -(g u) / F.kappa1 u)
      (F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)) s := by
  have hd := hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_N s hs)
  have hd' : HasDerivAt (fun u ↦ TauCeti.lorentzForm (ξg u) (F.N u))
      (F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s)) s := by
    refine hd.congr_deriv ?_
    simp only [map_add, map_smul, smul_apply, smul_eq_mul, F.ortho_TN s hs, hnorm s hs,
      mul_zero, zero_add]
  refine hd'.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun u hu ↦ ?_)
  exact (normalPrincipalCoord_eq F hg hnorm hI hu).2.2.symm

/-- Repaired equations `(4.9)` and `(4.4b)`: on an open interval $I$,
$\langle \xi_g(s), B_0^\xi(s) \rangle = \frac{1}{\kappa_2(s)}\left(-\frac{g}{\kappa_1}\right)'(s)$
and $\mu_1(s) = \frac{1}{\varepsilon_2 \kappa_2(s)}\left(-\frac{g}{\kappa_1}\right)'(s)$. -/
theorem normalFirstBinormal_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg) (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
        (1 / F.kappa2 s) * deriv (fun u ↦ -(g u) / F.kappa1 u) s ∧
      normalBinormalCoord F ξg ⟨0, F.hr⟩ s =
        (1 / (F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) * deriv (fun u ↦ -(g u) / F.kappa1 u) s := by
  have hderiv := (normalFirstBinormal_hasDerivAt F hg hnorm hI hs).deriv
  have hk2 := F.kappa2_ne s hs
  have hB0 : TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
      (1 / F.kappa2 s) * deriv (fun u ↦ -(g u) / F.kappa1 u) s := by
    rw [hderiv]
    field_simp [hk2]
  have hμ0 : normalBinormalCoord F ξg ⟨0, F.hr⟩ s =
      (1 / (F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) * deriv (fun u ↦ -(g u) / F.kappa1 u) s := by
    rw [normalBinormalCoord_apply, hB0]
    have hsq : F.sigB ⟨0, F.hr⟩ ^ 2 = 1 := F.sigB_sq ⟨0, F.hr⟩
    have hbne := F.sigB_ne_zero ⟨0, F.hr⟩
    calc F.sigB ⟨0, F.hr⟩ * ((1 / F.kappa2 s) * deriv (fun u ↦ -(g u) / F.kappa1 u) s)
        = (F.sigB ⟨0, F.hr⟩ ^ 2 / (F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) *
            deriv (fun u ↦ -(g u) / F.kappa1 u) s := by field_simp [hbne, hk2]
      _ = (1 / (F.sigB ⟨0, F.hr⟩ * F.kappa2 s)) * deriv (fun u ↦ -(g u) / F.kappa1 u) s := by
          rw [hsq]
  exact ⟨hB0, hμ0⟩

/-- Equations `(4.3c)`–`(4.3e)`: derivative ODE system for the binormal coordinates
$\mu_{i+1}(s)$ along any $g$-position vector field in a spacelike Frenet frame. -/
theorem normalBinormalCoord_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (i : Fin r) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (normalBinormalCoord F ξg i)
      ((if h0 : i.1 = 0 then -F.kappa2 s * normalPrincipalCoord F ξg s
        else -F.kappaB ⟨i.1 - 1, by omega⟩ s *
          normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) +
       (if hlast : i.1 + 1 < r then
          F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ * F.kappaB ⟨i.1, by omega⟩ s *
            normalBinormalCoord F ξg ⟨i.1 + 1, hlast⟩ s
        else 0)) s := by
  have hd0 : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.B i t)) _ s :=
    hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_B i s hs)
  have hd := hd0.const_mul (F.sigB i)
  refine hd.congr_deriv ?_
  have hTB : TauCeti.lorentzForm (g s • F.T s) (F.B i s) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, F.ortho_TB i s hs, mul_zero]
  rw [hTB, zero_add]
  have h1 : F.sigB i * TauCeti.lorentzForm (ξg s)
      (if h0 : i.1 = 0 then (-F.sigN * F.sigB i * F.kappa2 s) • F.N s
       else (-F.sigB ⟨i.1 - 1, by omega⟩ * F.sigB i *
         F.kappaB ⟨i.1 - 1, by omega⟩ s) • F.B ⟨i.1 - 1, by omega⟩ s) =
      if h0 : i.1 = 0 then -F.kappa2 s * normalPrincipalCoord F ξg s
      else -F.kappaB ⟨i.1 - 1, by omega⟩ s *
        normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s := by
    split_ifs with h0
    · simp only [map_smul, smul_eq_mul, normalPrincipalCoord_apply]
      have hsq : F.sigB i ^ 2 = 1 := F.sigB_sq i
      calc F.sigB i * (-F.sigN * F.sigB i * F.kappa2 s * TauCeti.lorentzForm (ξg s) (F.N s))
          = -F.sigB i ^ 2 * F.kappa2 s * (F.sigN * TauCeti.lorentzForm (ξg s) (F.N s)) := by ring
        _ = -F.kappa2 s * (F.sigN * TauCeti.lorentzForm (ξg s) (F.N s)) := by
            rw [hsq, neg_one_mul]
    · simp only [map_smul, smul_eq_mul, normalBinormalCoord_apply]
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
          normalBinormalCoord F ξg ⟨i.1 + 1, hlast⟩ s
      else 0 := by
    split_ifs with hlast
    · simp only [map_smul, smul_eq_mul, normalBinormalCoord_apply]
      have hsq : F.sigB ⟨i.1 + 1, hlast⟩ ^ 2 = 1 := F.sigB_sq ⟨i.1 + 1, hlast⟩
      calc F.sigB i * (F.kappaB ⟨i.1, by omega⟩ s *
              TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s))
          = F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ ^ 2 * F.kappaB ⟨i.1, by omega⟩ s *
              TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s) := by rw [hsq]; ring
        _ = F.sigB i * F.sigB ⟨i.1 + 1, hlast⟩ * F.kappaB ⟨i.1, by omega⟩ s *
              (F.sigB ⟨i.1 + 1, hlast⟩ *
                TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hlast⟩ s)) := by ring
    · simp only [map_zero, mul_zero]
  simp only [map_add, mul_add, h1, h2]

/-- Repaired equation `(4.10)` for the second binormal $B_1^\xi$ (`n ≥ 4`, i.e., `1 < r`):
on an open interval $I$,
$\langle \xi_g(s), B_1^\xi(s) \rangle = \frac{1}{\kappa_3(s)}\left(
\left(\frac{1}{\kappa_2}\left(-\frac{g}{\kappa_1}\right)'\right)'(s) -
\varepsilon_1 \varepsilon_2 \frac{\kappa_2(s)}{\kappa_1(s)} g(s)\right)$. -/
theorem normalSecondBinormal_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hnorm : IsSpacelikeGNormal F ξg)
    (hI : IsOpen I) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s) =
      (1 / F.kappaB ⟨0, by omega⟩ s) *
        (deriv (fun u ↦ (1 / F.kappa2 u) * deriv (fun t ↦ -(g t) / F.kappa1 t) u) s -
          F.sigN * F.sigB ⟨0, F.hr⟩ * (F.kappa2 s / F.kappa1 s) * g s) := by
  have hdB0 := hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_B ⟨0, F.hr⟩ s hs)
  have hN := (normalPrincipalCoord_eq F hg hnorm hI hs).2.2
  have hd_val : HasDerivAt (fun u ↦ TauCeti.lorentzForm (ξg u) (F.B ⟨0, F.hr⟩ u))
      (F.sigN * F.sigB ⟨0, F.hr⟩ * (F.kappa2 s / F.kappa1 s) * g s +
        F.kappaB ⟨0, by omega⟩ s * TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s)) s := by
    refine hdB0.congr_deriv ?_
    simp only [↓reduceDIte, hr2, map_add, map_smul, smul_apply, smul_eq_mul,
      F.ortho_TB ⟨0, F.hr⟩ s hs, mul_zero, zero_add, hN]
    ring
  have hd_expr : HasDerivAt
      (fun u ↦ (1 / F.kappa2 u) * deriv (fun t ↦ -(g t) / F.kappa1 t) u)
      (F.sigN * F.sigB ⟨0, F.hr⟩ * (F.kappa2 s / F.kappa1 s) * g s +
        F.kappaB ⟨0, by omega⟩ s * TauCeti.lorentzForm (ξg s) (F.B ⟨1, hr2⟩ s)) s :=
    hd_val.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI.mem_nhds hs) fun u hu ↦
        (normalFirstBinormal_eq F hg hnorm hI hu).1.symm)
  have hderiv := hd_expr.deriv
  have hk3 := F.kappaB_ne ⟨0, by omega⟩ s hs
  rw [hderiv]
  field_simp [hk3]
  ring

/-- Equations `(4.11)` and `(4.4e)` for intermediate binormals $B_{i+1}^\xi$
(`0 < i.1` and `i.1 + 1 < r`):
$\langle \xi_g(s), B_{i+1}^\xi(s) \rangle = \frac{1}{\varepsilon_{i+2}\kappa_{i+3}(s)}
(\mu_{i+1}'(s) + \kappa_{i+2}(s)\,\mu_i(s))$. -/
theorem normalHigherBinormal_eq (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (i : Fin r) (hi0 : 0 < i.1) (hnext : i.1 + 1 < r) {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
        (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
          (deriv (normalBinormalCoord F ξg i) s +
            F.kappaB ⟨i.1 - 1, by omega⟩ s *
              normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) ∧
      normalBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s =
        (1 / (F.sigB i * F.sigB ⟨i.1 + 1, hnext⟩ * F.kappaB ⟨i.1, by omega⟩ s)) *
          (deriv (normalBinormalCoord F ξg i) s +
            F.kappaB ⟨i.1 - 1, by omega⟩ s *
              normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
  have hd := (normalBinormalCoord_hasDerivAt F hg i hs).deriv
  have hi_ne : i.1 ≠ 0 := Nat.ne_of_gt hi0
  simp only [hi_ne, ↓reduceDIte, hnext] at hd
  have hsi := F.sigB_ne_zero i
  have hsnext := F.sigB_ne_zero ⟨i.1 + 1, hnext⟩
  have hk := F.kappaB_ne ⟨i.1, by omega⟩ s hs
  have hμ : normalBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s =
      (1 / (F.sigB i * F.sigB ⟨i.1 + 1, hnext⟩ * F.kappaB ⟨i.1, by omega⟩ s)) *
        (deriv (normalBinormalCoord F ξg i) s +
          F.kappaB ⟨i.1 - 1, by omega⟩ s *
            normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
    rw [hd]
    field_simp [hsi, hsnext, hk]
    ring
  have hB : TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) =
      (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
        (deriv (normalBinormalCoord F ξg i) s +
          F.kappaB ⟨i.1 - 1, by omega⟩ s *
            normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
    have hsq : F.sigB ⟨i.1 + 1, hnext⟩ ^ 2 = 1 := F.sigB_sq ⟨i.1 + 1, hnext⟩
    calc TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s)
        = F.sigB ⟨i.1 + 1, hnext⟩ ^ 2 *
            TauCeti.lorentzForm (ξg s) (F.B ⟨i.1 + 1, hnext⟩ s) := by rw [hsq, one_mul]
      _ = F.sigB ⟨i.1 + 1, hnext⟩ * normalBinormalCoord F ξg ⟨i.1 + 1, hnext⟩ s := by
          rw [normalBinormalCoord_apply]; ring
      _ = (1 / (F.sigB i * F.kappaB ⟨i.1, by omega⟩ s)) *
            (deriv (normalBinormalCoord F ξg i) s +
              F.kappaB ⟨i.1 - 1, by omega⟩ s *
                normalBinormalCoord F ξg ⟨i.1 - 1, by omega⟩ s) := by
          rw [hμ]
          field_simp [hsi, hsnext, hk]
  exact ⟨hB, hμ⟩

/-- Equation `(4.3e)` for the last binormal $B_{r-1}^\xi$ (`n ≥ 4`, i.e., `1 < r`):
$\mu_r'(s) = -\kappa_{r+1}(s)\,\mu_{r-1}(s)$. -/
theorem normalLastBinormal_hasDerivAt (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (normalBinormalCoord F ξg ⟨r - 1, by omega⟩)
      (-F.kappaB ⟨r - 2, by omega⟩ s *
        normalBinormalCoord F ξg ⟨r - 2, by omega⟩ s) s := by
  have hd := normalBinormalCoord_hasDerivAt F hg ⟨r - 1, by omega⟩ hs
  refine hd.congr_deriv ?_
  have hne : r - 1 ≠ 0 := by omega
  have hnot : ¬ (r - 1 + 1 < r) := by omega
  simp only [hne, hnot, ↓reduceDIte, add_zero]
  have hsub : r - 1 - 1 = r - 2 := by omega
  simp only [hsub]

/-- Equations `(4.4d)` and `(4.12)` for the last binormal $B_{r-1}^\xi$ (`1 < r`): on a convex
interval $I$, integrating `(4.3e)` from $s_0$ to $s$ gives
$\mu_r(s) = \mu_r(s_0) - \int_{s_0}^s \kappa_{r+1}(u)\,\mu_{r-1}(u)\,du$ and
$\langle \xi_g(s), B_{r-1}^\xi(s) \rangle = \langle \xi_g(s_0), B_{r-1}^\xi(s_0) \rangle
- \varepsilon_{r+1} \int_{s_0}^s \kappa_{r+1}(u)\,\mu_{r-1}(u)\,du$. -/
theorem normalLastBinormal_eq_integral (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hr2 : 1 < r)
    (hg : IsGPositionField I ξ g ξg) (hI : Convex ℝ I)
    {s₀ s : ℝ} (hs₀ : s₀ ∈ I) (hs : s ∈ I)
    (hint : IntervalIntegrable
      (fun u ↦ F.kappaB ⟨r - 2, by omega⟩ u *
        normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u) volume s₀ s) :
    normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
        normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
          ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
            normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u ∧
      TauCeti.lorentzForm (ξg s) (F.B ⟨r - 1, by omega⟩ s) =
        TauCeti.lorentzForm (ξg s₀) (F.B ⟨r - 1, by omega⟩ s₀) -
          F.sigB ⟨r - 1, by omega⟩ *
            ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
              normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
  have hsub : uIcc s₀ s ⊆ I := hI.ordConnected.uIcc_subset hs₀ hs
  have hint' : IntervalIntegrable
      (fun u ↦ -F.kappaB ⟨r - 2, by omega⟩ u *
        normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u) volume s₀ s :=
    hint.neg.congr fun u _ ↦ by simp only [Pi.neg_apply, neg_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ normalLastBinormal_hasDerivAt F hr2 hg (hsub hu)) hint'
  have hneg : (∫ u in s₀..s, -(F.kappaB ⟨r - 2, by omega⟩ u *
        normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u)) =
      -(∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
        normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u) :=
    intervalIntegral.integral_neg
  have hμ : normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
      normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
        ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
          normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
    have hftc' : -(∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
          normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u) =
        normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s -
          normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ := by
      simpa only [neg_mul, hneg] using hftc
    linarith
  have hB : TauCeti.lorentzForm (ξg s) (F.B ⟨r - 1, by omega⟩ s) =
      TauCeti.lorentzForm (ξg s₀) (F.B ⟨r - 1, by omega⟩ s₀) -
        F.sigB ⟨r - 1, by omega⟩ *
          ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
            normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
    have hsq : F.sigB ⟨r - 1, by omega⟩ ^ 2 = 1 := F.sigB_sq ⟨r - 1, by omega⟩
    have hmul : F.sigB ⟨r - 1, by omega⟩ * normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s =
        F.sigB ⟨r - 1, by omega⟩ * normalBinormalCoord F ξg ⟨r - 1, by omega⟩ s₀ -
          F.sigB ⟨r - 1, by omega⟩ *
            ∫ u in s₀..s, F.kappaB ⟨r - 2, by omega⟩ u *
              normalBinormalCoord F ξg ⟨r - 2, by omega⟩ u := by
      rw [hμ]; ring
    have heval : ∀ t : ℝ, F.sigB ⟨r - 1, by omega⟩ *
        normalBinormalCoord F ξg ⟨r - 1, by omega⟩ t =
        TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := fun t ↦ by
      rw [normalBinormalCoord_apply]
      calc F.sigB ⟨r - 1, by omega⟩ * (F.sigB ⟨r - 1, by omega⟩ *
              TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t))
          = F.sigB ⟨r - 1, by omega⟩ ^ 2 *
              TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := by ring
        _ = TauCeti.lorentzForm (ξg t) (F.B ⟨r - 1, by omega⟩ t) := by rw [hsq, one_mul]
    simpa only [heval] using hmul
  exact ⟨hμ, hB⟩

/-- Repaired equations `(4.5)`–`(4.8)`: along a spacelike $g$-normal curve on an open convex
interval $I$, the total Lorentzian square norm $\langle \xi_g(s), \xi_g(s) \rangle = C$ is
constant, and consequently the binormal-part square norm satisfies
$\langle \xi_g^{nB}(s), \xi_g^{nB}(s) \rangle = C - \varepsilon_1 (g(s)/\kappa_1(s))^2$. -/
theorem spacelikeGNormal_sqNorm_const (F : SpacelikeFrenetFrame r I ξ) {g : ℝ → ℝ}
    {ξg : ℝ → LorentzSpace (r + 1)} (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ C : ℝ, ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (ξg s) = C ∧
      TauCeti.lorentzForm (spacelikeBinormalPart F ξg s) (spacelikeBinormalPart F ξg s) =
        C - F.sigN * (g s / F.kappa1 s) ^ 2 := by
  have hderiv0 : ∀ s ∈ I, HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t)) 0 s := by
    intro s hs
    have hd := hasDerivAt_lorentzSqNorm (hasDerivAt_gPos_T F hg hs)
    refine hd.congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s),
      hnorm s hs, mul_zero]
  refine ⟨TauCeti.lorentzForm (ξg s₀) (ξg s₀), fun s hs ↦ ?_⟩
  have hconst : TauCeti.lorentzForm (ξg s) (ξg s) = TauCeti.lorentzForm (ξg s₀) (ξg s₀) :=
    eq_const_of_hasDerivAt_zero hI_conv hderiv0 hs hs₀
  have hϑ := (normalPrincipalCoord_eq F hg hnorm hI_open hs).2.1
  have hsq_ϑ : normalPrincipalCoord F ξg s ^ 2 = (g s / F.kappa1 s) ^ 2 := by
    rw [hϑ]
    have hsq : F.sigN ^ 2 = 1 := F.sigN_sq
    calc (-(g s) / (F.sigN * F.kappa1 s)) ^ 2
        = (g s / F.kappa1 s) ^ 2 / F.sigN ^ 2 := by ring
      _ = (g s / F.kappa1 s) ^ 2 := by rw [hsq, div_one]
  have hdecomp := spacelikeGNormal_sqNorm F hnorm hs
  rw [← spacelikeBinormalPart_sqNorm F ξg hs, hsq_ϑ] at hdecomp
  exact ⟨hconst, by linarith⟩

end DefinitionsAndODEs

/-! ### Theorem 4: Characterization of Spacelike $g$-Normal Curves -/

section Theorem4

variable {r : ℕ} {I : Set ℝ} {ξ : ℝ → LorentzSpace (r + 1)}

/-- **Theorem 4 (Forward direction, Almaz–Diken `arXiv:2603.28779`, Section 4, repaired)**:
If $\xi : I \to L^{r+2}$ is a unit-speed spacelike $g$-normal curve on an open convex interval $I$
with $s_0 \in I$, then there exists a constant $C \in \mathbb{R}$ such that for all $s \in I$:
1. $\langle \xi_g(s), \xi_g(s) \rangle = C$ (constant total Lorentzian square norm),
2. $\langle \xi_g(s), N_\xi(s) \rangle = -g(s)/\kappa_1(s)$,
3. $\langle \xi_g^{nB}(s), \xi_g^{nB}(s) \rangle = C - \varepsilon_1 (g(s)/\kappa_1(s))^2$,
4. $\langle \xi_g(s), B_0^\xi(s) \rangle =
   \frac{1}{\kappa_2(s)}\left(-\frac{g}{\kappa_1}\right)'(s)$
   and $\langle \xi_g(s), B_i^\xi(s) \rangle = \varepsilon_{i+2}\,\mu_{i+1}(s)$ for all $i$,
5. $\xi_g(s) = \left(-\frac{g(s)}{\varepsilon_1 \kappa_1(s)}\right) N_\xi(s) +
   \sum_{i=0}^{r-1} \mu_{i+1}(s)\,B_i^\xi(s)$. -/
theorem theorem4_spacelike_gNormal (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hg : IsGPositionField I ξ g ξg)
    (hnorm : IsSpacelikeGNormal F ξg)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ C : ℝ, ∀ s ∈ I,
      TauCeti.lorentzForm (ξg s) (ξg s) = C ∧
      TauCeti.lorentzForm (ξg s) (F.N s) = -(g s) / F.kappa1 s ∧
      TauCeti.lorentzForm (spacelikeBinormalPart F ξg s) (spacelikeBinormalPart F ξg s) =
        C - F.sigN * (g s / F.kappa1 s) ^ 2 ∧
      TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) =
        (1 / F.kappa2 s) * deriv (fun u ↦ -(g u) / F.kappa1 u) s ∧
      (∀ i : Fin r, TauCeti.lorentzForm (ξg s) (F.B i s) =
        F.sigB i * normalBinormalCoord F ξg i s) ∧
      ξg s = (-(g s) / (F.sigN * F.kappa1 s)) • F.N s +
        ∑ i : Fin r, normalBinormalCoord F ξg i s • F.B i s := by
  obtain ⟨C, hC⟩ := spacelikeGNormal_sqNorm_const F hg hnorm hI_open hI_conv hs₀
  refine ⟨C, fun s hs ↦ ?_⟩
  have hN_all := normalPrincipalCoord_eq F hg hnorm hI_open hs
  have hB0 := (normalFirstBinormal_eq F hg hnorm hI_open hs).1
  have hBi : ∀ i : Fin r, TauCeti.lorentzForm (ξg s) (F.B i s) =
      F.sigB i * normalBinormalCoord F ξg i s := by
    intro i
    rw [normalBinormalCoord_apply]
    have hsq : F.sigB i ^ 2 = 1 := F.sigB_sq i
    calc TauCeti.lorentzForm (ξg s) (F.B i s)
        = F.sigB i ^ 2 * TauCeti.lorentzForm (ξg s) (F.B i s) := by rw [hsq, one_mul]
      _ = F.sigB i * (F.sigB i * TauCeti.lorentzForm (ξg s) (F.B i s)) := by ring
  have h5 : ξg s = (-(g s) / (F.sigN * F.kappa1 s)) • F.N s +
      ∑ i : Fin r, normalBinormalCoord F ξg i s • F.B i s := by
    rw [spacelikeGNormal_decomp F hnorm hs, hN_all.2.1, spacelikeBinormalPart_apply]
  exact ⟨(hC s hs).1, hN_all.2.2, (hC s hs).2, hB0, hBi, h5⟩

/-- **Theorem 4 (Converse from constant total square norm `(1)`)**: if
$\langle \xi_g(s), \xi_g(s) \rangle = C$ is constant on an open interval $I$ where $g(s) \neq 0$,
then $\xi$ is a spacelike $g$-normal curve. -/
theorem theorem4_converse_of_sqNorm_const (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {C : ℝ}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hg_ne : ∀ s ∈ I, g s ≠ 0)
    (hsq : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (ξg s) = C) :
    IsSpacelikeGNormal F ξg := by
  intro s hs
  have hd := hasDerivAt_lorentzSqNorm (hasDerivAt_gPos_T F hg hs)
  have hconst : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t)) 0 s :=
    (hasDerivAt_const s C).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hsq t ht)
  have heq : 2 * TauCeti.lorentzForm (g s • F.T s) (ξg s) = 0 := hd.unique hconst
  simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s)] at heq
  have hprod : g s * TauCeti.lorentzForm (ξg s) (F.T s) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (hg_ne s hs)

/-- **Theorem 4 (Converse from normal and first binormal projections `(2)` & `(4)`)**: if on an
open interval $I$, $\langle \xi_g(s), N_\xi(s) \rangle = -g(s)/\kappa_1(s)$,
$u \mapsto -g(u)/\kappa_1(u)$ has derivative $d(s)$, and
$\langle \xi_g(s), B_0^\xi(s) \rangle = d(s)/\kappa_2(s)$, then $\xi$ is a spacelike $g$-normal
curve. -/
theorem theorem4_converse_of_normal_and_firstBinormal (F : SpacelikeFrenetFrame r I ξ)
    {g d : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hN : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = -(g s) / F.kappa1 s)
    (hd : ∀ s ∈ I, HasDerivAt (fun u ↦ -(g u) / F.kappa1 u) (d s) s)
    (hB0 : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.B ⟨0, F.hr⟩ s) = d s / F.kappa2 s) :
    IsSpacelikeGNormal F ξg := by
  intro s hs
  have hdN := hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_N s hs)
  have hd_rhs : HasDerivAt (fun u ↦ TauCeti.lorentzForm (ξg u) (F.N u)) (d s) s :=
    (hd s hs).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun u hu ↦ hN u hu)
  have heq : TauCeti.lorentzForm (g s • F.T s) (F.N s) +
      TauCeti.lorentzForm (ξg s)
        ((-F.sigN * F.kappa1 s) • F.T s + F.kappa2 s • F.B ⟨0, F.hr⟩ s) = d s :=
    hdN.unique hd_rhs
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, F.ortho_TN s hs, mul_zero,
    zero_add, hB0 s hs] at heq
  have hk2_cancel : F.kappa2 s * (d s / F.kappa2 s) = d s :=
    mul_div_cancel₀ (d s) (F.kappa2_ne s hs)
  rw [hk2_cancel] at heq
  have hprod : (-F.sigN * F.kappa1 s) * TauCeti.lorentzForm (ξg s) (F.T s) = 0 := by linarith
  have hcoeff : -F.sigN * F.kappa1 s ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr F.sigN_ne_zero) (F.kappa1_ne s hs)
  exact (mul_eq_zero.mp hprod).resolve_left hcoeff

/-- **Theorem 4 (Converse from normal projection and binormal-part square norm `(2)` & `(3)`)**:
if on an open interval $I$ with $g(s) \neq 0$,
$\langle \xi_g(s), N_\xi(s) \rangle = -g(s)/\kappa_1(s)$ and
$\langle \xi_g^{nB}(s), \xi_g^{nB}(s) \rangle = C - \varepsilon_1 (g(s)/\kappa_1(s))^2$,
then $\xi$ is a spacelike $g$-normal curve. -/
theorem theorem4_converse_of_binormalPart_sqNorm (F : SpacelikeFrenetFrame r I ξ)
    {g : ℝ → ℝ} {ξg : ℝ → LorentzSpace (r + 1)} {C : ℝ}
    (hI_open : IsOpen I)
    (hg : IsGPositionField I ξ g ξg)
    (hg_ne : ∀ s ∈ I, g s ≠ 0)
    (hN : ∀ s ∈ I, TauCeti.lorentzForm (ξg s) (F.N s) = -(g s) / F.kappa1 s)
    (hBsq : ∀ s ∈ I,
      TauCeti.lorentzForm (spacelikeBinormalPart F ξg s) (spacelikeBinormalPart F ξg s) =
        C - F.sigN * (g s / F.kappa1 s) ^ 2) :
    IsSpacelikeGNormal F ξg := by
  intro s hs
  have hsq_eq : ∀ t ∈ I,
      TauCeti.lorentzForm (ξg t) (ξg t) = TauCeti.lorentzForm (ξg t) (F.T t) ^ 2 + C := by
    intro t ht
    have hdec := spacelike_sqNorm_decomp F ξg ht
    have hϑ2 : normalPrincipalCoord F ξg t ^ 2 = (g t / F.kappa1 t) ^ 2 := by
      rw [normalPrincipalCoord_apply, hN t ht]
      have hsq : F.sigN ^ 2 = 1 := F.sigN_sq
      calc (F.sigN * (-(g t) / F.kappa1 t)) ^ 2
          = F.sigN ^ 2 * (g t / F.kappa1 t) ^ 2 := by ring
        _ = (g t / F.kappa1 t) ^ 2 := by rw [hsq, one_mul]
    rw [hϑ2, hBsq t ht] at hdec
    linarith
  have hd_lhs := hasDerivAt_lorentzSqNorm (hasDerivAt_gPos_T F hg hs)
  have hd_T : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.T t)) 0 s := by
    have hd := hasDerivAt_lorentzForm (hasDerivAt_gPos_T F hg hs) (F.deriv_T s hs)
    refine hd.congr_deriv ?_
    simp only [map_smul, smul_apply, smul_eq_mul, (F.unit_speed s hs).2, mul_one, hN s hs]
    rw [mul_div_cancel₀ _ (F.kappa1_ne s hs)]
    ring
  have hd_rhs : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (ξg t)) 0 s := by
    have hpow : HasDerivAt (fun t ↦ TauCeti.lorentzForm (ξg t) (F.T t) ^ 2 + C) 0 s := by
      refine ((hd_T.pow 2).add_const C).congr_deriv ?_
      ring
    exact hpow.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hs) fun t ht ↦ hsq_eq t ht)
  have heq : 2 * TauCeti.lorentzForm (g s • F.T s) (ξg s) = 0 := hd_lhs.unique hd_rhs
  simp only [map_smul, smul_apply, smul_eq_mul, TauCeti.lorentzForm_comm (F.T s) (ξg s)] at heq
  have hprod : g s * TauCeti.lorentzForm (ξg s) (F.T s) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).resolve_left (hg_ne s hs)

/-- **Theorem 4 (Converse from normal-frame decomposition `(5)`)**: if `ξg(s)` expands in the
normal subspace spanned by `{N(s), B_0(s), ..., B_{r-1}(s)}` for all `s ∈ I`, then `ξ` is a
spacelike $g$-normal curve. -/
theorem theorem4_converse_of_decomp (F : SpacelikeFrenetFrame r I ξ)
    {ξg : ℝ → LorentzSpace (r + 1)} {a : ℝ → ℝ} {b : Fin r → ℝ → ℝ}
    (hdecomp : ∀ s ∈ I, ξg s = a s • F.N s + ∑ i : Fin r, b i s • F.B i s) :
    IsSpacelikeGNormal F ξg := by
  intro s hs
  rw [hdecomp s hs]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, map_sum, sum_apply,
    TauCeti.lorentzForm_comm (F.N s) (F.T s), F.ortho_TN s hs, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TauCeti.lorentzForm_comm (F.B i s) (F.T s), F.ortho_TB i s hs, mul_zero]

end Theorem4

end Papers.arxiv_2603_28779
