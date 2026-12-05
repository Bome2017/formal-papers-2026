module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripMeanExitTime

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Open-Domain Extended Planar Laplace and Poisson PDEs and Strip Instantiations

Open-domain (`IsOpen U`, `ContDiffOn ℝ 4 _ U`) formulations of the finite-velocity planar
extended Laplace equation (`\label{extendedlaplacian}`) and extended Poisson equation
(`\label{hpoispde}`), their component-wise forms, hydrodynamic PDE coefficient limits, and
instantiations on `openHorizontalStrip L := Set.univ ×ˢ Set.Ioo 0 L` for the strip lower-boundary
exit probabilities `p_j, p` and mean exit times `h_j, h` (`L454–462`, `L618–622`, `L677–686` of
`arXiv:2605.05430`).

## Main declarations

* `planar_extended_laplace_components_of_system`, `planar_extended_laplace_of_system`,
  `planar_extended_poisson_components_of_system`, `planar_extended_poisson_of_system`.
* `tendsto_extended_pde_coeff_hydrodynamic`, `tendsto_poisson_rhs_hydrodynamic`.
* `openHorizontalStrip`, `isOpen_openHorizontalStrip`,
  `planarStripLowerProb_firstOrder_system`, `planarStripLowerProb_extended_laplace_components`,
  `planarStripLowerProbUncond_extended_laplace`, `planarStripMeanExitTime_firstOrder_system`,
  `planarStripMeanExitTime_extended_poisson_components`,
  `planarStripMeanExitTimeUncond_extended_poisson`.

## Source correspondence

Formalizes Section 4 (`L454–462`, `L618–622`, `L677–686`) of `arXiv:2605.05430`:
* `\label{bivudsys}`, `\label{extendedlaplacian}`:
  `planar_extended_laplace_components_of_system`, `planar_extended_laplace_of_system`.
* `\label{bivpdsys}` instantiated on `openHorizontalStrip L`:
  `planarStripLowerProb_extended_laplace_components`,
  `planarStripLowerProbUncond_extended_laplace`.
* `\label{bivhjdsys}`, `\label{hpoispde}` instantiated on `openHorizontalStrip L`:
  `planar_extended_poisson_components_of_system`, `planar_extended_poisson_of_system`,
  `planarStripMeanExitTime_extended_poisson_components`,
  `planarStripMeanExitTimeUncond_extended_poisson`.

-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory Set Topology

/-! ### 1. Open-Domain Partial Derivatives and Extended Laplace/Poisson PDEs -/

section PlanarExtendedPDEs

private noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, p.2)) p.1

private noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (p.1, y)) p.2

private noncomputable def partialXX (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialX (partialX f)

private noncomputable def partialYY (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  partialY (partialY f)

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  simpa [partialX, Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  simpa [partialY, Function.comp_def] using (hf.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

private lemma partialX_congr_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ}
    (hfg : Set.EqOn f g U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialX f p = partialX g p := by
  have hev : (fun x ↦ f (x, p.2)) =ᶠ[𝓝 p.1] fun x ↦ g (x, p.2) := by
    have hmem : ∀ᶠ x in 𝓝 p.1, (x, p.2) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hU.mem_nhds hp)
    exact hmem.mono fun x hx ↦ hfg hx
  exact hev.deriv_eq

private lemma partialY_congr_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : ℝ × ℝ → ℝ}
    (hfg : Set.EqOn f g U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialY f p = partialY g p := by
  have hev : (fun y ↦ f (p.1, y)) =ᶠ[𝓝 p.2] fun y ↦ g (p.1, y) := by
    have hmem : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem (hU.mem_nhds hp)
    exact hmem.mono fun y hy ↦ hfg hy
  exact hev.deriv_eq

private lemma hasDerivAt_partialX_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x ↦ f (x, p.2)) (partialX f p) p.1 :=
  ((((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt hn).comp p.1
    (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt)

private lemma hasDerivAt_partialY_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : n ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun y ↦ f (p.1, y)) (partialY f p) p.2 :=
  ((((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt hn).comp p.2
    ((differentiableAt_const p.1).prodMk differentiableAt_id)).hasDerivAt)

private lemma contDiffOn_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ (n : ℕ) (partialX f) U := by
  have hdiff : ContDiffOn ℝ n (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn le_rfl
  refine (hdiff.clm_apply (contDiffOn_const (c := (1, 0)))).congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by positivity)
  rw [partialX_eq_fderiv hd, fderivWithin_of_isOpen hU hp]

private lemma contDiffOn_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    {n : ℕ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ (n : ℕ) (partialY f) U := by
  have hdiff : ContDiffOn ℝ n (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn le_rfl
  refine (hdiff.clm_apply (contDiffOn_const (c := (0, 1)))).congr fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by positivity)
  rw [partialY_eq_fderiv hd, fderivWithin_of_isOpen hU hp]

private lemma partialXX_linear_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) (a b : ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    Set.EqOn (partialXX (fun q ↦ a * f q + b * g q))
      (fun q ↦ a * partialXX f q + b * partialXX g q) U := by
  have h1 : Set.EqOn (partialX (fun q ↦ a * f q + b * g q))
      (fun q ↦ a * partialX f q + b * partialX g q) U := fun q hq ↦
    (((hasDerivAt_partialX_on hU hf (by norm_num) hq).const_mul a).add
      ((hasDerivAt_partialX_on hU hg (by norm_num) hq).const_mul b)).deriv
  have hf1 : ContDiffOn ℝ 1 (partialX f) U := contDiffOn_partialX hU (n := 1) hf
  have hg1 : ContDiffOn ℝ 1 (partialX g) U := contDiffOn_partialX hU (n := 1) hg
  intro q hq
  dsimp only [partialXX]
  rw [partialX_congr_open hU h1 hq]
  exact (((hasDerivAt_partialX_on hU hf1 one_ne_zero hq).const_mul a).add
    ((hasDerivAt_partialX_on hU hg1 one_ne_zero hq).const_mul b)).deriv

private lemma partialYY_linear_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) (a b : ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) :
    Set.EqOn (partialYY (fun q ↦ a * f q + b * g q))
      (fun q ↦ a * partialYY f q + b * partialYY g q) U := by
  have h1 : Set.EqOn (partialY (fun q ↦ a * f q + b * g q))
      (fun q ↦ a * partialY f q + b * partialY g q) U := fun q hq ↦
    (((hasDerivAt_partialY_on hU hf (by norm_num) hq).const_mul a).add
      ((hasDerivAt_partialY_on hU hg (by norm_num) hq).const_mul b)).deriv
  have hf1 : ContDiffOn ℝ 1 (partialY f) U := contDiffOn_partialY hU (n := 1) hf
  have hg1 : ContDiffOn ℝ 1 (partialY g) U := contDiffOn_partialY hU (n := 1) hg
  intro q hq
  dsimp only [partialYY]
  rw [partialY_congr_open hU h1 hq]
  exact (((hasDerivAt_partialY_on hU hf1 one_ne_zero hq).const_mul a).add
    ((hasDerivAt_partialY_on hU hg1 one_ne_zero hq).const_mul b)).deriv

private lemma partialX_partialY_comm_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialX (partialY f) p = partialY (partialX f) p := by
  have hf_at : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have h_pY : ContDiffOn ℝ 1 (partialY f) U := contDiffOn_partialY hU (n := 1) hf
  have h_pX : ContDiffOn ℝ 1 (partialX f) U := contDiffOn_partialX hU (n := 1) hf
  rw [partialX_eq_fderiv ((h_pY.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero),
    partialY_eq_fderiv ((h_pX.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((hf_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hevY : partialY f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
      partialY_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num))
  have hevX : partialX f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (1, 0) :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
      partialX_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num))
  have h1 : fderiv ℝ (partialY f) p (1, 0) = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [hevY.fderiv_eq]
    simpa using congrFun (congrArg DFunLike.coe
      (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) p)).fderiv) (1, 0)
  have h2 : fderiv ℝ (partialX f) p (0, 1) = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [hevX.fderiv_eq]
    simpa using congrFun (congrArg DFunLike.coe
      (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) p)).fderiv) (0, 1)
  rw [h1, h2]
  exact (hf_at.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

private lemma partialXX_partialYY_comm_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialXX (partialYY f) p = partialYY (partialXX f) p := by
  have hf3 : ContDiffOn ℝ 3 f U := hf.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by norm_num)
  have h_xy : Set.EqOn (partialX (partialY f)) (partialY (partialX f)) U := fun q hq ↦
    partialX_partialY_comm_on hU hf2 hq
  have h_yxy : Set.EqOn (partialX (partialY (partialY f)))
      (partialY (partialX (partialY f))) U := fun q hq ↦
    partialX_partialY_comm_on hU (contDiffOn_partialY hU (n := 2) hf3) hq
  have h_xxy : Set.EqOn (partialX (partialX (partialY f)))
      (partialY (partialX (partialX f))) U := fun q hq ↦ by
    rw [partialX_congr_open hU h_xy hq]
    exact partialX_partialY_comm_on hU (contDiffOn_partialX hU (n := 2) hf3) hq
  dsimp only [partialXX, partialYY]
  rw [partialX_congr_open hU h_yxy hp,
    partialX_partialY_comm_on hU (contDiffOn_partialX hU (n := 2)
      (contDiffOn_partialY hU (n := 3) hf)) hp,
    partialY_congr_open hU h_xxy hp]

private lemma extOp_linear_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) (c lam a b : ℝ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U) (hg : ContDiffOn ℝ 4 g U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    (partialXX (fun q ↦ a * f q + b * g q) p + partialYY (fun q ↦ a * f q + b * g q) p) -
        (c ^ 2 / lam ^ 2) * partialXX (partialYY (fun q ↦ a * f q + b * g q)) p =
      a * ((partialXX f p + partialYY f p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY f) p) +
        b * ((partialXX g p + partialYY g p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY g) p) := by
  have hf2 : ContDiffOn ℝ 2 f U := hf.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g U := hg.of_le (by norm_num)
  have hf_yy2 : ContDiffOn ℝ 2 (partialYY f) U :=
    contDiffOn_partialY hU (n := 2) (contDiffOn_partialY hU (n := 3) hf)
  have hg_yy2 : ContDiffOn ℝ 2 (partialYY g) U :=
    contDiffOn_partialY hU (n := 2) (contDiffOn_partialY hU (n := 3) hg)
  have hlin_yy : Set.EqOn (partialYY (fun q ↦ a * f q + b * g q))
      (fun q ↦ a * partialYY f q + b * partialYY g q) U :=
    partialYY_linear_on hU a b hf2 hg2
  have hxx_yy := partialXX_linear_on hU a b hf_yy2 hg_yy2 hp
  have hxx_yy' : partialXX (partialYY (fun q ↦ a * f q + b * g q)) p =
      a * partialXX (partialYY f) p + b * partialXX (partialYY g) p := by
    dsimp only [partialXX] at hxx_yy ⊢
    rw [partialX_congr_open hU (fun q hq ↦ partialX_congr_open hU hlin_yy hq) hp]
    exact hxx_yy
  rw [partialXX_linear_on hU a b hf2 hg2 hp, hlin_yy hp, hxx_yy']
  ring

private lemma planar_extended_pde_components_of_system {c lam γ : ℝ} (hc : c ≠ 0)
    (hlam : lam ≠ 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {w₀ w₁ w₂ w₃ : ℝ × ℝ → ℝ}
    (hw₀ : ContDiffOn ℝ 4 w₀ U) (hw₁ : ContDiffOn ℝ 4 w₁ U)
    (hw₂ : ContDiffOn ℝ 4 w₂ U) (hw₃ : ContDiffOn ℝ 4 w₃ U)
    (heq₀ : ∀ p ∈ U,
      deriv (fun x ↦ w₀ (x, p.2)) p.1 = -(lam / (2 * c)) * (w₁ p + w₃ p - 2 * w₀ p) - γ)
    (heq₁ : ∀ p ∈ U,
      deriv (fun y ↦ w₁ (p.1, y)) p.2 = -(lam / (2 * c)) * (w₀ p + w₂ p - 2 * w₁ p) - γ)
    (heq₂ : ∀ p ∈ U,
      deriv (fun x ↦ w₂ (x, p.2)) p.1 = (lam / (2 * c)) * (w₁ p + w₃ p - 2 * w₂ p) + γ)
    (heq₃ : ∀ p ∈ U,
      deriv (fun y ↦ w₃ (p.1, y)) p.2 = (lam / (2 * c)) * (w₀ p + w₂ p - 2 * w₃ p) + γ)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let op := fun (w : ℝ × ℝ → ℝ) ↦
      (deriv (fun x ↦ deriv (fun x' ↦ w (x', p.2)) x) p.1 +
          deriv (fun y ↦ deriv (fun y' ↦ w (p.1, y')) y) p.2) -
        (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
          deriv (fun y ↦ deriv (fun y' ↦ w (x', y')) y) p.2) x) p.1
    op w₀ = -2 * lam / c * γ ∧ op w₁ = -2 * lam / c * γ ∧
      op w₂ = -2 * lam / c * γ ∧ op w₃ = -2 * lam / c * γ := by
  let k : ℝ := lam / (2 * c)
  let Sx : ℝ × ℝ → ℝ := fun q ↦ w₀ q + w₂ q; let Dx : ℝ × ℝ → ℝ := fun q ↦ w₀ q - w₂ q
  let Sy : ℝ × ℝ → ℝ := fun q ↦ w₁ q + w₃ q; let Dy : ℝ × ℝ → ℝ := fun q ↦ w₁ q - w₃ q
  have hSx4 : ContDiffOn ℝ 4 Sx U := hw₀.add hw₂
  have hDx4 : ContDiffOn ℝ 4 Dx U := hw₀.sub hw₂
  have hSy4 : ContDiffOn ℝ 4 Sy U := hw₁.add hw₃
  have hDy4 : ContDiffOn ℝ 4 Dy U := hw₁.sub hw₃
  have hSx2 : ContDiffOn ℝ 2 Sx U := hSx4.of_le (by norm_num)
  have hDx2 : ContDiffOn ℝ 2 Dx U := hDx4.of_le (by norm_num)
  have hSy2 : ContDiffOn ℝ 2 Sy U := hSy4.of_le (by norm_num)
  have hDy2 : ContDiffOn ℝ 2 Dy U := hDy4.of_le (by norm_num)
  have hpSx : Set.EqOn (partialX Sx) (fun q ↦ 2 * k * Dx q) U := fun q hq ↦ by
    have ha := ((hasDerivAt_partialX_on hU hw₀ (by norm_num) hq).add
      (hasDerivAt_partialX_on hU hw₂ (by norm_num) hq)).deriv
    simp only [partialX, Sx, Dx] at ha ⊢
    exact ha.trans (by rw [heq₀ q hq, heq₂ q hq]; dsimp only [k]; ring)
  have hpDx : Set.EqOn (partialX Dx) (fun q ↦ 2 * k * (Sx q - Sy q) - 2 * γ) U := fun q hq ↦ by
    have ha := ((hasDerivAt_partialX_on hU hw₀ (by norm_num) hq).sub
      (hasDerivAt_partialX_on hU hw₂ (by norm_num) hq)).deriv
    simp only [partialX, Sx, Dx, Sy] at ha ⊢
    exact ha.trans (by rw [heq₀ q hq, heq₂ q hq]; dsimp only [k]; ring)
  have hpSy : Set.EqOn (partialY Sy) (fun q ↦ 2 * k * Dy q) U := fun q hq ↦ by
    have ha := ((hasDerivAt_partialY_on hU hw₁ (by norm_num) hq).add
      (hasDerivAt_partialY_on hU hw₃ (by norm_num) hq)).deriv
    simp only [partialY, Sy, Dy] at ha ⊢
    exact ha.trans (by rw [heq₁ q hq, heq₃ q hq]; dsimp only [k]; ring)
  have hpDy : Set.EqOn (partialY Dy) (fun q ↦ 2 * k * (Sy q - Sx q) - 2 * γ) U := fun q hq ↦ by
    have ha := ((hasDerivAt_partialY_on hU hw₁ (by norm_num) hq).sub
      (hasDerivAt_partialY_on hU hw₃ (by norm_num) hq)).deriv
    simp only [partialY, Sx, Sy, Dy] at ha ⊢
    exact ha.trans (by rw [heq₁ q hq, heq₃ q hq]; dsimp only [k]; ring)
  have hxxSx : Set.EqOn (partialXX Sx) (fun q ↦ 4 * k ^ 2 * (Sx q - Sy q) - 4 * k * γ) U := by
    intro q hq
    dsimp only [partialXX]
    rw [partialX_congr_open hU hpSx hq]
    have hmul : partialX (fun r ↦ 2 * k * Dx r) q = 2 * k * partialX Dx q :=
      ((hasDerivAt_partialX_on hU hDx2 (by norm_num) hq).const_mul (2 * k)).deriv
    rw [hmul, hpDx hq]
    ring
  have hyySy : Set.EqOn (partialYY Sy) (fun q ↦ 4 * k ^ 2 * (Sy q - Sx q) - 4 * k * γ) U := by
    intro q hq
    dsimp only [partialYY]
    rw [partialY_congr_open hU hpSy hq]
    have hmul : partialY (fun r ↦ 2 * k * Dy r) q = 2 * k * partialY Dy q :=
      ((hasDerivAt_partialY_on hU hDy2 (by norm_num) hq).const_mul (2 * k)).deriv
    rw [hmul, hpDy hq]
    ring
  have h0y : partialYY (fun _ : ℝ × ℝ ↦ 4 * k * γ) p = 0 := by
    have ha : partialY (fun _ ↦ 4 * k * γ) = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [partialY]
    dsimp only [partialYY]; rw [ha]; simp [partialY]
  have h0x : partialXX (fun _ : ℝ × ℝ ↦ 4 * k * γ) p = 0 := by
    have ha : partialX (fun _ ↦ 4 * k * γ) = fun _ : ℝ × ℝ ↦ 0 := funext fun _ ↦ by simp [partialX]
    dsimp only [partialXX]; rw [ha]; simp [partialX]
  have hyyxxSx : partialYY (partialXX Sx) p = 4 * k ^ 2 * (partialYY Sx p - partialYY Sy p) := by
    let G : ℝ × ℝ → ℝ := fun q ↦ 4 * k ^ 2 * (Sx q - Sy q) - 4 * k * γ
    have hG_eq : G = fun q ↦ 1 * (4 * k ^ 2 * Sx q + (-4 * k ^ 2) * Sy q) + (-1) * (4 * k * γ) := by
      funext q; dsimp only [G]; ring
    have h1 : partialYY (partialXX Sx) p = partialYY G p := by
      dsimp only [partialYY]
      exact partialY_congr_open hU (fun q hq ↦ partialY_congr_open hU hxxSx hq) hp
    have hlin1 := partialYY_linear_on hU 1 (-1)
      (((contDiffOn_const (c := 4 * k ^ 2)).mul hSx2).add
        ((contDiffOn_const (c := -4 * k ^ 2)).mul hSy2))
      (contDiffOn_const (c := 4 * k * γ)) hp
    have hlin2 := partialYY_linear_on hU (4 * k ^ 2) (-4 * k ^ 2) hSx2 hSy2 hp
    dsimp only at hlin1 hlin2
    rw [h1, hG_eq, hlin1, hlin2, h0y]
    ring
  have hxxyySy : partialXX (partialYY Sy) p = 4 * k ^ 2 * (partialXX Sy p - partialXX Sx p) := by
    let G : ℝ × ℝ → ℝ := fun q ↦ 4 * k ^ 2 * (Sy q - Sx q) - 4 * k * γ
    have hG_eq : G = fun q ↦ 1 * (4 * k ^ 2 * Sy q + (-4 * k ^ 2) * Sx q) + (-1) * (4 * k * γ) := by
      funext q; dsimp only [G]; ring
    have h1 : partialXX (partialYY Sy) p = partialXX G p := by
      dsimp only [partialXX]
      exact partialX_congr_open hU (fun q hq ↦ partialX_congr_open hU hyySy hq) hp
    have hlin1 := partialXX_linear_on hU 1 (-1)
      (((contDiffOn_const (c := 4 * k ^ 2)).mul hSy2).add
        ((contDiffOn_const (c := -4 * k ^ 2)).mul hSx2))
      (contDiffOn_const (c := 4 * k * γ)) hp
    have hlin2 := partialXX_linear_on hU (4 * k ^ 2) (-4 * k ^ 2) hSy2 hSx2 hp
    dsimp only at hlin1 hlin2
    rw [h1, hG_eq, hlin1, hlin2, h0x]
    ring
  have hOpSx : (partialXX Sx p + partialYY Sx p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY Sx) p = -4 * lam / c * γ := by
    rw [partialXX_partialYY_comm_on hU hSx4 hp, hyyxxSx]
    have h1 : partialXX Sx p + partialYY Sy p = -8 * k * γ := by
      rw [hxxSx hp, hyySy hp]; ring
    dsimp only [k] at h1 ⊢; field_simp [hc, hlam] at h1 ⊢; linarith
  have hOpSy : (partialXX Sy p + partialYY Sy p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY Sy) p = -4 * lam / c * γ := by
    rw [hxxyySy]
    have h1 : partialXX Sx p + partialYY Sy p = -8 * k * γ := by
      rw [hxxSx hp, hyySy hp]; ring
    dsimp only [k] at h1 ⊢; field_simp [hc, hlam] at h1 ⊢; linarith
  have hxxDx : Set.EqOn (partialXX Dx) (fun q ↦ 2 * k * (partialX Sx q - partialX Sy q)) U := by
    intro q hq
    dsimp only [partialXX]
    rw [partialX_congr_open hU hpDx hq]
    exact (((((hasDerivAt_partialX_on hU hSx4 (by norm_num) hq).sub
      (hasDerivAt_partialX_on hU hSy4 (by norm_num) hq)).const_mul (2 * k)).sub_const
      (2 * γ))).deriv
  have hyyDy : Set.EqOn (partialYY Dy) (fun q ↦ 2 * k * (partialY Sy q - partialY Sx q)) U := by
    intro q hq
    dsimp only [partialYY]
    rw [partialY_congr_open hU hpDy hq]
    exact (((((hasDerivAt_partialY_on hU hSy4 (by norm_num) hq).sub
      (hasDerivAt_partialY_on hU hSx4 (by norm_num) hq)).const_mul (2 * k)).sub_const
      (2 * γ))).deriv
  have hOpDx : (partialXX Dx p + partialYY Dx p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY Dx) p = 0 := by
    have h2 : ContDiffOn ℝ 2 (partialX Sy) U :=
      (contDiffOn_partialX hU (n := 3) hSy4).of_le (by norm_num)
    have heq_xxDx : Set.EqOn (partialXX Dx)
        (fun q ↦ 4 * k ^ 2 * Dx q + (-2 * k) * partialX Sy q) U := fun q hq ↦ by
      have hdx := hxxDx hq
      have hsx := hpSx hq
      dsimp only at hdx hsx
      rw [hdx, hsx]; ring
    have hyy_xSy : partialYY (partialX Sy) p = 4 * k ^ 2 * (partialX Sy p - partialX Sx p) := by
      have hcomm1 : Set.EqOn (partialY (partialX Sy)) (partialX (partialY Sy)) U := fun q hq ↦
        (partialX_partialY_comm_on hU hSy2 hq).symm
      have hcomm2 : partialY (partialX (partialY Sy)) p = partialX (partialYY Sy) p :=
        (partialX_partialY_comm_on hU (contDiffOn_partialY hU (n := 2)
          (hSy4.of_le (by norm_num))) hp).symm
      dsimp only [partialYY]
      rw [partialY_congr_open hU hcomm1 hp, hcomm2, partialX_congr_open hU hyySy hp]
      exact (((((hasDerivAt_partialX_on hU hSy4 (by norm_num) hp).sub
        (hasDerivAt_partialX_on hU hSx4 (by norm_num) hp)).const_mul (4 * k ^ 2)).sub_const
        (4 * k * γ))).deriv
    have hyyxxDx : partialYY (partialXX Dx) p =
        4 * k ^ 2 * (partialXX Dx p + partialYY Dx p) := by
      have hcongr : partialYY (partialXX Dx) p =
          partialYY (fun q ↦ 4 * k ^ 2 * Dx q + (-2 * k) * partialX Sy q) p := by
        dsimp only [partialYY]
        exact partialY_congr_open hU (fun q hq ↦ partialY_congr_open hU heq_xxDx hq) hp
      have hlin := partialYY_linear_on hU (4 * k ^ 2) (-2 * k) hDx2 h2 hp
      have hsx := hpSx hp
      dsimp only at hlin hsx
      rw [hcongr, hlin, hyy_xSy, hsx, heq_xxDx hp]
      ring
    rw [partialXX_partialYY_comm_on hU hDx4 hp, hyyxxDx]
    dsimp only [k]; field_simp [hc, hlam]; ring
  have hOpDy : (partialXX Dy p + partialYY Dy p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY Dy) p = 0 := by
    have h2 : ContDiffOn ℝ 2 (partialY Sx) U :=
      (contDiffOn_partialY hU (n := 3) hSx4).of_le (by norm_num)
    have heq_yyDy : Set.EqOn (partialYY Dy)
        (fun q ↦ 4 * k ^ 2 * Dy q + (-2 * k) * partialY Sx q) U := fun q hq ↦ by
      have hdy := hyyDy hq
      have hsy := hpSy hq
      dsimp only at hdy hsy
      rw [hdy, hsy]; ring
    have hxx_ySx : partialXX (partialY Sx) p = 4 * k ^ 2 * (partialY Sx p - partialY Sy p) := by
      have hcomm1 : Set.EqOn (partialX (partialY Sx)) (partialY (partialX Sx)) U := fun q hq ↦
        partialX_partialY_comm_on hU hSx2 hq
      have hcomm2 : partialX (partialY (partialX Sx)) p = partialY (partialXX Sx) p :=
        partialX_partialY_comm_on hU (contDiffOn_partialX hU (n := 2)
          (hSx4.of_le (by norm_num))) hp
      dsimp only [partialXX]
      rw [partialX_congr_open hU hcomm1 hp, hcomm2, partialY_congr_open hU hxxSx hp]
      exact (((((hasDerivAt_partialY_on hU hSx4 (by norm_num) hp).sub
        (hasDerivAt_partialY_on hU hSy4 (by norm_num) hp)).const_mul (4 * k ^ 2)).sub_const
        (4 * k * γ))).deriv
    have hxxyyDy : partialXX (partialYY Dy) p =
        4 * k ^ 2 * (partialXX Dy p + partialYY Dy p) := by
      have hcongr : partialXX (partialYY Dy) p =
          partialXX (fun q ↦ 4 * k ^ 2 * Dy q + (-2 * k) * partialY Sx q) p := by
        dsimp only [partialXX]
        exact partialX_congr_open hU (fun q hq ↦ partialX_congr_open hU heq_yyDy hq) hp
      have hlin := partialXX_linear_on hU (4 * k ^ 2) (-2 * k) hDy2 h2 hp
      have hsy := hpSy hp
      dsimp only at hlin hsy
      rw [hcongr, hlin, hxx_ySx, hsy, heq_yyDy hp]
      ring
    rw [hxxyyDy]
    dsimp only [k]; field_simp [hc, hlam]; ring
  have hw₀_eq : w₀ = fun q ↦ (1 / 2 : ℝ) * Sx q + (1 / 2 : ℝ) * Dx q := by
    funext q; dsimp only [Sx, Dx]; ring
  have hw₂_eq : w₂ = fun q ↦ (1 / 2 : ℝ) * Sx q + (-1 / 2 : ℝ) * Dx q := by
    funext q; dsimp only [Sx, Dx]; ring
  have hw₁_eq : w₁ = fun q ↦ (1 / 2 : ℝ) * Sy q + (1 / 2 : ℝ) * Dy q := by
    funext q; dsimp only [Sy, Dy]; ring
  have hw₃_eq : w₃ = fun q ↦ (1 / 2 : ℝ) * Sy q + (-1 / 2 : ℝ) * Dy q := by
    funext q; dsimp only [Sy, Dy]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (partialXX w₀ p + partialYY w₀ p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY w₀) p = _
    rw [hw₀_eq, extOp_linear_on hU c lam (1 / 2) (1 / 2) hSx4 hDx4 hp, hOpSx, hOpDx]; ring
  · change (partialXX w₁ p + partialYY w₁ p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY w₁) p = _
    rw [hw₁_eq, extOp_linear_on hU c lam (1 / 2) (1 / 2) hSy4 hDy4 hp, hOpSy, hOpDy]; ring
  · change (partialXX w₂ p + partialYY w₂ p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY w₂) p = _
    rw [hw₂_eq, extOp_linear_on hU c lam (1 / 2) (-1 / 2) hSx4 hDx4 hp, hOpSx, hOpDx]; ring
  · change (partialXX w₃ p + partialYY w₃ p) - (c ^ 2 / lam ^ 2) * partialXX (partialYY w₃) p = _
    rw [hw₃_eq, extOp_linear_on hU c lam (1 / 2) (-1 / 2) hSy4 hDy4 hp, hOpSy, hOpDy]; ring

/-- Component-wise finite-velocity planar extended Laplace equation (`\label{extendedlaplacian}`):
on any open domain `U : Set (ℝ × ℝ)`, each component `u_j` (`j = 0, 1, 2, 3`) of a `ContDiffOn ℝ 4`
solution to (`\label{bivudsys}`) satisfies `∂_x² u_j + ∂_y² u_j = (c² / λ²) * ∂_x² ∂_y² u_j` at
every `p ∈ U`. -/
theorem planar_extended_laplace_components_of_system {c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u₀ u₁ u₂ u₃ : ℝ × ℝ → ℝ}
    (hu₀ : ContDiffOn ℝ 4 u₀ U) (hu₁ : ContDiffOn ℝ 4 u₁ U)
    (hu₂ : ContDiffOn ℝ 4 u₂ U) (hu₃ : ContDiffOn ℝ 4 u₃ U)
    (heq₀ : ∀ p ∈ U, deriv (fun x ↦ u₀ (x, p.2)) p.1 = -(lam / (2 * c)) * (u₁ p + u₃ p - 2 * u₀ p))
    (heq₁ : ∀ p ∈ U, deriv (fun y ↦ u₁ (p.1, y)) p.2 = -(lam / (2 * c)) * (u₀ p + u₂ p - 2 * u₁ p))
    (heq₂ : ∀ p ∈ U, deriv (fun x ↦ u₂ (x, p.2)) p.1 = (lam / (2 * c)) * (u₁ p + u₃ p - 2 * u₂ p))
    (heq₃ : ∀ p ∈ U, deriv (fun y ↦ u₃ (p.1, y)) p.2 = (lam / (2 * c)) * (u₀ p + u₂ p - 2 * u₃ p))
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let lap := fun (u : ℝ × ℝ → ℝ) ↦
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2
    let mixed := fun (u : ℝ × ℝ → ℝ) ↦
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ u (x', y')) y) p.2) x) p.1
    lap u₀ = mixed u₀ ∧ lap u₁ = mixed u₁ ∧ lap u₂ = mixed u₂ ∧ lap u₃ = mixed u₃ := by
  have hpde := planar_extended_pde_components_of_system (γ := 0) hc hlam hU hu₀ hu₁ hu₂ hu₃
    (fun q hq ↦ by simpa using heq₀ q hq) (fun q hq ↦ by simpa using heq₁ q hq)
    (fun q hq ↦ by simpa using heq₂ q hq) (fun q hq ↦ by simpa using heq₃ q hq) hp
  rcases hpde with ⟨h0, h1, h2, h3⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Finite-velocity planar extended Laplace equation (`\label{extendedlaplacian}`): on any open
domain `U : Set (ℝ × ℝ)`, for `ContDiffOn ℝ 4` functions `u₀, u₁, u₂, u₃` solving
(`\label{bivudsys}`) on `U`, the unconditional average `u = (u₀ + u₁ + u₂ + u₃) / 4` satisfies
`∂_x² u + ∂_y² u = (c² / lam²) * ∂_x² ∂_y² u` at every `p ∈ U`. -/
theorem planar_extended_laplace_of_system {c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u₀ u₁ u₂ u₃ : ℝ × ℝ → ℝ}
    (hu₀ : ContDiffOn ℝ 4 u₀ U) (hu₁ : ContDiffOn ℝ 4 u₁ U)
    (hu₂ : ContDiffOn ℝ 4 u₂ U) (hu₃ : ContDiffOn ℝ 4 u₃ U)
    (heq₀ : ∀ p ∈ U, deriv (fun x ↦ u₀ (x, p.2)) p.1 = -(lam / (2 * c)) * (u₁ p + u₃ p - 2 * u₀ p))
    (heq₁ : ∀ p ∈ U, deriv (fun y ↦ u₁ (p.1, y)) p.2 = -(lam / (2 * c)) * (u₀ p + u₂ p - 2 * u₁ p))
    (heq₂ : ∀ p ∈ U, deriv (fun x ↦ u₂ (x, p.2)) p.1 = (lam / (2 * c)) * (u₁ p + u₃ p - 2 * u₂ p))
    (heq₃ : ∀ p ∈ U, deriv (fun y ↦ u₃ (p.1, y)) p.2 = (lam / (2 * c)) * (u₀ p + u₂ p - 2 * u₃ p))
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let u : ℝ × ℝ → ℝ := fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4
    deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 =
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ u (x', y')) y) p.2) x) p.1 := by
  have hpde := planar_extended_pde_components_of_system (γ := 0) hc hlam hU hu₀ hu₁ hu₂ hu₃
    (fun q hq ↦ by simpa using heq₀ q hq) (fun q hq ↦ by simpa using heq₁ q hq)
    (fun q hq ↦ by simpa using heq₂ q hq) (fun q hq ↦ by simpa using heq₃ q hq) hp
  rcases hpde with ⟨h0, h1, h2, h3⟩
  simp only [mul_zero] at h0 h1 h2 h3
  change partialXX u₀ p + partialYY u₀ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY u₀) p = 0 at h0
  change partialXX u₁ p + partialYY u₁ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY u₁) p = 0 at h1
  change partialXX u₂ p + partialYY u₂ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY u₂) p = 0 at h2
  change partialXX u₃ p + partialYY u₃ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY u₃) p = 0 at h3
  let u₀₁ : ℝ × ℝ → ℝ := fun q ↦ 1 * u₀ q + 1 * u₁ q
  let u₂₃ : ℝ × ℝ → ℝ := fun q ↦ 1 * u₂ q + 1 * u₃ q
  have hu_eq : (fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) =
      fun q ↦ (1 / 4 : ℝ) * u₀₁ q + (1 / 4 : ℝ) * u₂₃ q := by
    funext q; dsimp only [u₀₁, u₂₃]; ring
  have hu₀₁ : ContDiffOn ℝ 4 u₀₁ U := (contDiffOn_const.mul hu₀).add (contDiffOn_const.mul hu₁)
  have hu₂₃ : ContDiffOn ℝ 4 u₂₃ U := (contDiffOn_const.mul hu₂).add (contDiffOn_const.mul hu₃)
  have hlin := extOp_linear_on hU c lam (1 / 4) (1 / 4) hu₀₁ hu₂₃ hp
  have hlin01 := extOp_linear_on hU c lam 1 1 hu₀ hu₁ hp
  have hlin23 := extOp_linear_on hU c lam 1 1 hu₂ hu₃ hp
  change partialXX (fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p +
      partialYY (fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p =
    (c ^ 2 / lam ^ 2) * partialXX (partialYY fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p
  have hcomb : (partialXX (fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p +
      partialYY (fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY fun q ↦ (u₀ q + u₁ q + u₂ q + u₃ q) / 4) p = 0 := by
    rw [hu_eq, hlin, hlin01, hlin23, h0, h1, h2, h3]; ring
  linarith

/-- Component-wise finite-velocity planar extended Poisson equation (`\label{hpoispde}`, L686):
on any open domain `U : Set (ℝ × ℝ)`, each component `h_j` (`j = 0, 1, 2, 3`) of a `ContDiffOn ℝ 4`
solution to (`\label{bivhjdsys}`) satisfies `(∂_x² h_j + ∂_y² h_j) - (c² / λ²) * ∂_x² ∂_y² h_j =
-2 λ / c²` at every `p ∈ U`. -/
theorem planar_extended_poisson_components_of_system {c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {h₀ h₁ h₂ h₃ : ℝ × ℝ → ℝ}
    (hh₀ : ContDiffOn ℝ 4 h₀ U) (hh₁ : ContDiffOn ℝ 4 h₁ U)
    (hh₂ : ContDiffOn ℝ 4 h₂ U) (hh₃ : ContDiffOn ℝ 4 h₃ U)
    (heq₀ : ∀ p ∈ U,
      deriv (fun x ↦ h₀ (x, p.2)) p.1 = -(lam / (2 * c)) * (h₁ p + h₃ p - 2 * h₀ p) - 1 / c)
    (heq₁ : ∀ p ∈ U,
      deriv (fun y ↦ h₁ (p.1, y)) p.2 = -(lam / (2 * c)) * (h₀ p + h₂ p - 2 * h₁ p) - 1 / c)
    (heq₂ : ∀ p ∈ U,
      deriv (fun x ↦ h₂ (x, p.2)) p.1 = (lam / (2 * c)) * (h₁ p + h₃ p - 2 * h₂ p) + 1 / c)
    (heq₃ : ∀ p ∈ U,
      deriv (fun y ↦ h₃ (p.1, y)) p.2 = (lam / (2 * c)) * (h₀ p + h₂ p - 2 * h₃ p) + 1 / c)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let pois := fun (h : ℝ × ℝ → ℝ) ↦
      (deriv (fun x ↦ deriv (fun x' ↦ h (x', p.2)) x) p.1 +
          deriv (fun y ↦ deriv (fun y' ↦ h (p.1, y')) y) p.2) -
        (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
          deriv (fun y ↦ deriv (fun y' ↦ h (x', y')) y) p.2) x) p.1
    pois h₀ = -2 * lam / c ^ 2 ∧ pois h₁ = -2 * lam / c ^ 2 ∧
      pois h₂ = -2 * lam / c ^ 2 ∧ pois h₃ = -2 * lam / c ^ 2 := by
  have hpde := planar_extended_pde_components_of_system (γ := 1 / c) hc hlam hU hh₀ hh₁ hh₂ hh₃
    heq₀ heq₁ heq₂ heq₃ hp
  rcases hpde with ⟨h0, h1, h2, h3⟩
  have hrhs : -2 * lam / c * (1 / c) = -2 * lam / c ^ 2 := by field_simp [hc]
  exact ⟨h0.trans hrhs, h1.trans hrhs, h2.trans hrhs, h3.trans hrhs⟩

/-- Finite-velocity planar extended Poisson equation (`\label{hpoispde}`): on any open domain
`U : Set (ℝ × ℝ)`, for `ContDiffOn ℝ 4` functions `h₀, h₁, h₂, h₃` solving (`\label{bivhjdsys}`) on
`U`, the unconditional average `h = (h₀ + h₁ + h₂ + h₃) / 4` satisfies
`(∂_x² h + ∂_y² h) - (c² / lam²) * ∂_x² ∂_y² h = -2 * lam / c²` at every `p ∈ U`. -/
theorem planar_extended_poisson_of_system {c lam : ℝ} (hc : c ≠ 0) (hlam : lam ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {h₀ h₁ h₂ h₃ : ℝ × ℝ → ℝ}
    (hh₀ : ContDiffOn ℝ 4 h₀ U) (hh₁ : ContDiffOn ℝ 4 h₁ U)
    (hh₂ : ContDiffOn ℝ 4 h₂ U) (hh₃ : ContDiffOn ℝ 4 h₃ U)
    (heq₀ : ∀ p ∈ U,
      deriv (fun x ↦ h₀ (x, p.2)) p.1 = -(lam / (2 * c)) * (h₁ p + h₃ p - 2 * h₀ p) - 1 / c)
    (heq₁ : ∀ p ∈ U,
      deriv (fun y ↦ h₁ (p.1, y)) p.2 = -(lam / (2 * c)) * (h₀ p + h₂ p - 2 * h₁ p) - 1 / c)
    (heq₂ : ∀ p ∈ U,
      deriv (fun x ↦ h₂ (x, p.2)) p.1 = (lam / (2 * c)) * (h₁ p + h₃ p - 2 * h₂ p) + 1 / c)
    (heq₃ : ∀ p ∈ U,
      deriv (fun y ↦ h₃ (p.1, y)) p.2 = (lam / (2 * c)) * (h₀ p + h₂ p - 2 * h₃ p) + 1 / c)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    let h : ℝ × ℝ → ℝ := fun q ↦ (h₀ q + h₁ q + h₂ q + h₃ q) / 4
    (deriv (fun x ↦ deriv (fun x' ↦ h (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ h (p.1, y')) y) p.2) -
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ h (x', y')) y) p.2) x) p.1 = -2 * lam / c ^ 2 := by
  have hpde := planar_extended_poisson_components_of_system hc hlam hU hh₀ hh₁ hh₂ hh₃
    heq₀ heq₁ heq₂ heq₃ hp
  rcases hpde with ⟨h0, h1, h2, h3⟩
  change partialXX h₀ p + partialYY h₀ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY h₀) p =
    -2 * lam / c ^ 2 at h0
  change partialXX h₁ p + partialYY h₁ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY h₁) p =
    -2 * lam / c ^ 2 at h1
  change partialXX h₂ p + partialYY h₂ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY h₂) p =
    -2 * lam / c ^ 2 at h2
  change partialXX h₃ p + partialYY h₃ p - (c ^ 2 / lam ^ 2) * partialXX (partialYY h₃) p =
    -2 * lam / c ^ 2 at h3
  let h₀₁ : ℝ × ℝ → ℝ := fun q ↦ 1 * h₀ q + 1 * h₁ q
  let h₂₃ : ℝ × ℝ → ℝ := fun q ↦ 1 * h₂ q + 1 * h₃ q
  have hh_eq : (fun q ↦ (h₀ q + h₁ q + h₂ q + h₃ q) / 4) =
      fun q ↦ (1 / 4 : ℝ) * h₀₁ q + (1 / 4 : ℝ) * h₂₃ q := by
    funext q; dsimp only [h₀₁, h₂₃]; ring
  have hh₀₁ : ContDiffOn ℝ 4 h₀₁ U := (contDiffOn_const.mul hh₀).add (contDiffOn_const.mul hh₁)
  have hh₂₃ : ContDiffOn ℝ 4 h₂₃ U := (contDiffOn_const.mul hh₂).add (contDiffOn_const.mul hh₃)
  have hlin := extOp_linear_on hU c lam (1 / 4) (1 / 4) hh₀₁ hh₂₃ hp
  have hlin01 := extOp_linear_on hU c lam 1 1 hh₀ hh₁ hp
  have hlin23 := extOp_linear_on hU c lam 1 1 hh₂ hh₃ hp
  change (partialXX (fun q ↦ (h₀ q + h₁ q + h₂ q + h₃ q) / 4) p +
      partialYY (fun q ↦ (h₀ q + h₁ q + h₂ q + h₃ q) / 4) p) -
      (c ^ 2 / lam ^ 2) * partialXX (partialYY fun q ↦ (h₀ q + h₁ q + h₂ q + h₃ q) / 4) p = _
  rw [hh_eq, hlin, hlin01, hlin23, h0, h1, h2, h3]
  ring

/-- Hydrodynamic limit (`c, λ → +∞`, `λ / c² → 1`, `L169`, `L686–691`) of the fourth-order
coefficient in the extended planar Laplace and Poisson PDEs: `c² / λ² → 0`. -/
theorem tendsto_extended_pde_coeff_hydrodynamic {ι : Type*} {l : Filter ι} {c lam : ι → ℝ}
    (hc : Tendsto c l atTop) (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1)) :
    Tendsto (fun i ↦ (c i) ^ 2 / (lam i) ^ 2) l (𝓝 0) := by
  have hprod : Tendsto (fun i ↦ (lam i / (c i) ^ 2) * c i) l atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hscale hc
  have hc_div : Tendsto (fun i ↦ c i / lam i) l (𝓝 0) := by
    have hev : (fun i ↦ c i / lam i) =ᶠ[l] fun i ↦ ((lam i / (c i) ^ 2) * c i)⁻¹ := by
      filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ))] with i hci
      field_simp [hci.ne']
    rw [tendsto_congr' hev]
    exact tendsto_inv_atTop_zero.comp hprod
  have hev_sq : (fun i ↦ (c i) ^ 2 / (lam i) ^ 2) = fun i ↦ (c i / lam i) ^ 2 := by
    funext i; ring
  rw [hev_sq]
  simpa using hc_div.pow 2

/-- Hydrodynamic limit (`λ / c² → 1`, `L142`, `L686–691`) of the inhomogeneous right-hand side in
the 1D and planar finite-velocity Poisson equations: `-2 * λ / c² → -2`. -/
theorem tendsto_poisson_rhs_hydrodynamic {ι : Type*} {l : Filter ι} {c lam : ι → ℝ}
    (hscale : Tendsto (fun i ↦ lam i / (c i) ^ 2) l (𝓝 1)) :
    Tendsto (fun i ↦ -2 * lam i / (c i) ^ 2) l (𝓝 (-2)) := by
  have hev : (fun i ↦ -2 * lam i / (c i) ^ 2) = fun i ↦ -2 * (lam i / (c i) ^ 2) := by
    funext i; ring
  rw [hev]
  simpa using hscale.const_mul (-2 : ℝ)

end PlanarExtendedPDEs

/-! ### 2. Instantiation on the Open Horizontal Strip `ℝ × (0, L)` -/

section HorizontalStripInstantiation

/-- Interior of the horizontal strip `horizontalStrip L`: `ℝ × (0, L)` (`L445`, `L465`). -/
def openHorizontalStrip (L : ℝ) : Set (ℝ × ℝ) :=
  Set.univ ×ˢ Set.Ioo 0 L

theorem isOpen_openHorizontalStrip (L : ℝ) : IsOpen (openHorizontalStrip L) :=
  isOpen_univ.prod isOpen_Ioo

private lemma planarStripLowerProb_contDiffOn {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j : Fin 4) :
    ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ planarStripLowerProb L c lam j p.1 p.2)
      (openHorizontalStrip L) := by
  fin_cases j
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ (c + lam * (L - p.2)) / (lam * L + 2 * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ (c + lam * (L - p.2)) / (lam * L + 2 * c)) :=
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_snd))).div_const _
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripLowerProb_zero hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ lam * (L - p.2) / (lam * L + 2 * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ lam * (L - p.2) / (lam * L + 2 * c)) :=
        (contDiff_const.mul (contDiff_const.sub contDiff_snd)).div_const _
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripLowerProb_one hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ (c + lam * (L - p.2)) / (lam * L + 2 * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ (c + lam * (L - p.2)) / (lam * L + 2 * c)) :=
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_snd))).div_const _
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripLowerProb_two hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ (2 * c + lam * (L - p.2)) / (lam * L + 2 * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4
          (fun p : ℝ × ℝ ↦ (2 * c + lam * (L - p.2)) / (lam * L + 2 * c)) :=
        (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_snd))).div_const _
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripLowerProb_three hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)

/-- First-order PDE system (`\label{bivpdsys}`) satisfied by the strip lower-boundary exit
probabilities `p_j` (`j = 0, 1, 2, 3`) on `openHorizontalStrip L`. -/
theorem planarStripLowerProb_firstOrder_system {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    deriv (fun x ↦ planarStripLowerProb L c lam 0 x p.2) p.1 =
      -(lam / (2 * c)) * (planarStripLowerProb L c lam 1 p.1 p.2 +
        planarStripLowerProb L c lam 3 p.1 p.2 - 2 * planarStripLowerProb L c lam 0 p.1 p.2) ∧
    deriv (fun y ↦ planarStripLowerProb L c lam 1 p.1 y) p.2 =
      -(lam / (2 * c)) * (planarStripLowerProb L c lam 0 p.1 p.2 +
        planarStripLowerProb L c lam 2 p.1 p.2 - 2 * planarStripLowerProb L c lam 1 p.1 p.2) ∧
    deriv (fun x ↦ planarStripLowerProb L c lam 2 x p.2) p.1 =
      (lam / (2 * c)) * (planarStripLowerProb L c lam 1 p.1 p.2 +
        planarStripLowerProb L c lam 3 p.1 p.2 - 2 * planarStripLowerProb L c lam 2 p.1 p.2) ∧
    deriv (fun y ↦ planarStripLowerProb L c lam 3 p.1 y) p.2 =
      (lam / (2 * c)) * (planarStripLowerProb L c lam 0 p.1 p.2 +
        planarStripLowerProb L c lam 2 p.1 p.2 - 2 * planarStripLowerProb L c lam 3 p.1 p.2) := by
  have hy_icc : p.2 ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hp.2
  have h0_eq : planarStripLowerProb L c lam 0 p.1 p.2 =
      (planarStripLowerProb L c lam 1 p.1 p.2 + planarStripLowerProb L c lam 3 p.1 p.2) / 2 :=
    planarStripLowerProb_zero_eq hL hc hlam p.1 hy_icc
  have h2_eq : planarStripLowerProb L c lam 2 p.1 p.2 =
      (planarStripLowerProb L c lam 1 p.1 p.2 + planarStripLowerProb L c lam 3 p.1 p.2) / 2 :=
    planarStripLowerProb_two_eq hL hc hlam p.1 hy_icc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc0 : (fun x ↦ planarStripLowerProb L c lam 0 x p.2) =
        fun _ ↦ planarStripLowerProb L c lam 0 0 p.2 :=
      funext fun x ↦ planarStripLowerProb_independent_x L c lam 0 x 0 p.2
    rw [hc0, deriv_const, h0_eq]; ring
  · rw [(hasDerivAt_planarStripLowerProb_one hL hc hlam p.1 hp.2).deriv, h0_eq, h2_eq]; ring
  · have hc2 : (fun x ↦ planarStripLowerProb L c lam 2 x p.2) =
        fun _ ↦ planarStripLowerProb L c lam 2 0 p.2 :=
      funext fun x ↦ planarStripLowerProb_independent_x L c lam 2 x 0 p.2
    rw [hc2, deriv_const, h2_eq]; ring
  · rw [(hasDerivAt_planarStripLowerProb_three hL hc hlam p.1 hp.2).deriv, h0_eq, h2_eq]; ring

/-- Component-wise extended planar Laplace PDE (`\label{bivpdsys}`, `\label{extendedlaplacian}`)
instantiated on the strip lower-boundary exit probabilities `p_j` (`j = 0, 1, 2, 3`) on
`openHorizontalStrip L`. -/
theorem planarStripLowerProb_extended_laplace_components {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    let u₀ : ℝ × ℝ → ℝ := fun q ↦ planarStripLowerProb L c lam 0 q.1 q.2
    let u₁ : ℝ × ℝ → ℝ := fun q ↦ planarStripLowerProb L c lam 1 q.1 q.2
    let u₂ : ℝ × ℝ → ℝ := fun q ↦ planarStripLowerProb L c lam 2 q.1 q.2
    let u₃ : ℝ × ℝ → ℝ := fun q ↦ planarStripLowerProb L c lam 3 q.1 q.2
    let lap := fun (u : ℝ × ℝ → ℝ) ↦
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2
    let mixed := fun (u : ℝ × ℝ → ℝ) ↦
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ u (x', y')) y) p.2) x) p.1
    lap u₀ = mixed u₀ ∧ lap u₁ = mixed u₁ ∧ lap u₂ = mixed u₂ ∧ lap u₃ = mixed u₃ :=
  planar_extended_laplace_components_of_system hc.ne' hlam.ne' (isOpen_openHorizontalStrip L)
    (planarStripLowerProb_contDiffOn hL hc hlam 0) (planarStripLowerProb_contDiffOn hL hc hlam 1)
    (planarStripLowerProb_contDiffOn hL hc hlam 2) (planarStripLowerProb_contDiffOn hL hc hlam 3)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.2.1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.2.2) hp

/-- Extended planar Laplace PDE (`\label{extendedlaplacian}`) instantiated on the unconditional
strip lower-boundary exit probability `planarStripLowerProbUncond` on `openHorizontalStrip L`. -/
theorem planarStripLowerProbUncond_extended_laplace {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    let u : ℝ × ℝ → ℝ := fun q ↦ planarStripLowerProbUncond L c lam q.1 q.2
    deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 =
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ u (x', y')) y) p.2) x) p.1 := by
  have hu_eq : (fun q : ℝ × ℝ ↦ planarStripLowerProbUncond L c lam q.1 q.2) =
      fun q ↦ (planarStripLowerProb L c lam 0 q.1 q.2 + planarStripLowerProb L c lam 1 q.1 q.2 +
        planarStripLowerProb L c lam 2 q.1 q.2 + planarStripLowerProb L c lam 3 q.1 q.2) / 4 := by
    funext q; exact planarStripLowerProbUncond_apply L c lam q.1 q.2
  rw [hu_eq]
  exact planar_extended_laplace_of_system hc.ne' hlam.ne' (isOpen_openHorizontalStrip L)
    (planarStripLowerProb_contDiffOn hL hc hlam 0) (planarStripLowerProb_contDiffOn hL hc hlam 1)
    (planarStripLowerProb_contDiffOn hL hc hlam 2) (planarStripLowerProb_contDiffOn hL hc hlam 3)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.2.1)
    (fun _ hq ↦ (planarStripLowerProb_firstOrder_system hL hc hlam hq).2.2.2) hp

private lemma planarStripMeanExitTime_contDiffOn {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j : Fin 4) :
    ContDiffOn ℝ 4 (fun p : ℝ × ℝ ↦ planarStripMeanExitTime L c lam j p.1 p.2)
      (openHorizontalStrip L) := by
  fin_cases j
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + (lam * L + c) / (lam * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4
          (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + (lam * L + c) / (lam * c)) :=
        (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).div_const
          _).add contDiff_const
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripMeanExitTime_zero hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + 2 * (L - p.2) / c)
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4
          (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + 2 * (L - p.2) / c) :=
        (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).div_const
          _).add ((contDiff_const.mul (contDiff_const.sub contDiff_snd)).div_const _)
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripMeanExitTime_one hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + (lam * L + c) / (lam * c))
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4
          (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + (lam * L + c) / (lam * c)) :=
        (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).div_const
          _).add contDiff_const
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripMeanExitTime_two hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)
  · have hsm : ContDiffOn ℝ 4
        (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + 2 * p.2 / c)
        (openHorizontalStrip L) := by
      have hc4 : ContDiff ℝ 4
          (fun p : ℝ × ℝ ↦ lam * p.2 * (L - p.2) / c ^ 2 + 2 * p.2 / c) :=
        (((contDiff_const.mul contDiff_snd).mul (contDiff_const.sub contDiff_snd)).div_const
          _).add ((contDiff_const.mul contDiff_snd).div_const _)
      exact hc4.contDiffOn
    exact hsm.congr fun p hp ↦
      planarStripMeanExitTime_three hL hc hlam p.1 (Set.Ioo_subset_Icc_self hp.2)

/-- First-order inhomogeneous PDE system (`\label{bivhjdsys}`) satisfied by the conditional mean
strip exit times `h_j` (`j = 0, 1, 2, 3`) on `openHorizontalStrip L`. -/
theorem planarStripMeanExitTime_firstOrder_system {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    deriv (fun x ↦ planarStripMeanExitTime L c lam 0 x p.2) p.1 =
      -(lam / (2 * c)) * (planarStripMeanExitTime L c lam 1 p.1 p.2 +
        planarStripMeanExitTime L c lam 3 p.1 p.2 -
        2 * planarStripMeanExitTime L c lam 0 p.1 p.2) - 1 / c ∧
    deriv (fun y ↦ planarStripMeanExitTime L c lam 1 p.1 y) p.2 =
      -(lam / (2 * c)) * (planarStripMeanExitTime L c lam 0 p.1 p.2 +
        planarStripMeanExitTime L c lam 2 p.1 p.2 -
        2 * planarStripMeanExitTime L c lam 1 p.1 p.2) - 1 / c ∧
    deriv (fun x ↦ planarStripMeanExitTime L c lam 2 x p.2) p.1 =
      (lam / (2 * c)) * (planarStripMeanExitTime L c lam 1 p.1 p.2 +
        planarStripMeanExitTime L c lam 3 p.1 p.2 -
        2 * planarStripMeanExitTime L c lam 2 p.1 p.2) + 1 / c ∧
    deriv (fun y ↦ planarStripMeanExitTime L c lam 3 p.1 y) p.2 =
      (lam / (2 * c)) * (planarStripMeanExitTime L c lam 0 p.1 p.2 +
        planarStripMeanExitTime L c lam 2 p.1 p.2 -
        2 * planarStripMeanExitTime L c lam 3 p.1 p.2) + 1 / c := by
  have hy_icc : p.2 ∈ Set.Icc 0 L := Set.Ioo_subset_Icc_self hp.2
  have h0_eq : planarStripMeanExitTime L c lam 0 p.1 p.2 =
      (planarStripMeanExitTime L c lam 1 p.1 p.2 + planarStripMeanExitTime L c lam 3 p.1 p.2) / 2 +
        1 / lam :=
    planarStripMeanExitTime_zero_eq hL hc hlam p.1 hy_icc
  have h2_eq : planarStripMeanExitTime L c lam 2 p.1 p.2 =
      (planarStripMeanExitTime L c lam 1 p.1 p.2 + planarStripMeanExitTime L c lam 3 p.1 p.2) / 2 +
        1 / lam :=
    planarStripMeanExitTime_two_eq hL hc hlam p.1 hy_icc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc0 : (fun x ↦ planarStripMeanExitTime L c lam 0 x p.2) =
        fun _ ↦ planarStripMeanExitTime L c lam 0 0 p.2 :=
      funext fun x ↦ planarStripMeanExitTime_independent_x L c lam 0 x 0 p.2
    rw [hc0, deriv_const, h0_eq]; field_simp [hc.ne', hlam.ne']; ring
  · rw [(hasDerivAt_planarStripMeanExitTime_one hL hc hlam p.1 hp.2).deriv, h0_eq, h2_eq]
    field_simp [hc.ne', hlam.ne']; ring
  · have hc2 : (fun x ↦ planarStripMeanExitTime L c lam 2 x p.2) =
        fun _ ↦ planarStripMeanExitTime L c lam 2 0 p.2 :=
      funext fun x ↦ planarStripMeanExitTime_independent_x L c lam 2 x 0 p.2
    rw [hc2, deriv_const, h2_eq]; field_simp [hc.ne', hlam.ne']; ring
  · rw [(hasDerivAt_planarStripMeanExitTime_three hL hc hlam p.1 hp.2).deriv, h0_eq, h2_eq]
    field_simp [hc.ne', hlam.ne']; ring

/-- Component-wise extended planar Poisson PDE (`\label{bivhjdsys}`, `\label{hpoispde}`)
instantiated on the conditional mean strip exit times `h_j` (`j = 0, 1, 2, 3`) on
`openHorizontalStrip L`. -/
theorem planarStripMeanExitTime_extended_poisson_components {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    let h₀ : ℝ × ℝ → ℝ := fun q ↦ planarStripMeanExitTime L c lam 0 q.1 q.2
    let h₁ : ℝ × ℝ → ℝ := fun q ↦ planarStripMeanExitTime L c lam 1 q.1 q.2
    let h₂ : ℝ × ℝ → ℝ := fun q ↦ planarStripMeanExitTime L c lam 2 q.1 q.2
    let h₃ : ℝ × ℝ → ℝ := fun q ↦ planarStripMeanExitTime L c lam 3 q.1 q.2
    let pois := fun (h : ℝ × ℝ → ℝ) ↦
      (deriv (fun x ↦ deriv (fun x' ↦ h (x', p.2)) x) p.1 +
          deriv (fun y ↦ deriv (fun y' ↦ h (p.1, y')) y) p.2) -
        (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
          deriv (fun y ↦ deriv (fun y' ↦ h (x', y')) y) p.2) x) p.1
    pois h₀ = -2 * lam / c ^ 2 ∧ pois h₁ = -2 * lam / c ^ 2 ∧
      pois h₂ = -2 * lam / c ^ 2 ∧ pois h₃ = -2 * lam / c ^ 2 :=
  planar_extended_poisson_components_of_system hc.ne' hlam.ne' (isOpen_openHorizontalStrip L)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 0)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 1)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 2)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 3)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.2.1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.2.2) hp

/-- Extended planar Poisson PDE (`\label{hpoispde}`) instantiated on the unconditional mean strip
exit time `planarStripMeanExitTimeUncond` on `openHorizontalStrip L`. -/
theorem planarStripMeanExitTimeUncond_extended_poisson {L c lam : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hlam : 0 < lam) {p : ℝ × ℝ} (hp : p ∈ openHorizontalStrip L) :
    let h : ℝ × ℝ → ℝ := fun q ↦ planarStripMeanExitTimeUncond L c lam q.1 q.2
    (deriv (fun x ↦ deriv (fun x' ↦ h (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ h (p.1, y')) y) p.2) -
      (c ^ 2 / lam ^ 2) * deriv (fun x ↦ deriv (fun x' ↦
        deriv (fun y ↦ deriv (fun y' ↦ h (x', y')) y) p.2) x) p.1 = -2 * lam / c ^ 2 := by
  have hh_eq : (fun q : ℝ × ℝ ↦ planarStripMeanExitTimeUncond L c lam q.1 q.2) =
      fun q ↦ (planarStripMeanExitTime L c lam 0 q.1 q.2 +
        planarStripMeanExitTime L c lam 1 q.1 q.2 +
        planarStripMeanExitTime L c lam 2 q.1 q.2 +
        planarStripMeanExitTime L c lam 3 q.1 q.2) / 4 := by
    funext q; exact planarStripMeanExitTimeUncond_apply L c lam q.1 q.2
  rw [hh_eq]
  exact planar_extended_poisson_of_system hc.ne' hlam.ne' (isOpen_openHorizontalStrip L)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 0)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 1)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 2)
    (planarStripMeanExitTime_contDiffOn hL hc hlam 3)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.2.1)
    (fun _ hq ↦ (planarStripMeanExitTime_firstOrder_system hL hc hlam hq).2.2.2) hp

end HorizontalStripInstantiation

end Papers.arxiv_2605_05430

end
