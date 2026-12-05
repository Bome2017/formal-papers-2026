module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2604_10002.GlobalInversion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Papers.arxiv_2604_10002.PropertyAScales

/-!
# Global Non-$C^1$ Hilbert Witness and Global Inversion Counterexamples

This module formalizes under standard Lean axioms an infinite-dimensional global non-$C^1$
global diffeomorphism witness on $\ell^2(\mathbb{N}, \mathbb{R})$ together with the three sharp
counterexamples to Corollary 1 and Corollary 2 in `arXiv:2604.10002v1`.

## Main declarations

- **Corollary 1 counterexamples**: `exists_counterexample_corol_main_1_disconnected`,
  `exists_counterexample_corol_main_1_compact_nonopen`.
- **Global non-$C^1$ Hilbert witness**: `globalOscScalar`, `globalOscScalar_def`,
  `globalOscScalar_zero`, `globalOscScalar_of_ne_zero`, `globalNonC1Map`, `globalNonC1Map_def`,
  `globalNonC1Map_apply`, `isGlobalDiffeomorph_globalNonC1Map`.
- **Forward operator-norm Hadamard–Lévy counterexample**:
  `exists_counterexample_hadamardLevy_operator_norm`.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Corollary 1 (`\label{corol:main-1}`, lines 651–660) and Proof of Corollary 1 (lines 887–894):
  `exists_counterexample_corol_main_1_disconnected`,
  `exists_counterexample_corol_main_1_compact_nonopen`.
- Corollary 2 (`\label{corol:main-2}`, lines 661–667) and Proof of Corollary 2 (lines 895–897):
  `isGlobalDiffeomorph_globalNonC1Map`, `exists_counterexample_hadamardLevy_operator_norm`.

## Statement adjustments

1. **Corollary 1(1b) connectedness hypothesis (`\label{corol:main-1}`, lines 659, 891)**:
   Upgrading a covering map onto a simply connected target $f(U)$ to a global diffeomorphism
   requires $U$ to be connected (and nonempty). On $E = F = \mathbb{R}$,
   $U = (0, 1) \cup (2, 3)$ and $f(x) = x$ on $(0, 1)$, $f(x) = x - 2$ on $(2, 3)$ satisfy all four
   hypotheses of Theorem 1 on $U$, $f(U) = (0, 1)$ is simply connected, and $f : U \to f(U)$ is a
   proper $2$-sheeted covering map, yet $f(1 / 2) = f(5 / 2)$ so $f$ is not injective on $U$
   (`exists_counterexample_corol_main_1_disconnected`).
2. **Corollary 1(2) compact-domain claim (`\label{corol:main-1}`, lines 656–658, 892–894)**:
   For non-open compact $K = [0, 1] \cup [2, 3] \subset \mathbb{R}$, $g(x) = x$ on $x < 3 / 2$ and
   $g(x) = x - 3 / 2$ on $x \ge 3 / 2$ is a local diffeomorphism on an open neighborhood of $K$ with
   simply connected image $g(K) = [0, 3 / 2]$, yet $g|_K : K \to g(K)$ is neither injective nor a
   covering map (`exists_counterexample_corol_main_1_compact_nonopen`).
3. **Corollary 2 forward-derivative norm (`\label{corol:main-2}`, lines 661–667 & 895–897)**:
   the literal Plastock condition $\int_0^\infty \inf_{\|f(x)\| \le s} \|f'_x\|\,\mathrm{d}s =
   \infty$ using the forward norm $\|f'_x\|$ on sublevel sets $\{x \mid \|f(x)\| \le s\}$ does not
   imply surjectivity or global invertibility. On $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
   $f(x_1, x_2) = (x_1, e^{x_2} - 1)$ satisfies $\|f'_x\| \ge 1$ everywhere (so the integral
   diverges), $f$ is $C^\infty$ with everywhere invertible derivative, and satisfies all four
   cases of Theorem 1, yet $(0, -2) \notin \mathrm{range}(f)$
   (`exists_counterexample_hadamardLevy_operator_norm`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2604_10002

section CorolMain1Counterexamples

private lemma isWeakWeakContinuousOn_real {S : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f S) :
    IsWeakWeakContinuousOn S f := by
  rw [isWeakWeakContinuousOn_iff]
  have hsymm_cont : Continuous ((toWeakSpace ℝ ℝ).symm : WeakSpace ℝ ℝ → ℝ) :=
    WeakBilin.eval_continuous (topDualPairing ℝ ℝ).flip (ContinuousLinearMap.id ℝ ℝ)
  have hmaps : MapsTo (toWeakSpace ℝ ℝ).symm (toWeakSpace ℝ ℝ '' S) S := by
    rintro _ ⟨x, hxS, rfl⟩; simpa using hxS
  exact (toWeakSpaceCLM ℝ ℝ).continuous.comp_continuousOn (hf.comp hsymm_cont.continuousOn hmaps)

/-- Counterexample on $\mathbb{R}$ showing that connectedness of $U$ is essential when upgrading a
proper local diffeomorphism onto a simply connected image $f(U)$ to a global diffeomorphism: on
$U = (0, 1) \cup (2, 3)$, $f(x) = x$ for $x < 3 / 2$ and $f(x) = x - 2$ for $x \ge 3 / 2$ satisfies
all four hypotheses of the generalized inverse mapping theorem on $U$, $f(U) = (0, 1)$ is simply
connected, and $U \to f(U)$ is a proper covering map, yet $f$ is not injective on $U$. -/
theorem exists_counterexample_corol_main_1_disconnected :
    let U : Set ℝ := Ioo (0 : ℝ) 1 ∪ Ioo 2 3
    let f : ℝ → ℝ := fun x ↦ if x < 3 / 2 then x else x - 2
    IsOpen U ∧
      (∀ x ∈ U, ∃ f' : ℝ ≃L[ℝ] ℝ, HasFDerivAt f (f' : ℝ →L[ℝ] ℝ) x) ∧
      HasStrongLinAOnAllScales U U f ∧
      (CompleteSpace ℝ ∧ HasStrongPropAOnAllScales U U f) ∧
      (IsLocallyWeaklyCompact ℝ ∧ IsWeakWeakContinuousOn U f ∧
        HasWeaklyContPropAOnAllScales U U f) ∧
      (IsLocallyWeaklyCompact ℝ ∧ HasFixedPointProperty ℝ ∧ HasPropAOnAllScales U U f) ∧
      (StrictConvexSpace ℝ ℝ ∧ HasQNEPropAOnAllScales U U f) ∧
      f '' U = Ioo 0 1 ∧
      SimplyConnectedSpace (f '' U) ∧
      IsProperMap ((mapsTo_image f U).restrict f U (f '' U)) ∧
      IsCoveringMap ((mapsTo_image f U).restrict f U (f '' U)) ∧
      ¬ InjOn f U := by
  let U : Set ℝ := Ioo (0 : ℝ) 1 ∪ Ioo 2 3
  let f : ℝ → ℝ := fun x ↦ if x < 3 / 2 then x else x - 2
  have hU : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hf_cd : ContDiffOn ℝ 1 f U := by
    refine contDiffOn_of_locally_contDiffOn fun x hxU ↦ ?_
    rcases hxU with hx1 | hx2
    · refine ⟨Iio (3 / 2 : ℝ), isOpen_Iio, show x < 3 / 2 by linarith [hx1.2], ?_⟩
      exact contDiffOn_id.congr fun z hz ↦ ite_eq_left (show z < 3 / 2 from hz.2)
    · refine ⟨Ioi (3 / 2 : ℝ), isOpen_Ioi, show (3 / 2 : ℝ) < x by linarith [hx2.1], ?_⟩
      exact (contDiffOn_id.sub contDiffOn_const).congr fun z hz ↦
        ite_eq_right (not_lt.mpr (show (3 / 2 : ℝ) ≤ z from hz.2.le))
  have hderiv : ∀ x ∈ U, ∃ f' : ℝ ≃L[ℝ] ℝ, HasFDerivAt f (f' : ℝ →L[ℝ] ℝ) x := by
    intro x hxU
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    rcases hxU with hx1 | hx2
    · refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds (by linarith [hx1.2] : x < 3 / 2)] with z hz
      exact ite_eq_left hz
    · refine ((hasFDerivAt_id x).sub_const (2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith [hx2.1] : (3 / 2 : ℝ) < x)] with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt hz))
  have hLin : HasStrongLinAOnAllScales U U f :=
    ContDiffOn.hasStrongLinAOnAllScales hU hf_cd fun x hx ↦
      let ⟨f', hf'⟩ := hderiv x hx
      ⟨f', hf'.fderiv.symm⟩
  have hStrong := hLin.hasStrongPropAOnAllScales
  have himg : f '' U = Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx1 | hx2, rfl⟩
      · dsimp [f]; rw [ite_eq_left (by linarith [hx1.2])]; exact hx1
      · dsimp [f]; rw [ite_eq_right (by linarith [hx2.1])]
        exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    · intro hy
      refine ⟨y, Or.inl hy, ?_⟩
      dsimp [f]; exact ite_eq_left (by linarith [hy.2])
  have hsc : SimplyConnectedSpace (f '' U) := by
    have hcontr : ContractibleSpace (f '' U) := by
      rw [himg]
      exact (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨1 / 2, by norm_num⟩
    infer_instance
  let p : U → f '' U := (mapsTo_image f U).restrict f U (f '' U)
  have hp_cont : Continuous p := hf_cd.continuousOn.mapsToRestrict (mapsTo_image f U)
  have hp : IsProperMap p := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hp_cont, fun K hK ↦ ?_⟩
    let K' : Set ℝ := Subtype.val '' K
    have hK'_cpt : IsCompact K' := hK.image continuous_subtype_val
    have hK'_sub : K' ⊆ Ioo 0 1 := by
      rintro _ ⟨y, _, rfl⟩; rw [← himg]; exact y.2
    let S : Set ℝ := K' ∪ (fun y : ℝ ↦ y + 2) '' K'
    have hS_cpt : IsCompact S := hK'_cpt.union (hK'_cpt.image (by fun_prop))
    have hSU : S ⊆ range (Subtype.val : U → ℝ) := by
      rw [Subtype.range_coe]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact Or.inl (hK'_sub hx)
      · have hyI := hK'_sub hy
        exact Or.inr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
    have hpre_eq : p ⁻¹' K = Subtype.val ⁻¹' S := by
      ext ⟨x, hxU⟩
      simp only [mem_preimage, mem_union, S, K', p]
      constructor
      · intro hpx
        rcases hxU with hx1 | hx2
        · left; refine ⟨⟨f x, ⟨x, Or.inl hx1, rfl⟩⟩, hpx, ?_⟩
          dsimp [f]; exact ite_eq_left (by linarith [hx1.2])
        · right; refine ⟨f x, ⟨⟨f x, ⟨x, Or.inr hx2, rfl⟩⟩, hpx, rfl⟩, ?_⟩
          dsimp [f]; rw [ite_eq_right (by linarith [hx2.1])]; ring
      · rintro (⟨⟨y, hyU⟩, hyK, rfl⟩ | ⟨_, ⟨⟨y, hyU⟩, hyK, rfl⟩, rfl⟩)
        · have hyI : y ∈ Ioo 0 1 := himg ▸ hyU
          have hfy : f y = y := by dsimp [f]; exact ite_eq_left (by linarith [hyI.2])
          convert hyK using 1; exact Subtype.ext hfy
        · have hyI : y ∈ Ioo 0 1 := himg ▸ hyU
          have hfy : f (y + 2) = y := by
            dsimp [f]; rw [ite_eq_right (by linarith [hyI.1])]; ring
          convert hyK using 1; exact Subtype.ext hfy
    rw [hpre_eq]
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hSU).mpr hS_cpt
  have hcov : IsCoveringMap p :=
    (isCoveringMap_and_finite_fibers_of_isLocalDiffeomorphOn_of_isProperMap
      (isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales hU hderiv hLin)
      (mapsTo_image f U) hp).1
  have hnot_inj : ¬ InjOn f U := by
    intro hinj
    have h1 : (1 / 2 : ℝ) ∈ U := Or.inl ⟨by norm_num, by norm_num⟩
    have h2 : (5 / 2 : ℝ) ∈ U := Or.inr ⟨by norm_num, by norm_num⟩
    have hfeq : f (1 / 2) = f (5 / 2) := by
      dsimp [f]
      rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      norm_num
    have heq := hinj h1 h2 hfeq
    norm_num at heq
  exact ⟨hU, hderiv, hLin, ⟨inferInstance, hStrong⟩,
    ⟨FiniteDimensional.isLocallyWeaklyCompact ℝ, isWeakWeakContinuousOn_real hf_cd.continuousOn,
      hLin.hasLinAOnAllScales.hasWeaklyContPropAOnAllScales⟩,
    ⟨FiniteDimensional.isLocallyWeaklyCompact ℝ, FiniteDimensional.hasFixedPointProperty ℝ,
      hStrong.hasPropAOnAllScales⟩,
    ⟨inferInstance, hStrong.hasQNEPropAOnAllScales⟩,
    himg, hsc, hp, hcov, hnot_inj⟩

/-- Non-open compact-domain counterexample on $\mathbb{R}$: on $K = [0, 1] \cup [2, 3]$,
$g(x) = x$ for $x < 3 / 2$ and $g(x) = x - 3 / 2$ for $x \ge 3 / 2$ admits an open neighborhood
$U_{\mathrm{ext}} \supseteq K$ on which `IsLocalDiffeomorphOn U_ext g` holds with unit derivative
everywhere, and $g(K) = [0, 3 / 2]$ is compact, convex, and simply connected, yet $K \to g(K)$ is
neither injective nor a covering map. -/
theorem exists_counterexample_corol_main_1_compact_nonopen :
    let K : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
    let g : ℝ → ℝ := fun x ↦ if x < 3 / 2 then x else x - 3 / 2
    IsCompact K ∧
      (∃ Uext : Set ℝ, K ⊆ Uext ∧ IsLocalDiffeomorphOn Uext g ∧
        ∀ x ∈ Uext, HasFDerivAt g (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) x) ∧
      g '' K = Icc 0 (3 / 2) ∧
      SimplyConnectedSpace (g '' K) ∧
      ¬ InjOn g K ∧
      ¬ IsCoveringMap ((mapsTo_image g K).restrict g K (g '' K)) := by
  let K : Set ℝ := Icc (0 : ℝ) 1 ∪ Icc 2 3
  let Uext : Set ℝ := Ioo (-1 / 2 : ℝ) (3 / 2) ∪ Ioo (3 / 2) (7 / 2)
  let g : ℝ → ℝ := fun x ↦ if x < 3 / 2 then x else x - 3 / 2
  have hK_cpt : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hKU : K ⊆ Uext := by
    rintro x (hx1 | hx2)
    · exact Or.inl ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    · exact Or.inr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have hUext : IsOpen Uext := isOpen_Ioo.union isOpen_Ioo
  have hg_cd : ContDiffOn ℝ 1 g Uext := by
    refine contDiffOn_of_locally_contDiffOn fun x hxU ↦ ?_
    rcases hxU with hx1 | hx2
    · exact ⟨Iio (3 / 2 : ℝ), isOpen_Iio, hx1.2,
        contDiffOn_id.congr fun z hz ↦ ite_eq_left (show z < 3 / 2 from hz.2)⟩
    · exact ⟨Ioi (3 / 2 : ℝ), isOpen_Ioi, hx2.1,
        (contDiffOn_id.sub contDiffOn_const).congr fun z hz ↦
          ite_eq_right (not_lt.mpr (show (3 / 2 : ℝ) ≤ z from hz.2.le))⟩
  have hderiv : ∀ x ∈ Uext, HasFDerivAt g (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) x := by
    intro x hxU
    rcases hxU with hx1 | hx2
    · refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hx1.2] with z hz
      exact ite_eq_left hz
    · refine ((hasFDerivAt_id x).sub_const (3 / 2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx2.1] with z hz
      exact ite_eq_right (not_lt.mpr (le_of_lt hz))
  have hLin : HasStrongLinAOnAllScales Uext Uext g :=
    ContDiffOn.hasStrongLinAOnAllScales hUext hg_cd fun x hx ↦
      ⟨ContinuousLinearEquiv.refl ℝ ℝ, (hderiv x hx).fderiv.symm⟩
  have hg_loc : IsLocalDiffeomorphOn Uext g :=
    isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales hUext
      (fun x hx ↦ ⟨ContinuousLinearEquiv.refl ℝ ℝ, hderiv x hx⟩) hLin
  have himg : g '' K = Icc (0 : ℝ) (3 / 2) := by
    ext y
    constructor
    · rintro ⟨x, hx1 | hx2, rfl⟩
      · dsimp [g]; rw [ite_eq_left (by linarith [hx1.2])]
        exact ⟨hx1.1, by linarith [hx1.2]⟩
      · dsimp [g]; rw [ite_eq_right (by linarith [hx2.1])]
        exact ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    · intro hy
      by_cases hy1 : y ≤ 1
      · refine ⟨y, Or.inl ⟨hy.1, hy1⟩, ?_⟩
        dsimp [g]; exact ite_eq_left (by linarith)
      · refine ⟨y + 3 / 2, Or.inr ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
        dsimp [g]; rw [ite_eq_right (by linarith)]; ring
  have hsc : SimplyConnectedSpace (g '' K) := by
    have hcontr : ContractibleSpace (g '' K) := by
      rw [himg]
      exact (convex_Icc (0 : ℝ) (3 / 2)).contractibleSpace ⟨0, by norm_num⟩
    infer_instance
  have hnot_inj : ¬ InjOn g K := by
    intro hinj
    have h1 : (3 / 4 : ℝ) ∈ K := Or.inl ⟨by norm_num, by norm_num⟩
    have h2 : (9 / 4 : ℝ) ∈ K := Or.inr ⟨by norm_num, by norm_num⟩
    have hgeq : g (3 / 4) = g (9 / 4) := by
      dsimp [g]
      rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num)]
      norm_num
    have heq := hinj h1 h2 hgeq
    norm_num at heq
  have hnot_cov : ¬ IsCoveringMap ((mapsTo_image g K).restrict g K (g '' K)) := by
    intro hcov
    let p := (mapsTo_image g K).restrict g K (g '' K)
    have hop : IsOpenMap p := hcov.isLocalHomeomorph.isOpenMap
    let W : Set K := Subtype.val ⁻¹' Iio (3 / 2 : ℝ)
    have hW_open : IsOpen W := isOpen_Iio.preimage continuous_subtype_val
    have hpW_open : IsOpen (p '' W) := hop W hW_open
    rw [isOpen_induced_iff] at hpW_open
    obtain ⟨O, hO_open, hO_eq⟩ := hpW_open
    have h1_mem_O : (1 : ℝ) ∈ O := by
      have h1K : (1 : ℝ) ∈ K := Or.inl ⟨by norm_num, le_rfl⟩
      have h1W : (⟨1, h1K⟩ : K) ∈ W := by change (1 : ℝ) < 3 / 2; norm_num
      have hg1 : g 1 = 1 := by dsimp [g]; exact ite_eq_left (by norm_num)
      have hp1_mem : p ⟨1, h1K⟩ ∈ p '' W := mem_image_of_mem p h1W
      rw [← hO_eq] at hp1_mem
      simpa [p, hg1] using hp1_mem
    obtain ⟨r, hr, hballO⟩ := Metric.isOpen_iff.mp hO_open 1 h1_mem_O
    let z : ℝ := 1 + min (r / 2) (1 / 4)
    have hz_gt_1 : 1 < z := by
      dsimp [z]
      linarith [lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)]
    have hz_mem_img : z ∈ g '' K := by
      rw [himg]
      refine ⟨by linarith, ?_⟩
      have hm : min (r / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
      dsimp [z]; linarith
    have hz_mem_O : z ∈ O := by
      apply hballO
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt_1)]
      have hm : min (r / 2) (1 / 4) ≤ r / 2 := min_le_left _ _
      dsimp [z]; linarith
    have hz_in_pW : (⟨z, hz_mem_img⟩ : g '' K) ∈ p '' W := by
      rw [← hO_eq]; exact hz_mem_O
    rcases hz_in_pW with ⟨⟨x, hxK⟩, hxW, hxz⟩
    have hx_lt : x < 3 / 2 := hxW
    have hgx : g x = x := by dsimp [g]; exact ite_eq_left hx_lt
    have hx_eq_z : x = z := by
      have hv := congrArg Subtype.val hxz
      simpa [p, hgx] using hv
    rcases hxK with hx1 | hx2
    · linarith [hx1.2]
    · linarith [hx2.1]
  exact ⟨hK_cpt, ⟨Uext, hKU, hg_loc, hderiv⟩, himg, hsc, hnot_inj, hnot_cov⟩

end CorolMain1Counterexamples

section L2Helper

private abbrev l2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2Basis (n : ℕ) : l2Seq := lp.single 2 n (1 : ℝ)

@[simp]
private lemma l2Basis_self (n : ℕ) : l2Basis n n = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 n 1

@[simp]
private lemma norm_l2Basis (n : ℕ) : ‖l2Basis n‖ = 1 := by
  rw [l2Basis, lp.norm_single (by positivity), norm_one]

end L2Helper

section GlobalWitnessesAndErratum5

/-- Globally $C^1$-bounded oscillatory scalar perturbation
$\psi_{\mathrm{glob}}(t) = \frac{1}{10} \frac{t^2}{1 + t^2} \sin(1 / t)$ for $t \ne 0$ and
$\psi_{\mathrm{glob}}(0) = 0$. It is everywhere differentiable on $\mathbb{R}$ with
$|\psi_{\mathrm{glob}}'(t)| \le \frac{3}{10}$ globally, yet fails $C^1$ regularity at $0$. -/
noncomputable def globalOscScalar (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 / 10 : ℝ) * (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t)

/-- Definitional equality for `globalOscScalar`. -/
theorem globalOscScalar_def (t : ℝ) :
    globalOscScalar t =
      if t = 0 then 0 else (1 / 10 : ℝ) * (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t) := by rfl

/-- Evaluation of `globalOscScalar` at $0$. -/
@[simp, grind =]
theorem globalOscScalar_zero : globalOscScalar 0 = 0 := by simp [globalOscScalar_def]

/-- Evaluation of `globalOscScalar` away from $0$. -/
theorem globalOscScalar_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    globalOscScalar t = (1 / 10 : ℝ) * (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t) := by
  rw [globalOscScalar_def, ite_eq_right ht]

private noncomputable def globalOscScalarDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0
  else (1 / 5 : ℝ) * (t / (1 + t ^ 2) ^ 2) * Real.sin (1 / t) -
    (1 / 10 : ℝ) * (1 / (1 + t ^ 2)) * Real.cos (1 / t)

private lemma hasDerivAt_globalOscScalar (t : ℝ) :
    HasDerivAt globalOscScalar (globalOscScalarDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have h10c : 0 < 10 * c := mul_pos (by norm_num) hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h10c] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    by_cases hh0 : h = 0
    · simp [hh0, globalOscScalarDeriv]
    · rw [zero_add, globalOscScalar_of_ne_zero hh0, globalOscScalar_zero, sub_zero]
      simp only [globalOscScalarDeriv, ↓reduceIte, smul_zero, sub_zero, Real.norm_eq_abs]
      have hden : 1 ≤ 1 + h ^ 2 := by nlinarith [sq_nonneg h]
      have hdiv : |h ^ 2 / (1 + h ^ 2)| ≤ h ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg h), abs_of_pos (by linarith)]
        exact div_le_self (sq_nonneg h) hden
      have habs :
          |(1 / 10 : ℝ) * (h ^ 2 / (1 + h ^ 2)) * Real.sin (1 / h)| ≤
            (1 / 10 : ℝ) * |h| * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10)]
        calc
          (1 / 10 : ℝ) * |h ^ 2 / (1 + h ^ 2)| * |Real.sin (1 / h)|
            ≤ (1 / 10 : ℝ) * h ^ 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = (1 / 10 : ℝ) * |h| * |h| := by rw [← sq_abs]; ring
      exact habs.trans (by nlinarith [abs_nonneg h])
  · have hden_pos : 0 < 1 + t ^ 2 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add hnum using 1; ring
    have hq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2))
        ((2 * t * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
      hnum.div hden hden_pos.ne'
    have hq' : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (s ^ 2 / (1 + s ^ 2)))
        ((1 / 5 : ℝ) * (t / (1 + t ^ 2) ^ 2)) t := by
      convert hq.const_mul (1 / 10 : ℝ) using 1; ring
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s))
        (Real.cos (1 / t) * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin (1 / t)).comp t hinv
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * (s ^ 2 / (1 + s ^ 2)) * Real.sin (1 / s))
        (globalOscScalarDeriv t) t := by
      convert hq'.mul hsin using 1
      dsimp [globalOscScalarDeriv]; rw [ite_eq_right ht]
      field_simp [ht, hden_pos.ne']; ring
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact globalOscScalar_of_ne_zero hs

private lemma abs_globalOscScalarDeriv_le (t : ℝ) : |globalOscScalarDeriv t| ≤ 3 / 10 := by
  dsimp [globalOscScalarDeriv]
  split_ifs with h0
  · norm_num
  · have hden1 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have hsq1 : |t| ≤ 1 + t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have h1 : |t / (1 + t ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 2)]
      refine div_le_one_of_le₀ ?_ (by positivity)
      have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith
      exact hsq1.trans h2
    have h2 : |1 / (1 + t ^ 2)| ≤ 1 := by
      rw [abs_div, abs_one, abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
      exact div_le_one_of_le₀ hden1 (by positivity)
    calc
      |(1 / 5 : ℝ) * (t / (1 + t ^ 2) ^ 2) * Real.sin (1 / t) -
          (1 / 10 : ℝ) * (1 / (1 + t ^ 2)) * Real.cos (1 / t)|
        ≤ |(1 / 5 : ℝ) * (t / (1 + t ^ 2) ^ 2) * Real.sin (1 / t)| +
            |(1 / 10 : ℝ) * (1 / (1 + t ^ 2)) * Real.cos (1 / t)| := abs_sub _ _
      _ = (1 / 5 : ℝ) * |t / (1 + t ^ 2) ^ 2| * |Real.sin (1 / t)| +
            (1 / 10 : ℝ) * |1 / (1 + t ^ 2)| * |Real.cos (1 / t)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 5),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10)]
      _ ≤ (1 / 5 : ℝ) * 1 * 1 + (1 / 10 : ℝ) * 1 * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ = 3 / 10 := by norm_num

private lemma globalOscScalar_sub_le (t₁ t₂ : ℝ) :
    |globalOscScalar t₁ - globalOscScalar t₂| ≤ (3 / 10 : ℝ) * |t₁ - t₂| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_globalOscScalar t).hasDerivWithinAt)
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_globalOscScalarDeriv_le t)
      (mem_univ t₂) (mem_univ t₁)

/-- Global infinite-dimensional non-$C^1$ perturbation map
$F(x) = x + \psi_{\mathrm{glob}}(x_0) e_0$ on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def globalNonC1Map (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  x + globalOscScalar (x 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `globalNonC1Map`. -/
theorem globalNonC1Map_def :
    globalNonC1Map =
      fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x + globalOscScalar (x 0) • lp.single 2 0 (1 : ℝ) := by rfl

/-- Pointwise evaluation formula for `globalNonC1Map`. -/
@[simp, grind =]
theorem globalNonC1Map_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    globalNonC1Map x = x + globalOscScalar (x 0) • lp.single 2 0 (1 : ℝ) := by rfl

private noncomputable def globCoord0CLM : l2Seq →L[ℝ] ℝ :=
  InnerProductSpace.toDualMap ℝ l2Seq (l2Basis 0)

private lemma globCoord0CLM_apply (x : l2Seq) : globCoord0CLM x = x 0 := by
  change inner ℝ (lp.single 2 0 (1 : ℝ)) x = x 0
  rw [lp.inner_single_left]; simp

private noncomputable def globEmb0CLM : ℝ →L[ℝ] l2Seq :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0

private lemma globEmb0CLM_apply (c : ℝ) : globEmb0CLM c = c • l2Basis 0 := by
  rw [globEmb0CLM, l2Basis, lp.singleContinuousLinearMap_apply, ← lp.single_smul, smul_eq_mul,
    mul_one]

private noncomputable def globRankOneEquiv {d : ℝ} (hd : 1 + d ≠ 0) :
    l2Seq ≃L[ℝ] l2Seq := by
  let P : l2Seq →L[ℝ] l2Seq := globEmb0CLM.comp globCoord0CLM
  have he0_coord : globCoord0CLM (l2Basis 0) = 1 := by
    rw [globCoord0CLM_apply, l2Basis_self]
  have hPP : ∀ x : l2Seq, P (P x) = P x := fun x ↦ by
    change globEmb0CLM (globCoord0CLM (globEmb0CLM (globCoord0CLM x))) =
      globEmb0CLM (globCoord0CLM x)
    rw [globEmb0CLM_apply (globCoord0CLM x), map_smul, he0_coord, smul_eq_mul, mul_one,
      ← globEmb0CLM_apply]
  let fwd : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq + d • P
  let inv : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq - (d / (1 + d)) • P
  have hcomp (a b : ℝ) (hab : a + b + a * b = 0) (x : l2Seq) :
      (ContinuousLinearMap.id ℝ l2Seq + a • P)
        ((ContinuousLinearMap.id ℝ l2Seq + b • P) x) = x := by
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, hPP x]
    have hcomb : x + a • P x + b • (P x + a • P x) = x + (a + b + a * b) • P x := by module
    rw [hcomb, hab, zero_smul, add_zero]
  have halg : d + -(d / (1 + d)) + d * -(d / (1 + d)) = 0 := by field_simp [hd]; ring
  have halg' : -(d / (1 + d)) + d + -(d / (1 + d)) * d = 0 := by field_simp [hd]; ring
  exact ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun x ↦ by simpa [fwd, inv, sub_eq_add_neg, neg_smul] using hcomp (-(d / (1 + d))) d halg' x)
    (fun x ↦ by simpa [fwd, inv, sub_eq_add_neg, neg_smul] using hcomp d (-(d / (1 + d))) halg x)

private lemma hasFDerivAt_globalNonC1Map (x : l2Seq) :
    HasFDerivAt globalNonC1Map
      (ContinuousLinearMap.id ℝ l2Seq +
        globalOscScalarDeriv (x 0) • (globEmb0CLM.comp globCoord0CLM)) x := by
  have hosc : HasFDerivAt (fun z ↦ globalOscScalar (globCoord0CLM z))
      (globalOscScalarDeriv (x 0) • globCoord0CLM) x := by
    have hd := (hasDerivAt_globalOscScalar (globCoord0CLM x)).comp_hasFDerivAt x
      globCoord0CLM.hasFDerivAt
    rwa [globCoord0CLM_apply] at hd
  have hemb : HasFDerivAt (fun z ↦ globEmb0CLM (globalOscScalar (globCoord0CLM z)))
      (globEmb0CLM.comp (globalOscScalarDeriv (x 0) • globCoord0CLM)) x :=
    globEmb0CLM.hasFDerivAt.comp x hosc
  have hfun : globalNonC1Map = fun z ↦ z + globEmb0CLM (globalOscScalar (globCoord0CLM z)) := by
    ext z i; simp [globalNonC1Map_apply, globEmb0CLM_apply, globCoord0CLM_apply, l2Basis]
  rw [hfun]
  refine ((hasFDerivAt_id x).add hemb).congr_fderiv ?_
  ext v; simp

/-- Infinite-dimensional global non-$C^1$ Hilbert-space witness on $\ell^2(\mathbb{N},
\mathbb{R})$: `globalNonC1Map` fails $C^1$ regularity at $0$, satisfies all four hypotheses of the
generalized inverse mapping theorem on `univ` with global uniform bound
$\|(f'(x))^{-1}\| \le 10 / 7$, and is a global diffeomorphism via the Plastock–Hadamard–Lévy
criterion. -/
theorem isGlobalDiffeomorph_globalNonC1Map :
    ¬ ContDiffAt ℝ 1 globalNonC1Map 0 ∧
      HasStrongLinAOnAllScales univ univ globalNonC1Map ∧
      (CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasStrongPropAOnAllScales univ univ globalNonC1Map) ∧
      (IsLocallyWeaklyCompact (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        IsWeakWeakContinuousOn univ globalNonC1Map ∧
        HasWeaklyContPropAOnAllScales univ univ globalNonC1Map) ∧
      (IsLocallyWeaklyCompact (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasFixedPointProperty (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasPropAOnAllScales univ univ globalNonC1Map) ∧
      (StrictConvexSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
        HasQNEPropAOnAllScales univ univ globalNonC1Map) ∧
      IsGlobalDiffeomorph globalNonC1Map := by
  let e₀ : l2Seq := l2Basis 0
  have he₀_norm : ‖e₀‖ = 1 := norm_l2Basis 0
  let idCLM : l2Seq →L[ℝ] l2Seq := ContinuousLinearMap.id ℝ l2Seq
  have hnot_c1 : ¬ ContDiffAt ℝ 1 globalNonC1Map 0 := by
    intro hcd
    let g : ℝ → ℝ := fun t ↦ globCoord0CLM (globalNonC1Map (globEmb0CLM t))
    have hg_cd : ContDiffAt ℝ 1 g 0 := by
      have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ globalNonC1Map (globEmb0CLM t)) 0 :=
        (by simpa [map_zero] using hcd :
          ContDiffAt ℝ 1 globalNonC1Map (globEmb0CLM 0)).comp 0 globEmb0CLM.contDiff.contDiffAt
      exact globCoord0CLM.contDiff.contDiffAt.comp 0 h1
    have hg_eq (t : ℝ) : g t = t + globalOscScalar t := by
      dsimp [g]
      rw [globalNonC1Map_apply, map_add, globCoord0CLM_apply, globCoord0CLM_apply,
        globEmb0CLM_apply]
      simp [l2Basis]
    have hg_deriv (t : ℝ) : deriv g t = 1 + globalOscScalarDeriv t := by
      have hd : HasDerivAt g (1 + globalOscScalarDeriv t) t := by
        rw [funext hg_eq]; exact (hasDerivAt_id t).add (hasDerivAt_globalOscScalar t)
      exact hd.deriv
    have hcont_deriv : ContinuousAt (deriv g) 0 :=
      (hg_cd.derivWithin (m := 0) (by rfl)).continuousAt
    let tSeq : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1) * Real.pi)⁻¹
    have ht_pos (n : ℕ) : 0 < tSeq n := by dsimp [tSeq]; positivity
    have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
      have hatTop : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * Real.pi) atTop atTop :=
        Filter.Tendsto.atTop_mul_const Real.pi_pos
          (Filter.Tendsto.const_mul_atTop zero_lt_two
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact tendsto_inv_atTop_zero.comp hatTop
    have hlim_val : Tendsto (fun n ↦ deriv g (tSeq n)) atTop (𝓝 (deriv g 0)) :=
      hcont_deriv.tendsto.comp ht_lim
    have hval_n (n : ℕ) :
        deriv g (tSeq n) = 1 - (1 / 10 : ℝ) * (1 / (1 + (tSeq n) ^ 2)) := by
      rw [hg_deriv]; dsimp [globalOscScalarDeriv]; rw [ite_eq_right (ht_pos n).ne']
      have hsin0 : Real.sin (1 / tSeq n) = 0 := by
        have heq_pi : 1 / tSeq n = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
          dsimp [tSeq]; push_cast; field_simp [Real.pi_ne_zero]
        rw [heq_pi, Real.sin_nat_mul_pi]
      have hcos1 : Real.cos (1 / tSeq n) = 1 := by
        have heq_2pi : 1 / tSeq n = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
          dsimp [tSeq]; push_cast; field_simp [Real.pi_ne_zero]
        rw [heq_2pi, Real.cos_nat_mul_two_pi]
      rw [hsin0, hcos1]; ring
    have hlim_rhs :
        Tendsto (fun n : ℕ ↦ 1 - (1 / 10 : ℝ) * (1 / (1 + (tSeq n) ^ 2))) atTop
          (𝓝 (9 / 10 : ℝ)) := by
      have hlim_sq : Tendsto (fun n : ℕ ↦ 1 - (1 / 10 : ℝ) * (1 / (1 + (tSeq n) ^ 2))) atTop
          (𝓝 (1 - (1 / 10 : ℝ) * (1 / (1 + (0 : ℝ) ^ 2)))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_const_nhds.div (tendsto_const_nhds.add (ht_lim.pow 2)) (by norm_num)))
      convert hlim_sq using 2
      norm_num
    have hval_0 : deriv g 0 = 1 := by simp [hg_deriv, globalOscScalarDeriv]
    have heq := tendsto_nhds_unique (hlim_val.congr fun n ↦ hval_n n) hlim_rhs
    rw [hval_0] at heq
    norm_num at heq
  have hLin : HasStrongLinAOnAllScales univ univ globalNonC1Map := by
    refine hasStrongLinAOnAllScales_iff.mpr ⟨Subset.rfl, fun a _ V hV haV _ ↦ ?_⟩
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV a haV
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    let C : Set l2Seq := closedBall a r
    have hCV : C ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans hballV
    refine ⟨r / 2, C, idCLM, hCV, hasStrongLinAWitness_iff.mpr <| hasStrongPropAWitness_iff.mpr
      ⟨isPropAWitnessBase_iff.mpr ⟨half_pos hr, subset_univ C, isClosed_closedBall,
        isBounded_closedBall, convex_closedBall a r,
        ball_subset_interior_closedBall (mem_ball_self hr), idCLM.continuous,
        fun _ _ h ↦ h, map_zero idCLM⟩, fun y hy ↦ ?_⟩⟩
    rw [mem_ball_iff_norm] at hy
    have hstep (x : l2Seq) :
        newtonStep globalNonC1Map idCLM y x = y - globalOscScalar (x 0) • e₀ := by
      rw [newtonStep_apply, globalNonC1Map_apply]
      change x - (x + globalOscScalar (x 0) • e₀ - y) = y - globalOscScalar (x 0) • e₀
      abel
    refine ⟨fun x hxC ↦ ?_, ⟨(3 / 10 : ℝ≥0), by norm_num, ?_⟩⟩
    · have hx : ‖x - a‖ ≤ r := by simpa [C, dist_eq_norm] using hxC
      rw [mem_closedBall, dist_eq_norm, hstep x]
      have hsub : (y - globalOscScalar (x 0) • e₀) - a =
          (y - globalNonC1Map a) + (globalOscScalar (a 0) - globalOscScalar (x 0)) • e₀ := by
        rw [globalNonC1Map_apply]
        change _ = (y - (a + globalOscScalar (a 0) • e₀)) + _
        module
      rw [hsub]
      have hosc_bd : |globalOscScalar (a 0) - globalOscScalar (x 0)| ≤ (3 / 10 : ℝ) * r := by
        calc
          |globalOscScalar (a 0) - globalOscScalar (x 0)|
            ≤ (3 / 10 : ℝ) * |a 0 - x 0| := globalOscScalar_sub_le (a 0) (x 0)
          _ ≤ (3 / 10 : ℝ) * ‖x - a‖ := by
              gcongr
              rw [← Real.norm_eq_abs, norm_sub_rev (a 0) (x 0)]
              exact lp.norm_apply_le_norm (by simp) (x - a) 0
          _ ≤ (3 / 10 : ℝ) * r := by gcongr
      calc
        ‖(y - globalNonC1Map a) + (globalOscScalar (a 0) - globalOscScalar (x 0)) • e₀‖
          ≤ ‖y - globalNonC1Map a‖ +
              ‖(globalOscScalar (a 0) - globalOscScalar (x 0)) • e₀‖ := norm_add_le _ _
        _ = ‖y - globalNonC1Map a‖ + |globalOscScalar (a 0) - globalOscScalar (x 0)| := by
            rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
        _ ≤ r := by linarith
    · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ _ x₂ _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, hstep x₁, hstep x₂, NNReal.coe_div, NNReal.coe_ofNat,
        NNReal.coe_ofNat]
      have hdiff : (y - globalOscScalar (x₁ 0) • e₀) - (y - globalOscScalar (x₂ 0) • e₀) =
          (globalOscScalar (x₂ 0) - globalOscScalar (x₁ 0)) • e₀ := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_sub_comm]
      calc
        |globalOscScalar (x₁ 0) - globalOscScalar (x₂ 0)|
          ≤ (3 / 10 : ℝ) * |x₁ 0 - x₂ 0| := globalOscScalar_sub_le (x₁ 0) (x₂ 0)
        _ ≤ (3 / 10 : ℝ) * ‖x₁ - x₂‖ := by
            gcongr; rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm (by simp) (x₁ - x₂) 0
  have hStrong := hLin.hasStrongPropAOnAllScales
  have hfw : IsWeakWeakContinuousOn univ globalNonC1Map := by
    have hosc_diff : Differentiable ℝ globalOscScalar :=
      fun t ↦ (hasDerivAt_globalOscScalar t).differentiableAt
    have hpert : IsWeakWeakContinuousOn univ (fun x : l2Seq ↦ globalOscScalar (x 0) • e₀) := by
      rw [isWeakWeakContinuousOn_iff]
      have hcont : Continuous (fun w : WeakSpace ℝ l2Seq ↦
          toWeakSpaceCLM ℝ l2Seq (globEmb0CLM (globalOscScalar
            ((topDualPairing ℝ l2Seq).flip w globCoord0CLM)))) :=
        (toWeakSpaceCLM ℝ l2Seq).continuous.comp
          (globEmb0CLM.continuous.comp (hosc_diff.continuous.comp
            (WeakBilin.eval_continuous (topDualPairing ℝ l2Seq).flip globCoord0CLM)))
      refine hcont.continuousOn.congr fun w _ ↦ ?_
      change toWeakSpace ℝ l2Seq
        (globalOscScalar (((toWeakSpace ℝ l2Seq).symm w) 0) • l2Basis 0) = _
      rw [← globEmb0CLM_apply, ← globCoord0CLM_apply]
      rfl
    exact (isWeakWeakContinuousOn_id univ).add hpert
  have hderiv_ne (x : l2Seq) : 1 + globalOscScalarDeriv (x 0) ≠ 0 := by
    linarith [abs_le.mp (abs_globalOscScalarDeriv_le (x 0))]
  let f' : l2Seq → l2Seq ≃L[ℝ] l2Seq := fun x ↦ globRankOneEquiv (hderiv_ne x)
  have hf'_at (x : l2Seq) : HasFDerivAt globalNonC1Map (f' x : l2Seq →L[ℝ] l2Seq) x :=
    hasFDerivAt_globalNonC1Map x
  have hd_loc : IsLocalDiffeomorphOn univ globalNonC1Map :=
    isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales isOpen_univ
      (fun x _ ↦ ⟨f' x, hf'_at x⟩) hLin
  have hsymm_bd (x : l2Seq) : ‖((f' x).symm : l2Seq →L[ℝ] l2Seq)‖ ≤ 10 / 7 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    let d : ℝ := globalOscScalarDeriv (x 0)
    let P : l2Seq →L[ℝ] l2Seq := globEmb0CLM.comp globCoord0CLM
    have hP_norm : ‖P v‖ ≤ ‖v‖ := by
      change ‖globEmb0CLM (globCoord0CLM v)‖ ≤ ‖v‖
      rw [globEmb0CLM_apply, globCoord0CLM_apply, norm_smul, Real.norm_eq_abs, norm_l2Basis,
        mul_one, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by simp) v 0
    have hd_bd : |d| ≤ 3 / 10 := abs_globalOscScalarDeriv_le (x 0)
    have hden_ge : 7 / 10 ≤ 1 + d := by linarith [abs_le.mp hd_bd]
    have hcoeff : |d / (1 + d)| ≤ 3 / 7 := by
      rw [abs_div, abs_of_pos (show 0 < 1 + d by linarith)]
      calc
        |d| / (1 + d) ≤ (3 / 10) / (7 / 10) :=
          div_le_div₀ (by positivity) hd_bd (by linarith) hden_ge
        _ = 3 / 7 := by norm_num
    have hval : ((f' x).symm : l2Seq →L[ℝ] l2Seq) v = v - (d / (1 + d)) • P v := rfl
    rw [hval]
    calc
      ‖v - (d / (1 + d)) • P v‖ ≤ ‖v‖ + ‖(d / (1 + d)) • P v‖ := norm_sub_le _ _
      _ = ‖v‖ + |d / (1 + d)| * ‖P v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ + (3 / 7) * ‖v‖ := by gcongr
      _ = (10 / 7) * ‖v‖ := by ring
  exact ⟨hnot_c1, hLin, ⟨inferInstance, hStrong⟩,
    ⟨UniformConvexSpace.isLocallyWeaklyCompact l2Seq, hfw,
      hLin.hasLinAOnAllScales.hasWeaklyContPropAOnAllScales⟩,
    ⟨UniformConvexSpace.isLocallyWeaklyCompact l2Seq,
      UniformConvexSpace.hasFixedPointProperty l2Seq, hStrong.hasPropAOnAllScales⟩,
    ⟨inferInstance, hStrong.hasQNEPropAOnAllScales⟩,
    isGlobalDiffeomorph_of_norm_symm_le hd_loc hf'_at (by norm_num) hsymm_bd⟩

/-- Counterexample on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) showing that the literal
Plastock-type condition using the forward operator norm $\inf_{\|f(x)\| \le s} \|f'_x\|$ on
sublevel sets fails to guarantee surjectivity or global invertibility: for
$f(x_1, x_2) = (x_1, e^{x_2} - 1)$, $f$ is $C^\infty$ with everywhere invertible derivative,
satisfies all four cases of the generalized inverse mapping theorem on $\mathbb{R}^2$, has
$\|f'_x\| \ge 1$ everywhere (so $\int_0^\infty \inf_{\|f(x)\| \le s} \|f'_x\|\,\mathrm{d}s =
\infty$), yet $(0, -2) \notin \mathrm{range}(f)$ and $f$ is not a global diffeomorphism. -/
theorem exists_counterexample_hadamardLevy_operator_norm :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : E2 → E2 := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, Real.exp (x 1) - 1]
    f 0 = 0 ∧
      ContDiff ℝ ⊤ f ∧
      (∀ x : E2, ∃ f' : E2 ≃L[ℝ] E2, HasFDerivAt f (f' : E2 →L[ℝ] E2) x) ∧
      HasStrongLinAOnAllScales univ univ f ∧
      (CompleteSpace E2 ∧ HasStrongPropAOnAllScales univ univ f) ∧
      (IsLocallyWeaklyCompact E2 ∧ IsWeakWeakContinuousOn univ f ∧
        HasWeaklyContPropAOnAllScales univ univ f) ∧
      (IsLocallyWeaklyCompact E2 ∧ HasFixedPointProperty E2 ∧ HasPropAOnAllScales univ univ f) ∧
      (StrictConvexSpace ℝ E2 ∧ HasQNEPropAOnAllScales univ univ f) ∧
      (∀ x : E2, 1 ≤ ‖fderiv ℝ f x‖) ∧
      (∫⁻ s in Ici (0 : ℝ),
        ENNReal.ofReal (sInf ((fun x : E2 ↦ ‖fderiv ℝ f x‖) '' {x : E2 | ‖f x‖ ≤ s})) = ⊤) ∧
      ¬ Surjective f ∧
      ¬ IsGlobalDiffeomorph f := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let eqv := EuclideanSpace.equiv (Fin 2) ℝ
  let f : E2 → E2 := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, Real.exp (x 1) - 1]
  have hf0 : f 0 = 0 := by
    ext i; fin_cases i <;> simp [f]
  have hcomp_cd : ContDiff ℝ ⊤ (fun x : E2 ↦ ![x 0, Real.exp (x 1) - 1]) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact ((Real.contDiff_exp.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const)
  have hf_cd : ContDiff ℝ ⊤ f := eqv.symm.contDiff.comp hcomp_cd
  let linAt (x : E2) : E2 →L[ℝ] E2 :=
    (eqv.symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) 0,
        Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1])
  let invAt (x : E2) : E2 →L[ℝ] E2 :=
    (eqv.symm : (Fin 2 → ℝ) →L[ℝ] E2).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) 0,
        Real.exp (-x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1])
  have hlinAt_apply (x v : E2) (i : Fin 2) :
      linAt x v i = if i = 0 then v 0 else Real.exp (x 1) * v 1 := by
    fin_cases i
    · simp only [linAt, eqv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, Fin.isValue]
      rfl
    · simp only [linAt, eqv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
      rfl
  have hinvAt_apply (x v : E2) (i : Fin 2) :
      invAt x v i = if i = 0 then v 0 else Real.exp (-x 1) * v 1 := by
    fin_cases i
    · simp only [invAt, eqv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, Fin.isValue]
      rfl
    · simp only [invAt, eqv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
      rfl
  let equivAt (x : E2) : E2 ≃L[ℝ] E2 :=
    ContinuousLinearEquiv.equivOfInverse (linAt x) (invAt x)
      (fun v ↦ by
        ext i; fin_cases i
        · simp [hlinAt_apply, hinvAt_apply]
        · simp only [hlinAt_apply, hinvAt_apply]
          change Real.exp (-x 1) * (Real.exp (x 1) * v 1) = v 1
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
      (fun v ↦ by
        ext i; fin_cases i
        · simp [hlinAt_apply, hinvAt_apply]
        · simp only [hlinAt_apply, hinvAt_apply]
          change Real.exp (x 1) * (Real.exp (-x 1) * v 1) = v 1
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
  have hhasf (x : E2) : HasFDerivAt f (equivAt x : E2 →L[ℝ] E2) x := by
    have h0 : HasFDerivAt (fun z : E2 ↦ z 0) (EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun z : E2 ↦ Real.exp (z 1) - 1)
        (Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
      have he := (Real.hasDerivAt_exp (x 1)).comp_hasFDerivAt x
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt)
      simpa using he.sub_const 1
    have hpi : HasFDerivAt (fun z : E2 ↦ ![z 0, Real.exp (z 1) - 1])
        (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) 0,
          Real.exp (x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1]) x := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i <;> assumption
    exact (eqv.symm.hasFDerivAt).comp x hpi
  have hLin : HasStrongLinAOnAllScales univ univ f :=
    ContDiffOn.hasStrongLinAOnAllScales isOpen_univ (hf_cd.of_le le_top).contDiffOn fun x _ ↦
      ⟨equivAt x, (hhasf x).fderiv.symm⟩
  have hStrong := hLin.hasStrongPropAOnAllScales
  have hfw : IsWeakWeakContinuousOn univ f := by
    rw [isWeakWeakContinuousOn_iff]
    have hcoord (i : Fin 2) : Continuous (fun w : WeakSpace ℝ E2 ↦
        EuclideanSpace.proj (𝕜 := ℝ) i ((toWeakSpace ℝ E2).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ E2).flip (EuclideanSpace.proj (𝕜 := ℝ) i)
    have hcont_symm : Continuous ((toWeakSpace ℝ E2).symm : WeakSpace ℝ E2 → E2) := by
      change Continuous (fun w : WeakSpace ℝ E2 ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
          EuclideanSpace.proj (𝕜 := ℝ) i ((toWeakSpace ℝ E2).symm w))
      exact eqv.symm.continuous.comp (continuous_pi hcoord)
    exact (toWeakSpaceCLM ℝ E2).continuous.comp_continuousOn
      (hf_cd.continuous.continuousOn.comp hcont_symm.continuousOn (mapsTo_univ _ _))
  have hnorm_ge (x : E2) : 1 ≤ ‖fderiv ℝ f x‖ := by
    let e₀ : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [e₀]
    have hfe₀ : fderiv ℝ f x e₀ = e₀ := by
      rw [(hhasf x).fderiv]
      ext i; fin_cases i <;> simp [equivAt, hlinAt_apply, e₀]
    have h1 : ‖e₀‖ ≤ ‖fderiv ℝ f x‖ * ‖e₀‖ := by
      simpa [hfe₀] using (fderiv ℝ f x).le_opNorm e₀
    simpa [he₀_norm] using h1
  have hsInf_ge (s : ℝ) (hs : 0 ≤ s) :
      1 ≤ sInf ((fun x : E2 ↦ ‖fderiv ℝ f x‖) '' {x : E2 | ‖f x‖ ≤ s}) := by
    have hne : ((fun x : E2 ↦ ‖fderiv ℝ f x‖) '' {x : E2 | ‖f x‖ ≤ s}).Nonempty :=
      ⟨‖fderiv ℝ f 0‖, 0, by simp [hf0, hs], rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨x, _, rfl⟩
    exact hnorm_ge x
  have htop : ∫⁻ s in Ici (0 : ℝ),
      ENNReal.ofReal (sInf ((fun x : E2 ↦ ‖fderiv ℝ f x‖) '' {x : E2 | ‖f x‖ ≤ s})) = ⊤ := by
    rw [eq_top_iff]
    calc
      ⊤ = ∫⁻ _ in Ici (0 : ℝ), (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ici, one_mul]
      _ ≤ ∫⁻ s in Ici (0 : ℝ),
            ENNReal.ofReal (sInf ((fun x : E2 ↦ ‖fderiv ℝ f x‖) '' {x : E2 | ‖f x‖ ≤ s})) :=
          setLIntegral_mono' measurableSet_Ici fun s hs ↦
            by simpa using ENNReal.ofReal_le_ofReal (hsInf_ge s hs)
  have hnot_surj : ¬ Surjective f := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2])
    have hx1 := congrArg (fun v : E2 ↦ v 1) hx
    have hexp : Real.exp (x 1) - 1 = -2 := by simpa [f] using hx1
    linarith [Real.exp_pos (x 1)]
  have hnot_gd : ¬ IsGlobalDiffeomorph f := fun hgd ↦ hnot_surj hgd.bijective.2
  exact ⟨hf0, hf_cd, fun x ↦ ⟨equivAt x, hhasf x⟩, hLin, ⟨inferInstance, hStrong⟩,
    ⟨FiniteDimensional.isLocallyWeaklyCompact E2, hfw,
      hLin.hasLinAOnAllScales.hasWeaklyContPropAOnAllScales⟩,
    ⟨FiniteDimensional.isLocallyWeaklyCompact E2, FiniteDimensional.hasFixedPointProperty E2,
      hStrong.hasPropAOnAllScales⟩,
    ⟨inferInstance, hStrong.hasQNEPropAOnAllScales⟩,
    hnorm_ge, htop, hnot_surj, hnot_gd⟩

end GlobalWitnessesAndErratum5

end Papers.arxiv_2604_10002
