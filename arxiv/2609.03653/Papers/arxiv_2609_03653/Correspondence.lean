module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "The derived set of multiple
   star polylogarithms", arXiv:2609.03653, https://arxiv.org/abs/2609.03653. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2609_03653.InfiniteSeparation
public import Papers.arxiv_2609_03653.ZetaStarInjective

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Section 5: The Polylogarithm–Star Correspondence (`Theorem \ref{one}`, `Corollary \ref{minusone}`)

Formalizes Section 5 (after Proposition `indexcontinuity`) together with Theorem `one` and
Corollary `minusone` of Jiangtao Li's *The derived set of multiple star polylogarithms*
(`arXiv:2609.03653`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* The slit punctured disc `puncturedDiscX` ($X$), its interior `openPuncturedDiscXo` ($X^o$),
  the polar-coordinate identification `tauS` (`\eqref{taudef}`, `tauS_homeomorph`), and the
  polylogarithm–star correspondence map `PhiS` (`\eqref{Phidef}`, `continuousOn_PhiS`).
* Lemma `halfplaneimage` (`\eqref{halfplanekernel}`): `PhiS` maps $X$ into $\mathcal{H} \setminus
  \{1\}$, with $\mathrm{Re}\,\Phi_{\mathcal{S}}(u) > 1/2$ for $|u| < 1$ and $= 1/2$ for $|u| = 1$.
* Proposition `Phiinjective`: injectivity of `etaS` and `PhiS`.
* Proposition `Phiproper`: boundary limits as $u \to 0$ and along $[1/2, 1]$, compact preimages,
  and properness of `PhiS`.
* Theorem `one` (`\eqref{cotformula}`): invariance of domain on $X^o$, boundary identification
  along $S^1 \setminus \{1\}$, bijectivity (`PhiS_bijOn`, `etaS_bijOn`), and homeomorphisms
  `PhiS_homeomorph` and `etaS_homeomorph`.
* Corollary `minusone`: the real slice at $z = -1$ gives a bijection onto $[1/2, 1)$.

## Source correspondence

Corresponds to Theorem `one`, Corollary `minusone`, `\eqref{taudef}`, `\eqref{Phidef}`,
Lemma `halfplaneimage` (`\eqref{halfplanekernel}`), Proposition `Phiinjective`,
Proposition `Phiproper` (`\eqref{boundaryblowup}`), `\eqref{cotformula}`, and the proofs of
Theorem `one` and Corollary `minusone` in Section 5 of
`The_derived_set_of_multiple_star_polylogarithms.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_03653

private lemma continuous_integrable {E : Type*} [NormedAddCommGroup E]
    {μ : Measure unitInterval} [IsFiniteMeasure μ] {f : unitInterval → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma div_norm_mem_unitCircle {u : ℂ} (h : 0 < ‖u‖) :
    u / (‖u‖ : ℂ) ∈ unitCircleSet := by
  rw [mem_unitCircleSet_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_self h.ne']

/-! ### 1. Domains, Polar Identification `\tau_{\mathcal{S}}`, and `\Phi_{\mathcal{S}}` -/

section DomainsAndMaps

/-- The slit punctured closed unit disc
$X = \overline{\mathcal{U}} \setminus (\{0\} \cup [1/2, 1])$. -/
def puncturedDiscX : Set ℂ :=
  closedUnitDisc \ ({0} ∪ {u : ℂ | u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re ≤ 1})

/-- Unapplied definitional unfolding lemma for `puncturedDiscX`. -/
theorem puncturedDiscX_def :
    puncturedDiscX =
      closedUnitDisc \ ({0} ∪ {u : ℂ | u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re ≤ 1}) := by
  rw [puncturedDiscX]

/-- Membership characterization for `puncturedDiscX`. -/
@[simp, grind =]
theorem mem_puncturedDiscX_iff {u : ℂ} :
    u ∈ puncturedDiscX ↔
      ‖u‖ ≤ 1 ∧ u ≠ 0 ∧ ¬ (u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re ≤ 1) := by
  rw [puncturedDiscX_def, Set.mem_sdiff, mem_closedUnitDisc_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]

/-- The open slit punctured disc
$X^o = \{u \in \mathbb{C} \mid 0 < |u| < 1\} \setminus [1/2, 1)$. -/
def openPuncturedDiscXo : Set ℂ :=
  {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1} \ {u : ℂ | u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re < 1}

/-- Unapplied definitional unfolding lemma for `openPuncturedDiscXo`. -/
theorem openPuncturedDiscXo_def :
    openPuncturedDiscXo =
      {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1} \ {u : ℂ | u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re < 1} := by
  rw [openPuncturedDiscXo]

/-- Membership characterization for `openPuncturedDiscXo`. -/
@[simp, grind =]
theorem mem_openPuncturedDiscXo_iff {u : ℂ} :
    u ∈ openPuncturedDiscXo ↔
      (0 < ‖u‖ ∧ ‖u‖ < 1) ∧ ¬ (u.im = 0 ∧ 1 / 2 ≤ u.re ∧ u.re < 1) := by
  rw [openPuncturedDiscXo_def, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]

/-- `openPuncturedDiscXo` is an open subset of `ℂ`. -/
theorem isOpen_openPuncturedDiscXo : IsOpen openPuncturedDiscXo := by
  have hEq : openPuncturedDiscXo =
      {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < 1} \ {u : ℂ | u.im = 0 ∧ 1 / 2 ≤ u.re} := by
    ext u
    simp only [mem_openPuncturedDiscXo_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨h0, h1⟩, hnot⟩ ↦
        ⟨⟨h0, h1⟩, fun ⟨him, hre⟩ ↦ hnot ⟨him, hre, (Complex.re_le_norm u).trans_lt h1⟩⟩,
      fun ⟨⟨h0, h1⟩, hnot⟩ ↦ ⟨⟨h0, h1⟩, fun ⟨him, hre, _⟩ ↦ hnot ⟨him, hre⟩⟩⟩
  rw [hEq]
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))

/-- `openPuncturedDiscXo` is the subset of `puncturedDiscX` with `‖u‖ < 1`. -/
theorem mem_openPuncturedDiscXo_iff_mem_puncturedDiscX {u : ℂ} :
    u ∈ openPuncturedDiscXo ↔ u ∈ puncturedDiscX ∧ ‖u‖ < 1 := by
  simp only [mem_openPuncturedDiscXo_iff, mem_puncturedDiscX_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, hnot⟩ ↦
      ⟨⟨h1.le, norm_pos_iff.mp h0, fun ⟨him, hre, _⟩ ↦
        hnot ⟨him, hre, (Complex.re_le_norm u).trans_lt h1⟩⟩, h1⟩,
    fun ⟨⟨_, hne, hnot⟩, h1⟩ ↦
      ⟨⟨norm_pos_iff.mpr hne, h1⟩, fun ⟨him, hre, hre1⟩ ↦ hnot ⟨him, hre, hre1.le⟩⟩⟩

/-- `openPuncturedDiscXo` is contained in `puncturedDiscX`. -/
theorem openPuncturedDiscXo_subset_puncturedDiscX : openPuncturedDiscXo ⊆ puncturedDiscX :=
  fun _ hu ↦ (mem_openPuncturedDiscXo_iff_mem_puncturedDiscX.mp hu).1

private lemma norm_eq_re_of_im_zero {u : ℂ} (him : u.im = 0) (hre : 0 ≤ u.re) : ‖u‖ = u.re := by
  conv_lhs => rw [show u = (u.re : ℂ) from Complex.ext rfl him]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- `unitCircleSet \ {1}` is contained in `puncturedDiscX`. -/
theorem unitCircleSet_sdiff_one_subset_puncturedDiscX :
    unitCircleSet \ {1} ⊆ puncturedDiscX := by
  rintro u ⟨hu1, hne1⟩
  rw [mem_unitCircleSet_iff] at hu1
  rw [mem_puncturedDiscX_iff]
  exact ⟨hu1.le, fun h0 ↦ by simp [h0] at hu1, fun ⟨him, hre, _⟩ ↦
    hne1 (Complex.ext ((norm_eq_re_of_im_zero him (by linarith)).symm.trans hu1) him)⟩

private lemma div_norm_eq_one_iff {u : ℂ} (hu : u ≠ 0) :
    u / (‖u‖ : ℂ) = 1 ↔ u.im = 0 ∧ 0 < u.re := by
  rw [div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]
  exact ⟨fun h ↦ ⟨by rw [h, Complex.ofReal_im],
      by rw [h, Complex.ofReal_re]; exact norm_pos_iff.mpr hu⟩,
    fun ⟨him, hre⟩ ↦ Complex.ext (by simp [norm_eq_re_of_im_zero him hre.le]) (by simp [him])⟩

private lemma mem_puncturedDiscX_iff_polar {u : ℂ} :
    u ∈ puncturedDiscX ↔
      0 < ‖u‖ ∧ ‖u‖ ≤ 1 ∧ (u / (‖u‖ : ℂ) = 1 → ‖u‖ < 1 / 2) := by
  rw [mem_puncturedDiscX_iff]
  constructor
  · rintro ⟨hle, hne, hnot⟩
    refine ⟨norm_pos_iff.mpr hne, hle, fun hdiv ↦ ?_⟩
    obtain ⟨him, hre⟩ := (div_norm_eq_one_iff hne).mp hdiv
    have hnorm := norm_eq_re_of_im_zero him hre.le
    by_contra hge; exact hnot ⟨him, hnorm ▸ not_lt.mp hge, hnorm ▸ hle⟩
  · rintro ⟨hpos, hle, hlt⟩
    have hne : u ≠ 0 := norm_pos_iff.mp hpos
    refine ⟨hle, hne, fun ⟨him, hre1, _⟩ ↦ ?_⟩
    have hnorm := norm_eq_re_of_im_zero him (by linarith)
    linarith [hlt ((div_norm_eq_one_iff hne).mpr ⟨him, by linarith⟩)]

private lemma polar_mem_omegaParamSet {u : ℂ} (hu : u ∈ puncturedDiscX) :
    (‖u‖, u / (‖u‖ : ℂ)) ∈ omegaParamSet := by
  obtain ⟨hpos, hle, hlt⟩ := mem_puncturedDiscX_iff_polar.mp hu
  rw [mem_omegaParamSet_iff]
  by_cases h1 : u / (‖u‖ : ℂ) = 1
  · exact Or.inr ⟨⟨hpos, hlt h1⟩, h1⟩
  · exact Or.inl ⟨⟨hpos, hle⟩, div_norm_mem_unitCircle hpos, h1⟩

/-- The boundary parameter space $\widetilde{\mathcal{ST}}$ viewed as a subset of
`ℂ × BinaryIndex` so that it carries the subspace topology of $S^1 \times \widehat{\mathcal{T}}$
with the binary-coordinate topology on $\widehat{\mathcal{T}}$. -/
def tildeSTBinarySet : Set (ℂ × BinaryIndex) :=
  {p : ℂ × BinaryIndex | (p.1, p.2.val) ∈ tildeSTSet}

/-- Unapplied definitional unfolding lemma for `tildeSTBinarySet`. -/
theorem tildeSTBinarySet_def :
    tildeSTBinarySet = {p : ℂ × BinaryIndex | (p.1, p.2.val) ∈ tildeSTSet} := by
  rw [tildeSTBinarySet]

/-- Membership characterization for `tildeSTBinarySet`. -/
@[simp, grind =]
theorem mem_tildeSTBinarySet_iff {p : ℂ × BinaryIndex} :
    p ∈ tildeSTBinarySet ↔ (p.1, p.2.val) ∈ tildeSTSet := by
  rw [tildeSTBinarySet_def, Set.mem_ofPred_eq]

/-- Polar-coordinate identification `\eqref{taudef}`:
$\tau_{\mathcal{S}}(z, \mathbf{k}) = z \beta(\mathbf{k})$. -/
def tauS (p : ℂ × (ℕ → ℕ+)) : ℂ := p.1 * (binaryCoord p.2 : ℂ)

/-- Unapplied definitional unfolding lemma for `tauS`. -/
theorem tauS_def : tauS = fun p : ℂ × (ℕ → ℕ+) ↦ p.1 * (binaryCoord p.2 : ℂ) := by
  funext p; rw [tauS]

/-- Application lemma for `tauS`. -/
@[simp, grind =]
theorem tauS_apply (p : ℂ × (ℕ → ℕ+)) : tauS p = p.1 * (binaryCoord p.2 : ℂ) := by
  rw [tauS_def]

/-- The polylogarithm–star correspondence map `\eqref{Phidef}`:
$\Phi_{\mathcal{S}}(u) = H_{\mathbf{k}(|u|)}(u / |u|)$. -/
def PhiS (u : ℂ) : ℂ := infH (invBinaryCoord ‖u‖) (u / (‖u‖ : ℂ))

/-- Unapplied definitional unfolding lemma for `PhiS`. -/
theorem PhiS_def : PhiS = fun u : ℂ ↦ infH (invBinaryCoord ‖u‖) (u / (‖u‖ : ℂ)) := by
  funext u; rw [PhiS]

/-- Application lemma for `PhiS`. -/
@[simp, grind =]
theorem PhiS_apply (u : ℂ) : PhiS u = infH (invBinaryCoord ‖u‖) (u / (‖u‖ : ℂ)) := by
  rw [PhiS_def]

private lemma norm_tauS {p : ℂ × (ℕ → ℕ+)} (hp : p.1 ∈ unitCircleSet) :
    ‖tauS p‖ = binaryCoord p.2 := by
  rw [tauS_apply, norm_mul, mem_unitCircleSet_iff.mp hp, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (binaryCoord_pos p.2).le]

/-- Composition identity $\Phi_{\mathcal{S}}(\tau_{\mathcal{S}}(z, \mathbf{k})) =
H_{\mathbf{k}}(z)$ on `tildeSTSet`. -/
theorem PhiS_comp_tauS {p : ℂ × (ℕ → ℕ+)} (hp : p ∈ tildeSTSet) :
    PhiS (tauS p) = infH p.2 p.1 := by
  rw [PhiS_apply, norm_tauS (mem_tildeSTSet_iff.mp hp).1, invBinaryCoord_binaryCoord, tauS_apply,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (binaryCoord_pos p.2).ne')]

/-- The polar-coordinate map `tauS` is a bijection from `tildeSTSet` onto `puncturedDiscX`. -/
theorem tauS_bijOn : Set.BijOn tauS tildeSTSet puncturedDiscX := by
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨hz, h1⟩ := mem_tildeSTSet_iff.mp hp
    rw [mem_puncturedDiscX_iff_polar, norm_tauS hz]
    refine ⟨binaryCoord_pos p.2, binaryCoord_le_one p.2, fun hdiv ↦ ?_⟩
    rw [tauS_apply, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (binaryCoord_pos p.2).ne')]
      at hdiv
    exact (binaryCoord_lt_one_half_iff p.2).mpr (h1 hdiv)
  · have h1 := (mem_tildeSTSet_iff.mp hp₁).1
    have h2 := (mem_tildeSTSet_iff.mp hp₂).1
    have hk : p₁.2 = p₂.2 := binaryCoord_injective (by
      rw [← norm_tauS h1, ← norm_tauS h2, hEq])
    rw [tauS_apply, tauS_apply, hk] at hEq
    exact Prod.ext
      (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (binaryCoord_pos p₂.2).ne') hEq) hk
  · obtain ⟨hpos, hle, hlt⟩ := mem_puncturedDiscX_iff_polar.mp hu
    refine ⟨(u / (‖u‖ : ℂ), invBinaryCoord ‖u‖), mem_tildeSTSet_iff.mpr
        ⟨div_norm_mem_unitCircle hpos, fun h1 ↦ (binaryCoord_lt_one_half_iff _).mp
          ((binaryCoord_invBinaryCoord ⟨hpos, hle⟩).symm ▸ hlt h1)⟩, ?_⟩
    rw [tauS_apply, binaryCoord_invBinaryCoord ⟨hpos, hle⟩,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

/-- Polar-coordinate homeomorphism identifying `↥tildeSTBinarySet` with `↥puncturedDiscX`. -/
def tauS_homeomorph : ↥tildeSTBinarySet ≃ₜ ↥puncturedDiscX where
  toFun p := ⟨tauS (p.1.1, p.1.2.val), tauS_bijOn.mapsTo p.2⟩
  invFun u :=
    ⟨(u.1 / (‖u.1‖ : ℂ), ⟨invBinaryCoord ‖u.1‖⟩), by
      obtain ⟨hpos, hle, hlt⟩ := mem_puncturedDiscX_iff_polar.mp u.2
      exact mem_tildeSTBinarySet_iff.mpr (mem_tildeSTSet_iff.mpr ⟨div_norm_mem_unitCircle hpos,
        fun h1 ↦ (binaryCoord_lt_one_half_iff _).mp
          ((binaryCoord_invBinaryCoord ⟨hpos, hle⟩).symm ▸ hlt h1)⟩)⟩
  left_inv p := Subtype.ext <| Prod.ext (by
    dsimp only; rw [norm_tauS (mem_tildeSTSet_iff.mp p.2).1, tauS_apply,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (binaryCoord_pos _).ne')])
    (BinaryIndex.ext (by dsimp only; rw [norm_tauS (mem_tildeSTSet_iff.mp p.2).1,
      invBinaryCoord_binaryCoord]))
  right_inv u := Subtype.ext <| by
    obtain ⟨hpos, hle, _⟩ := mem_puncturedDiscX_iff_polar.mp u.2
    dsimp only; rw [tauS_apply, binaryCoord_invBinaryCoord ⟨hpos, hle⟩,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  continuous_toFun := Continuous.subtype_mk (by
    rw [show (fun p : ↥tildeSTBinarySet ↦ tauS (p.1.1, p.1.2.val)) =
      fun p ↦ p.1.1 * (((BinaryIndex.homeomorphIoc p.1.2 : Set.Ioc (0 : ℝ) 1) : ℝ) : ℂ) from
      funext fun p ↦ by simp [tauS_apply]]
    exact (continuous_fst.comp continuous_subtype_val).mul (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (BinaryIndex.homeomorphIoc.continuous.comp
        (continuous_snd.comp continuous_subtype_val))))) _
  continuous_invFun := Continuous.subtype_mk (by
    refine (continuous_subtype_val.div (Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtype_val)) fun u ↦
        Complex.ofReal_ne_zero.mpr (mem_puncturedDiscX_iff_polar.mp u.2).1.ne').prodMk ?_
    rw [show (fun u : ↥puncturedDiscX ↦ (⟨invBinaryCoord ‖u.1‖⟩ : BinaryIndex)) =
      fun u ↦ BinaryIndex.homeomorphIoc.symm
        ⟨‖u.1‖, (mem_puncturedDiscX_iff_polar.mp u.2).1,
          (mem_puncturedDiscX_iff_polar.mp u.2).2.1⟩ from funext fun u ↦ by simp]
    exact BinaryIndex.homeomorphIoc.symm.continuous.comp
      ((continuous_norm.comp continuous_subtype_val).subtype_mk _)) fun u ↦ by
      obtain ⟨hpos, hle, hlt⟩ := mem_puncturedDiscX_iff_polar.mp u.2
      exact mem_tildeSTBinarySet_iff.mpr (mem_tildeSTSet_iff.mpr ⟨div_norm_mem_unitCircle hpos,
        fun h1 ↦ (binaryCoord_lt_one_half_iff _).mp
          ((binaryCoord_invBinaryCoord ⟨hpos, hle⟩).symm ▸ hlt h1)⟩)

/-- Evaluation of `tauS_homeomorph`. -/
@[simp]
theorem tauS_homeomorph_apply (p : ↥tildeSTBinarySet) :
    (tauS_homeomorph p : ℂ) = tauS (p.1.1, p.1.2.val) := by
  simp [tauS_homeomorph]

/-- `PhiS` is continuous on `puncturedDiscX`. -/
theorem continuousOn_PhiS : ContinuousOn PhiS puncturedDiscX := by
  have hpol : ContinuousOn (fun u : ℂ ↦ (‖u‖, u / (‖u‖ : ℂ))) puncturedDiscX :=
    continuous_norm.continuousOn.prodMk
      (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun u hu ↦ Complex.ofReal_ne_zero.mpr (mem_puncturedDiscX_iff_polar.mp hu).1.ne')
  exact (continuousOn_infH_binary_omegaParamSet.comp hpol fun _ hu ↦
    polar_mem_omegaParamSet hu).congr fun _ _ ↦ by simp [PhiS_apply]

end DomainsAndMaps

/-! ### 2. Half-Plane Image (`Lemma \ref{halfplaneimage}`, `\eqref{halfplanekernel}`) -/

section LemmaHalfPlaneImage

private lemma one_sub_mul_ne_zero_of_unitCircle_sdiff_one {z : ℂ}
    (hz : z ∈ unitCircleSet \ {1}) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - (t : ℂ) * z ≠ 0 := by
  rw [mul_comm]
  exact one_sub_mul_ne_zero_of_mem_slitOne
    (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz)) t ht.1 ht.2

/-- Equation `\eqref{halfplanekernel}`: for $z \in S^1 \setminus \{1\}$ and $t \in [0, 1]$,
$\mathrm{Re}\bigl((1 - t z)^{-1}\bigr) - \frac{1}{2} = \frac{1 - t^2}{2 |1 - t z|^2}$. -/
theorem re_inv_one_sub_mul_sub_half {z : ℂ} (hz : z ∈ unitCircleSet \ {1}) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - (t : ℂ) * z)⁻¹).re - 1 / 2 = (1 - t ^ 2) / (2 * ‖1 - (t : ℂ) * z‖ ^ 2) := by
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_unitCircleSet_iff.mp hz.1]; norm_num
    simpa [Complex.normSq_apply, sq] using hns
  have hnorm_sq : ‖1 - (t : ℂ) * z‖ ^ 2 = 1 - 2 * t * z.re + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_sub]
    nlinarith [hz_sq]
  have hne : ‖1 - (t : ℂ) * z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_mul_ne_zero_of_unitCircle_sdiff_one hz ht)
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hne]; linarith [hnorm_sq]

/-- For the constant-one index `fun _ ↦ 1`, `infH (fun _ ↦ 1) z = (1 - z)⁻¹` on `halfPlaneD`. -/
theorem infH_const_one_eq_inv {z : ℂ} (hz : z ∈ halfPlaneD) :
    infH (fun _ ↦ 1) z = (1 - z)⁻¹ := by
  have hpre (r : ℕ) : infPrefix (fun _ ↦ 1) (r + 1) = List.replicate (r + 1) 1 :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have ht1 := (tendstoLocallyUniformlyOn_finH_infPrefix_halfPlaneD (fun _ ↦ 1)).tendsto_at hz
  simp_rw [hpre] at ht1
  exact tendsto_nhds_unique ht1
    (tendstoLocallyUniformlyOn_finH_replicate_one_halfPlaneD.tendsto_at hz)

/-- On $S^1 \setminus \{1\}$, $\mathrm{Re}\, H_{\mathbf{k}}(z) \ge 1/2$, with equality if and only
if $\mathbf{k} = (1, 1, \ldots)$. -/
theorem re_infH_eq_one_half_iff (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ unitCircleSet \ {1}) :
    (1 / 2 : ℝ) ≤ (infH k z).re ∧ ((infH k z).re = 1 / 2 ↔ k = fun _ ↦ 1) := by
  have _ := isProbabilityMeasure_infMeasure k
  have hzD : z ∈ halfPlaneD := unitCircleSet_sub_one_subset_halfPlaneD hz
  have hz_slit : z ∈ slitOne := halfPlaneD_subset_slitOne hzD
  let g : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ) ^ 2) / (2 * ‖1 - ((t : ℝ) : ℂ) * z‖ ^ 2)
  have hden_ne (t : unitInterval) : 2 * ‖1 - ((t : ℝ) : ℂ) * z‖ ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_mul_ne_zero_of_unitCircle_sdiff_one hz t.2)))
  have hker_cont : Continuous fun t : unitInterval ↦ (1 - z * (t : ℝ))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun t ↦
      one_sub_mul_ne_zero_of_mem_slitOne hz_slit t t.2.1 t.2.2
  have hg_nn : ∀ t : unitInterval, 0 ≤ g t := fun t ↦
    div_nonneg (by nlinarith [t.2.1, t.2.2]) (by positivity)
  have hdiff : (infH k z).re - 1 / 2 = ∫ t : unitInterval, g t ∂(infMeasure k) := by
    rw [infH_eq_unitStieltjesTransform_slitOne k z hz_slit, Complex.unitStieltjesTransform_apply]
    have hre := integral_re (continuous_integrable hker_cont) (μ := infMeasure k)
    simp only [RCLike.re_to_complex] at hre
    rw [← hre, show (1 / 2 : ℝ) = ∫ _ : unitInterval, (1 / 2 : ℝ) ∂(infMeasure k) by
        simp [probReal_univ],
      ← integral_sub (continuous_integrable (by fun_prop : Continuous fun t : unitInterval ↦
        ((1 - z * (t : ℝ))⁻¹).re)) (integrable_const _)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simpa only [g, mul_comm z ((t : ℝ) : ℂ)] using re_inv_one_sub_mul_sub_half hz t.2
  refine ⟨by linarith [integral_nonneg (f := g) (μ := infMeasure k) hg_nn],
    ⟨fun hEq ↦ ?_, fun hk ↦ ?_⟩⟩
  · have hg_int : Integrable g (infMeasure k) :=
      continuous_integrable (Continuous.div (by fun_prop) (by fun_prop) hden_ne)
    have hae1 : ∀ᵐ t : unitInterval ∂(infMeasure k), (t : ℝ) = 1 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn) hg_int).mp
        (by linarith)] with t ht
      have hsq : (1 : ℝ) - (t : ℝ) ^ 2 = 0 := (div_eq_zero_iff.mp ht).resolve_right (hden_ne t)
      nlinarith [t.2.1, t.2.2]
    have hb1 : binaryCoord k = 1 := by
      rw [← infCoeffA_one_eq_binaryCoord k, ← integral_pow_infMeasure k 1]
      simp only [pow_one]; rw [integral_congr_ae hae1]; simp [probReal_univ]
    exact binaryCoord_injective (hb1.trans binaryCoord_const_one.symm)
  · subst hk; rw [infH_const_one_eq_inv hzD]
    have h1 := re_inv_one_sub_mul_sub_half hz (right_mem_Icc.mpr zero_le_one)
    simp only [Complex.ofReal_one, one_mul, one_pow, sub_self, zero_div] at h1; linarith

/-- **Lemma `\ref{halfplaneimage}` (interior half-plane)**: if $u \in X$ and $|u| < 1$, then
$\mathrm{Re}\,\Phi_{\mathcal{S}}(u) > 1/2$. -/
theorem one_half_lt_re_PhiS_of_norm_lt_one {u : ℂ} (hu : u ∈ puncturedDiscX) (hlt : ‖u‖ < 1) :
    (1 / 2 : ℝ) < (PhiS u).re := by
  obtain ⟨hpos, hle, hlt_half⟩ := mem_puncturedDiscX_iff_polar.mp hu
  rw [PhiS_apply]
  by_cases hz1 : u / (‖u‖ : ℂ) = 1
  · rw [hz1]
    have hk_adm : invBinaryCoord ‖u‖ ∈ admInfSet :=
      (binaryCoord_lt_one_half_iff _).mp
        ((binaryCoord_invBinaryCoord ⟨hpos, hle⟩).symm ▸ hlt_half hz1)
    linarith [one_lt_infH_one_of_mem_admInfSet hk_adm]
  · obtain ⟨hge, hiff⟩ :=
      re_infH_eq_one_half_iff (invBinaryCoord ‖u‖) ⟨div_norm_mem_unitCircle hpos, hz1⟩
    refine lt_of_le_of_ne hge fun hEq ↦ ?_
    have h1 : ‖u‖ = 1 := by
      rw [← binaryCoord_invBinaryCoord ⟨hpos, hle⟩, hiff.mp hEq.symm, binaryCoord_const_one]
    linarith

/-- **Lemma `\ref{halfplaneimage}` (boundary line)**: if $u \in X$ and $|u| = 1$, then
$\mathrm{Re}\,\Phi_{\mathcal{S}}(u) = 1/2$. -/
theorem re_PhiS_eq_one_half_of_norm_eq_one {u : ℂ} (hu : u ∈ puncturedDiscX) (h1 : ‖u‖ = 1) :
    (PhiS u).re = 1 / 2 := by
  obtain ⟨_, _, hlt_half⟩ := mem_puncturedDiscX_iff_polar.mp hu
  have hz : u / (‖u‖ : ℂ) ∈ unitCircleSet \ {1} :=
    ⟨mem_unitCircleSet_iff.mpr (by simp [h1]), fun h ↦ by linarith [hlt_half h]⟩
  rw [PhiS_apply, show invBinaryCoord ‖u‖ = fun _ ↦ 1 from by rw [h1, invBinaryCoord_one]]
  exact (re_infH_eq_one_half_iff (fun _ ↦ 1) hz).2.mpr rfl

/-- **Lemma `\ref{halfplaneimage}` (target inclusion)**: $\Phi_{\mathcal{S}}$ maps $X$ into
$\mathcal{H} \setminus \{1\}$. -/
theorem PhiS_mapsTo_rightHalfPlaneH_sdiff_one :
    Set.MapsTo PhiS puncturedDiscX (rightHalfPlaneH \ {1}) := by
  intro u hu
  obtain ⟨hpos, hle, hlt_half⟩ := mem_puncturedDiscX_iff_polar.mp hu
  refine ⟨mem_rightHalfPlaneH_iff.mpr ?_, fun hPhi1 ↦ ?_⟩
  · rcases lt_or_eq_of_le hle with hlt | h1
    · exact (one_half_lt_re_PhiS_of_norm_lt_one hu hlt).le
    · exact (re_PhiS_eq_one_half_of_norm_eq_one hu h1).ge
  · rw [PhiS_apply] at hPhi1
    by_cases hz1 : u / (‖u‖ : ℂ) = 1
    · rw [hz1] at hPhi1
      have hgt := one_lt_infH_one_of_mem_admInfSet ((binaryCoord_lt_one_half_iff _).mp
        ((binaryCoord_invBinaryCoord ⟨hpos, hle⟩).symm ▸ hlt_half hz1))
      rw [hPhi1, Complex.one_re] at hgt; exact lt_irrefl 1 hgt
    · have hz_circ : u / (‖u‖ : ℂ) ∈ unitCircleSet \ {1} := ⟨div_norm_mem_unitCircle hpos, hz1⟩
      have hz_ne0 : u / (‖u‖ : ℂ) ≠ 0 := fun h0 ↦ by
        have := mem_unitCircleSet_iff.mp hz_circ.1; rw [h0, norm_zero] at this; norm_num at this
      exact infF_ne_zero_of_mem_slitOne_ne_zero (invBinaryCoord ‖u‖)
        (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz_circ)) hz_ne0
        (by rw [infF_def, hPhi1, sub_self])

end LemmaHalfPlaneImage

/-! ### 3. Injectivity (`Proposition \ref{Phiinjective}`) -/

section PropositionPhiInjective

/-- At every nonreal point $z \in S^1 \setminus \{1\}$, the imaginary part of $H_{\mathbf{k}}(z)$
is nonzero. -/
theorem im_infH_ne_zero_of_im_ne_zero (k : ℕ → ℕ+) {z : ℂ} (hz : z ∈ unitCircleSet \ {1})
    (him : z.im ≠ 0) : (infH k z).im ≠ 0 := by
  rw [show (infH k z).im = (infF k z).im by simp [infF_def]]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hpos_conj := im_infF_pos_of_im_pos k (show 0 < (starRingEnd ℂ z).im by simp [hneg])
    rw [infF_map_conj k (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hz)),
      Complex.conj_im] at hpos_conj
    linarith
  · exact (im_infF_pos_of_im_pos k hpos).ne'

/-- At $z = -1$, $H_{\mathbf{k}}(-1)$ is real and lies in $[1/2, 1)$. -/
theorem infH_neg_one_mem_Ico (k : ℕ → ℕ+) :
    (infH k (-1)).im = 0 ∧ (infH k (-1)).re ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have _ := isProbabilityMeasure_infMeasure k
  have hneg1_circ : (-1 : ℂ) ∈ unitCircleSet \ {1} := ⟨by simp, by norm_num⟩
  have hneg1_slit : (-1 : ℂ) ∈ slitOne :=
    halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD hneg1_circ)
  have him0 : (infH k (-1)).im = 0 := by
    simpa using
      ((inStieltjesT_infH k).im_eq_zero_and_re_nonneg_of_lt_one (x := -1) (by norm_num)).1
  have hre_eq : (infH k (-1)).re = ∫ t : unitInterval, (1 + (t : ℝ))⁻¹ ∂(infMeasure k) := by
    rw [infH_eq_unitStieltjesTransform_slitOne k (-1) hneg1_slit,
      Complex.unitStieltjesTransform_apply]
    have hre := integral_re (f := fun t : unitInterval ↦ (1 - (-1 : ℂ) * (t : ℝ))⁻¹)
      (continuous_integrable (Continuous.inv₀ (by fun_prop) fun t ↦
        one_sub_mul_ne_zero_of_mem_slitOne hneg1_slit t t.2.1 t.2.2)) (μ := infMeasure k)
    simp only [RCLike.re_to_complex] at hre
    rw [← hre]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [show (1 - (-1 : ℂ) * (t : ℝ))⁻¹ = (((1 + (t : ℝ))⁻¹ : ℝ) : ℂ) by push_cast; ring_nf,
      Complex.ofReal_re]
  have hlt1 : (infH k (-1)).re < 1 := by
    rw [hre_eq]
    have hmono := integral_mono (μ := infMeasure k)
      (f := fun t : unitInterval ↦ (1 + (t : ℝ))⁻¹)
      (g := fun t : unitInterval ↦ (1 : ℝ) - (t : ℝ) / 2)
      (continuous_integrable (Continuous.inv₀ (by fun_prop) fun t ↦ by linarith [t.2.1]))
      (continuous_integrable (by fun_prop))
      fun t ↦ by
        dsimp only; rw [inv_le_iff_one_le_mul₀ (by linarith [t.2.1])]; nlinarith [t.2.1, t.2.2]
    have hsub : ∫ t : unitInterval, ((1 : ℝ) - (t : ℝ) / 2) ∂(infMeasure k) =
        1 - binaryCoord k / 2 := by
      rw [integral_sub (integrable_const 1)
          (continuous_integrable (continuous_subtype_val.div_const 2)),
        integral_div, ← infCoeffA_one_eq_binaryCoord k, ← integral_pow_infMeasure k 1]
      simp [probReal_univ]
    linarith [binaryCoord_pos k]
  exact ⟨him0, (re_infH_eq_one_half_iff k hneg1_circ).1, hlt1⟩

private lemma unitCircle_eq_neg_one_of_im_eq_zero {z : ℂ} (hz : z ∈ unitCircleSet \ {1})
    (him : z.im = 0) : z = -1 := by
  have hsq : z.re ^ 2 = 1 := by
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_unitCircleSet_iff.mp hz.1]; norm_num
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hns; exact hns
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd (Complex.ext h1 him) hz.2
  · exact Complex.ext (by simpa using hm1) (by simpa using him)

private lemma infH_one_ne_of_ne_one {k₁ k₂ : ℕ → ℕ+} (hk₁ : k₁ ∈ admInfSet) {z₂ : ℂ}
    (hz₂ : z₂ ∈ unitCircleSet \ {1}) : infH k₁ 1 ≠ infH k₂ z₂ := fun hEq ↦ by
  have hz₂_im : z₂.im = 0 := by
    by_contra hne
    exact im_infH_ne_zero_of_im_ne_zero k₂ hz₂ hne (by rw [← hEq, infH_one_im_eq_zero])
  have hz₂_neg := unitCircle_eq_neg_one_of_im_eq_zero hz₂ hz₂_im
  subst hz₂_neg
  have hgt := one_lt_infH_one_of_mem_admInfSet hk₁
  rw [hEq] at hgt; linarith [(infH_neg_one_mem_Ico k₂).2.2]

/-- **Proposition `\ref{Phiinjective}` (boundary-parameter form)**:
$(z, \mathbf{k}) \mapsto H_{\mathbf{k}}(z)$ is injective on `tildeSTSet`. -/
theorem injOn_etaS : Set.InjOn (fun p : ℂ × (ℕ → ℕ+) ↦ infH p.2 p.1) tildeSTSet := by
  rintro ⟨z₁, k₁⟩ hp₁ ⟨z₂, k₂⟩ hp₂ hEq
  dsimp only at hEq
  obtain ⟨hz₁, h1₁⟩ := mem_tildeSTSet_iff.mp hp₁
  obtain ⟨hz₂, h1₂⟩ := mem_tildeSTSet_iff.mp hp₂
  by_cases hze₁ : z₁ = 1 <;> by_cases hze₂ : z₂ = 1
  · subst hze₁ hze₂; exact Prod.ext rfl (injOn_infH_one_admInfSet (h1₁ rfl) (h1₂ rfl) hEq)
  · subst hze₁; exact (infH_one_ne_of_ne_one (h1₁ rfl) ⟨hz₂, hze₂⟩ hEq).elim
  · subst hze₂; exact (infH_one_ne_of_ne_one (h1₂ rfl) ⟨hz₁, hze₁⟩ hEq.symm).elim
  · have hk : k₁ = k₂ := by
      by_contra hne; exact infH_ne_of_ne hne ⟨hz₁, hze₁⟩ ⟨hz₂, hze₂⟩ hEq
    subst hk; exact Prod.ext (injOn_infH_unitCircle k₁ ⟨hz₁, hze₁⟩ ⟨hz₂, hze₂⟩ hEq) rfl

/-- **Proposition `\ref{Phiinjective}`**: $\Phi_{\mathcal{S}}$ is injective on $X$. -/
theorem injOn_PhiS : Set.InjOn PhiS puncturedDiscX := by
  intro u₁ hu₁ u₂ hu₂ hEq
  obtain ⟨p₁, hp₁, rfl⟩ := tauS_bijOn.surjOn hu₁
  obtain ⟨p₂, hp₂, rfl⟩ := tauS_bijOn.surjOn hu₂
  rw [PhiS_comp_tauS hp₁, PhiS_comp_tauS hp₂] at hEq
  exact congrArg tauS (injOn_etaS hp₁ hp₂ hEq)

end PropositionPhiInjective

/-! ### 4. Boundary Limits and Properness (`Proposition \ref{Phiproper}`) -/

section PropositionPhiProper

/-- Explicit logarithm formula $H_{(1)}(z) = -\frac{\log(1 - z)}{z}$ on $\mathcal{D} \setminus
\{0\}$. -/
theorem finH_singleton_one_eq_neg_log_div {z : ℂ} (hz : z ∈ halfPlaneD) (hz0 : z ≠ 0) :
    finH [1] z = -Complex.log (1 - z) / z := by
  rw [finH_eq_integral_sigmaDensity (List.cons_ne_nil 1 []) z (halfPlaneD_subset_slitOne hz),
    sigmaDensity_singleton_one]
  simp only [Complex.ofReal_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hslit : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 1 - (t : ℂ) * z ∈ Complex.slitPlane := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; refine Or.inl ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hzre : z.re < 1 := mem_halfPlaneD_iff.mp hz
    rcases le_or_gt z.re 0 with _ | _ <;> nlinarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -Complex.log (1 - (s : ℂ) * z) / z)
        ((1 : ℂ) / (1 - (t : ℂ) * z)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * z) (-z) t := by
      simpa using (hasDerivAt_const t (1 : ℂ)).fun_sub
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z)
    have hq :=
      (((Complex.hasDerivAt_log (hslit t ht)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        t hlin).neg.div_const z
    have hden : 1 - (t : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    have heq : -((ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (1 - (t : ℂ) * z)⁻¹)) (-z)) / z =
        (1 : ℂ) / (1 - (t : ℂ) * z) := by
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hz0, hden]
    rwa [heq] at hq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
      Complex.slitPlane_ne_zero (hslit t ht)).intervalIntegrable)]
  simp [Complex.log_one]

private lemma exp_I_mul_mem_unitCircle_sdiff_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Complex.exp (Complex.I * θ) ∈ unitCircleSet \ {1} := by
  refine ⟨mem_unitCircleSet_iff.mpr (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ),
    fun h1 ↦ ?_⟩
  have him : (Complex.exp (Complex.I * θ)).im = 0 := by rw [h1]; simp
  rw [mul_comm, Complex.exp_ofReal_mul_I_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne' him

/-- Blowup at the exceptional index `twoOnesInf = (2, 1, 1, ...)`:
$\|F_{(2, 1^\infty)}(e^{i\theta})\| \to +\infty$ as $\theta \to 0^+$. -/
theorem tendsto_norm_infF_twoOnesInf_atTop :
    Tendsto (fun θ : ℝ ↦ ‖infF twoOnesInf (Complex.exp (Complex.I * θ))‖) (𝓝[>] 0) atTop := by
  have heq_finH : Set.EqOn (infH twoOnesInf) (finH [1]) halfPlaneD := by
    simpa [infPrefix_zero] using infH_eq_finH_of_eventually_one (k₀ := twoOnesInf) (m := 0)
      (p_last := 1) (by rw [twoOnesInf_zero]; rfl) fun j hj ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact twoOnesInf_succ d
  have h1_sub_tend : Tendsto (fun θ : ℝ ↦ ‖1 - Complex.exp (Complex.I * θ)‖)
      (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((by fun_prop : Continuous fun θ : ℝ ↦
        ‖1 - Complex.exp (Complex.I * θ)‖).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
          exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            (exp_I_mul_mem_unitCircle_sdiff_one hθ).2 h.symm))
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_sub_tend)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hexp_circ := exp_I_mul_mem_unitCircle_sdiff_one hθ
  have hexp_D := unitCircleSet_sub_one_subset_halfPlaneD hexp_circ
  have hH_norm : ‖infH twoOnesInf (Complex.exp (Complex.I * θ))‖ =
      ‖Complex.log (1 - Complex.exp (Complex.I * θ))‖ := by
    rw [heq_finH hexp_D, finH_singleton_one_eq_neg_log_div hexp_D (Complex.exp_ne_zero _),
      norm_div, norm_neg, mem_unitCircleSet_iff.mp hexp_circ.1, div_one]
  have hre_le : -Real.log ‖1 - Complex.exp (Complex.I * θ)‖ ≤
      ‖Complex.log (1 - Complex.exp (Complex.I * θ))‖ := by
    rw [← Complex.log_re]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have htri := norm_sub_norm_le (infH twoOnesInf (Complex.exp (Complex.I * θ))) (1 : ℂ)
  rw [norm_one (α := ℂ), ← infF_def] at htri
  simp only [Function.comp_apply]; linarith

/-- As $u_j \in X$ tends to $0$, $\Phi_{\mathcal{S}}(u_j) \to 1$. -/
theorem tendsto_PhiS_of_tendsto_zero {u : ℕ → ℂ} (hu : ∀ j, u j ∈ puncturedDiscX)
    (hlim : Tendsto u atTop (𝓝 0)) : Tendsto (fun j ↦ PhiS (u j)) atTop (𝓝 1) := by
  let b : ℕ → ℝ := fun j ↦ ‖u j‖
  let k : ℕ → ℕ → ℕ+ := fun j ↦ invBinaryCoord (b j)
  let z : ℕ → ℂ := fun j ↦ u j / (b j : ℂ)
  have hb_tend : Tendsto b atTop (𝓝 0) := by
    simpa [b, Function.comp_def] using (continuous_norm.tendsto 0).comp hlim
  have hk0_top : Tendsto (fun j ↦ (k j 0 : ℕ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro N
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (hb_tend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ N)))
    refine ⟨J, fun j hj ↦ ?_⟩; by_contra hlt
    have hb_ge : ((2 : ℝ)⁻¹) ^ (k j 0 : ℕ) ≤ b j := by
      have hbc := binaryCoord_eq_pow_mul_one_add (k j)
      rw [binaryCoord_invBinaryCoord ⟨(mem_puncturedDiscX_iff_polar.mp (hu j)).1,
        (mem_puncturedDiscX_iff_polar.mp (hu j)).2.1⟩] at hbc
      have hpos : 0 < binaryCoord (fun i ↦ k j (i + 1)) := binaryCoord_pos _
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k j 0 : ℕ)]
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
      (Nat.le_of_lt (not_le.mp hlt))
    linarith [hJ j hj]
  have hsum2 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2 := by
    simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
        (add_left_injective 2)
  set C : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).comp ((tendsto_sub_atTop_nat 3).comp hk0_top)).mul_const C)
  filter_upwards [hk0_top.eventually (eventually_ge_atTop 3)] with j hj
  have hkj_adm : k j ∈ admInfSet := mem_admInfSet_iff.mpr ⟨by omega, fun hEq ↦ by
    have : (k j 0 : ℕ) = 2 := by rw [hEq, twoOnesInf_zero]; rfl
    omega⟩
  have hzj_norm : ‖z j‖ = 1 :=
    mem_unitCircleSet_iff.mp (div_norm_mem_unitCircle (mem_puncturedDiscX_iff_polar.mp (hu j)).1)
  have hseries := hasSum_infH_of_mem_admInfSet_of_mem_closedUnitDisc hkj_adm
    (mem_closedUnitDisc_iff.mpr hzj_norm.le)
  have hPhi_sub : PhiS (u j) - 1 =
      ∑' n : ℕ, (infCoeffA (k j) (n + 1) : ℂ) * (z j) ^ (n + 1) := by
    rw [PhiS_apply]; change infH (k j) (z j) - 1 = _
    rw [← hseries.tsum_eq, hseries.summable.tsum_eq_zero_add, pow_zero, mul_one, infCoeffA_zero,
      Complex.ofReal_one, add_sub_cancel_left]
  have hterm_le (n : ℕ) : ‖(infCoeffA (k j) (n + 1) : ℂ) * (z j) ^ (n + 1)‖ ≤
      ((2 : ℝ)⁻¹) ^ ((k j 0 : ℕ) - 3) * (1 / ((n : ℝ) + 2) ^ 2) := by
    rw [norm_mul, norm_pow, hzj_norm, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (infCoeffA_pos _ _).le]
    have h1 := infCoeffA_le_inv_pow_sub_one (k j) (n + 1)
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring] at h1
    refine h1.trans ?_
    rw [show (k j 0 : ℕ) - 1 = ((k j 0 : ℕ) - 3) + 2 by omega, pow_add, inv_pow, one_div, one_div,
      ← mul_inv]
    exact inv_anti₀ (mul_pos (pow_pos (by norm_num) _) (sq_pos_of_pos (by positivity)))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) (sq_nonneg _))
  have hnorm_sum : Summable fun n : ℕ ↦ ‖(infCoeffA (k j) (n + 1) : ℂ) * (z j) ^ (n + 1)‖ :=
    (hsum2.mul_left (((2 : ℝ)⁻¹) ^ ((k j 0 : ℕ) - 3))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hterm_le
  rw [Real.norm_of_nonneg (norm_nonneg _), hPhi_sub]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans <|
    (hnorm_sum.tsum_le_tsum hterm_le (hsum2.mul_left _)).trans_eq (by rw [tsum_mul_left, inv_pow])

private lemma tendsto_norm_infF_atTop_of_ge_half {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun θ : ℝ ↦ ‖infF (invBinaryCoord b₀) (Complex.exp (Complex.I * θ))‖)
      (𝓝[>] 0) atTop := by
  rcases eq_or_lt_of_le hb₀.1 with rfl | hgt
  · rw [invBinaryCoord_one_half]; exact tendsto_norm_infF_twoOnesInf_atTop
  · have hrev : revLexInf (invBinaryCoord b₀) twoOnesInf := by
      have hbc : binaryCoord (invBinaryCoord b₀) = b₀ :=
        binaryCoord_invBinaryCoord ⟨by linarith, hb₀.2⟩
      rcases revLexInf_trichotomous (invBinaryCoord b₀) twoOnesInf with h | hEq | h
      · exact h
      · rw [hEq, binaryCoord_twoOnesInf] at hbc; linarith
      · have hlt := binaryCoord_lt_of_revLexInf h; rw [hbc, binaryCoord_twoOnesInf] at hlt; linarith
    refine tendsto_atTop_mono' _ ?_ tendsto_norm_infF_twoOnesInf_atTop
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact (norm_lt_and_arg_lt_infF_of_revLexInf hrev hθ).1.le

private lemma norm_infF_exp_le_of_abs_arg_lt {b : ℝ} {z : ℂ} (hp : (b, z) ∈ omegaParamSet)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) Real.pi) (harg : |z.arg| < θ₀) :
    ‖infF (invBinaryCoord b) (Complex.exp (Complex.I * θ₀))‖ ≤ ‖infF (invBinaryCoord b) z‖ := by
  let k := invBinaryCoord b
  by_cases hz1 : z = 1
  · subst hz1
    have hb_oo : b ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ((mem_omegaParamSet_iff.mp hp).resolve_left fun ⟨_, hz⟩ ↦ hz.2 rfl).1
    have ht_path : Tendsto (fun θ : ℝ ↦ (b, Complex.exp (Complex.I * θ)))
        (𝓝[>] 0) (𝓝[omegaParamSet] (b, (1 : ℂ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((by fun_prop : Continuous fun θ : ℝ ↦
          (b, Complex.exp (Complex.I * θ))).tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
            exact mem_omegaParamSet_iff.mpr (Or.inl ⟨⟨hb_oo.1, hb_oo.2.le.trans (by norm_num)⟩,
              exp_I_mul_mem_unitCircle_sdiff_one hθ⟩))
    have ht_norm : Tendsto (fun θ : ℝ ↦ ‖infF k (Complex.exp (Complex.I * θ))‖)
        (𝓝[>] 0) (𝓝 ‖infF k 1‖) := by
      simpa only [Function.comp_def, infF_def] using
        (((continuousOn_infH_binary_omegaParamSet (b, 1) hp).tendsto.comp ht_path).sub_const
          (1 : ℂ)).norm
    refine ge_of_tendsto ht_norm ?_
    filter_upwards [Ioo_mem_nhdsGT hθ₀.1] with θ hθ
    exact (strictAntiOn_norm_infF k ⟨hθ.1, hθ.2.trans hθ₀.2⟩ hθ₀ hθ.2).le
  · have hz_circ : z ∈ unitCircleSet \ {1} :=
      ((mem_omegaParamSet_iff.mp hp).resolve_right fun ⟨_, h1⟩ ↦ hz1 h1).2
    have hexp_arg : Complex.exp (Complex.I * z.arg) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rw [mem_unitCircleSet_iff.mp hz_circ.1, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
    rcases lt_or_gt_of_ne (show z.arg ≠ 0 from fun h0 ↦ hz1 (by rw [← hexp_arg, h0]; simp))
      with hneg | hpos
    · have hconj : Complex.exp (Complex.I * (-z.arg : ℝ)) = starRingEnd ℂ z := by
        conv_rhs => rw [← hexp_arg, ← Complex.exp_conj]
        simp [mul_comm]
      rw [show ‖infF k z‖ = ‖infF k (Complex.exp (Complex.I * (-z.arg : ℝ)))‖ by
        rw [hconj, infF_map_conj k (halfPlaneD_subset_slitOne
          (unitCircleSet_sub_one_subset_halfPlaneD hz_circ)), Complex.norm_conj]]
      exact (strictAntiOn_norm_infF k ⟨neg_pos.mpr hneg, by linarith [abs_of_neg hneg, hθ₀.2]⟩
        hθ₀ (by linarith [abs_of_neg hneg])).le
    · rw [← hexp_arg]
      exact (strictAntiOn_norm_infF k ⟨hpos, (abs_of_pos hpos ▸ harg).trans hθ₀.2⟩ hθ₀
        (abs_of_pos hpos ▸ harg)).le

/-- Along the deleted slit $[1/2, 1]$, if $u_j \in X$ converges to $b_0 \in [1/2, 1]$, then
$\|\Phi_{\mathcal{S}}(u_j)\| \to +\infty$. -/
theorem tendsto_norm_PhiS_atTop_of_tendsto_slit {b₀ : ℝ} (hb₀ : b₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    {u : ℕ → ℂ} (hu : ∀ j, u j ∈ puncturedDiscX) (hlim : Tendsto u atTop (𝓝 (b₀ : ℂ))) :
    Tendsto (fun j ↦ ‖PhiS (u j)‖) atTop atTop := by
  let b : ℕ → ℝ := fun j ↦ ‖u j‖
  let z : ℕ → ℂ := fun j ↦ u j / (b j : ℂ)
  have hb₀_pos : 0 < b₀ := by linarith [hb₀.1]
  have hb_tend : Tendsto b atTop (𝓝 b₀) := by
    simpa only [b, Function.comp_def, Complex.norm_real, Real.norm_of_nonneg hb₀_pos.le] using
      (continuous_norm.tendsto (b₀ : ℂ)).comp hlim
  have hz_tend : Tendsto z atTop (𝓝 1) := by
    have hdiv := hlim.div ((Complex.continuous_ofReal.tendsto b₀).comp hb_tend)
      (Complex.ofReal_ne_zero.mpr hb₀_pos.ne')
    change Tendsto (fun j ↦ u j / (b j : ℂ)) atTop (𝓝 ((b₀ : ℂ) / (b₀ : ℂ))) at hdiv
    simpa [z, div_self (Complex.ofReal_ne_zero.mpr hb₀_pos.ne')] using hdiv
  have harg_tend : Tendsto (fun j ↦ |(z j).arg|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.arg_one] using
      (continuous_abs.tendsto (Complex.arg 1)).comp
        ((Complex.continuousAt_arg (Or.inl (by simp) : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp
          hz_tend)
  rw [tendsto_atTop_atTop]; intro M
  let M' : ℝ := max M 0 + 1
  have h1M' : 1 ≤ M' := by dsimp [M']; linarith [le_max_right M 0]
  have hMle : M ≤ M' := by dsimp [M']; linarith [le_max_left M 0]
  obtain ⟨θ₀, hθ₀, hθ₀_gt⟩ :=
    ((Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun _ h ↦ h).and
      ((tendsto_norm_infF_atTop_of_ge_half hb₀).eventually (eventually_gt_atTop (2 * M')))).exists
  let w₀ : ℂ := Complex.exp (Complex.I * θ₀)
  have hw₀_circ : w₀ ∈ unitCircleSet \ {1} := exp_I_mul_mem_unitCircle_sdiff_one hθ₀
  have ht_pair : Tendsto (fun j ↦ (b j, w₀)) atTop (𝓝[omegaParamSet] (b₀, w₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hb_tend.prodMk_nhds tendsto_const_nhds)
      (Eventually.of_forall fun j ↦ mem_omegaParamSet_iff.mpr (Or.inl
        ⟨⟨(mem_puncturedDiscX_iff_polar.mp (hu j)).1,
          (mem_puncturedDiscX_iff_polar.mp (hu j)).2.1⟩, hw₀_circ⟩))
  have ht_w₀ : Tendsto (fun j ↦ ‖infF (invBinaryCoord (b j)) w₀‖) atTop
      (𝓝 ‖infF (invBinaryCoord b₀) w₀‖) := by
    simpa only [Function.comp_def, infF_def] using
      (((continuousOn_infH_binary_omegaParamSet (b₀, w₀)
        (mem_omegaParamSet_iff.mpr (Or.inl ⟨⟨hb₀_pos, hb₀.2⟩, hw₀_circ⟩))).tendsto.comp
          ht_pair).sub_const (1 : ℂ)).norm
  have hMlt : M' + 1 < ‖infF (invBinaryCoord b₀) w₀‖ := by linarith
  obtain ⟨J, hJ⟩ := eventually_atTop.mp
    ((ht_w₀.eventually (Ioi_mem_nhds hMlt)).and (harg_tend.eventually (Iio_mem_nhds hθ₀.1)))
  refine ⟨J, fun j hj ↦ ?_⟩
  obtain ⟨hgt, harg⟩ := hJ j hj
  have hcomp := norm_infF_exp_le_of_abs_arg_lt (polar_mem_omegaParamSet (hu j)) hθ₀ harg
  have htri : ‖infF (invBinaryCoord (b j)) (z j)‖ - 1 ≤ ‖PhiS (u j)‖ := by
    rw [PhiS_apply, infF_def]
    linarith [norm_sub_le (infH (invBinaryCoord (b j)) (z j)) (1 : ℂ), norm_one (α := ℂ)]
  linarith

/-- Preimages under `PhiS` of compact subsets of $\mathcal{H} \setminus \{1\}$ are compact in
$X$. -/
theorem isCompact_preimage_PhiS {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ rightHalfPlaneH \ {1}) : IsCompact (puncturedDiscX ∩ PhiS ⁻¹' K) := by
  rw [isCompact_iff_isSeqCompact]; intro u hu
  have hdisc_cpt : IsCompact closedUnitDisc := by
    rw [closedUnitDisc_def]; exact isCompact_closedBall 0 1
  obtain ⟨u₀, hu₀_disc, φ, hφ_mono, hφ_tend⟩ := hdisc_cpt.isSeqCompact fun j ↦
    mem_closedUnitDisc_iff.mpr (mem_puncturedDiscX_iff.mp (hu j).1).1
  have hu₀_X : u₀ ∈ puncturedDiscX := by
    rw [mem_puncturedDiscX_iff]
    refine ⟨mem_closedUnitDisc_iff.mp hu₀_disc, fun h0 ↦ ?_, fun ⟨him, hre1, hre2⟩ ↦ ?_⟩
    · subst h0
      exact (hKsub (hK.isClosed.mem_of_tendsto
        (tendsto_PhiS_of_tendsto_zero (fun j ↦ (hu (φ j)).1) hφ_tend)
        (Eventually.of_forall fun j ↦ (hu (φ j)).2))).2 rfl
    · rw [show u₀ = (u₀.re : ℂ) from Complex.ext rfl him] at hφ_tend
      obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
      obtain ⟨j, hj⟩ := ((tendsto_norm_PhiS_atTop_of_tendsto_slit ⟨hre1, hre2⟩
        (fun j ↦ (hu (φ j)).1) hφ_tend).eventually (eventually_gt_atTop C)).exists
      have hle : ‖PhiS (u (φ j))‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC (hu (φ j)).2
      linarith
  have hPhi_lim : Tendsto (fun j ↦ PhiS (u (φ j))) atTop (𝓝 (PhiS u₀)) :=
    (continuousOn_PhiS u₀ hu₀_X).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Eventually.of_forall fun j ↦ (hu (φ j)).1))
  exact ⟨u₀, ⟨hu₀_X, hK.isClosed.mem_of_tendsto hPhi_lim
    (Eventually.of_forall fun j ↦ (hu (φ j)).2)⟩, φ, hφ_mono, hφ_tend⟩

/-- **Proposition `\ref{Phiproper}`**: $\Phi_{\mathcal{S}} : X \to \mathcal{H} \setminus \{1\}$
is a proper continuous map. -/
theorem isProperMap_PhiS :
    IsProperMap
      (fun u : ↥puncturedDiscX ↦
        (⟨PhiS u.1, PhiS_mapsTo_rightHalfPlaneH_sdiff_one u.2⟩ :
          ↥(rightHalfPlaneH \ ({1} : Set ℂ)))) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(continuousOn_iff_continuous_domRestrict.mp continuousOn_PhiS).subtype_mk _,
    fun K hK ↦ ?_⟩
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have hEq : Subtype.val ''
      ((fun u : ↥puncturedDiscX ↦
        (⟨PhiS u.1, PhiS_mapsTo_rightHalfPlaneH_sdiff_one u.2⟩ :
          ↥(rightHalfPlaneH \ ({1} : Set ℂ)))) ⁻¹' K) =
      puncturedDiscX ∩ PhiS ⁻¹' (Subtype.val '' K) := by
    ext x; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    refine ⟨fun ⟨⟨a, ha⟩, hmem, heq⟩ ↦ by
        dsimp only at heq; subst heq
        exact ⟨ha, ⟨⟨PhiS a, PhiS_mapsTo_rightHalfPlaneH_sdiff_one ha⟩, hmem, rfl⟩⟩,
      fun ⟨hx, ⟨w, hwK, hwEq⟩⟩ ↦ ⟨⟨x, hx⟩, ?_, rfl⟩⟩
    rwa [show (⟨PhiS x, PhiS_mapsTo_rightHalfPlaneH_sdiff_one hx⟩ :
      ↥(rightHalfPlaneH \ ({1} : Set ℂ))) = w from Subtype.ext hwEq.symm]
  rw [hEq]
  exact isCompact_preimage_PhiS (hK.image continuous_subtype_val) fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.2

end PropositionPhiProper

/-! ### 5. Main Correspondence Theorem (`Theorem \ref{one}`, `\eqref{cotformula}`) -/

section TheoremOne

/-- Equation `\eqref{cotformula}`: for $\theta \in \mathbb{R}$ with $e^{i\theta} \neq 1$,
$\frac{1}{1 - e^{i\theta}} = \frac{1}{2} + \frac{i}{2}\cot\frac{\theta}{2}$. -/
theorem inv_one_sub_exp_I_mul_eq {θ : ℝ} (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    (1 - Complex.exp (Complex.I * θ))⁻¹ =
      (1 / 2 : ℂ) + (Complex.I / 2) * (Real.cot (θ / 2) : ℂ) := by
  have hcos_2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ θ two_ne_zero] at h
  have hsin_ne : Real.sin (θ / 2) ≠ 0 := fun h0 ↦ hθ <| by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_2, hsin_2,
      h0]
    simp
  refine inv_eq_of_mul_eq_one_right ?_
  let s : ℂ := (Real.sin (θ / 2) : ℝ)
  let c : ℂ := (Real.cos (θ / 2) : ℝ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  have hsc : s ^ 2 + c ^ 2 = 1 := by dsimp [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hexp : Complex.exp (Complex.I * θ) = (1 - 2 * s ^ 2) + Complex.I * (2 * s * c) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_2, hsin_2,
      mul_comm Complex.I]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, s, c]
  rw [hexp, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  change (1 - ((1 - 2 * s ^ 2) + Complex.I * (2 * s * c))) * (1 / 2 + Complex.I / 2 * (c / s)) = 1
  field_simp [hs_ne]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination 2 * s * hsc - 2 * s * c ^ 2 * hI

private lemma convex_lt_linear (f : ℂ →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {w : ℂ | c < f w} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]

/-- The punctured open right half-plane $\mathcal{H}^o \setminus \{1\}$ is connected. -/
theorem isConnected_openRightHalfPlaneHo_sdiff_one :
    IsConnected (openRightHalfPlaneHo \ {1}) := by
  let A : Set ℂ := {w : ℂ | 1 / 2 < w.re} ∩ {w : ℂ | 0 < w.im}
  let B : Set ℂ := {w : ℂ | 1 / 2 < w.re} ∩ {w : ℂ | 0 < -w.im}
  let C : Set ℂ := {w : ℂ | 1 < w.re}
  let D : Set ℂ := {w : ℂ | 1 / 2 < w.re} ∩ {w : ℂ | -1 < -w.re}
  have hre := convex_lt_linear Complex.reLm (1 / 2)
  have hA : IsPreconnected A := (hre.inter (convex_lt_linear Complex.imLm 0)).isPreconnected
  have hB : IsPreconnected B := (hre.inter (convex_lt_linear (-Complex.imLm) 0)).isPreconnected
  have hC : IsPreconnected C := (convex_lt_linear Complex.reLm 1).isPreconnected
  have hD : IsPreconnected D := (hre.inter (convex_lt_linear (-Complex.reLm) (-1))).isPreconnected
  have hEq : openRightHalfPlaneHo \ {1} = ((A ∪ C) ∪ B) ∪ D := by
    ext w
    simp only [Set.mem_sdiff, mem_openRightHalfPlaneHo_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_inter_iff, A, B, C, D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy w.im 0 with hneg | him0 | hpos
      · exact Or.inl (Or.inr ⟨hre, by linarith⟩)
      · rcases lt_trichotomy w.re 1 with hlt | hre1 | hgt
        · exact Or.inr ⟨hre, by linarith⟩
        · exact absurd (Complex.ext hre1 him0) hne
        · exact Or.inl (Or.inl (Or.inr hgt))
      · exact Or.inl (Or.inl (Or.inl ⟨hre, hpos⟩))
    · rintro (((⟨hre, hpos⟩ | hgt) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
      · exact ⟨hre, fun h1 ↦ by rw [h1] at hpos; simp at hpos⟩
      · exact ⟨by linarith, fun h1 ↦ by rw [h1] at hgt; simp at hgt⟩
      · exact ⟨hre, fun h1 ↦ by rw [h1] at hneg; simp at hneg⟩
      · exact ⟨hre, fun h1 ↦ by rw [h1] at hlt; simp at hlt⟩
  have hAC : IsPreconnected (A ∪ C) :=
    hA.union (2 + Complex.I) ⟨by norm_num, by norm_num⟩
      (show (1 : ℝ) < (2 + Complex.I).re by simp) hC
  have hACB : IsPreconnected ((A ∪ C) ∪ B) :=
    hAC.union (2 - Complex.I) (Or.inr (show (1 : ℝ) < (2 - Complex.I).re by simp))
      ⟨by norm_num, by norm_num⟩ hB
  have hACBD : IsPreconnected (((A ∪ C) ∪ B) ∪ D) :=
    hACB.union (3 / 4 + Complex.I) (Or.inl (Or.inl ⟨by norm_num, by norm_num⟩))
      ⟨by norm_num, by norm_num⟩ hD
  exact ⟨⟨2, mem_openRightHalfPlaneHo_iff.mpr (by norm_num), by norm_num⟩, hEq ▸ hACBD⟩

/-- **Theorem `\ref{one}` (interior surjectivity)**:
$\Phi_{\mathcal{S}}(X^o) = \mathcal{H}^o \setminus \{1\}$. -/
theorem PhiS_image_openPuncturedDiscXo :
    PhiS '' openPuncturedDiscXo = openRightHalfPlaneHo \ {1} := by
  let S : Set ℂ := PhiS '' openPuncturedDiscXo
  let Y : Set ℂ := openRightHalfPlaneHo \ {1}
  have hsub : S ⊆ Y := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨huX, hlt⟩ := mem_openPuncturedDiscXo_iff_mem_puncturedDiscX.mp hu
    exact ⟨mem_openRightHalfPlaneHo_iff.mpr (one_half_lt_re_PhiS_of_norm_lt_one huX hlt),
      (PhiS_mapsTo_rightHalfPlaneH_sdiff_one huX).2⟩
  have hopen : IsOpen S :=
    isOpen_openPuncturedDiscXo.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (continuousOn_PhiS.mono openPuncturedDiscXo_subset_puncturedDiscX)
      (injOn_PhiS.mono openPuncturedDiscXo_subset_puncturedDiscX) rfl
  have hclosed : Y ∩ closure S ⊆ S := by
    rintro w ⟨hwY, hwcl⟩
    obtain ⟨v, hvS, hv_tend⟩ := mem_closure_iff_seq_limit.mp hwcl
    choose u hu_mem hu_eq using hvS
    have hPhi_tend : Tendsto (fun j ↦ PhiS (u j)) atTop (𝓝 w) := by
      simpa only [hu_eq] using hv_tend
    have hK_sub : insert w (Set.range (fun j ↦ PhiS (u j))) ⊆ rightHalfPlaneH \ {1} := by
      rintro y (rfl | ⟨j, rfl⟩)
      · exact ⟨openRightHalfPlaneHo_subset_rightHalfPlaneH hwY.1, hwY.2⟩
      · exact PhiS_mapsTo_rightHalfPlaneH_sdiff_one
          (openPuncturedDiscXo_subset_puncturedDiscX (hu_mem j))
    obtain ⟨u₀, ⟨hu₀X, _⟩, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_preimage_PhiS hPhi_tend.isCompact_insert_range hK_sub).isSeqCompact fun j ↦
        ⟨openPuncturedDiscXo_subset_puncturedDiscX (hu_mem j), Set.mem_insert_of_mem w ⟨j, rfl⟩⟩
    have hPhi_sub : Tendsto (fun j ↦ PhiS (u (φ j))) atTop (𝓝 (PhiS u₀)) :=
      (continuousOn_PhiS u₀ hu₀X).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
          (Eventually.of_forall fun j ↦ openPuncturedDiscXo_subset_puncturedDiscX (hu_mem (φ j))))
    have hPhi_eq : PhiS u₀ = w :=
      tendsto_nhds_unique hPhi_sub (hPhi_tend.comp hφ_mono.tendsto_atTop)
    have hlt1 : ‖u₀‖ < 1 := lt_of_le_of_ne (mem_puncturedDiscX_iff.mp hu₀X).1 fun h1 ↦ by
      have hre1 := re_PhiS_eq_one_half_of_norm_eq_one hu₀X h1
      rw [hPhi_eq] at hre1; linarith [mem_openRightHalfPlaneHo_iff.mp hwY.1]
    exact ⟨u₀, mem_openPuncturedDiscXo_iff_mem_puncturedDiscX.mpr ⟨hu₀X, hlt1⟩, hPhi_eq⟩
  have hne : (Y ∩ S).Nonempty := by
    have hm : (-1 / 2 : ℂ) ∈ openPuncturedDiscXo :=
      mem_openPuncturedDiscXo_iff.mpr
        ⟨⟨by norm_num, by norm_num⟩, fun ⟨_, hre, _⟩ ↦ by norm_num at hre⟩
    exact ⟨PhiS (-1 / 2), hsub ⟨-1 / 2, hm, rfl⟩, ⟨-1 / 2, hm, rfl⟩⟩
  refine Set.Subset.antisymm hsub
    (isConnected_openRightHalfPlaneHo_sdiff_one.2.subset_left_of_subset_union hopen
      isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ hwS hnot ↦ hnot (subset_closure hwS))
      (fun w hw ↦ by
        by_cases hcl : w ∈ closure S
        · exact Or.inl (hclosed ⟨hw, hcl⟩)
        · exact Or.inr hcl) hne)

/-- **Theorem `\ref{one}` (boundary surjectivity)**:
$\Phi_{\mathcal{S}}(S^1 \setminus \{1\}) = \{w \in \mathbb{C} \mid \mathrm{Re}\, w = 1/2\}$. -/
theorem PhiS_image_unitCircle_sdiff_one :
    PhiS '' (unitCircleSet \ {1}) = {w : ℂ | w.re = 1 / 2} := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    exact re_PhiS_eq_one_half_of_norm_eq_one
      (unitCircleSet_sdiff_one_subset_puncturedDiscX hu) (mem_unitCircleSet_iff.mp hu.1)
  · intro hw; change w.re = 1 / 2 at hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; norm_num at hw
    let u : ℂ := 1 - w⁻¹
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        nlinarith [hw]
      have heq_norm : ‖w - 1‖ = ‖w‖ := by nlinarith [norm_nonneg (w - 1), norm_nonneg w, hsq]
      rw [show u = (w - 1) / w by dsimp [u]; field_simp [hw_ne], norm_div, heq_norm,
        div_self (norm_ne_zero_iff.mpr hw_ne)]
    have hu_circ : u ∈ unitCircleSet \ {1} :=
      ⟨mem_unitCircleSet_iff.mpr hu_norm, fun h1 ↦ hw_ne (inv_eq_zero.mp (sub_eq_self.mp h1))⟩
    refine ⟨u, hu_circ, ?_⟩
    rw [PhiS_apply, hu_norm, Complex.ofReal_one, div_one, invBinaryCoord_one,
      infH_const_one_eq_inv (unitCircleSet_sub_one_subset_halfPlaneD hu_circ)]
    simp [u]

/-- **Theorem `\ref{one}` (bijectivity of `\Phi_{\mathcal{S}}`)**:
$\Phi_{\mathcal{S}}$ is a bijection from $X$ onto $\mathcal{H} \setminus \{1\}$. -/
theorem PhiS_bijOn : Set.BijOn PhiS puncturedDiscX (rightHalfPlaneH \ {1}) := by
  refine ⟨PhiS_mapsTo_rightHalfPlaneH_sdiff_one, injOn_PhiS, fun w ⟨hwH, hw1⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le (mem_rightHalfPlaneH_iff.mp hwH) with hgt | heq
  · have hwY : w ∈ openRightHalfPlaneHo \ {1} := ⟨mem_openRightHalfPlaneHo_iff.mpr hgt, hw1⟩
    rw [← PhiS_image_openPuncturedDiscXo] at hwY
    obtain ⟨u, hu, rfl⟩ := hwY; exact ⟨u, openPuncturedDiscXo_subset_puncturedDiscX hu, rfl⟩
  · have hwL : w ∈ {z : ℂ | z.re = 1 / 2} := heq.symm
    rw [← PhiS_image_unitCircle_sdiff_one] at hwL
    obtain ⟨u, hu, rfl⟩ := hwL; exact ⟨u, unitCircleSet_sdiff_one_subset_puncturedDiscX hu, rfl⟩

/-- **Theorem `\ref{one}` (bijectivity of `\eta_{\mathcal{S}}`)**:
$(z, \mathbf{k}) \mapsto H_{\mathbf{k}}(z)$ is a bijection from $\widetilde{\mathcal{ST}}$ onto
$\mathcal{H} \setminus \{1\}$. -/
theorem etaS_bijOn :
    Set.BijOn (fun p : ℂ × (ℕ → ℕ+) ↦ infH p.2 p.1) tildeSTSet (rightHalfPlaneH \ {1}) :=
  (PhiS_bijOn.comp tauS_bijOn).congr fun _ hp ↦ PhiS_comp_tauS hp

/-- **Theorem `\ref{one}` (homeomorphism `\Phi_{\mathcal{S}}`)**:
$\Phi_{\mathcal{S}} : X \simeq_t \mathcal{H} \setminus \{1\}$ is a homeomorphism. -/
def PhiS_homeomorph : ↥puncturedDiscX ≃ₜ ↥(rightHalfPlaneH \ ({1} : Set ℂ)) where
  toEquiv := PhiS_bijOn.equiv
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp continuousOn_PhiS).subtype_mk _
  continuous_invFun := continuous_iff_isClosed.mpr fun s hs ↦ by
    have hEq : PhiS_bijOn.equiv.invFun ⁻¹' s =
        (fun u : ↥puncturedDiscX ↦
          (⟨PhiS u.1, PhiS_mapsTo_rightHalfPlaneH_sdiff_one u.2⟩ :
            ↥(rightHalfPlaneH \ ({1} : Set ℂ)))) '' s := by
      ext y
      refine ⟨fun hy ↦ ⟨PhiS_bijOn.equiv.invFun y, hy,
          Subtype.ext (congrArg Subtype.val (PhiS_bijOn.equiv.right_inv y))⟩,
        fun ⟨u, hu, heq⟩ ↦ ?_⟩
      have hfu : (⟨PhiS u.1, PhiS_mapsTo_rightHalfPlaneH_sdiff_one u.2⟩ :
          ↥(rightHalfPlaneH \ ({1} : Set ℂ))) = PhiS_bijOn.equiv.toFun u := Subtype.ext rfl
      rw [← heq, Set.mem_preimage]; dsimp only; rw [hfu, PhiS_bijOn.equiv.left_inv u]; exact hu
    rw [hEq]; exact isProperMap_PhiS.isClosedMap s hs

/-- Evaluation of `PhiS_homeomorph`. -/
@[simp]
theorem PhiS_homeomorph_apply (u : ↥puncturedDiscX) :
    (PhiS_homeomorph u : ℂ) = PhiS u.1 := by
  rw [PhiS_homeomorph]; rfl

/-- **Theorem `\ref{one}` (homeomorphism `\eta_{\mathcal{S}}`)**:
the correspondence $\eta_{\mathcal{S}} : \widetilde{\mathcal{ST}} \simeq_t
\mathcal{H} \setminus \{1\}$ is a homeomorphism. -/
def etaS_homeomorph : ↥tildeSTBinarySet ≃ₜ ↥(rightHalfPlaneH \ ({1} : Set ℂ)) :=
  tauS_homeomorph.trans PhiS_homeomorph

/-- Evaluation of `etaS_homeomorph`. -/
@[simp]
theorem etaS_homeomorph_apply (p : ↥tildeSTBinarySet) :
    (etaS_homeomorph p : ℂ) = infH p.1.2.val p.1.1 := by
  rw [etaS_homeomorph, Homeomorph.trans_apply, PhiS_homeomorph_apply, tauS_homeomorph_apply,
    PhiS_comp_tauS p.2]

end TheoremOne

/-! ### 6. Real Slice at $z = -1$ (`Corollary \ref{minusone}`) -/

section CorollaryMinusOne

/-- At $z = -1$, $H_{\mathbf{k}}(-1)$ equals the iterated limit of finite star partial sums. -/
theorem infH_neg_one_eq_iterated_lim (k : ℕ → ℕ+) :
    infH k (-1) =
      Filter.limUnder Filter.atTop
        (fun r ↦ Filter.limUnder Filter.atTop
          (fun N ↦ partialStarSum (infPrefix k (r + 1)) (-1) N)) := by
  have hneg1_circ : (-1 : ℂ) ∈ unitCircleSet \ {1} := ⟨by simp, by norm_num⟩
  have hinner (r : ℕ) :
      Filter.limUnder Filter.atTop (fun N ↦ partialStarSum (infPrefix k (r + 1)) (-1) N) =
        finH (infPrefix k (r + 1)) (-1) :=
    (tendsto_partialStarSum_unitCircle (infPrefix_succ_ne_nil k r) hneg1_circ).limUnder_eq
  simp_rw [hinner]
  exact ((tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k).tendsto_at
    (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD
      hneg1_circ))).limUnder_eq.symm

/-- **Corollary `\ref{minusone}` (`infH` form)**:
$\mathbf{k} \mapsto \mathrm{Re}\, H_{\mathbf{k}}(-1)$ is a bijection from
$(\mathbb{Z}^+)^\infty$ onto $[1/2, 1)$. -/
theorem etaNegOne_bijOn :
    Set.BijOn (fun k : ℕ → ℕ+ ↦ (infH k (-1)).re) Set.univ (Set.Ico (1 / 2 : ℝ) 1) := by
  refine ⟨fun k _ ↦ (infH_neg_one_mem_Ico k).2, fun k₁ _ k₂ _ hEq ↦ ?_, fun x hx ↦ ?_⟩
  · have hC : infH k₁ (-1) = infH k₂ (-1) :=
      Complex.ext hEq ((infH_neg_one_mem_Ico k₁).1.trans (infH_neg_one_mem_Ico k₂).1.symm)
    have hmem (k : ℕ → ℕ+) : ((-1 : ℂ), k) ∈ tildeSTSet :=
      mem_tildeSTSet_iff.mpr ⟨by simp, fun h ↦ absurd h (by norm_num)⟩
    exact congrArg Prod.snd (injOn_etaS (hmem k₁) (hmem k₂) hC)
  · have hx_mem : (x : ℂ) ∈ rightHalfPlaneH \ {1} :=
      ⟨mem_rightHalfPlaneH_iff.mpr (by simpa using hx.1),
        fun h1 ↦ hx.2.ne (Complex.ofReal_inj.mp (by simpa using h1))⟩
    obtain ⟨⟨z, k⟩, hp, hval⟩ := etaS_bijOn.surjOn hx_mem
    dsimp only at hval
    obtain ⟨hz_circ, hz1_imp⟩ := mem_tildeSTSet_iff.mp hp
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by
      subst h1; have hgt := one_lt_infH_one_of_mem_admInfSet (hz1_imp rfl)
      rw [hval, Complex.ofReal_re] at hgt; linarith [hx.2]
    have hz_im : z.im = 0 := by
      by_contra hne
      exact im_infH_ne_zero_of_im_ne_zero k ⟨hz_circ, hz_ne1⟩ hne
        (by rw [hval, Complex.ofReal_im])
    have hz_neg1 := unitCircle_eq_neg_one_of_im_eq_zero ⟨hz_circ, hz_ne1⟩ hz_im
    subst hz_neg1
    exact ⟨k, Set.mem_univ k, by dsimp only; rw [hval, Complex.ofReal_re]⟩

/-- **Corollary `\ref{minusone}` (iterated-limit form)**: the alternating multiple zeta-star
correspondence
$\mathbf{k} \mapsto \lim_{r \to \infty} \sum_{n_1 \ge \cdots \ge n_r \ge 1}
\frac{(-1)^{n_1 - 1}}{n_1^{k_1} \cdots n_r^{k_r}}$
is a bijection from $(\mathbb{Z}^+)^\infty$ onto $[1/2, 1)$. -/
theorem etaNegOne_iteratedLim_bijOn :
    Set.BijOn
      (fun k : ℕ → ℕ+ ↦
        Filter.limUnder Filter.atTop
          (fun r ↦ Filter.limUnder Filter.atTop
            (fun N ↦ (partialStarSum (infPrefix k (r + 1)) (-1) N).re)))
      Set.univ (Set.Ico (1 / 2 : ℝ) 1) := by
  have hneg1_circ : (-1 : ℂ) ∈ unitCircleSet \ {1} := ⟨by simp, by norm_num⟩
  refine etaNegOne_bijOn.congr fun k _ ↦ ?_
  have hinner (r : ℕ) :
      Filter.limUnder Filter.atTop
          (fun N ↦ (partialStarSum (infPrefix k (r + 1)) (-1) N).re) =
        (finH (infPrefix k (r + 1)) (-1)).re :=
    ((Complex.continuous_re.tendsto _).comp
      (tendsto_partialStarSum_unitCircle (infPrefix_succ_ne_nil k r) hneg1_circ)).limUnder_eq
  simp_rw [hinner]
  exact ((Complex.continuous_re.tendsto _).comp
    ((tendstoLocallyUniformlyOn_finH_infPrefix_slitOne k).tendsto_at
      (halfPlaneD_subset_slitOne (unitCircleSet_sub_one_subset_halfPlaneD
        hneg1_circ)))).limUnder_eq.symm

end CorollaryMinusOne

end Papers.arxiv_2609_03653

end
