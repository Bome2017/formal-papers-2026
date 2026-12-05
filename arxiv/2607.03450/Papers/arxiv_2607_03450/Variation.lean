module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Riesz $(p, \alpha)$-Variation, Oscillation, and $p$-Continuity Modulus

Formalizes oscillation, interval families, Riesz $(p, \alpha)$-variation $\mathcal{V}_p^\alpha$,
extended Hölder seminorms, embeddings with Wiener $p$-variation and Hölder spaces, lower
semicontinuity, the modulus of $p$-continuity, and counterexamples documenting the parameter
conditions in the Lipschitz estimate of Lind and Barza (`PolyaSzegoNew.tex`).

## Main declarations

- `eOsc`, `osc`, `eOscENN`: extended and real oscillation on subsets of `ℝ`, plus `ℝ≥0∞`-valued
  `eOscENN`, with `eOsc_eq_ofReal_sSup_sub_sInf`, `eOsc_Ioo_eq_Icc_of_continuousOn`,
  `eOscENN_comp_ofReal`, `eOsc_abs_le`, and `eOscENN_Icc_eq_sub_of_antitoneOn`.
- `IsIntervalFamily`, `IsIntervalFamily.sum_length_le`: finite non-overlapping interval families
  in `[a, b]` and total-length bound via Lebesgue measure.
- `eRieszVariation`, `eRieszVariationENN`, `rieszVariation`, `MemRieszBV`: Riesz
  $(p, \alpha)$-variation, Minkowski subadditivity, bridge at $\alpha = 0$ to `ePVariationOn` and
  `pVariationSeminorm`, and monotone/antitone evaluations.
- `eHolderSeminorm`, `MemHolderOn`, `eRieszVariation_le_mul_eHolderSeminorm`,
  `eHolderSeminorm_le_eRieszVariation`, `MemRieszBV.continuousOn`: Hölder seminorm equivalence
  with `HolderOnWith` and fractional embeddings.
- `eRieszVariation_le_liminf_of_tendsto`, `eRieszVariation_le_of_tendsto`,
  `eRieszVariation_zero_le_of_embedding`, `MemRieszBV.of_embedding`: pointwise lower
  semicontinuity and fractional-to-Wiener embedding.
- `ePModulus`, `pModulus`, `ePModulusENN`, `ePModulus_le_liminf_of_tendsto`, `ePModulus_add_le`,
  `ePModulus_le_of_lipschitz`: modulus of $p$-continuity and its analytic properties.
- `eRieszVariation_le_of_lipschitz`, `counterexample_mainTeoEq2`,
  `counterexample_lipschitz_shift_neg`: sharp Lipschitz variation bound `ε (b - a)^{1 - α}` and
  explicit counterexamples to the unshifted and `ε (b - a)^{1/p}` bounds.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`:
- Section 1 (`p-alpha-var`), Section 2.2 (`contProp`, `semicontinuityLem`), Section 3
  (`verySimplePS` monotone formula, `mainTeoEq2` erratum and repair), Section 4 (`embedding`,
  `pmodDef`).

## Formalization notes

See `README.md#formalization-notes` for details of the `ε (b - a)^{1/p}` bound on intervals
of length exceeding `1` (`counterexample_mainTeoEq2`) and the unnormalized Lipschitz shift
(`counterexample_lipschitz_shift_neg`). All results are proved under standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03450

/-! ### Private helpers -/

private lemma sum_rpow_le_rpow_sum_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) : (∑ i ∈ s, g i ^ r) ≤ (∑ i ∈ s, g i) ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

private lemma finset_sum_iSup_le {ι : Type*} {κ : ι → Type*} [∀ i, Nonempty (κ i)]
    (s : Finset ι) (F : ∀ i, κ i → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : ∀ c : ∀ i, κ i, ∑ i ∈ s, F i (c i) ≤ B) :
    ∑ i ∈ s, (⨆ x : κ i, F i x) ≤ B := by
  classical
  have hsum : ∑ i ∈ s, (⨆ x : κ i, F i x) ≤ ⨆ c : ∀ i, κ i, ∑ i ∈ s, F i (c i) := by
    clear hB
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact le_iSup_of_le (fun i ↦ Classical.arbitrary (κ i)) le_rfl
    | @insert i s his ih =>
      rw [Finset.sum_insert his]
      refine (add_le_add le_rfl ih).trans (ENNReal.iSup_add_iSup_le fun x c ↦ ?_)
      let c' : ∀ j, κ j := fun j ↦ if hj : j = i then hj ▸ x else c j
      have hci : F i x = F i (c' i) := by simp [c']
      have hcs : ∑ j ∈ s, F j (c j) = ∑ j ∈ s, F j (c' j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ his (h ▸ hj)
          simp [c', hji]
      rw [hci, hcs, ← Finset.sum_insert (f := fun j ↦ F j (c' j)) his]
      exact le_iSup (fun c : ∀ j, κ j ↦ ∑ j ∈ insert i s, F j (c j)) c'
  exact hsum.trans (iSup_le hB)

private lemma ennreal_tsub_add_tsub_le {w x y z : ℝ≥0∞}
    (hwx : w ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) + (x - w) ≤ z - w := by
  rcases eq_or_ne z ⊤ with rfl | hz
  · rcases eq_or_ne w ⊤ with rfl | hw
    · have hx : x = ⊤ := top_unique hwx
      have hy : y = ⊤ := top_unique (hx ▸ hxy)
      subst hx; subst hy; simp
    · rw [ENNReal.top_sub hw]; exact le_top
  · calc (z - y) + (x - w) ≤ (z - x) + (x - w) := add_le_add_left (tsub_le_tsub_left hxy z) _
      _ = z - w := tsub_add_tsub_cancel (hxy.trans hyz) hwx

/-! ### Oscillation -/

/-- Extended oscillation of `f : ℝ → ℝ` on `E : Set ℝ` in `ℝ≥0∞`. -/
noncomputable def eOsc (f : ℝ → ℝ) (E : Set ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ E, ⨆ y ∈ E, edist (f x) (f y)

/-- Explicit unfolding of `eOsc`. -/
theorem eOsc_def (f : ℝ → ℝ) (E : Set ℝ) :
    eOsc f E = ⨆ x ∈ E, ⨆ y ∈ E, edist (f x) (f y) := by rfl

/-- Real-valued oscillation of `f : ℝ → ℝ` on `E : Set ℝ`. -/
noncomputable def osc (f : ℝ → ℝ) (E : Set ℝ) : ℝ :=
  (eOsc f E).toReal

/-- Explicit unfolding of `osc`. -/
theorem osc_def (f : ℝ → ℝ) (E : Set ℝ) : osc f E = (eOsc f E).toReal := by rfl

/-- `osc f E` is always nonnegative. -/
theorem osc_nonneg (f : ℝ → ℝ) (E : Set ℝ) : 0 ≤ osc f E :=
  ENNReal.toReal_nonneg

/-- Extended oscillation of an `ℝ≥0∞`-valued function `f` on `E : Set ℝ`. -/
noncomputable def eOscENN (f : ℝ → ℝ≥0∞) (E : Set ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ E, ⨆ y ∈ E, (f x - f y) + (f y - f x)

/-- Explicit unfolding of `eOscENN`. -/
theorem eOscENN_def (f : ℝ → ℝ≥0∞) (E : Set ℝ) :
    eOscENN f E = ⨆ x ∈ E, ⨆ y ∈ E, (f x - f y) + (f y - f x) := by rfl

/-- Pointwise extended distance on `E` is bounded above by `eOsc f E`. -/
theorem edist_le_eOsc {f : ℝ → ℝ} {E : Set ℝ} {x y : ℝ} (hx : x ∈ E) (hy : y ∈ E) :
    edist (f x) (f y) ≤ eOsc f E := by
  rw [eOsc_def]
  exact le_iSup_of_le x (le_iSup_of_le hx
    (le_iSup_of_le y (le_iSup (fun _ : y ∈ E ↦ edist (f x) (f y)) hy)))

/-- Upper-bound characterization of `eOsc f E ≤ B`. -/
theorem eOsc_le_iff {f : ℝ → ℝ} {E : Set ℝ} {B : ℝ≥0∞} :
    eOsc f E ≤ B ↔ ∀ x ∈ E, ∀ y ∈ E, edist (f x) (f y) ≤ B := by
  rw [eOsc_def]
  exact ⟨fun h x hx y hy ↦ (le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le y (le_iSup (fun _ : y ∈ E ↦ edist (f x) (f y)) hy)))).trans h,
    fun h ↦ iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ h x hx y hy⟩

/-- Domain monotonicity of `eOsc`. -/
theorem eOsc_mono (f : ℝ → ℝ) {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂) :
    eOsc f E₁ ≤ eOsc f E₂ :=
  eOsc_le_iff.mpr fun _ hx _ hy ↦ edist_le_eOsc (hE hx) (hE hy)

/-- `eOsc` on the empty set is `0`. -/
@[simp, grind =] theorem eOsc_empty (f : ℝ → ℝ) : eOsc f ∅ = 0 := by
  simp [eOsc_def]

/-- `eOsc` on a subsingleton set is `0`. -/
theorem eOsc_subsingleton (f : ℝ → ℝ) {E : Set ℝ} (hE : E.Subsingleton) : eOsc f E = 0 :=
  nonpos_iff_eq_zero.mp <| eOsc_le_iff.mpr fun x hx y hy ↦ by rw [hE hx hy, edist_self]

/-- `eOsc` of a constant function is `0`. -/
@[simp] theorem eOsc_const (c : ℝ) (E : Set ℝ) : eOsc (fun _ ↦ c) E = 0 :=
  nonpos_iff_eq_zero.mp <| eOsc_le_iff.mpr fun _ _ _ _ ↦ by simp

/-- Pointwise negation leaves `eOsc` invariant. -/
@[simp, grind =] theorem eOsc_neg (f : ℝ → ℝ) (E : Set ℝ) : eOsc (-f) E = eOsc f E := by
  rw [eOsc_def, eOsc_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    edist_neg_neg _ _

/-- Adding a constant leaves `eOsc` invariant. -/
@[simp] theorem eOsc_add_const (f : ℝ → ℝ) (c : ℝ) (E : Set ℝ) :
    eOsc (fun x ↦ f x + c) E = eOsc f E := by
  rw [eOsc_def, eOsc_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    edist_add_right _ _ c

/-- Subtracting a constant leaves `eOsc` invariant. -/
@[simp] theorem eOsc_sub_const (f : ℝ → ℝ) (c : ℝ) (E : Set ℝ) :
    eOsc (fun x ↦ f x - c) E = eOsc f E := by
  simpa only [sub_eq_add_neg] using eOsc_add_const f (-c) E

/-- Triangle inequality for `eOsc` under pointwise addition. -/
theorem eOsc_add_le (f g : ℝ → ℝ) (E : Set ℝ) :
    eOsc (f + g) E ≤ eOsc f E + eOsc g E := by
  refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
  calc edist (f x + g x) (f y + g y)
      ≤ edist (f x) (f y) + edist (g x) (g y) := edist_add_add_le (f x) (g x) (f y) (g y)
    _ ≤ eOsc f E + eOsc g E := add_le_add (edist_le_eOsc hx hy) (edist_le_eOsc hx hy)

/-- `eOscENN` upper-bound characterization. -/
theorem eOscENN_le_iff {f : ℝ → ℝ≥0∞} {E : Set ℝ} {B : ℝ≥0∞} :
    eOscENN f E ≤ B ↔ ∀ x ∈ E, ∀ y ∈ E, (f x - f y) + (f y - f x) ≤ B := by
  rw [eOscENN_def]
  exact ⟨fun h x hx y hy ↦ (le_iSup_of_le x (le_iSup_of_le hx
      (le_iSup_of_le y (le_iSup (fun _ : y ∈ E ↦ (f x - f y) + (f y - f x)) hy)))).trans h,
    fun h ↦ iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ h x hx y hy⟩

/-- Pointwise bound by `eOscENN`. -/
theorem tsub_add_tsub_le_eOscENN {f : ℝ → ℝ≥0∞} {E : Set ℝ} {x y : ℝ}
    (hx : x ∈ E) (hy : y ∈ E) : (f x - f y) + (f y - f x) ≤ eOscENN f E := by
  rw [eOscENN_def]
  exact le_iSup_of_le x (le_iSup_of_le hx
    (le_iSup_of_le y (le_iSup (fun _ : y ∈ E ↦ (f x - f y) + (f y - f x)) hy)))

/-- Domain monotonicity of `eOscENN`. -/
theorem eOscENN_mono (f : ℝ → ℝ≥0∞) {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂) :
    eOscENN f E₁ ≤ eOscENN f E₂ :=
  eOscENN_le_iff.mpr fun _ hx _ hy ↦ tsub_add_tsub_le_eOscENN (hE hx) (hE hy)

/-- `eOscENN` on the empty set is `0`. -/
@[simp, grind =] theorem eOscENN_empty (f : ℝ → ℝ≥0∞) : eOscENN f ∅ = 0 := by
  simp [eOscENN_def]

private lemma eOscENN_ofReal_eq_eOsc {f : ℝ → ℝ} {E : Set ℝ} (hf : ∀ x ∈ E, 0 ≤ f x) :
    eOscENN (fun x ↦ ENNReal.ofReal (f x)) E = eOsc f E := by
  rw [eOscENN_def, eOsc_def]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
  rcases le_total (f x) (f y) with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add,
      ← ENNReal.ofReal_sub _ (hf x hx), edist_dist, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero,
      ← ENNReal.ofReal_sub _ (hf y hy), edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr h)]

/-- `eOscENN` of `fun x ↦ ENNReal.ofReal |f x|` equals `eOsc` of `fun x ↦ |f x|`. -/
theorem eOscENN_comp_ofReal (f : ℝ → ℝ) (E : Set ℝ) :
    eOscENN (fun x ↦ ENNReal.ofReal |f x|) E = eOsc (fun x ↦ |f x|) E :=
  eOscENN_ofReal_eq_eOsc fun _ _ ↦ abs_nonneg _

/-- Taking absolute values does not increase `eOsc`. -/
theorem eOsc_abs_le (f : ℝ → ℝ) (E : Set ℝ) :
    eOsc (fun x ↦ |f x|) E ≤ eOsc f E := by
  refine eOsc_le_iff.mpr fun x hx y hy ↦ (le_trans ?_ (edist_le_eOsc hx hy))
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub (f x) (f y))

/-- On a nonempty set with bounded image, `eOsc f E` equals
`ENNReal.ofReal (sSup (f '' E) - sInf (f '' E))`. -/
theorem eOsc_eq_ofReal_sSup_sub_sInf {f : ℝ → ℝ} {E : Set ℝ} (hE : E.Nonempty)
    (hba : BddAbove (f '' E)) (hbb : BddBelow (f '' E)) :
    eOsc f E = ENNReal.ofReal (sSup (f '' E) - sInf (f '' E)) := by
  have himg : (f '' E).Nonempty := hE.image f
  have hle : eOsc f E ≤ ENNReal.ofReal (sSup (f '' E) - sInf (f '' E)) := by
    refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · exact sub_le_sub (le_csSup hba (mem_image_of_mem f hx))
        (csInf_le hbb (mem_image_of_mem f hy))
    · exact sub_le_sub (le_csSup hba (mem_image_of_mem f hy))
        (csInf_le hbb (mem_image_of_mem f hx))
  have hne : eOsc f E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm hle (ENNReal.ofReal_le_of_le_toReal ?_)
  refine sub_le_iff_le_add.mpr (csSup_le himg ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hlow : f x - (eOsc f E).toReal ≤ sInf (f '' E) := by
    refine le_csInf himg ?_
    rintro _ ⟨y, hy, rfl⟩
    have hxy : ENNReal.ofReal (f x - f y) ≤ eOsc f E := by
      refine le_trans ?_ (edist_le_eOsc hx hy)
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    linarith [(ENNReal.ofReal_le_iff_le_toReal hne).mp hxy]
  linarith

/-- For `u < v` and `f` continuous on `[u, v]`, `eOsc` on `(u, v)` equals `eOsc` on `[u, v]`. -/
theorem eOsc_Ioo_eq_Icc_of_continuousOn {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Icc u v)) :
    eOsc f (Ioo u v) = eOsc f (Icc u v) := by
  refine le_antisymm (eOsc_mono f Ioo_subset_Icc_self) (eOsc_le_iff.mpr fun x hx y hy ↦ ?_)
  have hcl : Icc u v = closure (Ioo u v) := (closure_Ioo huv.ne).symm
  have hx_nb : (𝓝[Ioo u v] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hx)
  have hy_nb : (𝓝[Ioo u v] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl ▸ hy)
  have hfx : Tendsto f (𝓝[Ioo u v] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
  have hfy : Tendsto f (𝓝[Ioo u v] y) (𝓝 (f y)) :=
    (hf y hy).mono_left (nhdsWithin_mono y Ioo_subset_Icc_self)
  have htend : Tendsto (fun p : ℝ × ℝ ↦ edist (f p.1) (f p.2))
      (𝓝[Ioo u v] x ×ˢ 𝓝[Ioo u v] y) (𝓝 (edist (f x) (f y))) :=
    (hfx.comp tendsto_fst).edist (hfy.comp tendsto_snd)
  have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioo u v] x ×ˢ 𝓝[Ioo u v] y, p.1 ∈ Ioo u v :=
    tendsto_fst.eventually eventually_mem_nhdsWithin
  have hev2 : ∀ᶠ p : ℝ × ℝ in 𝓝[Ioo u v] x ×ˢ 𝓝[Ioo u v] y, p.2 ∈ Ioo u v :=
    tendsto_snd.eventually eventually_mem_nhdsWithin
  exact le_of_tendsto htend ((hev1.and hev2).mono fun p hp ↦ edist_le_eOsc hp.1 hp.2)

/-- For an antitone function `g : ℝ → ℝ≥0∞` on `[u, v]` (`u ≤ v`),
`eOscENN g [u, v] = g u - g v`. -/
theorem eOscENN_Icc_eq_sub_of_antitoneOn {g : ℝ → ℝ≥0∞} {u v : ℝ} (huv : u ≤ v)
    (hg : AntitoneOn g (Icc u v)) :
    eOscENN g (Icc u v) = g u - g v := by
  refine le_antisymm ?_ ?_
  · refine eOscENN_le_iff.mpr fun x hx y hy ↦ ?_
    rcases le_total x y with hxy | hyx
    · rw [tsub_eq_zero_of_le (hg hx hy hxy), add_zero]
      exact tsub_le_tsub (hg (left_mem_Icc.mpr huv) hx hx.1)
        (hg hy (right_mem_Icc.mpr huv) hy.2)
    · rw [tsub_eq_zero_of_le (hg hy hx hyx), zero_add]
      exact tsub_le_tsub (hg (left_mem_Icc.mpr huv) hy hy.1)
        (hg hx (right_mem_Icc.mpr huv) hx.2)
  · exact le_self_add.trans
      (tsub_add_tsub_le_eOscENN (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv))

/-! ### Interval families and Riesz $(p, \alpha)$-variation -/

/-- A finite family of non-overlapping open intervals `(u j, v j)` contained in `[a, b]`. -/
def IsIntervalFamily (a b : ℝ) {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  (∀ j, a ≤ u j ∧ u j < v j ∧ v j ≤ b) ∧ Pairwise (fun j k ↦ v j ≤ u k ∨ v k ≤ u j)

/-- Explicit unfolding of `IsIntervalFamily`. -/
theorem isIntervalFamily_def (a b : ℝ) {n : ℕ} (u v : Fin n → ℝ) :
    IsIntervalFamily a b u v ↔
      (∀ j, a ≤ u j ∧ u j < v j ∧ v j ≤ b) ∧ Pairwise (fun j k ↦ v j ≤ u k ∨ v k ≤ u j) :=
  Iff.rfl

namespace IsIntervalFamily

lemma lt {a b : ℝ} {n : ℕ} {u v : Fin n → ℝ} (h : IsIntervalFamily a b u v) (j : Fin n) :
    u j < v j :=
  (h.1 j).2.1

lemma Icc_subset_Icc {a b : ℝ} {n : ℕ} {u v : Fin n → ℝ} (h : IsIntervalFamily a b u v)
    (j : Fin n) : Icc (u j) (v j) ⊆ Icc a b :=
  Set.Icc_subset_Icc (h.1 j).1 (h.1 j).2.2

lemma pairwise_disjoint_Ioo {a b : ℝ} {n : ℕ} {u v : Fin n → ℝ}
    (h : IsIntervalFamily a b u v) :
    Pairwise (Function.onFun Disjoint fun j ↦ Ioo (u j) (v j)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  rcases h.2 hjk with hle | hle
  · exact not_lt_of_ge hle (hxk.1.trans hxj.2)
  · exact not_lt_of_ge hle (hxj.1.trans hxk.2)

/-- The total length of a non-overlapping interval family in `[a, b]` is at most `b - a`. -/
theorem sum_length_le {a b : ℝ} (hab : a ≤ b) {n : ℕ} {u v : Fin n → ℝ}
    (h : IsIntervalFamily a b u v) :
    ∑ j : Fin n, (v j - u j) ≤ b - a := by
  have hnonneg : ∀ j : Fin n, 0 ≤ v j - u j := fun j ↦ sub_nonneg.mpr (h.lt j).le
  have hvol : ENNReal.ofReal (∑ j : Fin n, (v j - u j)) ≤ ENNReal.ofReal (b - a) := by
    calc ENNReal.ofReal (∑ j : Fin n, (v j - u j))
        = ∑ j : Fin n, ENNReal.ofReal (v j - u j) :=
          ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnonneg j
      _ = ∑ j ∈ (Finset.univ : Finset (Fin n)), volume (Ioo (u j) (v j)) :=
          Finset.sum_congr rfl fun j _ ↦ (Real.volume_Ioo).symm
      _ = volume (⋃ j ∈ (Finset.univ : Finset (Fin n)), Ioo (u j) (v j)) :=
          (measure_biUnion_finset
            (fun j _ k _ hjk ↦ h.pairwise_disjoint_Ioo hjk)
            fun _ _ ↦ measurableSet_Ioo).symm
      _ ≤ volume (Icc a b) := by
          simp only [Finset.mem_univ, iUnion_true]
          exact measure_mono (iUnion_subset fun j ↦ Ioo_subset_Icc_self.trans (h.Icc_subset_Icc j))
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hvol

private lemma sorted_mono {a b : ℝ} {n : ℕ} {u v : Fin n → ℝ}
    (h : IsIntervalFamily a b u v) :
    ∀ ⦃j k : Fin n⦄, j < k → v (Tuple.sort u j) ≤ u (Tuple.sort u k) := by
  intro j k hjk
  have hne : Tuple.sort u j ≠ Tuple.sort u k := (Tuple.sort u).injective.ne hjk.ne
  rcases h.2 hne with hle | hle
  · exact hle
  · exfalso
    have hlt : u (Tuple.sort u k) < v (Tuple.sort u k) := h.lt (Tuple.sort u k)
    have hum : u (Tuple.sort u j) ≤ u (Tuple.sort u k) := Tuple.monotone_sort u hjk.le
    linarith

end IsIntervalFamily

/-- Extended Riesz $(p, \alpha)$-variation of `f : ℝ → ℝ` on `[a, b]` in `ℝ≥0∞`. -/
noncomputable def eRieszVariation (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
    ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p)

/-- Explicit unfolding of `eRieszVariation`. -/
theorem eRieszVariation_def (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eRieszVariation p α f a b =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n,
          (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) := by
  rfl

/-- Extended Riesz $(p, \alpha)$-variation of `f : ℝ → ℝ≥0∞` on `[a, b]`. -/
noncomputable def eRieszVariationENN (p α : ℝ) (f : ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ :=
  (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
    ∑ j : Fin n,
      (eOscENN f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p)

/-- Explicit unfolding of `eRieszVariationENN`. -/
theorem eRieszVariationENN_def (p α : ℝ) (f : ℝ → ℝ≥0∞) (a b : ℝ) :
    eRieszVariationENN p α f a b =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n,
          (eOscENN f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) := by
  rfl

/-- Real-valued Riesz $(p, \alpha)$-variation of `f : ℝ → ℝ` on `[a, b]`. -/
noncomputable def rieszVariation (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (eRieszVariation p α f a b).toReal

/-- Explicit unfolding of `rieszVariation`. -/
theorem rieszVariation_def (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    rieszVariation p α f a b = (eRieszVariation p α f a b).toReal := by rfl

/-- `rieszVariation` is always nonnegative. -/
theorem rieszVariation_nonneg (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    0 ≤ rieszVariation p α f a b := ENNReal.toReal_nonneg

/-- Membership in the Riesz space $\mathcal{BV}_p^\alpha([a, b])$. -/
def MemRieszBV (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eRieszVariation p α f a b ≠ ⊤

/-- Characterization of `MemRieszBV` as `eRieszVariation p α f a b ≠ ⊤`. -/
@[simp, grind =] theorem memRieszBV_iff {p α : ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    MemRieszBV p α f a b ↔ eRieszVariation p α f a b ≠ ⊤ := Iff.rfl

/-- Characterization of `MemRieszBV` as `eRieszVariation p α f a b < ⊤`. -/
theorem memRieszBV_iff_lt_top {p α : ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    MemRieszBV p α f a b ↔ eRieszVariation p α f a b < ⊤ := lt_top_iff_ne_top.symm

/-- `MemRieszBV` implies `eRieszVariation < ⊤`. -/
theorem MemRieszBV.lt_top {p α : ℝ} {f : ℝ → ℝ} {a b : ℝ} (hf : MemRieszBV p α f a b) :
    eRieszVariation p α f a b < ⊤ := lt_top_iff_ne_top.mpr hf

/-- For nonnegative `f` on `[a, b]`, `eRieszVariation` coincides with `eRieszVariationENN` of
`fun x ↦ ENNReal.ofReal (f x)`. -/
theorem eRieszVariation_eq_eRieszVariationENN_ofReal (p α : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    eRieszVariation p α f a b = eRieszVariationENN p α (fun x ↦ ENNReal.ofReal (f x)) a b := by
  rw [eRieszVariation_def, eRieszVariationENN_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦ iSup_congr fun h ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eOscENN_ofReal_eq_eOsc fun x hx ↦ hf x (h.Icc_subset_Icc j hx)]

/-- For `0 < p`, raising `eRieszVariation` to power `p` removes the outer `1 / p` power. -/
theorem eRieszVariation_rpow {p : ℝ} (hp : 0 < p) (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eRieszVariation p α f a b ^ p =
      ⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p := by
  rw [eRieszVariation_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- For `0 < p`, raising `eRieszVariationENN` to power `p` removes the outer `1 / p` power. -/
theorem eRieszVariationENN_rpow {p : ℝ} (hp : 0 < p) (α : ℝ) (f : ℝ → ℝ≥0∞) (a b : ℝ) :
    eRieszVariationENN p α f a b ^ p =
      ⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n, (eOscENN f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p := by
  rw [eRieszVariationENN_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Any non-overlapping interval family bounds `eRieszVariation ^ p` from below (`0 < p`). -/
theorem sum_le_eRieszVariation_rpow {p : ℝ} (hp : 0 < p) (α : ℝ) (f : ℝ → ℝ) {a b : ℝ}
    {n : ℕ} {u v : Fin n → ℝ} (h : IsIntervalFamily a b u v) :
    ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p ≤
      eRieszVariation p α f a b ^ p := by
  rw [eRieszVariation_rpow hp]
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h le_rfl)))

/-- Pointwise negation leaves `eRieszVariation` invariant. -/
@[simp, grind =] theorem eRieszVariation_neg (p α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eRieszVariation p α (-f) a b = eRieszVariation p α f a b := by
  rw [eRieszVariation_def, eRieszVariation_def]
  congr 1
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [eOsc_neg]

/-- Adding a constant leaves `eRieszVariation` invariant. -/
@[simp] theorem eRieszVariation_add_const (p α : ℝ) (f : ℝ → ℝ) (c a b : ℝ) :
    eRieszVariation p α (fun x ↦ f x + c) a b = eRieszVariation p α f a b := by
  rw [eRieszVariation_def, eRieszVariation_def]
  congr 1
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [eOsc_add_const]

/-- Subtracting a constant leaves `eRieszVariation` invariant. -/
@[simp] theorem eRieszVariation_sub_const (p α : ℝ) (f : ℝ → ℝ) (c a b : ℝ) :
    eRieszVariation p α (fun x ↦ f x - c) a b = eRieszVariation p α f a b := by
  simpa only [sub_eq_add_neg] using eRieszVariation_add_const p α f (-c) a b

/-- Pointwise negation preserves `MemRieszBV`. -/
theorem MemRieszBV.neg {p α : ℝ} {f : ℝ → ℝ} {a b : ℝ} (hf : MemRieszBV p α f a b) :
    MemRieszBV p α (-f) a b := by simpa using hf

/-- Taking absolute values does not increase `eRieszVariation` (`0 ≤ p`). -/
theorem eRieszVariation_abs_le {p : ℝ} (hp : 0 ≤ p) (α : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eRieszVariation p α (fun x ↦ |f x|) a b ≤ eRieszVariation p α f a b := by
  rw [eRieszVariation_def, eRieszVariation_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp)
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h le_rfl))))
  exact Finset.sum_le_sum fun j _ ↦
    ENNReal.rpow_le_rpow (ENNReal.div_le_div_right (eOsc_abs_le f _) _) hp

/-- Minkowski triangle inequality for `eRieszVariation` (`1 ≤ p`). -/
theorem eRieszVariation_add_le {p : ℝ} (hp : 1 ≤ p) (α : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    eRieszVariation p α (f + g) a b ≤ eRieszVariation p α f a b + eRieszVariation p α g a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eRieszVariation_def, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
  have hle : (∑ j : Fin n, (eOsc (f + g) (Icc (u j) (v j)) /
      ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) ≤
      eRieszVariation p α f a b + eRieszVariation p α g a b := by
    calc (∑ j : Fin n, (eOsc (f + g) (Icc (u j) (v j)) /
          ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p)
        ≤ (∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α) +
            eOsc g (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) := by
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ ?_) (one_div_nonneg.mpr hp0.le)
          refine ENNReal.rpow_le_rpow ?_ hp0.le
          rw [← ENNReal.add_div]
          exact ENNReal.div_le_div_right (eOsc_add_le f g _) _
      _ ≤ (∑ j : Fin n, (eOsc f (Icc (u j) (v j)) /
              ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) +
            (∑ j : Fin n, (eOsc g (Icc (u j) (v j)) /
              ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) :=
          ENNReal.Lp_add_le _ _ _ hp
      _ ≤ eRieszVariation p α f a b + eRieszVariation p α g a b := by
          refine add_le_add ?_ ?_
          · have h1 := ENNReal.rpow_le_rpow (sum_le_eRieszVariation_rpow hp0 α f h)
              (one_div_nonneg.mpr hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
          · have h1 := ENNReal.rpow_le_rpow (sum_le_eRieszVariation_rpow hp0 α g h)
              (one_div_nonneg.mpr hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Pointwise addition preserves `MemRieszBV` (`1 ≤ p`). -/
theorem MemRieszBV.add {p α : ℝ} {f g : ℝ → ℝ} {a b : ℝ} (hp : 1 ≤ p)
    (hf : MemRieszBV p α f a b) (hg : MemRieszBV p α g a b) :
    MemRieszBV p α (f + g) a b :=
  memRieszBV_iff.mpr <| ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
    (eRieszVariation_add_le hp α f g a b)

/-- Pointwise subtraction preserves `MemRieszBV` (`1 ≤ p`). -/
theorem MemRieszBV.sub {p α : ℝ} {f g : ℝ → ℝ} {a b : ℝ} (hp : 1 ≤ p)
    (hf : MemRieszBV p α f a b) (hg : MemRieszBV p α g a b) :
    MemRieszBV p α (f - g) a b :=
  sub_eq_add_neg f g ▸ hf.add hp hg.neg

/-- Minkowski triangle inequality for `rieszVariation` (`1 ≤ p`). -/
theorem rieszVariation_add_le {p : ℝ} (hp : 1 ≤ p) (α : ℝ) {f g : ℝ → ℝ} {a b : ℝ}
    (hf : MemRieszBV p α f a b) (hg : MemRieszBV p α g a b) :
    rieszVariation p α (f + g) a b ≤ rieszVariation p α f a b + rieszVariation p α g a b := by
  rw [rieszVariation_def, rieszVariation_def, rieszVariation_def, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) (eRieszVariation_add_le hp α f g a b)

/-- For a continuous function on `[a, b]`, `eRieszVariation` can be computed over open
intervals. -/
theorem eRieszVariation_eq_iSup_Ioo_of_continuousOn (p α : ℝ) {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    eRieszVariation p α f a b =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n,
          (eOsc f (Ioo (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) ^ (1 / p) := by
  rw [eRieszVariation_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦ iSup_congr fun h ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [eOsc_Ioo_eq_Icc_of_continuousOn (h.lt j) (hf.mono (h.Icc_subset_Icc j))]

/-! ### Bridge to Wiener $p$-variation and monotone evaluations at $\alpha = 0$ -/

private lemma eOsc_div_rpow_eq_iSup {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) (E : Set ℝ) (d : ℝ≥0∞) :
    (eOsc f E / d) ^ p =
      ⨆ q : { z : ℝ × ℝ // z.1 ∈ E ∧ z.2 ∈ E }, (edist (f q.1.1) (f q.1.2) / d) ^ p := by
  rw [eOsc_def, div_eq_mul_inv, ENNReal.iSup_mul, ENNReal.iSup_rpow_of_pos hp]
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun ⟨⟨x, y⟩, hx, hy⟩ ↦ ?_)
  · simp_rw [ENNReal.iSup_mul, ENNReal.iSup_rpow_of_pos hp]
    exact iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ by
      rw [← div_eq_mul_inv]
      exact le_iSup (fun q : { z : ℝ × ℝ // z.1 ∈ E ∧ z.2 ∈ E } ↦
        (edist (f q.1.1) (f q.1.2) / d) ^ p) ⟨(x, y), hx, hy⟩
  · refine le_trans ?_ (le_iSup _ x)
    simp_rw [ENNReal.iSup_mul, ENNReal.iSup_rpow_of_pos hp]
    refine le_trans ?_ (le_iSup _ hx)
    refine le_trans ?_ (le_iSup _ y)
    exact le_trans (by rw [div_eq_mul_inv]) (le_iSup _ hy)

/-- At $\alpha = 0$ (`1 ≤ p`, `a ≤ b`),
`eRieszVariation p 0 f a b ^ p = ePVariationOn p f (Icc a b)`. -/
theorem eRieszVariation_zero_rpow_eq_ePVariationOn {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p 0 f a b ^ p = ePVariationOn p f (Icc a b) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eRieszVariation_rpow hp0]
  simp only [Real.rpow_zero, ENNReal.ofReal_one, div_one]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
    have hpow : ∀ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p =
        ⨆ q : { z : ℝ × ℝ // z.1 ∈ Icc (u j) (v j) ∧ z.2 ∈ Icc (u j) (v j) },
          edist (f q.1.1) (f q.1.2) ^ p := fun j ↦ by
      simpa only [div_one] using eOsc_div_rpow_eq_iSup hp0 f (Icc (u j) (v j)) 1
    have hne : ∀ j : Fin n,
        Nonempty { z : ℝ × ℝ // z.1 ∈ Icc (u j) (v j) ∧ z.2 ∈ Icc (u j) (v j) } :=
      fun j ↦ ⟨⟨(u j, u j), left_mem_Icc.mpr (h.lt j).le, left_mem_Icc.mpr (h.lt j).le⟩⟩
    simp_rw [hpow]
    refine finset_sum_iSup_le Finset.univ _ fun c ↦ ?_
    let σ := Tuple.sort u
    rw [← Equiv.sum_comp σ (fun j ↦ edist (f (c j).1.1) (f (c j).1.2) ^ p)]
    let pPt : Fin n → ℝ := fun j ↦ min (c (σ j)).1.1 (c (σ j)).1.2
    let qPt : Fin n → ℝ := fun j ↦ max (c (σ j)).1.1 (c (σ j)).1.2
    have hpq_le : ∀ j : Fin n, pPt j ≤ qPt j := fun _ ↦ min_le_max
    have hp_mem : ∀ j : Fin n, u (σ j) ≤ pPt j :=
      fun j ↦ le_min (c (σ j)).2.1.1 (c (σ j)).2.2.1
    have hq_mem : ∀ j : Fin n, qPt j ≤ v (σ j) :=
      fun j ↦ max_le (c (σ j)).2.1.2 (c (σ j)).2.2.2
    have hed : ∀ j : Fin n,
        edist (f (c (σ j)).1.1) (f (c (σ j)).1.2) = edist (f (qPt j)) (f (pPt j)) := fun j ↦ by
      rcases le_total (c (σ j)).1.1 (c (σ j)).1.2 with hle | hle
      · simp [pPt, qPt, min_eq_left hle, max_eq_right hle, edist_comm]
      · simp [pPt, qPt, min_eq_right hle, max_eq_left hle]
    let w : ℕ → ℝ := fun i ↦
      if hi : i / 2 < n then if i % 2 = 0 then pPt ⟨i / 2, hi⟩ else qPt ⟨i / 2, hi⟩ else b
    have hw_even : ∀ j : Fin n, w (2 * j.1) = pPt j := fun j ↦ by
      have hi : (2 * j.1) / 2 < n := by omega
      have hfin : (⟨(2 * j.1) / 2, hi⟩ : Fin n) = j := Fin.ext (by simp)
      simp only [w, hi, ↓reduceDIte, Nat.mul_mod_right, ↓reduceIte, hfin]
    have hw_odd : ∀ j : Fin n, w (2 * j.1 + 1) = qPt j := fun j ↦ by
      have hi : (2 * j.1 + 1) / 2 < n := by omega
      have hm : (2 * j.1 + 1) % 2 = 1 := by omega
      have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
      have hfin : (⟨(2 * j.1 + 1) / 2, hi⟩ : Fin n) = j := Fin.ext hdiv
      simp only [w, hi, ↓reduceDIte, hm, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, hfin]
    have hw_mono : Monotone w := by
      refine monotone_nat_of_le_succ fun i ↦ ?_
      by_cases hi1 : i + 1 < 2 * n
      · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · let j : Fin n := ⟨i / 2, by omega⟩
          rw [show i = 2 * j.1 by dsimp [j]; omega, hw_even j, hw_odd j]
          exact hpq_le j
        · let j : Fin n := ⟨i / 2, by omega⟩
          let k : Fin n := ⟨i / 2 + 1, by omega⟩
          rw [show i = 2 * j.1 + 1 by dsimp [j]; omega,
            show 2 * j.1 + 1 + 1 = 2 * k.1 by dsimp [j, k]; omega, hw_odd j, hw_even k]
          exact (hq_mem j).trans ((h.sorted_mono (by simp [j, k, Fin.lt_def])).trans (hp_mem k))
      · by_cases hi : i < 2 * n
        · let j : Fin n := ⟨n - 1, by omega⟩
          have hneg : ¬ (2 * j.1 + 1 + 1) / 2 < n := by dsimp [j]; omega
          rw [show i = 2 * j.1 + 1 by dsimp [j]; omega, hw_odd j]
          dsimp only [w]; split_ifs
          exact (hq_mem j).trans (h.1 (σ j)).2.2
        · have hneg1 : ¬ i / 2 < n := by omega
          have hneg2 : ¬ (i + 1) / 2 < n := by omega
          simp only [w, hneg1, hneg2, ↓reduceDIte, le_refl]
    have hw_mem : ∀ i : ℕ, w i ∈ Icc a b := fun i ↦ by
      by_cases hi : i / 2 < n
      · simp only [w, hi, ↓reduceDIte]
        split_ifs
        · exact ⟨(h.1 (σ _)).1.trans (hp_mem _),
            (hpq_le _).trans ((hq_mem _).trans (h.1 (σ _)).2.2)⟩
        · exact ⟨(h.1 (σ _)).1.trans ((hp_mem _).trans (hpq_le _)),
            (hq_mem _).trans (h.1 (σ _)).2.2⟩
      · simp only [w, hi, ↓reduceDIte, right_mem_Icc, hab]
    have hsum : ∑ j : Fin n, edist (f (c (σ j)).1.1) (f (c (σ j)).1.2) ^ p =
        ∑ j ∈ Finset.range n, edist (f (w (2 * j + 1))) (f (w (2 * j))) ^ p := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ edist (f (w (2 * j + 1))) (f (w (2 * j))) ^ p) n]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hw_even j, hw_odd j, hed j]
    rw [hsum]
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun _ _ hxy ↦ by dsimp at hxy; omega
    calc ∑ j ∈ Finset.range n, edist (f (w (2 * j + 1))) (f (w (2 * j))) ^ p
        = ∑ i ∈ (Finset.range n).image (fun j ↦ 2 * j),
            edist (f (w (i + 1))) (f (w i)) ^ p :=
          (Finset.sum_image (f := fun i ↦ edist (f (w (i + 1))) (f (w i)) ^ p)
            fun _ _ _ _ hxy ↦ hinj hxy).symm
      _ ≤ ∑ i ∈ Finset.range (2 * n), edist (f (w (i + 1))) (f (w i)) ^ p :=
          Finset.sum_le_sum_of_subset fun i hi ↦ by
            rw [Finset.mem_image] at hi
            rcases hi with ⟨j, hj, rfl⟩
            rw [Finset.mem_range] at hj ⊢; omega
      _ ≤ ePVariationOn p f (Icc a b) := ePVariationOn.sum_le hw_mono hw_mem
  · rw [ePVariationOn_eq_strictMonoOn hp0 f (Icc a b)]
    refine iSup_le fun ⟨m, ⟨w, hw_strict, hw_mem⟩⟩ ↦ ?_
    let u : Fin m → ℝ := fun j ↦ w j.1
    let v : Fin m → ℝ := fun j ↦ w (j.1 + 1)
    have hfam : IsIntervalFamily a b u v := by
      refine ⟨fun j ↦ ⟨?_, ?_, ?_⟩, fun j k hjk ↦ ?_⟩
      · exact (hw_mem j.1 (mem_Iic.mpr j.2.le)).1
      · exact hw_strict (mem_Iic.mpr j.2.le) (mem_Iic.mpr j.2) (Nat.lt_succ_self j.1)
      · exact (hw_mem (j.1 + 1) (mem_Iic.mpr j.2)).2
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hlt
        · left
          exact hw_strict.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt j.2))
            (mem_Iic.mpr k.2.le) (Nat.succ_le_of_lt hlt)
        · right
          exact hw_strict.monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt k.2))
            (mem_Iic.mpr j.2.le) (Nat.succ_le_of_lt hlt)
    calc ∑ i ∈ Finset.range m, edist (f (w (i + 1))) (f (w i)) ^ p
        = ∑ j : Fin m, edist (f (v j)) (f (u j)) ^ p := (Fin.sum_univ_eq_sum_range _ m).symm
      _ ≤ ∑ j : Fin m, eOsc f (Icc (u j) (v j)) ^ p := by
          refine Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow ?_ hp0.le
          exact edist_le_eOsc (right_mem_Icc.mpr (hfam.lt j).le) (left_mem_Icc.mpr (hfam.lt j).le)
      _ ≤ ⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
            ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p :=
          le_iSup_of_le m (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le hfam le_rfl)))

/-- At $\alpha = 0$ (`1 ≤ p`, `a ≤ b`),
`eRieszVariation p 0 f a b = ePVariationOn p f (Icc a b) ^ (1 / p)`. -/
theorem eRieszVariation_zero_eq_ePVariationOn_rpow {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p 0 f a b = ePVariationOn p f (Icc a b) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc eRieszVariation p 0 f a b
      = (eRieszVariation p 0 f a b ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = ePVariationOn p f (Icc a b) ^ (1 / p) := by
        rw [eRieszVariation_zero_rpow_eq_ePVariationOn hp f hab]

/-- At $\alpha = 0$ (`1 ≤ p`, `a ≤ b`),
`rieszVariation p 0 f a b = pVariationSeminorm p f (Icc a b)`. -/
theorem rieszVariation_zero_eq_pVariationSeminorm {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    rieszVariation p 0 f a b = pVariationSeminorm p f (Icc a b) := by
  rw [rieszVariation_def, pVariationSeminorm_def,
    eRieszVariation_zero_eq_ePVariationOn_rpow hp f hab, ENNReal.toReal_rpow]

/-- At $\alpha = 0$ (`1 ≤ p`, `a ≤ b`),
`MemRieszBV p 0 f a b ↔ HasFinitePVariationOn p f (Icc a b)`. -/
theorem memRieszBV_zero_iff_hasFinitePVariationOn {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    MemRieszBV p 0 f a b ↔ HasFinitePVariationOn p f (Icc a b) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [memRieszBV_iff, hasFinitePVariationOn_iff,
    eRieszVariation_zero_eq_ePVariationOn_rpow hp f hab, ne_eq, ne_eq, ENNReal.rpow_eq_top_iff]
  simp [hp0, hp0.not_gt]

private lemma sum_antitone_sub_le {g : ℝ → ℝ≥0∞} :
    ∀ (n : ℕ) (a b : ℝ) (u v : Fin n → ℝ), a ≤ b → AntitoneOn g (Icc a b) →
      (∀ j, a ≤ u j ∧ u j < v j ∧ v j ≤ b) → (∀ ⦃j k : Fin n⦄, j < k → v j ≤ u k) →
      ∑ j : Fin n, (g (u j) - g (v j)) ≤ g a - g b
  | 0, _, _, _, _, _, _, _, _ => by simp
  | m + 1, a, b, u, v, hab, hg, hbd, hord => by
    rw [Fin.sum_univ_castSucc]
    let c := u (Fin.last m)
    have hac : a ≤ c := (hbd (Fin.last m)).1
    have hcb : c ≤ b := (hbd (Fin.last m)).2.1.le.trans (hbd (Fin.last m)).2.2
    have ih := sum_antitone_sub_le m a c (fun j ↦ u j.castSucc) (fun j ↦ v j.castSucc) hac
      (hg.mono (Set.Icc_subset_Icc_right hcb))
      (fun j ↦ ⟨(hbd j.castSucc).1, (hbd j.castSucc).2.1, hord (Fin.castSucc_lt_last j)⟩)
      (fun j k hjk ↦ hord (Fin.castSucc_lt_castSucc_iff.mpr hjk))
    have hlast_mem : v (Fin.last m) ∈ Icc a b :=
      ⟨hac.trans (hbd (Fin.last m)).2.1.le, (hbd (Fin.last m)).2.2⟩
    have hc_mem : c ∈ Icc a b := ⟨hac, hcb⟩
    refine (add_le_add ih le_rfl).trans ?_
    refine (ennreal_tsub_add_tsub_le
      (hg hc_mem hlast_mem (hbd (Fin.last m)).2.1.le)
      le_rfl
      (hg (left_mem_Icc.mpr hab) hc_mem hac)).trans ?_
    exact tsub_le_tsub_left (hg hlast_mem (right_mem_Icc.mpr hab) (hbd (Fin.last m)).2.2) _

/-- For an antitone `g : ℝ → ℝ≥0∞` on `[a, b]` (`1 ≤ p`, `a ≤ b`),
`eRieszVariationENN p 0 g a b = g a - g b`. -/
theorem eRieszVariationENN_zero_of_antitoneOn {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ≥0∞}
    {a b : ℝ} (hab : a ≤ b) (hg : AntitoneOn g (Icc a b)) :
    eRieszVariationENN p 0 g a b = g a - g b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine le_antisymm ?_ ?_
  · rw [eRieszVariationENN_def, one_div, ENNReal.rpow_inv_le_iff hp0]
    refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
    simp only [Real.rpow_zero, ENNReal.ofReal_one, div_one]
    have hosc : ∀ j : Fin n, eOscENN g (Icc (u j) (v j)) = g (u j) - g (v j) := fun j ↦
      eOscENN_Icc_eq_sub_of_antitoneOn (h.lt j).le (hg.mono (h.Icc_subset_Icc j))
    simp_rw [hosc]
    refine (sum_rpow_le_rpow_sum_ennreal Finset.univ _ hp).trans (ENNReal.rpow_le_rpow ?_ hp0.le)
    let σ := Tuple.sort u
    rw [← Equiv.sum_comp σ (fun j ↦ g (u j) - g (v j))]
    exact sum_antitone_sub_le n a b (u ∘ σ) (v ∘ σ) hab hg (fun j ↦ h.1 (σ j))
      (fun j k hjk ↦ h.sorted_mono hjk)
  · rcases hab.eq_or_lt with rfl | hlt
    · simp
    · let u : Fin 1 → ℝ := fun _ ↦ a
      let v : Fin 1 → ℝ := fun _ ↦ b
      have hfam : IsIntervalFamily a b u v :=
        ⟨fun _ ↦ ⟨le_rfl, hlt, le_rfl⟩, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
      rw [← ENNReal.rpow_one (g a - g b), ← one_div_mul_cancel hp0.ne',
        mul_comm (1 / p) p, ENNReal.rpow_mul, eRieszVariationENN_def]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
      refine le_iSup_of_le 1 (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le hfam ?_)))
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_zero,
        ENNReal.ofReal_one, div_one, u, v, eOscENN_Icc_eq_sub_of_antitoneOn hab hg, le_rfl]

/-- For an antitone `f : ℝ → ℝ` on `[a, b]` (`1 ≤ p`, `a ≤ b`),
`eRieszVariation p 0 f a b = ENNReal.ofReal (f a - f b)`. -/
theorem eRieszVariation_zero_of_antitoneOn {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    eRieszVariation p 0 f a b = ENNReal.ofReal (f a - f b) := by
  have hnonneg : ∀ x ∈ Icc a b, 0 ≤ f x - f b :=
    fun x hx ↦ sub_nonneg.mpr (hf hx (right_mem_Icc.mpr hab) hx.2)
  have hanti : AntitoneOn (fun x ↦ ENNReal.ofReal (f x - f b)) (Icc a b) :=
    fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hf hx hy hxy) (f b))
  calc eRieszVariation p 0 f a b
      = eRieszVariation p 0 (fun x ↦ f x - f b) a b :=
        (eRieszVariation_sub_const p 0 f (f b) a b).symm
    _ = eRieszVariationENN p 0 (fun x ↦ ENNReal.ofReal (f x - f b)) a b :=
        eRieszVariation_eq_eRieszVariationENN_ofReal p 0 hnonneg
    _ = ENNReal.ofReal (f a - f b) - ENNReal.ofReal (f b - f b) :=
        eRieszVariationENN_zero_of_antitoneOn hp hab hanti
    _ = ENNReal.ofReal (f a - f b) := by simp

/-- For a monotone `f : ℝ → ℝ` on `[a, b]` (`1 ≤ p`, `a ≤ b`),
`eRieszVariation p 0 f a b = ENNReal.ofReal (f b - f a)`. -/
theorem eRieszVariation_zero_of_monotoneOn {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    eRieszVariation p 0 f a b = ENNReal.ofReal (f b - f a) := by
  have hanti : AntitoneOn (-f) (Icc a b) := hf.neg
  rw [← eRieszVariation_neg p 0 f a b, eRieszVariation_zero_of_antitoneOn hp hab hanti]
  simp [sub_eq_add_neg, add_comm]

/-! ### Extended Hölder seminorms and fractional embeddings -/

/-- Extended $\gamma$-Hölder seminorm of `f : ℝ → ℝ` on `[a, b]` in `ℝ≥0∞`. -/
noncomputable def eHolderSeminorm (γ : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Icc a b, ⨆ y ∈ Icc a b,
    if x = y then 0 else edist (f x) (f y) / ENNReal.ofReal (|x - y| ^ γ)

/-- Explicit unfolding of `eHolderSeminorm`. -/
theorem eHolderSeminorm_def (γ : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    eHolderSeminorm γ f a b =
      ⨆ x ∈ Icc a b, ⨆ y ∈ Icc a b,
        if x = y then 0 else edist (f x) (f y) / ENNReal.ofReal (|x - y| ^ γ) := by
  rfl

/-- Membership in the $\gamma$-Hölder space on `[a, b]`. -/
def MemHolderOn (γ : ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eHolderSeminorm γ f a b ≠ ⊤

/-- Characterization of `MemHolderOn` as `eHolderSeminorm γ f a b ≠ ⊤`. -/
@[simp, grind =] theorem memHolderOn_iff {γ : ℝ} {f : ℝ → ℝ} {a b : ℝ} :
    MemHolderOn γ f a b ↔ eHolderSeminorm γ f a b ≠ ⊤ := Iff.rfl

/-- `eHolderSeminorm (r : ℝ) f a b ≤ C` iff `HolderOnWith C r f (Icc a b)`. -/
theorem eHolderSeminorm_le_coe_iff (C r : ℝ≥0) (f : ℝ → ℝ) (a b : ℝ) :
    eHolderSeminorm (r : ℝ) f a b ≤ C ↔ HolderOnWith C r f (Icc a b) := by
  rw [eHolderSeminorm_def]
  simp only [iSup_le_iff, HolderOnWith]
  have hpow : ∀ x y : ℝ, edist x y ^ (r : ℝ) = ENNReal.ofReal (|x - y| ^ (r : ℝ)) := fun x y ↦ by
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hpos : 0 < ENNReal.ofReal (|x - y| ^ (r : ℝ)) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)
      have hdiv := h x hx y hy
      simp only [hxy, ↓reduceIte] at hdiv
      rw [ENNReal.div_le_iff hpos.ne' ENNReal.ofReal_ne_top] at hdiv
      rwa [hpow]
  · split_ifs with hxy
    · exact zero_le
    · have hpos : 0 < ENNReal.ofReal (|x - y| ^ (r : ℝ)) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)
      rw [ENNReal.div_le_iff hpos.ne' ENNReal.ofReal_ne_top]
      exact (h x hx y hy).trans_eq (by rw [hpow x y])

/-- `HolderOnWith` implies the corresponding bound on `eHolderSeminorm`. -/
theorem HolderOnWith.eHolderSeminorm_le {C r : ℝ≥0} {f : ℝ → ℝ} {a b : ℝ}
    (hf : HolderOnWith C r f (Icc a b)) :
    eHolderSeminorm (r : ℝ) f a b ≤ C :=
  (eHolderSeminorm_le_coe_iff C r f a b).mpr hf

/-- For `0 ≤ γ`, `MemHolderOn γ f a b` iff `∃ C : ℝ≥0, HolderOnWith C ⟨γ, hγ⟩ f (Icc a b)`. -/
theorem memHolderOn_iff_exists_holderOnWith {γ : ℝ} (hγ : 0 ≤ γ) (f : ℝ → ℝ) (a b : ℝ) :
    MemHolderOn γ f a b ↔ ∃ C : ℝ≥0, HolderOnWith C (⟨γ, hγ⟩ : ℝ≥0) f (Icc a b) := by
  let r : ℝ≥0 := ⟨γ, hγ⟩
  have hr : (r : ℝ) = γ := rfl
  constructor
  · intro h
    refine ⟨(eHolderSeminorm γ f a b).toNNReal, (eHolderSeminorm_le_coe_iff _ r f a b).mp ?_⟩
    rw [hr, ENNReal.coe_toNNReal h]
  · rintro ⟨C, hC⟩
    rw [memHolderOn_iff, ← hr]
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top ((eHolderSeminorm_le_coe_iff C r f a b).mpr hC)

/-- Continuous embedding of $\mathrm{Lip}_{\alpha + 1/p}([a, b])$ into
$\mathcal{BV}_p^\alpha([a, b])$. -/
theorem eRieszVariation_le_mul_eHolderSeminorm {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p α f a b ≤
      ENNReal.ofReal ((b - a) ^ (1 / p)) * eHolderSeminorm (α + 1 / p) f a b := by
  have hγ : 0 ≤ α + 1 / p := add_nonneg hα (one_div_nonneg.mpr hp.le)
  rw [eRieszVariation_def, one_div, ENNReal.rpow_inv_le_iff hp, ← one_div]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
  have hterm : ∀ j : Fin n,
      (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p ≤
        eHolderSeminorm (α + 1 / p) f a b ^ p * ENNReal.ofReal (v j - u j) := fun j ↦ by
    have hlen : 0 < v j - u j := sub_pos.mpr (h.lt j)
    have hosc : eOsc f (Icc (u j) (v j)) ≤
        eHolderSeminorm (α + 1 / p) f a b * ENNReal.ofReal ((v j - u j) ^ (α + 1 / p)) := by
      refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · have hdist_le : |x - y| ≤ v j - u j := abs_sub_le_iff.mpr
          ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩
        have hpos : 0 < ENNReal.ofReal (|x - y| ^ (α + 1 / p)) := ENNReal.ofReal_pos.mpr
          (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)
        have hdiv : edist (f x) (f y) / ENNReal.ofReal (|x - y| ^ (α + 1 / p)) ≤
            eHolderSeminorm (α + 1 / p) f a b := by
          rw [eHolderSeminorm_def]
          refine le_iSup_of_le x (le_iSup_of_le (h.Icc_subset_Icc j hx)
            (le_iSup_of_le y (le_iSup_of_le (h.Icc_subset_Icc j hy) ?_)))
          simp only [hxy, ↓reduceIte, le_rfl]
        have hmul := (ENNReal.div_le_iff hpos.ne' ENNReal.ofReal_ne_top).mp hdiv
        refine hmul.trans ?_
        gcongr
    have hpow_split : (v j - u j) ^ (α + 1 / p) = (v j - u j) ^ (1 / p) * (v j - u j) ^ α := by
      rw [Real.rpow_add hlen α (1 / p), mul_comm]
    have hα_pos : 0 < ENNReal.ofReal ((v j - u j) ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlen α)
    have hdiv_osc : eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α) ≤
        eHolderSeminorm (α + 1 / p) f a b * ENNReal.ofReal ((v j - u j) ^ (1 / p)) := by
      rw [ENNReal.div_le_iff hα_pos.ne' ENNReal.ofReal_ne_top]
      refine hosc.trans_eq ?_
      rw [hpow_split, ENNReal.ofReal_mul (Real.rpow_nonneg hlen.le _), mul_assoc]
    refine (ENNReal.rpow_le_rpow hdiv_osc hp.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hlen.le _) hp.le,
      ← Real.rpow_mul hlen.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  calc ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p
      ≤ ∑ j : Fin n, eHolderSeminorm (α + 1 / p) f a b ^ p * ENNReal.ofReal (v j - u j) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = eHolderSeminorm (α + 1 / p) f a b ^ p * ∑ j : Fin n, ENNReal.ofReal (v j - u j) :=
        (Finset.mul_sum _ _ _).symm
    _ = eHolderSeminorm (α + 1 / p) f a b ^ p * ENNReal.ofReal (∑ j : Fin n, (v j - u j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr (h.lt j).le]
    _ ≤ eHolderSeminorm (α + 1 / p) f a b ^ p * ENNReal.ofReal (b - a) := by
        gcongr; exact h.sum_length_le hab
    _ = (ENNReal.ofReal ((b - a) ^ (1 / p)) * eHolderSeminorm (α + 1 / p) f a b) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, mul_comm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hp.le,
          ← Real.rpow_mul (sub_nonneg.mpr hab), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- `HolderOnWith` with exponent `r = α + 1 / p` implies `MemRieszBV p α`. -/
theorem HolderOnWith.memRieszBV {C r : ℝ≥0} {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hr : (r : ℝ) = α + 1 / p)
    (hf : HolderOnWith C r f (Icc a b)) :
    MemRieszBV p α f a b := by
  have hle : eHolderSeminorm (α + 1 / p) f a b ≤ C := hr ▸ HolderOnWith.eHolderSeminorm_le hf
  have hbound : eRieszVariation p α f a b ≤ ENNReal.ofReal ((b - a) ^ (1 / p)) * C :=
    (eRieszVariation_le_mul_eHolderSeminorm hp hα f hab).trans (by gcongr)
  exact memRieszBV_iff.mpr (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top) hbound)

/-- Continuous embedding of $\mathcal{BV}_p^\alpha([a, b])$ into $\mathrm{Lip}_\alpha([a, b])$. -/
theorem eHolderSeminorm_le_eRieszVariation {p : ℝ} (hp : 0 < p) (α : ℝ)
    (f : ℝ → ℝ) (a b : ℝ) :
    eHolderSeminorm α f a b ≤ eRieszVariation p α f a b := by
  rw [eHolderSeminorm_def]
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun y ↦ iSup_le fun hy ↦ ?_
  split_ifs with hxy
  · exact zero_le
  · wlog hlt : x < y generalizing x y
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
      rw [edist_comm, abs_sub_comm]
      exact this y hy x hx (Ne.symm hxy) hyx
    let u : Fin 1 → ℝ := fun _ ↦ x
    let v : Fin 1 → ℝ := fun _ ↦ y
    have hfam : IsIntervalFamily a b u v :=
      ⟨fun _ ↦ ⟨hx.1, hlt, hy.2⟩, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
    have habs : |x - y| = y - x := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hpow : (edist (f x) (f y) / ENNReal.ofReal (|x - y| ^ α)) ^ p ≤
        eRieszVariation p α f a b ^ p := by
      refine le_trans ?_ (sum_le_eRieszVariation_rpow hp α f hfam)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u, v, habs]
      refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) hp.le
      exact edist_le_eOsc (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1

/-- Any function in $\mathcal{BV}_p^\alpha([a, b])$ (`1 ≤ p`, `0 < α`) is continuous on
`[a, b]`. -/
theorem MemRieszBV.continuousOn {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α) {f : ℝ → ℝ} {a b : ℝ}
    (hf : MemRieszBV p α f a b) :
    ContinuousOn f (Icc a b) := by
  have hmem : MemHolderOn α f a b := memHolderOn_iff.mpr <| ne_top_of_le_ne_top hf
    (eHolderSeminorm_le_eRieszVariation (zero_lt_one.trans_le hp) α f a b)
  obtain ⟨C, hC⟩ := (memHolderOn_iff_exists_holderOnWith hα.le f a b).mp hmem
  exact hC.continuousOn (NNReal.coe_pos.mp hα)

/-! ### Lower semicontinuity and fractional-to-Wiener embedding -/

private lemma eventually_sum_eOsc_div_lt {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 0 < p)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x)))
    {n : ℕ} {u v : Fin n → ℝ} (hsub : ∀ j, u j < v j ∧ Icc (u j) (v j) ⊆ Icc a b)
    {d : Fin n → ℝ≥0∞} (hd0 : ∀ j, d j ≠ 0)
    {r : ℝ≥0∞} (hr : r < ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / d j) ^ p) :
    ∀ᶠ k in l, r < ∑ j : Fin n, (eOsc (F k) (Icc (u j) (v j)) / d j) ^ p := by
  have hpow : ∀ j : Fin n, (eOsc f (Icc (u j) (v j)) / d j) ^ p =
      ⨆ q : { z : ℝ × ℝ // z.1 ∈ Icc (u j) (v j) ∧ z.2 ∈ Icc (u j) (v j) },
        (edist (f q.1.1) (f q.1.2) / d j) ^ p :=
    fun j ↦ eOsc_div_rpow_eq_iSup hp f (Icc (u j) (v j)) (d j)
  have hne : ∀ j : Fin n,
      Nonempty { z : ℝ × ℝ // z.1 ∈ Icc (u j) (v j) ∧ z.2 ∈ Icc (u j) (v j) } :=
    fun j ↦ ⟨⟨(u j, u j), left_mem_Icc.mpr (hsub j).1.le, left_mem_Icc.mpr (hsub j).1.le⟩⟩
  simp_rw [hpow] at hr
  have hex : ∃ c : ∀ j : Fin n, { z : ℝ × ℝ // z.1 ∈ Icc (u j) (v j) ∧ z.2 ∈ Icc (u j) (v j) },
      r < ∑ j : Fin n, (edist (f (c j).1.1) (f (c j).1.2) / d j) ^ p := by
    by_contra! hle
    exact not_lt_of_ge (finset_sum_iSup_le Finset.univ _ hle) hr
  obtain ⟨c, hc⟩ := hex
  have htend : Tendsto
      (fun k ↦ ∑ j : Fin n, (edist (F k (c j).1.1) (F k (c j).1.2) / d j) ^ p) l
      (𝓝 (∑ j : Fin n, (edist (f (c j).1.1) (f (c j).1.2) / d j) ^ p)) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have ht1 : Tendsto (fun k ↦ edist (F k (c j).1.1) (F k (c j).1.2)) l
        (𝓝 (edist (f (c j).1.1) (f (c j).1.2))) :=
      (hF _ ((hsub j).2 (c j).2.1)).edist (hF _ ((hsub j).2 (c j).2.2))
    have ht2 : Tendsto (fun k ↦ edist (F k (c j).1.1) (F k (c j).1.2) / d j) l
        (𝓝 (edist (f (c j).1.1) (f (c j).1.2) / d j)) := by
      simp_rw [div_eq_mul_inv]
      exact ENNReal.Tendsto.mul_const ht1 (Or.inr (ENNReal.inv_ne_top.mpr (hd0 j)))
    exact ht2.ennrpow_const p
  refine (htend.eventually_const_lt hc).mono fun k hk ↦ ?_
  refine hk.trans_le (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow ?_ hp.le)
  exact ENNReal.div_le_div_right (edist_le_eOsc (c j).2.1 (c j).2.2) _

/-- Pointwise lower semicontinuity of `eRieszVariation` in `liminf` form (`0 ≤ p`). -/
theorem eRieszVariation_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} {p α : ℝ} (hp : 0 ≤ p)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x))) :
    eRieszVariation p α f a b ≤ liminf (fun j ↦ eRieszVariation p α (F j) a b) l := by
  rcases hp.eq_or_lt with rfl | hp0
  · simp only [eRieszVariation_def, div_zero, ENNReal.rpow_zero]
    rw [le_liminf_iff]
    intro v hv
    exact Eventually.of_forall fun _ ↦ hv
  rw [le_liminf_iff]
  intro v hv
  have hvp : v ^ p < eRieszVariation p α f a b ^ p := ENNReal.rpow_lt_rpow hv hp0
  rw [eRieszVariation_rpow hp0, lt_iSup_iff] at hvp; obtain ⟨n, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨u, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨vEnd, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨hfam, hvp⟩ := hvp
  have hev := eventually_sum_eOsc_div_lt hp0 hF (fun j ↦ ⟨hfam.lt j, hfam.Icc_subset_Icc j⟩)
    (fun j ↦ (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr (hfam.lt j)) α)).ne')
    hvp
  refine hev.mono fun k hk ↦ ?_
  have hk' := ENNReal.rpow_lt_rpow (hk.trans_le (sum_le_eRieszVariation_rpow hp0 α (F k) hfam))
    (one_div_pos.mpr hp0)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hk'

/-- Pointwise lower semicontinuity of `eRieszVariation` (`0 ≤ p`). -/
theorem eRieszVariation_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p α : ℝ} (hp : 0 ≤ p)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ} {B : ℝ≥0∞}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x)))
    (hB : ∀ᶠ j in l, eRieszVariation p α (F j) a b ≤ B) :
    eRieszVariation p α f a b ≤ B :=
  (eRieszVariation_le_liminf_of_tendsto hp hF).trans (liminf_le_of_frequently_le' hB.frequently)

/-- Fractional-to-Wiener embedding (`1 < p < q`, `a ≤ b`):
$\mathcal{V}_p(f; [a, b]) \le (b - a)^{1/p - 1/q} \mathcal{V}_q^{1/p - 1/q}(f; [a, b])$. -/
theorem eRieszVariation_zero_le_of_embedding {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p 0 f a b ≤
      ENNReal.ofReal ((b - a) ^ (1 / p - 1 / q)) * eRieszVariation q (1 / p - 1 / q) f a b := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans hpq
  have hqp0 : 0 < q - p := sub_pos.mpr hpq
  set β : ℝ := 1 / p - 1 / q
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpq.le)
  have hconj : Real.HolderConjugate (q / p) (q / (q - p)) :=
    ⟨by simp only [inv_div, ← add_div, add_sub_cancel, div_self hq0.ne', inv_one],
      div_pos hq0 hp0, div_pos hq0 hqp0⟩
  rw [eRieszVariation_def, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
  simp only [Real.rpow_zero, ENNReal.ofReal_one, div_one]
  let A : Fin n → ℝ≥0∞ :=
    fun j ↦ (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ β)) ^ p
  let B : Fin n → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (v j - u j) ^ (β * p)
  have hsplit : ∀ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p = A j * B j := fun j ↦ by
    have hlen : 0 < v j - u j := sub_pos.mpr (h.lt j)
    have hl_pos : 0 < ENNReal.ofReal (v j - u j) := ENNReal.ofReal_pos.mpr hlen
    dsimp only [A, B]
    rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hlen.le β) hp0.le,
      ← Real.rpow_mul hlen.le, ← ENNReal.ofReal_rpow_of_nonneg hlen.le (mul_nonneg hβ0 hp0.le),
      ENNReal.inv_mul_cancel
        ((ENNReal.rpow_pos hl_pos ENNReal.ofReal_ne_top).ne')
        (ENNReal.rpow_ne_top_of_nonneg (mul_nonneg hβ0 hp0.le) ENNReal.ofReal_ne_top),
      mul_one]
  have hholder := ENNReal.inner_le_Lp_mul_Lq Finset.univ A B hconj
  have hA : (∑ j : Fin n, A j ^ (q / p)) ^ (1 / (q / p)) ≤ eRieszVariation q β f a b ^ p := by
    have hA_eq : ∑ j : Fin n, A j ^ (q / p) =
        ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ β)) ^ q :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [A]
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
    rw [hA_eq, one_div_div]
    calc (∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ β)) ^ q) ^
          (p / q)
        ≤ (eRieszVariation q β f a b ^ q) ^ (p / q) :=
          ENNReal.rpow_le_rpow (sum_le_eRieszVariation_rpow hq0 β f h) (div_nonneg hp0.le hq0.le)
      _ = eRieszVariation q β f a b ^ p := by
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq0.ne']
  have hB : (∑ j : Fin n, B j ^ (q / (q - p))) ^ (1 / (q / (q - p))) ≤
      ENNReal.ofReal (b - a) ^ ((q - p) / q) := by
    have hexp : β * p * (q / (q - p)) = 1 := by
      dsimp only [β]
      have hpne : p ≠ 0 := hp0.ne'
      have hqne : q ≠ 0 := hq0.ne'
      have hqpne : q - p ≠ 0 := hqp0.ne'
      field_simp
    have hB_eq : ∑ j : Fin n, B j ^ (q / (q - p)) = ∑ j : Fin n, ENNReal.ofReal (v j - u j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [B]
        rw [← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]
    rw [hB_eq, one_div_div, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr (h.lt j).le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h.sum_length_le hab))
      (div_nonneg hqp0.le hq0.le)
  calc ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p
      = ∑ j : Fin n, A j * B j := Finset.sum_congr rfl fun j _ ↦ hsplit j
    _ ≤ (∑ j : Fin n, A j ^ (q / p)) ^ (1 / (q / p)) *
          (∑ j : Fin n, B j ^ (q / (q - p))) ^ (1 / (q / (q - p))) := hholder
    _ ≤ eRieszVariation q β f a b ^ p * ENNReal.ofReal (b - a) ^ ((q - p) / q) :=
        mul_le_mul' hA hB
    _ = (ENNReal.ofReal ((b - a) ^ β) * eRieszVariation q β f a b) ^ p := by
        have hexp2 : β * p = (q - p) / q := by
          dsimp only [β]
          have hpne : p ≠ 0 := hp0.ne'
          have hqne : q ≠ 0 := hq0.ne'
          field_simp
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) β) hp0.le,
          ← Real.rpow_mul (sub_nonneg.mpr hab), hexp2,
          ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (div_nonneg hqp0.le hq0.le)]

/-- Membership in $\mathcal{BV}_q^{1/p - 1/q}([a, b])$ implies membership in
$\mathcal{BV}_p([a, b])$ (`1 < p < q`, `a ≤ b`). -/
theorem MemRieszBV.of_embedding {p q : ℝ} (hp : 1 < p) (hpq : p < q) {f : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : MemRieszBV q (1 / p - 1 / q) f a b) :
    MemRieszBV p 0 f a b :=
  memRieszBV_iff.mpr <| ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (eRieszVariation_zero_le_of_embedding hp hpq f hab)

/-! ### Modulus of $p$-continuity -/

/-- Extended modulus of $p$-continuity of `f : ℝ → ℝ` on `[a, b]` at scale `δ` in `ℝ≥0∞`. -/
noncomputable def ePModulus (p : ℝ) (f : ℝ → ℝ) (a b δ : ℝ) : ℝ≥0∞ :=
  (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
      (_ : ∀ j, v j - u j ≤ δ),
    ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p) ^ (1 / p)

/-- Explicit unfolding of `ePModulus`. -/
theorem ePModulus_def (p : ℝ) (f : ℝ → ℝ) (a b δ : ℝ) :
    ePModulus p f a b δ =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p) ^ (1 / p) := by
  rfl

/-- Real-valued modulus of $p$-continuity of `f : ℝ → ℝ` on `[a, b]` at scale `δ`. -/
noncomputable def pModulus (p : ℝ) (f : ℝ → ℝ) (a b δ : ℝ) : ℝ :=
  (ePModulus p f a b δ).toReal

/-- Explicit unfolding of `pModulus`. -/
theorem pModulus_def (p : ℝ) (f : ℝ → ℝ) (a b δ : ℝ) :
    pModulus p f a b δ = (ePModulus p f a b δ).toReal := by rfl

/-- `pModulus` is always nonnegative. -/
theorem pModulus_nonneg (p : ℝ) (f : ℝ → ℝ) (a b δ : ℝ) : 0 ≤ pModulus p f a b δ :=
  ENNReal.toReal_nonneg

/-- Extended modulus of $p$-continuity for `ℝ≥0∞`-valued functions. -/
noncomputable def ePModulusENN (p : ℝ) (f : ℝ → ℝ≥0∞) (a b δ : ℝ) : ℝ≥0∞ :=
  (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
      (_ : ∀ j, v j - u j ≤ δ),
    ∑ j : Fin n, eOscENN f (Icc (u j) (v j)) ^ p) ^ (1 / p)

/-- Explicit unfolding of `ePModulusENN`. -/
theorem ePModulusENN_def (p : ℝ) (f : ℝ → ℝ≥0∞) (a b δ : ℝ) :
    ePModulusENN p f a b δ =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOscENN f (Icc (u j) (v j)) ^ p) ^ (1 / p) := by
  rfl

/-- For `0 < p`, raising `ePModulus` to power `p` removes the outer `1 / p` power. -/
theorem ePModulus_rpow {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) (a b δ : ℝ) :
    ePModulus p f a b δ ^ p =
      ⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p := by
  rw [ePModulus_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- For `0 < p`, raising `ePModulusENN` to power `p` removes the outer `1 / p` power. -/
theorem ePModulusENN_rpow {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ≥0∞) (a b δ : ℝ) :
    ePModulusENN p f a b δ ^ p =
      ⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOscENN f (Icc (u j) (v j)) ^ p := by
  rw [ePModulusENN_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- Any qualifying interval family bounds `ePModulus ^ p` from below (`0 < p`). -/
theorem sum_le_ePModulus_rpow {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ) {a b δ : ℝ}
    {n : ℕ} {u v : Fin n → ℝ} (h : IsIntervalFamily a b u v) (hδ : ∀ j, v j - u j ≤ δ) :
    ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p ≤ ePModulus p f a b δ ^ p := by
  rw [ePModulus_rpow hp]
  exact le_iSup_of_le n
    (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h (le_iSup_of_le hδ le_rfl))))

/-- `ePModulus` is bounded by `eRieszVariation p 0` (`0 ≤ p`). -/
theorem ePModulus_le_eRieszVariation_zero {p : ℝ} (hp : 0 ≤ p) (f : ℝ → ℝ) (a b δ : ℝ) :
    ePModulus p f a b δ ≤ eRieszVariation p 0 f a b := by
  rw [ePModulus_def, eRieszVariation_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp)
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun _ ↦ ?_
  simp only [Real.rpow_zero, ENNReal.ofReal_one, div_one]
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h le_rfl)))

/-- Monotonicity of `ePModulus` in the scale parameter `δ` (`0 ≤ p`). -/
theorem ePModulus_mono_delta {p : ℝ} (hp : 0 ≤ p) (f : ℝ → ℝ) (a b : ℝ) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : ePModulus p f a b δ₁ ≤ ePModulus p f a b δ₂ := by
  rw [ePModulus_def, ePModulus_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp)
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun h1 ↦ ?_
  exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le h
    (le_iSup_of_le (fun j ↦ (h1 j).trans hδ) le_rfl))))

/-- Adding a constant leaves `ePModulus` invariant. -/
@[simp] theorem ePModulus_add_const (p : ℝ) (f : ℝ → ℝ) (c a b δ : ℝ) :
    ePModulus p (fun x ↦ f x + c) a b δ = ePModulus p f a b δ := by
  rw [ePModulus_def, ePModulus_def]
  congr 1
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [eOsc_add_const]

/-- Subtracting a constant leaves `ePModulus` invariant. -/
@[simp] theorem ePModulus_sub_const (p : ℝ) (f : ℝ → ℝ) (c a b δ : ℝ) :
    ePModulus p (fun x ↦ f x - c) a b δ = ePModulus p f a b δ := by
  simpa only [sub_eq_add_neg] using ePModulus_add_const p f (-c) a b δ

/-- For nonnegative `f` on `[a, b]`, `ePModulus` equals `ePModulusENN` of
`fun x ↦ ENNReal.ofReal (f x)`. -/
theorem ePModulus_eq_ePModulusENN_ofReal (p : ℝ) {f : ℝ → ℝ} {a b δ : ℝ}
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ePModulus p f a b δ = ePModulusENN p (fun x ↦ ENNReal.ofReal (f x)) a b δ := by
  rw [ePModulus_def, ePModulusENN_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦
    iSup_congr fun h ↦ iSup_congr fun _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eOscENN_ofReal_eq_eOsc fun x hx ↦ hf x (h.Icc_subset_Icc j hx)]

/-- For a continuous function on `[a, b]`, `ePModulus` can be computed over open intervals. -/
theorem ePModulus_eq_iSup_Ioo_of_continuousOn (p : ℝ) {f : ℝ → ℝ} {a b δ : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ePModulus p f a b δ =
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOsc f (Ioo (u j) (v j)) ^ p) ^ (1 / p) := by
  rw [ePModulus_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦
    iSup_congr fun h ↦ iSup_congr fun _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eOsc_Ioo_eq_Icc_of_continuousOn (h.lt j) (hf.mono (h.Icc_subset_Icc j))]

/-- Pointwise lower semicontinuity of `ePModulus` in `liminf` form (`0 ≤ p`). -/
theorem ePModulus_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 0 ≤ p)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {a b δ : ℝ}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x))) :
    ePModulus p f a b δ ≤ liminf (fun j ↦ ePModulus p (F j) a b δ) l := by
  rcases hp.eq_or_lt with rfl | hp0
  · simp only [ePModulus_def, div_zero, ENNReal.rpow_zero]
    rw [le_liminf_iff]
    intro v hv
    exact Eventually.of_forall fun _ ↦ hv
  rw [le_liminf_iff]
  intro v hv
  have hvp : v ^ p < ePModulus p f a b δ ^ p := ENNReal.rpow_lt_rpow hv hp0
  rw [ePModulus_rpow hp0, lt_iSup_iff] at hvp; obtain ⟨n, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨u, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨vEnd, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨hfam, hvp⟩ := hvp
  rw [lt_iSup_iff] at hvp; obtain ⟨hδ, hvp⟩ := hvp
  have hvp' : v ^ p < ∑ j : Fin n, (eOsc f (Icc (u j) (vEnd j)) / 1) ^ p := by
    simpa only [div_one] using hvp
  have hev := eventually_sum_eOsc_div_lt hp0 hF (fun j ↦ ⟨hfam.lt j, hfam.Icc_subset_Icc j⟩)
    (fun _ ↦ one_ne_zero) hvp'
  refine hev.mono fun k hk ↦ ?_
  simp only [div_one] at hk
  have hk' := ENNReal.rpow_lt_rpow (hk.trans_le (sum_le_ePModulus_rpow hp0 (F k) hfam hδ))
    (one_div_pos.mpr hp0)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hk'

/-- Minkowski triangle inequality for `ePModulus` (`1 ≤ p`). -/
theorem ePModulus_add_le {p : ℝ} (hp : 1 ≤ p) (f g : ℝ → ℝ) (a b δ : ℝ) :
    ePModulus p (f + g) a b δ ≤ ePModulus p f a b δ + ePModulus p g a b δ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [ePModulus_def, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun hδ ↦ ?_
  have hle : (∑ j : Fin n, eOsc (f + g) (Icc (u j) (v j)) ^ p) ^ (1 / p) ≤
      ePModulus p f a b δ + ePModulus p g a b δ := by
    calc (∑ j : Fin n, eOsc (f + g) (Icc (u j) (v j)) ^ p) ^ (1 / p)
        ≤ (∑ j : Fin n, (eOsc f (Icc (u j) (v j)) + eOsc g (Icc (u j) (v j))) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow
            (Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (eOsc_add_le f g _) hp0.le)
            (one_div_nonneg.mpr hp0.le)
      _ ≤ (∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p) ^ (1 / p) +
            (∑ j : Fin n, eOsc g (Icc (u j) (v j)) ^ p) ^ (1 / p) :=
          ENNReal.Lp_add_le _ _ _ hp
      _ ≤ ePModulus p f a b δ + ePModulus p g a b δ := by
          refine add_le_add ?_ ?_
          · have h1 := ENNReal.rpow_le_rpow (sum_le_ePModulus_rpow hp0 f h hδ)
              (one_div_nonneg.mpr hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
          · have h1 := ENNReal.rpow_le_rpow (sum_le_ePModulus_rpow hp0 g h hδ)
              (one_div_nonneg.mpr hp0.le)
            rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hpow := ENNReal.rpow_le_rpow hle hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow

/-- Upper bound on `ePModulus` for an $\varepsilon$-Lipschitz function on `[a, b]` (`1 ≤ p`). -/
theorem ePModulus_le_of_lipschitz {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ} {a b δ ε : ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ ε * |x - y|) :
    ePModulus p g a b δ ≤ ENNReal.ofReal (ε * (b - a)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [ePModulus_def, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun _ ↦ ?_
  have hosc : ∀ j : Fin n, eOsc g (Icc (u j) (v j)) ≤ ENNReal.ofReal (ε * (v j - u j)) :=
    fun j ↦ eOsc_le_iff.mpr fun x hx y hy ↦ by
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ((hg x (h.Icc_subset_Icc j hx) y
        (h.Icc_subset_Icc j hy)).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩) hε
  calc ∑ j : Fin n, eOsc g (Icc (u j) (v j)) ^ p
      ≤ ∑ j : Fin n, ENNReal.ofReal (ε * (v j - u j)) ^ p :=
        Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hosc j) hp0.le
    _ ≤ (∑ j : Fin n, ENNReal.ofReal (ε * (v j - u j))) ^ p :=
        sum_rpow_le_rpow_sum_ennreal Finset.univ _ hp
    _ = ENNReal.ofReal (∑ j : Fin n, ε * (v j - u j)) ^ p := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg hε (sub_nonneg.mpr (h.lt j).le)]
    _ = ENNReal.ofReal (ε * ∑ j : Fin n, (v j - u j)) ^ p := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (ε * (b - a)) ^ p := by
        gcongr; exact h.sum_length_le hab

/-! ### Repaired Lipschitz bound and errata counterexamples -/

/-- Repaired Riesz $(p, \alpha)$-variation bound for an $\varepsilon$-Lipschitz function on `[a, b]`
(`1 ≤ p`, `α ≤ 1 - 1 / p`, `a ≤ b`, `0 ≤ ε`): the sharp bound is `ε * (b - a) ^ (1 - α)`. -/
theorem eRieszVariation_le_of_lipschitz {p α : ℝ} (hp : 1 ≤ p) (hα : α ≤ 1 - 1 / p)
    {g : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b) (hε : 0 ≤ ε)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ ε * |x - y|) :
    eRieszVariation p α g a b ≤ ENNReal.ofReal (ε * (b - a) ^ (1 - α)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpα : 1 ≤ p * (1 - α) := by
    have h1 : 1 / p ≤ 1 - α := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hp0.le
    rwa [mul_one_div_cancel hp0.ne'] at h2
  have h1α : 0 ≤ 1 - α := by nlinarith
  rw [eRieszVariation_def, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_
  have hterm : ∀ j : Fin n,
      (eOsc g (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p ≤
        ENNReal.ofReal ε ^ p * ENNReal.ofReal (v j - u j) ^ (p * (1 - α)) := fun j ↦ by
    have hlen : 0 < v j - u j := sub_pos.mpr (h.lt j)
    have hosc : eOsc g (Icc (u j) (v j)) ≤
        ENNReal.ofReal ε * ENNReal.ofReal (v j - u j) := by
      rw [← ENNReal.ofReal_mul hε]
      refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ((hg x (h.Icc_subset_Icc j hx) y
        (h.Icc_subset_Icc j hy)).trans ?_)
      exact mul_le_mul_of_nonneg_left
        (abs_sub_le_iff.mpr ⟨sub_le_sub hx.2 hy.1, sub_le_sub hy.2 hx.1⟩) hε
    have hα_pos : 0 < ENNReal.ofReal ((v j - u j) ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlen α)
    have hmul_pow : ENNReal.ofReal (v j - u j) =
        ENNReal.ofReal ((v j - u j) ^ (1 - α)) * ENNReal.ofReal ((v j - u j) ^ α) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlen.le _), ← Real.rpow_add hlen,
        sub_add_cancel, Real.rpow_one]
    have hdiv : eOsc g (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α) ≤
        ENNReal.ofReal ε * ENNReal.ofReal ((v j - u j) ^ (1 - α)) := by
      rw [ENNReal.div_le_iff hα_pos.ne' ENNReal.ofReal_ne_top]
      exact hosc.trans_eq (by rw [hmul_pow, mul_assoc])
    refine (ENNReal.rpow_le_rpow hdiv hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hlen.le _) hp0.le,
      ← Real.rpow_mul hlen.le, mul_comm (1 - α) p,
      ← ENNReal.ofReal_rpow_of_nonneg hlen.le (mul_nonneg hp0.le h1α)]
  calc ∑ j : Fin n, (eOsc g (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p
      ≤ ∑ j : Fin n, ENNReal.ofReal ε ^ p * ENNReal.ofReal (v j - u j) ^ (p * (1 - α)) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ENNReal.ofReal ε ^ p * ∑ j : Fin n, ENNReal.ofReal (v j - u j) ^ (p * (1 - α)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal ε ^ p * (∑ j : Fin n, ENNReal.ofReal (v j - u j)) ^ (p * (1 - α)) := by
        gcongr; exact sum_rpow_le_rpow_sum_ennreal Finset.univ _ hpα
    _ = ENNReal.ofReal ε ^ p * ENNReal.ofReal (∑ j : Fin n, (v j - u j)) ^ (p * (1 - α)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr (h.lt j).le]
    _ ≤ ENNReal.ofReal ε ^ p * ENNReal.ofReal (b - a) ^ (p * (1 - α)) := by
        gcongr; exact h.sum_length_le hab
    _ = ENNReal.ofReal (ε * (b - a) ^ (1 - α)) ^ p := by
        rw [ENNReal.ofReal_mul hε, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hp0.le,
          ← Real.rpow_mul (sub_nonneg.mpr hab), mul_comm (1 - α) p,
          ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (mul_nonneg hp0.le h1α)]

/-- Counterexample on `[0, 16]` with `p = 2`, `α = 1 / 4`, `ε = 1`, `g x = (3 / 4) * x`:
`g` is `(3 / 4)`-Lipschitz (`3 / 4 < 1`), yet `eRieszVariation 2 (1 / 4) g 0 16 ≥ 6 > 4`,
refuting the claimed bound `ε * (b - a) ^ (1 / p)` when `b - a > 1`. -/
theorem counterexample_mainTeoEq2 :
    let g : ℝ → ℝ := fun x ↦ (3 / 4 : ℝ) * x
    (∀ x y : ℝ, |g x - g y| ≤ (3 / 4 : ℝ) * |x - y|) ∧ (3 / 4 : ℝ) < 1 ∧
      ENNReal.ofReal (1 * (16 - 0) ^ (1 / (2 : ℝ))) < eRieszVariation 2 (1 / 4) g 0 16 := by
  intro g
  refine ⟨fun x y ↦ ?_, by norm_num, ?_⟩
  · have heq : g x - g y = (3 / 4 : ℝ) * (x - y) := by simp only [g]; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  · have h4 : (1 : ℝ) * (16 - 0) ^ (1 / (2 : ℝ)) = 4 := by
      have h16 : (16 - 0 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [one_mul, h16, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (16 - 0 : ℝ) ^ (1 / (4 : ℝ)) = 2 := by
      have h16 : (16 - 0 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num)]
      norm_num
    let u : Fin 1 → ℝ := fun _ ↦ 0
    let v : Fin 1 → ℝ := fun _ ↦ 16
    have hfam : IsIntervalFamily 0 16 u v :=
      ⟨fun _ ↦ ⟨le_rfl, by norm_num, le_rfl⟩, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
    have hosc : ENNReal.ofReal 12 ≤ eOsc g (Icc 0 16) := by
      refine le_trans ?_ (edist_le_eOsc (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 16))
        (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 16)))
      rw [edist_dist, Real.dist_eq]
      have h12 : |g 16 - g 0| = 12 := by simp only [g]; norm_num
      rw [h12]
    have h6 : ENNReal.ofReal 6 ≤ eRieszVariation 2 (1 / 4) g 0 16 := by
      have hpow : ENNReal.ofReal 6 ^ (2 : ℝ) ≤ eRieszVariation 2 (1 / 4) g 0 16 ^ (2 : ℝ) := by
        refine le_trans ?_ (sum_le_eRieszVariation_rpow (by norm_num : (0 : ℝ) < 2) (1 / 4) g hfam)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u, v, h2]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by norm_num)]
        simpa only [show (6 : ℝ) * 2 = 12 by norm_num] using hosc
      have h1 := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.rpow_one, ENNReal.rpow_one] at h1
    rw [h4]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) h6

/-- Counterexample on `[0, 2]` with `ε = 1`, `g x = -(3 / 4) * x`: `|g|_{Lip} ≤ 3 / 4 < 1`,
yet `g 2 + 1 = -1 / 2 < 0`, showing that adding `ε` alone does not make `g + ε` nonnegative. -/
theorem counterexample_lipschitz_shift_neg :
    let g : ℝ → ℝ := fun x ↦ -(3 / 4 : ℝ) * x
    (∀ x y : ℝ, |g x - g y| ≤ (3 / 4 : ℝ) * |x - y|) ∧ (3 / 4 : ℝ) < 1 ∧
      eHolderSeminorm 1 g 0 2 < 1 ∧ (2 : ℝ) ∈ Icc 0 2 ∧ g 2 + 1 < 0 := by
  intro g
  refine ⟨fun x y ↦ ?_, by norm_num, ?_, by norm_num, by simp only [g]; norm_num⟩
  · have heq : g x - g y = -(3 / 4 : ℝ) * (x - y) := by simp only [g]; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  · have hhold : HolderOnWith (3 / 4 : ℝ≥0) 1 g (Icc 0 2) := by
      intro x _ y _
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, NNReal.coe_one, ENNReal.rpow_one,
        ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : g x - g y = -(3 / 4 : ℝ) * (x - y) := by simp only [g]; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      simp
    refine (HolderOnWith.eHolderSeminorm_le hhold).trans_lt ?_
    exact_mod_cast (by norm_num : (3 / 4 : ℝ≥0) < 1)

end Papers.arxiv_2607_03450
