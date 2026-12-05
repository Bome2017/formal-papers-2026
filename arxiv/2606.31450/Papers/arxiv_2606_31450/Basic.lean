module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Ulanovskii, Ilya Zlotnikov,
   "Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the
   Frame Property for Gabor Systems", arXiv:2606.31450, https://arxiv.org/abs/2606.31450v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.GeneralFrame.Uniqueness
public import PaperLib.Analysis.Gabor.ShiftInvariant.Stability
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Fourier.Continuous

/-!
# Preliminaries: Shift-Invariant Spaces, Uniqueness Sets, and Source Discrepancies

Formalizes Section 2 of Alexander Ulanovskii and Ilya Zlotnikov, *"Periodic Non-uniqueness Sets for
Shift-invariant Spaces and Parity-Based Obstructions to the Frame Property for Gabor Systems"*
(`arXiv:2606.31450v1`), under standard Lean axioms.

## Main declarations

- Continuous Wiener amalgam norm and shift-stability equivalences (`Papers.arxiv_2606_31450`):
  `contWienerNorm`, `isContWiener_iff_summable_norm`, `hasStableIntegerShifts_of_exists_lp`,
  `hasStableIntegerShifts_iff_no_common_fourier_zero`.
- Uniqueness-set monotonicity, integer-shift invariance, and parity reflection:
  `not_isUniquenessSetInfty_of_subset`, `isUniquenessSetInfty_add_int_iff`,
  `isUniquenessSetInfty_neg_iff_of_even`, `isUniquenessSetInfty_neg_iff_of_odd`,
  `isUniquenessSetInfty_neg_iff_of_parity`.
- Repaired Gabor-frame / uniqueness-set bridge and multi-generator independence criterion:
  `lem_gabor_frames_uniqueness_sets`, `lem_gabor_frames_uniqueness_sets_of_parity`,
  `lem_gabor_frames_uniqueness_sets_of_neg_eq`, `lem_mutual_stable`.
- Genuine-carrier counterexamples for `README.md#formalization-notes`:
  `errata_lem21_counterexample`, `errata_cor33_proof_counterexample`.

## Source correspondence

From `arxiv.tex` (`arXiv:2606.31450v1`, Section 2):
- Equation `\label{wiener}` (`arxiv.tex:138`): `contWienerNorm`, `isContWiener_iff_summable_norm`.
- Equations `\label{eq:stability}`--`\label{eq:stability_fourier}` (`arxiv.tex:146-159`):
  `hasStableIntegerShifts_of_exists_lp`, `hasStableIntegerShifts_iff_no_common_fourier_zero`.
- `\label{lem:gabor_frames_uniquenes_sets}` (`arxiv.tex:168-170`):
  `lem_gabor_frames_uniqueness_sets`, `lem_gabor_frames_uniqueness_sets_of_parity`,
  `errata_lem21_counterexample`.
- `\label{lem:mutual_stable}` (`arxiv.tex:196-207`): `lem_mutual_stable`.
- Dilation-stability step in `\label{cor:lyub_nes}` (`arxiv.tex:262`):
  `errata_cor33_proof_counterexample`.

## Formalization Notes

1. In `\label{lem:gabor_frames_uniquenes_sets}` (`arxiv.tex:168-170`), under the convention
   `G(g, Λ × Γ) = { g(· - λ) e^{2π i γ ·} }`, the reflected translate `-Λ + x` (rather than
   `Λ + x`) must fail to be a uniqueness set for `V^∞(g)` for general asymmetric windows `g ∈ W₀`
   (`errata_lem21_counterexample`); when `g` is even or odd, or `-Λ = Λ`, both formulations agree
   (`lem_gabor_frames_uniqueness_sets_of_parity`, `lem_gabor_frames_uniqueness_sets_of_neg_eq`).
2. In the proof of `\label{cor:lyub_nes}` (`arxiv.tex:262`), stable `βℤ`-shifts of `g` do not
   imply stable `ℤ`-shifts of `x ↦ g(β⁻¹ x)` when `β ≠ 1` (`errata_cor33_proof_counterexample`);
   the statement of Corollary 3.3 holds unconditionally via Zibulski--Zeevi parity.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2606_31450

/-! ### 1. Continuous Wiener norm `‖g‖_{W₀}` and shift-stability equivalences -/

/-- Continuous Wiener amalgam norm `‖g‖_{W₀} = ∑_{k ∈ ℤ} sup_{x ∈ (k, k + 1)} ‖g(x)‖`. -/
def contWienerNorm (g : ℝ → ℂ) : ℝ :=
  ∑' k : ℤ, sSup ((fun x : ℝ ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1))

/-- Definitional equation for `contWienerNorm`. -/
theorem contWienerNorm_def :
    contWienerNorm = fun g : ℝ → ℂ ↦
      ∑' k : ℤ, sSup ((fun x : ℝ ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by rfl

/-- Evaluation formula for `contWienerNorm`. -/
@[simp, grind =]
theorem contWienerNorm_apply (g : ℝ → ℂ) :
    contWienerNorm g =
      ∑' k : ℤ, sSup ((fun x : ℝ ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by rfl

/-- Characterization of `Gabor.IsContWiener` (`g ∈ W₀`) via continuity and summability of the
unit-interval suprema defining `‖g‖_{W₀}`. -/
theorem isContWiener_iff_summable_norm {g : ℝ → ℂ} :
    Gabor.IsContWiener g ↔
      Continuous g ∧
        Summable (fun k : ℤ ↦ sSup ((fun x : ℝ ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1))) := by
  rw [Gabor.isContWiener_iff]
  exact and_congr_right fun hcont ↦ Gabor.isContWiener_iff_summable_iSup hcont

/-- If `g ∈ W₀` has stable integer shifts at some exponent `p₀ ∈ [1, ∞]`, then `g` has stable
integer shifts across all `p ∈ [1, ∞]` simultaneously. -/
theorem hasStableIntegerShifts_of_exists_lp {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (h : Gabor.HasStableShiftsLp g p₀) :
    Gabor.HasStableIntegerShifts g :=
  Gabor.hasStableIntegerShifts_of_hasStableShiftsLp hg.continuous hg.memWienerShiftSpace hp₀ h

/-- Stability of integer shifts of `g ∈ W₀` holds iff there is no `x ∈ [0, 1)` at which
`𝓕 g (x + n) = 0` for every `n ∈ ℤ`. -/
theorem hasStableIntegerShifts_iff_no_common_fourier_zero {g : ℝ → ℂ}
    (hg : Gabor.IsContWiener g) :
    Gabor.HasStableIntegerShifts g ↔
      ¬ ∃ x ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℤ, 𝓕 g (x + n) = 0 := by
  rw [Gabor.hasStableIntegerShifts_iff_fourier_ne_zero hg.continuous hg.memWienerShiftSpace]
  push Not; rfl

/-! ### 2. Uniqueness-set monotonicity, integer shifts, and parity reflection -/

/-- Any subset of a non-uniqueness set for `V^∞(g)` is also a non-uniqueness set for `V^∞(g)`. -/
theorem not_isUniquenessSetInfty_of_subset {g : ℝ → ℂ} {Λ₁ Λ₂ : Set ℝ} (hsub : Λ₁ ⊆ Λ₂)
    (hnot : ¬ Gabor.IsUniquenessSetInfty g Λ₂) :
    ¬ Gabor.IsUniquenessSetInfty g Λ₁ := by
  intro h₁; apply hnot; rw [Gabor.isUniquenessSetInfty_iff] at h₁ ⊢
  exact fun f hf hvan ↦ h₁ f hf fun t ht ↦ hvan t (hsub ht)

/-- Shifting the argument of `Gabor.shiftSeries` by an integer `m : ℤ` shifts the coefficient
sequence by `-m`. -/
theorem shiftSeries_add_int (g : ℝ → ℂ) (c : ℤ → ℂ) (x : ℝ) (m : ℤ) :
    Gabor.shiftSeries g c (x + (m : ℝ)) = Gabor.shiftSeries g (fun n ↦ c (n + m)) x := by
  simp only [Gabor.shiftSeries_apply]
  rw [← (Equiv.addRight m).tsum_eq (fun n : ℤ ↦ c n * g (x + (m : ℝ) - (n : ℝ)))]
  exact tsum_congr fun k ↦ by
    simp only [Equiv.coe_addRight]; congr 2; push_cast; ring

/-- Integer translates preserve membership in `V^∞(g)`. -/
theorem memShiftInvariantInfty_add_int {g f : ℝ → ℂ} (hf : Gabor.memShiftInvariantInfty g f)
    (m : ℤ) : Gabor.memShiftInvariantInfty g (fun x ↦ f (x + (m : ℝ))) := by
  obtain ⟨c, ⟨C, hC⟩, hfeq⟩ := Gabor.memShiftInvariantInfty_iff.mp hf
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ c (n + m),
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨n + m, rfl⟩⟩, fun x ↦ ?_⟩
  rw [hfeq (x + (m : ℝ)), shiftSeries_add_int]

/-- Translating a set `Λ` by an integer `m : ℤ` preserves uniqueness sets for `V^∞(g)`. -/
theorem isUniquenessSetInfty_add_int_iff (g : ℝ → ℂ) (Λ : Set ℝ) (m : ℤ) :
    Gabor.IsUniquenessSetInfty g ((fun t : ℝ ↦ t + (m : ℝ)) '' Λ) ↔
      Gabor.IsUniquenessSetInfty g Λ := by
  simp only [Gabor.isUniquenessSetInfty_iff]
  constructor
  · intro h f hf hvan
    have hfm : (fun x ↦ f (x - (m : ℝ))) = 0 := by
      have hmem : Gabor.memShiftInvariantInfty g (fun x ↦ f (x + ((-m : ℤ) : ℝ))) :=
        memShiftInvariantInfty_add_int hf (-m)
      have heq : (fun x : ℝ ↦ f (x - (m : ℝ))) = (fun x : ℝ ↦ f (x + ((-m : ℤ) : ℝ))) :=
        funext fun x ↦ by push_cast; ring_nf
      rw [heq]
      refine h _ hmem ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa only [Int.cast_neg, add_neg_cancel_right] using hvan t ht
    funext x
    have hx := congrFun hfm (x + (m : ℝ))
    simpa only [add_sub_cancel_right, Pi.zero_apply] using hx
  · intro h f hf hvan
    have hfm : (fun x ↦ f (x + (m : ℝ))) = 0 :=
      h _ (memShiftInvariantInfty_add_int hf m) fun t ht ↦ hvan (t + m) ⟨t, ht, rfl⟩
    funext x
    have hx := congrFun hfm (x - (m : ℝ))
    simpa only [sub_add_cancel, Pi.zero_apply] using hx

/-- Spatial reflection preserves `V^∞(g)` when `g` is even. -/
theorem memShiftInvariantInfty_comp_neg_of_even {g f : ℝ → ℂ} (heven : Function.Even g)
    (hf : Gabor.memShiftInvariantInfty g f) :
    Gabor.memShiftInvariantInfty g (fun x ↦ f (-x)) := by
  obtain ⟨c, ⟨C, hC⟩, hfeq⟩ := Gabor.memShiftInvariantInfty_iff.mp hf
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ c (-n),
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC ⟨-n, rfl⟩⟩, fun x ↦ ?_⟩
  rw [hfeq (-x), Gabor.shiftSeries_apply, Gabor.shiftSeries_apply,
    ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ c n * g (-x - (n : ℝ)))]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, heven (x - (n : ℝ))]

/-- Spatial reflection preserves `V^∞(g)` when `g` is odd. -/
theorem memShiftInvariantInfty_comp_neg_of_odd {g f : ℝ → ℂ} (hodd : Function.Odd g)
    (hf : Gabor.memShiftInvariantInfty g f) :
    Gabor.memShiftInvariantInfty g (fun x ↦ f (-x)) := by
  obtain ⟨c, ⟨C, hC⟩, hfeq⟩ := Gabor.memShiftInvariantInfty_iff.mp hf
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ -c (-n),
    ⟨C, by rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_neg]; exact hC ⟨-n, rfl⟩⟩, fun x ↦ ?_⟩
  rw [hfeq (-x), Gabor.shiftSeries_apply, Gabor.shiftSeries_apply,
    ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ c n * g (-x - (n : ℝ)))]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, hodd (x - (n : ℝ)), neg_mul, mul_neg]

/-- Spatial reflection preserves uniqueness sets for `V^∞(g)` whenever `g` is even or odd. -/
theorem isUniquenessSetInfty_neg_iff_of_parity {g : ℝ → ℂ}
    (hpar : Function.Even g ∨ Function.Odd g) (Λ : Set ℝ) :
    Gabor.IsUniquenessSetInfty g (Neg.neg '' Λ) ↔ Gabor.IsUniquenessSetInfty g Λ := by
  have hclosed : ∀ {f : ℝ → ℂ}, Gabor.memShiftInvariantInfty g f →
      Gabor.memShiftInvariantInfty g (fun x ↦ f (-x)) := fun hf ↦
    hpar.elim (fun he ↦ memShiftInvariantInfty_comp_neg_of_even he hf)
      (fun ho ↦ memShiftInvariantInfty_comp_neg_of_odd ho hf)
  simp only [Gabor.isUniquenessSetInfty_iff]
  refine ⟨fun h f hf hvan ↦ ?_, fun h f hf hvan ↦ ?_⟩
  · have hfn : (fun x ↦ f (-x)) = 0 := h _ (hclosed hf) (by rintro _ ⟨t, ht, rfl⟩; simp [hvan t ht])
    funext x; simpa only [neg_neg, Pi.zero_apply] using congrFun hfn (-x)
  · have hfn : (fun x ↦ f (-x)) = 0 := h _ (hclosed hf) fun t ht ↦ hvan (-t) ⟨t, ht, rfl⟩
    funext x; simpa only [neg_neg, Pi.zero_apply] using congrFun hfn (-x)

/-- Spatial reflection preserves uniqueness sets for `V^∞(g)` when `g` is even. -/
theorem isUniquenessSetInfty_neg_iff_of_even {g : ℝ → ℂ} (heven : Function.Even g) (Λ : Set ℝ) :
    Gabor.IsUniquenessSetInfty g (Neg.neg '' Λ) ↔ Gabor.IsUniquenessSetInfty g Λ :=
  isUniquenessSetInfty_neg_iff_of_parity (.inl heven) Λ

/-- Spatial reflection preserves uniqueness sets for `V^∞(g)` when `g` is odd. -/
theorem isUniquenessSetInfty_neg_iff_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (Λ : Set ℝ) :
    Gabor.IsUniquenessSetInfty g (Neg.neg '' Λ) ↔ Gabor.IsUniquenessSetInfty g Λ :=
  isUniquenessSetInfty_neg_iff_of_parity (.inr hodd) Λ

/-! ### 3. Repaired Lemma 2.1, Parity Specialization, and Lemma 2.2 -/

/-- **Repaired Lemma 2.1**: if `g ∈ W₀` and for some `x : ℝ` the reflected translate `-Λ + x` is
not a uniqueness set for `V^∞(g)`, then `G(g, Λ × ℤ)` does not form a frame for `L²(ℝ)`. -/
theorem lem_gabor_frames_uniqueness_sets {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    {Λ : Set ℝ} {x : ℝ}
    (hnot : ¬ Gabor.IsUniquenessSetInfty g ((fun lam : ℝ ↦ -lam + x) '' Λ)) :
    ¬ Gabor.IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ)) :=
  fun hframe ↦ hnot
    (Gabor.isUniquenessSetInfty_neg_add_of_isGeneralGaborFrame_int
      hg.continuous hg.memWienerShiftSpace hframe x)

/-- **Even/odd Lemma 2.1**: when `g ∈ W₀` is even or odd, if `Λ + x` is not a uniqueness set for
`V^∞(g)`, then `G(g, Λ × ℤ)` does not form a frame for `L²(ℝ)`. -/
theorem lem_gabor_frames_uniqueness_sets_of_parity {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hpar : Function.Even g ∨ Function.Odd g) {Λ : Set ℝ} {x : ℝ}
    (hnot : ¬ Gabor.IsUniquenessSetInfty g ((fun lam : ℝ ↦ lam + x) '' Λ)) :
    ¬ Gabor.IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ)) := by
  refine lem_gabor_frames_uniqueness_sets hg (x := -x) fun hUS ↦ hnot ?_
  have himg : (fun lam : ℝ ↦ -lam + -x) '' Λ = Neg.neg '' ((fun lam : ℝ ↦ lam + x) '' Λ) := by
    ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun lam ↦ and_congr_right fun _ ↦ eq_iff_eq_cancel_right.mpr (by ring)
  rw [himg, isUniquenessSetInfty_neg_iff_of_parity hpar] at hUS
  exact hUS

/-- **Symmetric-set Lemma 2.1**: when `Neg.neg '' Λ = Λ`, if `Λ + x` is not a uniqueness set for
`V^∞(g)`, then `G(g, Λ × ℤ)` does not form a frame for `L²(ℝ)`. -/
theorem lem_gabor_frames_uniqueness_sets_of_neg_eq {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    {Λ : Set ℝ} (hsymm : Neg.neg '' Λ = Λ) {x : ℝ}
    (hnot : ¬ Gabor.IsUniquenessSetInfty g ((fun lam : ℝ ↦ lam + x) '' Λ)) :
    ¬ Gabor.IsGeneralGaborFrame g Λ (Set.range ((↑) : ℤ → ℝ)) := by
  refine lem_gabor_frames_uniqueness_sets hg (x := x) fun hUS ↦ hnot ?_
  have himg : (fun lam : ℝ ↦ -lam + x) '' Λ = (fun lam : ℝ ↦ lam + x) '' Λ := by
    calc (fun lam : ℝ ↦ -lam + x) '' Λ
        = (fun u : ℝ ↦ u + x) '' (Neg.neg '' Λ) := by
          ext y; simp only [Set.mem_image, exists_exists_and_eq_and]
      _ = (fun lam : ℝ ↦ lam + x) '' Λ := by rw [hsymm]
  rwa [himg] at hUS

/-- **Lemma 2.2 (Mutual independence criterion)**: if `g₁, ..., g_N ∈ W₀` satisfy that for every
`ξ ∈ [0, 1]`, the sequence vectors `(𝓕 (g j) (ξ + m))_{m ∈ ℤ}` are `ℂ`-linearly independent, then
`g` satisfies the mutual independence condition. -/
theorem lem_mutual_stable {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, Gabor.IsContWiener (g j))
    (hli : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      LinearIndependent ℂ (fun j : Fin N ↦ fun m : ℤ ↦ 𝓕 (g j) (ξ + m))) :
    Gabor.AreMutuallyIndependent g :=
  Gabor.areMutuallyIndependent_of_fourier_linearIndependent
    (fun j ↦ Gabor.isContWiener_iff.mp (hg j)) hli

/-! ### 4. Genuine-carrier counterexamples for `README.md#formalization-notes` -/

private def lem21TentReal (x : ℝ) : ℝ :=
  max 0 (1 - 12 * |x - 1 / 12|) + max 0 (1 - 6 * |x - 1 / 3|) + max 0 (1 - 4 * |x - 3 / 4|)

/-- Continuous three-tent window on `[0, 1]` vanishing on `{0, 1/6, 1/2, 1}` for the Lemma 2.1
counterexample. -/
def lem21CounterWindow (x : ℝ) : ℂ := (lem21TentReal x : ℂ)

/-- Definitional equation for `lem21CounterWindow`. -/
theorem lem21CounterWindow_def :
    lem21CounterWindow = fun x : ℝ ↦
      ((max 0 (1 - 12 * |x - 1 / 12|) + max 0 (1 - 6 * |x - 1 / 3|) +
        max 0 (1 - 4 * |x - 3 / 4|) : ℝ) : ℂ) := by rfl

/-- Evaluation formula for `lem21CounterWindow`. -/
@[simp, grind =]
theorem lem21CounterWindow_apply (x : ℝ) :
    lem21CounterWindow x =
      ((max 0 (1 - 12 * |x - 1 / 12|) + max 0 (1 - 6 * |x - 1 / 3|) +
        max 0 (1 - 4 * |x - 3 / 4|) : ℝ) : ℂ) := by rfl

/-- Asymmetric `1`-periodic time set `({0, 1/6, 1/2} + ℤ)` for the Lemma 2.1 counterexample. -/
def lem21CounterSet : Set ℝ :=
  ⋃ s ∈ ({(0 : ℝ), 1 / 6, 1 / 2} : Finset ℝ), Set.range (fun k : ℤ ↦ s + (k : ℝ))

/-- Definitional equation for `lem21CounterSet`. -/
theorem lem21CounterSet_def :
    lem21CounterSet =
      ⋃ s ∈ ({(0 : ℝ), 1 / 6, 1 / 2} : Finset ℝ), Set.range (fun k : ℤ ↦ s + (k : ℝ)) := by rfl

private lemma lem21TentReal_nonneg (x : ℝ) : 0 ≤ lem21TentReal x := by
  dsimp [lem21TentReal]; positivity

private lemma lem21TentReal_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : lem21TentReal x = 0 := by
  dsimp [lem21TentReal]
  have h1 : 1 - 12 * |x - 1 / 12| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
  have h2 : 1 - 6 * |x - 1 / 3| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
  have h3 : 1 - 4 * |x - 3 / 4| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]; norm_num

private lemma lem21TentReal_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : lem21TentReal x = 0 := by
  dsimp [lem21TentReal]
  have h1 : 1 - 12 * |x - 1 / 12| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
  have h2 : 1 - 6 * |x - 1 / 3| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
  have h3 : 1 - 4 * |x - 3 / 4| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
  rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]; norm_num

private lemma lem21TentReal_le_one (x : ℝ) : lem21TentReal x ≤ 1 := by
  dsimp [lem21TentReal]
  by_cases h16 : x ≤ 1 / 6
  · have h2 : 1 - 6 * |x - 1 / 3| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
    have h3 : 1 - 4 * |x - 3 / 4| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
    rw [max_eq_left h2, max_eq_left h3, add_zero, add_zero]
    exact max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 12)])
  · by_cases h12 : x ≤ 1 / 2
    · have h1 : 1 - 12 * |x - 1 / 12| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
      have h3 : 1 - 4 * |x - 3 / 4| ≤ 0 := by rw [abs_of_neg (by linarith)]; linarith
      rw [max_eq_left h1, max_eq_left h3, zero_add, add_zero]
      exact max_le zero_le_one (by linarith [abs_nonneg (x - 1 / 3)])
    · have h1 : 1 - 12 * |x - 1 / 12| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
      have h2 : 1 - 6 * |x - 1 / 3| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
      rw [max_eq_left h1, max_eq_left h2, zero_add, zero_add]
      exact max_le zero_le_one (by linarith [abs_nonneg (x - 3 / 4)])

private lemma lem21CounterWindow_zeros :
    lem21CounterWindow 0 = 0 ∧ lem21CounterWindow (1 / 6) = 0 ∧
      lem21CounterWindow (1 / 2) = 0 ∧ lem21CounterWindow (3 / 4) = 1 := by
  simp only [lem21CounterWindow, lem21TentReal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> { norm_num [abs_of_pos, abs_of_neg] }

private lemma isContWiener_lem21CounterWindow : Gabor.IsContWiener lem21CounterWindow := by
  have hcont : Continuous lem21CounterWindow := by
    unfold lem21CounterWindow lem21TentReal; fun_prop
  refine Gabor.isContWiener_iff.mpr ⟨hcont, Gabor.memWienerShiftSpace_iff.mpr
    ⟨hcont.aestronglyMeasurable, fun k ↦ if k = 0 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num,
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk],
      fun k x hx ↦ ?_⟩⟩
  rw [lem21CounterWindow, Complex.norm_real, Real.norm_of_nonneg (lem21TentReal_nonneg _)]
  by_cases hk : k = 0
  · subst hk; simp [lem21TentReal_le_one]
  · simp only [hk, ↓reduceIte]
    rcases (show k ≤ -1 ∨ 1 ≤ k by omega) with hlo | hhi
    · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hlo
      rw [lem21TentReal_eq_zero_of_nonpos (by linarith [hx.2])]
    · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhi
      rw [lem21TentReal_eq_zero_of_one_le (by linarith [hx.1])]

private lemma hasStableIntegerShifts_lem21CounterWindow :
    Gabor.HasStableIntegerShifts lem21CounterWindow := by
  have hcw := isContWiener_lem21CounterWindow
  refine hasStableIntegerShifts_of_exists_lp hcw le_top ?_
  obtain ⟨B, hB, hupp⟩ := Gabor.exists_upper_bound_shiftSeries_lp hcw.memWienerShiftSpace
  refine Gabor.hasStableShiftsLp_iff.mpr ⟨min 1 B, max 1 B, lt_min zero_lt_one hB,
    le_trans (min_le_left _ _) (le_max_left _ _), fun c ↦ ?_⟩
  obtain ⟨hmem, hleB⟩ := hupp ⊤ le_top c
  refine ⟨hmem, ?_, hleB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg c))⟩
  have hc_bdd : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) := memℓp_infty_iff.mp (lp.memℓp c)
  have hf_cont := Gabor.continuous_shiftSeries hcw.continuous hcw.memWienerShiftSpace hc_bdd
  have hf_bdd : BddAbove (Set.range fun x : ℝ ↦ ‖Gabor.shiftSeries lem21CounterWindow c x‖) := by
    refine ⟨max 1 B * ‖c‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hpt : ∀ n : ℤ, x - (n : ℝ) ∉ Set.Ioo (0 : ℝ) 1 → lem21CounterWindow (x - n) = 0 := by
      intro n hn; rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
      rcases hn with hle | hge
      · rw [lem21CounterWindow, lem21TentReal_eq_zero_of_nonpos hle, Complex.ofReal_zero]
      · rw [lem21CounterWindow, lem21TentReal_eq_zero_of_one_le hge, Complex.ofReal_zero]
    rw [Gabor.shiftSeries_apply, tsum_eq_single ⌊x⌋ fun n hn ↦ by
      have hnot : x - (n : ℝ) ∉ Set.Ioo (0 : ℝ) 1 := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt]
        rcases (show n ≤ ⌊x⌋ - 1 ∨ ⌊x⌋ + 1 ≤ n by omega) with h1 | h2
        · right; have : (n : ℝ) ≤ (⌊x⌋ : ℝ) - 1 := by exact_mod_cast h1
          linarith [Int.floor_le x]
        · left; have : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
          linarith [Int.lt_floor_add_one x]
      rw [hpt n hnot, mul_zero]]
    rw [norm_mul, lem21CounterWindow, Complex.norm_real,
      Real.norm_of_nonneg (lem21TentReal_nonneg _)]
    calc ‖c ⌊x⌋‖ * lem21TentReal (x - ⌊x⌋)
        ≤ ‖c‖ * 1 := mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero c ⌊x⌋)
          (lem21TentReal_le_one _) (lem21TentReal_nonneg _) (norm_nonneg c)
      _ = ‖c‖ := mul_one _
      _ ≤ max 1 B * ‖c‖ := le_mul_of_one_le_left (norm_nonneg c) (le_max_left 1 B)
  rw [Gabor.eLpNorm_top_toReal_eq_iSup hf_cont hf_bdd]
  have hsup_ge : ‖c‖ ≤ ⨆ x : ℝ, ‖Gabor.shiftSeries lem21CounterWindow c x‖ := by
    rw [lp.norm_eq_ciSup]
    refine ciSup_le fun n : ℤ ↦ ?_
    have hval : Gabor.shiftSeries lem21CounterWindow c ((n : ℝ) + 3 / 4) = c n := by
      rw [Gabor.shiftSeries_apply, tsum_eq_single n fun m hmn ↦ ?_]
      · rw [add_sub_cancel_left, lem21CounterWindow_zeros.2.2.2, mul_one]
      · have hz : lem21CounterWindow ((n : ℝ) + 3 / 4 - (m : ℝ)) = 0 := by
          rcases (show m ≤ n - 1 ∨ n + 1 ≤ m by omega) with hlo | hhi
          · have hmr : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast hlo
            rw [lem21CounterWindow, lem21TentReal_eq_zero_of_one_le (by linarith),
              Complex.ofReal_zero]
          · have hmr : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hhi
            rw [lem21CounterWindow, lem21TentReal_eq_zero_of_nonpos (by linarith),
              Complex.ofReal_zero]
        rw [hz, mul_zero]
    exact (by rw [hval] : ‖c n‖ = _).trans_le (le_ciSup hf_bdd ((n : ℝ) + 3 / 4))
  calc min 1 B * ‖c‖ ≤ 1 * ‖c‖ :=
        mul_le_mul_of_nonneg_right (min_le_left 1 B) (norm_nonneg c)
    _ = ‖c‖ := one_mul _
    _ ≤ ⨆ x : ℝ, ‖Gabor.shiftSeries lem21CounterWindow c x‖ := hsup_ge

private lemma lem21_three_shift_lower (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / 16 : ℝ) ≤ lem21TentReal r ^ 2 +
      (if r < 1 / 6 then lem21TentReal (r + 5 / 6) else lem21TentReal (r - 1 / 6)) ^ 2 +
      (if r < 1 / 2 then lem21TentReal (r + 1 / 2) else lem21TentReal (r - 1 / 2)) ^ 2 := by
  have hsq : ∀ {a b c : ℝ}, 1 / 4 ≤ a ∨ 1 / 4 ≤ b ∨ 1 / 4 ≤ c →
      0 ≤ a → 0 ≤ b → 0 ≤ c → (1 / 16 : ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c hor ha hb hc
    rcases hor with h | h | h
    · nlinarith [sq_nonneg b, sq_nonneg c]
    · nlinarith [sq_nonneg a, sq_nonneg c]
    · nlinarith [sq_nonneg a, sq_nonneg b]
  refine hsq ?_ (lem21TentReal_nonneg _)
    (by split_ifs <;> exact lem21TentReal_nonneg _)
    (by split_ifs <;> exact lem21TentReal_nonneg _)
  by_cases h1 : r ≤ 3 / 48
  · right; left
    have hlt : r < 1 / 6 := by linarith
    simp only [hlt, ↓reduceIte, lem21TentReal]
    have hge : 1 / 4 ≤ 1 - 4 * |r + 5 / 6 - 3 / 4| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith [le_max_left 0 (1 - 12 * |r + 5 / 6 - 1 / 12|),
      le_max_left 0 (1 - 6 * |r + 5 / 6 - 1 / 3|), le_max_right 0 (1 - 4 * |r + 5 / 6 - 3 / 4|)]
  · by_cases h2 : r ≤ 7 / 48
    · left; dsimp [lem21TentReal]
      have hge : 1 / 4 ≤ 1 - 12 * |r - 1 / 12| := by
        cases le_total r (1 / 12) with
        | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
        | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
      linarith [le_max_right 0 (1 - 12 * |r - 1 / 12|),
        le_max_left 0 (1 - 6 * |r - 1 / 3|), le_max_left 0 (1 - 4 * |r - 3 / 4|)]
    · by_cases h3 : r ≤ 10 / 48
      · right; right
        have hlt : r < 1 / 2 := by linarith
        simp only [hlt, ↓reduceIte, lem21TentReal]
        have hge : 1 / 4 ≤ 1 - 4 * |r + 1 / 2 - 3 / 4| := by
          cases le_total (r + 1 / 2) (3 / 4) with
          | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
          | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
        linarith [le_max_left 0 (1 - 12 * |r + 1 / 2 - 1 / 12|),
          le_max_left 0 (1 - 6 * |r + 1 / 2 - 1 / 3|),
          le_max_right 0 (1 - 4 * |r + 1 / 2 - 3 / 4|)]
      · by_cases h4 : r ≤ 22 / 48
        · left; dsimp [lem21TentReal]
          have hge : 1 / 4 ≤ 1 - 6 * |r - 1 / 3| := by
            cases le_total r (1 / 3) with
            | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
            | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
          linarith [le_max_left 0 (1 - 12 * |r - 1 / 12|),
            le_max_right 0 (1 - 6 * |r - 1 / 3|), le_max_left 0 (1 - 4 * |r - 3 / 4|)]
        · by_cases h5 : r ≤ 27 / 48
          · right; left
            have hnlt : ¬ r < 1 / 6 := by linarith
            simp only [hnlt, ↓reduceIte, lem21TentReal]
            have hge : 1 / 4 ≤ 1 - 6 * |r - 1 / 6 - 1 / 3| := by
              cases le_total (r - 1 / 6) (1 / 3) with
              | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
              | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
            linarith [le_max_left 0 (1 - 12 * |r - 1 / 6 - 1 / 12|),
              le_max_right 0 (1 - 6 * |r - 1 / 6 - 1 / 3|),
              le_max_left 0 (1 - 4 * |r - 1 / 6 - 3 / 4|)]
          · by_cases h6 : r ≤ 45 / 48
            · left; dsimp [lem21TentReal]
              have hge : 1 / 4 ≤ 1 - 4 * |r - 3 / 4| := by
                cases le_total r (3 / 4) with
                | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
                | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
              linarith [le_max_left 0 (1 - 12 * |r - 1 / 12|),
                le_max_left 0 (1 - 6 * |r - 1 / 3|), le_max_right 0 (1 - 4 * |r - 3 / 4|)]
            · right; left
              have hnlt : ¬ r < 1 / 6 := by linarith
              simp only [hnlt, ↓reduceIte, lem21TentReal]
              have hge : 1 / 4 ≤ 1 - 4 * |r - 1 / 6 - 3 / 4| := by
                cases le_total (r - 1 / 6) (3 / 4) with
                | inl hle => rw [abs_of_nonpos (by linarith)]; linarith
                | inr hge' => rw [abs_of_nonneg (by linarith)]; linarith
              linarith [le_max_left 0 (1 - 12 * |r - 1 / 6 - 1 / 12|),
                le_max_left 0 (1 - 6 * |r - 1 / 6 - 1 / 3|),
                le_max_right 0 (1 - 4 * |r - 1 / 6 - 3 / 4|)]

private lemma measurable_lem21Weight (s : ℝ) :
    Measurable fun ξ : ℝ ↦ lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 := by
  have hm1 : Measurable lem21TentReal := by
    unfold lem21TentReal; exact (by fun_prop : Continuous _).measurable
  have hmfl : Measurable fun ξ : ℝ ↦ (⌊ξ - s⌋ : ℝ) :=
    (measurable_of_countable _).comp
      (Int.measurable_floor.comp (measurable_id.sub measurable_const))
  exact (hm1.comp ((measurable_id.sub measurable_const).sub hmfl)).pow_const 2

private lemma coset_tsum_lem21CounterWindow (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∑' p : ℤ × ℤ, ‖⟪Gabor.timeFreqShiftLp (s + (p.1 : ℝ)) (p.2 : ℝ)
        (isContWiener_lem21CounterWindow.memWienerShiftSpace.memLp_two.toLp lem21CounterWindow),
      f⟫_ℂ‖ ^ 2) =
      ∫ ξ : ℝ, lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 ∂volume := by
  let hg := isContWiener_lem21CounterWindow.memWienerShiftSpace
  have hpt : ∀ k : ℤ,
      HasSum (fun m : ℤ ↦ ‖⟪Gabor.timeFreqShiftLp (s + (k : ℝ)) (m : ℝ)
          (hg.memLp_two.toLp lem21CounterWindow), f⟫_ℂ‖ ^ 2)
        (∫ ξ in Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1),
          lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 ∂volume) := fun k ↦ by
    have hparse := Gabor.hasSum_norm_inner_timeFreqShiftLp_int hg (s + (k : ℝ) + 1 / 2)
      (s + (k : ℝ)) f
    have hI : Set.Ico (s + (k : ℝ) + 1 / 2 - 1 / 2) (s + (k : ℝ) + 1 / 2 + 1 / 2) =
        Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1) := by congr 1 <;> ring
    rw [hI] at hparse
    have heq_int :
        (∫ ξ in Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1),
          ‖∑' n : ℤ, star (lem21CounterWindow (ξ + (n : ℝ) - (s + (k : ℝ)))) *
            (f : ℝ → ℂ) (ξ + (n : ℝ))‖ ^ 2 ∂volume) =
        (∫ ξ in Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1),
          lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 ∂volume) := by
      refine setIntegral_congr_fun measurableSet_Ico fun ξ hξ ↦ ?_
      have hfl : ⌊ξ - s⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      rw [tsum_eq_single 0 fun n hn ↦ ?_]
      · simp only [Int.cast_zero, add_zero, norm_mul, norm_star, mul_pow, hfl]
        rw [lem21CounterWindow, Complex.norm_real, Real.norm_of_nonneg (lem21TentReal_nonneg _)]
        congr 3; ring
      · have hz : lem21CounterWindow (ξ + (n : ℝ) - (s + (k : ℝ))) = 0 := by
          rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with hlo | hhi
          · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hlo
            rw [lem21CounterWindow, lem21TentReal_eq_zero_of_nonpos (by linarith [hξ.2]),
              Complex.ofReal_zero]
          · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
            rw [lem21CounterWindow, lem21TentReal_eq_zero_of_one_le (by linarith [hξ.1]),
              Complex.ofReal_zero]
        rw [hz, star_zero, zero_mul]
    rwa [heq_int] at hparse
  have hf_int : Integrable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hprod_int : Integrable
      (fun ξ : ℝ ↦ lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume :=
    hf_int.bdd_mul (measurable_lem21Weight s).aestronglyMeasurable (c := 1) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [lem21TentReal_nonneg (ξ - s - ⌊ξ - s⌋), lem21TentReal_le_one (ξ - s - ⌊ξ - s⌋)])
  have hiUnion : (⋃ k : ℤ, Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1)) = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨⌊x - s⌋, ?_, ?_⟩⟩
    · linarith [Int.floor_le (x - s)]
    · linarith [Int.lt_floor_add_one (x - s)]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      Set.Ico (s + (k : ℝ)) (s + (k : ℝ) + 1)) := by
    intro j k _; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    have h1 : j < k + 1 :=
      by exact_mod_cast (show (j : ℝ) < (k : ℝ) + 1 by linarith [hx1.1, hx2.2])
    have h2 : k < j + 1 :=
      by exact_mod_cast (show (k : ℝ) < (j : ℝ) + 1 by linarith [hx2.1, hx1.2])
    omega
  have hint_sum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj hprod_int.integrableOn
  rw [hiUnion, Measure.restrict_univ] at hint_sum
  have hsum_prod : Summable (fun p : ℤ × ℤ ↦
      ‖⟪Gabor.timeFreqShiftLp (s + (p.1 : ℝ)) (p.2 : ℝ)
        (hg.memLp_two.toLp lem21CounterWindow), f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun k ↦ (hpt k).summable,
      by simpa only [fun k ↦ (hpt k).tsum_eq] using hint_sum.summable⟩
  rw [hsum_prod.tsum_prod]; simp_rw [(hpt _).tsum_eq]; exact hint_sum.tsum_eq

/-- **Counterexample to unreflected Lemma 2.1 (`arxiv.tex:168-170`)**: `lem21CounterWindow ∈ W₀`
has stable integer shifts, `0 ∈ [0, 1)`, and `lem21CounterSet + 0` is **not** a uniqueness set for
`V^∞(lem21CounterWindow)`, yet `G(lem21CounterWindow, lem21CounterSet × ℤ)` **is** a frame for
`L²(ℝ)`. -/
theorem errata_lem21_counterexample :
    Gabor.IsContWiener lem21CounterWindow ∧
      Gabor.HasStableIntegerShifts lem21CounterWindow ∧
      (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      ¬ Gabor.IsUniquenessSetInfty lem21CounterWindow ((fun lam ↦ lam + 0) '' lem21CounterSet) ∧
      Gabor.IsGeneralGaborFrame lem21CounterWindow lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) := by
  have hcw := isContWiener_lem21CounterWindow
  refine ⟨hcw, hasStableIntegerShifts_lem21CounterWindow, ⟨le_rfl, zero_lt_one⟩, ?_, ?_⟩
  · rw [Gabor.isUniquenessSetInfty_iff]; push Not
    refine ⟨Gabor.shiftSeries lem21CounterWindow (fun _ ↦ 1),
      Gabor.memShiftInvariantInfty_iff.mpr ⟨fun _ ↦ 1, ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩,
        fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro _ ⟨lam, hlam, rfl⟩
      dsimp only
      rw [add_zero]
      simp only [lem21CounterSet, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
        Set.mem_range, exists_prop] at hlam
      obtain ⟨s, hs, k, rfl⟩ := hlam
      rw [Gabor.shiftSeries_apply]
      refine (tsum_congr fun n : ℤ ↦ ?_).trans tsum_zero
      rw [one_mul]
      rcases eq_or_ne n k with rfl | hnk
      · rw [add_sub_cancel_right]
        rcases hs with rfl | rfl | rfl
        · exact lem21CounterWindow_zeros.1
        · exact lem21CounterWindow_zeros.2.1
        · exact lem21CounterWindow_zeros.2.2.1
      · have hs_bounds : 0 ≤ s ∧ s ≤ 1 / 2 := by
          rcases hs with rfl | rfl | rfl <;> constructor <;> norm_num
        rcases (show n ≤ k - 1 ∨ k + 1 ≤ n by omega) with hlo | hhi
        · have hnr : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hlo
          rw [lem21CounterWindow,
            lem21TentReal_eq_zero_of_one_le (by linarith [hs_bounds.1]), Complex.ofReal_zero]
        · have hnr : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hhi
          rw [lem21CounterWindow,
            lem21TentReal_eq_zero_of_nonpos (by linarith [hs_bounds.2]), Complex.ofReal_zero]
    · intro hzero
      have h34 := congrFun hzero (3 / 4)
      rw [Gabor.shiftSeries_apply, tsum_eq_single 0 fun n hn ↦ by
        rcases (show n ≤ -1 ∨ 1 ≤ n by omega) with hlo | hhi
        · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hlo
          rw [lem21CounterWindow, lem21TentReal_eq_zero_of_one_le (by linarith),
            Complex.ofReal_zero, mul_zero]
        · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
          rw [lem21CounterWindow, lem21TentReal_eq_zero_of_nonpos (by linarith),
            Complex.ofReal_zero, mul_zero]] at h34
      simp only [Int.cast_zero, sub_zero, one_mul, Pi.zero_apply,
        lem21CounterWindow_zeros.2.2.2] at h34
      exact one_ne_zero h34
  · refine Gabor.isGeneralGaborFrame_of_finite_union_bessel hcw.memWienerShiftSpace
      ({(0 : ℝ), 1 / 6, 1 / 2} : Finset ℝ) subset_rfl (by norm_num : (0 : ℝ) < 1 / 16) fun f ↦ ?_
    let S : Finset ℝ := {(0 : ℝ), 1 / 6, 1 / 2}
    let gLp := hcw.memWienerShiftSpace.memLp_two.toLp lem21CounterWindow
    let cosetVal : Fin 3 → ℝ := fun i ↦
      if i.1 = 0 then 0 else if i.1 = 1 then 1 / 6 else 1 / 2
    have hcoset_le : ∀ s ∈ S, ∀ k m : ℤ, s + (k : ℝ) ∈ lem21CounterSet ∧
        (m : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) := fun s hs k m ↦
      ⟨Set.mem_iUnion₂.mpr ⟨s, hs, ⟨k, rfl⟩⟩, ⟨m, rfl⟩⟩
    let emb : (Fin 3 × ℤ) × ℤ → ↥lem21CounterSet × ↥(Set.range ((↑) : ℤ → ℝ)) := fun ⟨⟨i, k⟩, m⟩ ↦
      have hs : cosetVal i ∈ S := by fin_cases i <;> simp [cosetVal, S]
      (⟨cosetVal i + k, (hcoset_le (cosetVal i) hs k m).1⟩, ⟨m, m, rfl⟩)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨i₁, k₁⟩, m₁⟩ ⟨⟨i₂, k₂⟩, m₂⟩ h
      have hm : m₁ = m₂ := Int.cast_injective (congrArg (fun p ↦ p.2.1) h)
      have hsk : cosetVal i₁ + (k₁ : ℝ) = cosetVal i₂ + (k₂ : ℝ) := congrArg (fun p ↦ p.1.1) h
      have hi : i₁ = i₂ := by
        by_contra hne
        fin_cases i₁ <;> fin_cases i₂ <;> dsimp [cosetVal] at hsk
        · exact hne rfl
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = 1 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = 1)
          omega
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = 3 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = 3)
          omega
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = -1 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = -1)
          omega
        · exact hne rfl
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = 2 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = 2)
          omega
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = -3 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = -3)
          omega
        · have h6 : (6 : ℤ) * k₁ - 6 * k₂ = -2 := by
            exact_mod_cast (by linarith [hsk] : (6 : ℝ) * k₁ - 6 * k₂ = -2)
          omega
        · exact hne rfl
      subst hi hm
      have hk : k₁ = k₂ := Int.cast_injective (add_left_cancel hsk)
      subst hk; rfl
    obtain ⟨B, hB⟩ := Gabor.isGeneralBesselFamily_union_finset_int hcw.memWienerShiftSpace S
      (Λ := lem21CounterSet) subset_rfl
    have hsum_all := hB.summable f
    have hsum_emb : Summable (fun q : (Fin 3 × ℤ) × ℤ ↦
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) (emb q),
          f⟫_ℂ‖ ^ 2) := by
      classical
      refine summable_of_sum_le (c := B * ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
      rw [← Finset.sum_image (f := fun p ↦
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2)
        fun _ _ _ _ h ↦ hemb_inj h]
      exact (hsum_all.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans (hB.tsum_le f)
    have htsum_ge : (∑' q : (Fin 3 × ℤ) × ℤ,
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) (emb q),
          f⟫_ℂ‖ ^ 2) ≤
        ∑' p : ↥lem21CounterSet × ↥(Set.range ((↑) : ℤ → ℝ)),
          ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) p,
            f⟫_ℂ‖ ^ 2 := by
      classical
      refine hsum_emb.tsum_le_of_sum_le fun F ↦ ?_
      rw [← Finset.sum_image (f := fun p ↦
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) p, f⟫_ℂ‖ ^ 2)
        fun _ _ _ _ h ↦ hemb_inj h]
      exact hsum_all.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    refine le_trans ?_ htsum_ge
    let e3 : Fin 3 × (ℤ × ℤ) ≃ (Fin 3 × ℤ) × ℤ :=
      ⟨fun ⟨i, k, m⟩ ↦ ((i, k), m), fun ⟨⟨i, k⟩, m⟩ ↦ (i, (k, m)), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e3.tsum_eq]
    have hsum_e3 : Summable (fun q : Fin 3 × (ℤ × ℤ) ↦
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) (emb (e3 q)),
          f⟫_ℂ‖ ^ 2) := e3.summable_iff.mpr hsum_emb
    rw [hsum_e3.tsum_prod' fun i ↦ by
      classical
      refine summable_of_sum_le (c := ∑' q, ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet
          (Set.range ((↑) : ℤ → ℝ)) (emb (e3 q)), f⟫_ℂ‖ ^ 2) (fun _ ↦ sq_nonneg _) fun F ↦ ?_
      rw [← Finset.sum_image (f := fun q : Fin 3 × (ℤ × ℤ) ↦
        ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet (Set.range ((↑) : ℤ → ℝ)) (emb (e3 q)),
          f⟫_ℂ‖ ^ 2) fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
      exact hsum_e3.sum_le_tsum _ fun _ _ ↦ sq_nonneg _]
    have hcoset_eq : ∀ i : Fin 3,
        (∑' p : ℤ × ℤ, ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet
            (Set.range ((↑) : ℤ → ℝ)) (emb (e3 (i, p))), f⟫_ℂ‖ ^ 2) =
          ∫ ξ : ℝ,
            lem21TentReal (ξ - cosetVal i - ⌊ξ - cosetVal i⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 ∂volume :=
      fun i ↦ by
        have hterm : (fun p : ℤ × ℤ ↦ ‖⟪Gabor.generalGaborSystemLp gLp lem21CounterSet
              (Set.range ((↑) : ℤ → ℝ)) (emb (e3 (i, p))), f⟫_ℂ‖ ^ 2) =
            fun p : ℤ × ℤ ↦ ‖⟪Gabor.timeFreqShiftLp (cosetVal i + (p.1 : ℝ)) (p.2 : ℝ)
              (isContWiener_lem21CounterWindow.memWienerShiftSpace.memLp_two.toLp
                lem21CounterWindow), f⟫_ℂ‖ ^ 2 := by
          funext ⟨k, m⟩
          simp [e3, emb, gLp, Gabor.generalGaborSystemLp_apply]
        rw [hterm, coset_tsum_lem21CounterWindow]
    rw [tsum_fintype, Fin.sum_univ_three, hcoset_eq 0, hcoset_eq 1, hcoset_eq 2]
    have hc0 : cosetVal 0 = 0 := rfl
    have hc1 : cosetVal 1 = 1 / 6 := rfl
    have hc2 : cosetVal 2 = 1 / 2 := rfl
    rw [hc0, hc1, hc2]
    have hf_int : Integrable (fun ξ : ℝ ↦ ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp f).integrable_norm_pow two_ne_zero
    have hw_int : ∀ s : ℝ, Integrable
        (fun ξ : ℝ ↦ lem21TentReal (ξ - s - ⌊ξ - s⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume := fun s ↦
      hf_int.bdd_mul (measurable_lem21Weight s).aestronglyMeasurable (c := 1)
        (.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [lem21TentReal_nonneg (ξ - s - ⌊ξ - s⌋),
            lem21TentReal_le_one (ξ - s - ⌊ξ - s⌋)])
    have hw_int01 : Integrable (fun ξ : ℝ ↦
        lem21TentReal (ξ - 0 - ⌊ξ - 0⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 +
          lem21TentReal (ξ - 1 / 6 - ⌊ξ - 1 / 6⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume :=
      (hw_int 0).add (hw_int (1 / 6))
    have hw_int012 : Integrable (fun ξ : ℝ ↦
        (lem21TentReal (ξ - 0 - ⌊ξ - 0⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2 +
          lem21TentReal (ξ - 1 / 6 - ⌊ξ - 1 / 6⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2) +
          lem21TentReal (ξ - 1 / 2 - ⌊ξ - 1 / 2⌋) ^ 2 * ‖(f : ℝ → ℂ) ξ‖ ^ 2) volume :=
      hw_int01.add (hw_int (1 / 2))
    rw [← integral_add (hw_int 0) (hw_int (1 / 6)), ← integral_add hw_int01 (hw_int (1 / 2))]
    have hnorm_sq : ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖(f : ℝ → ℂ) ξ‖ ^ 2 ∂volume := by
      have h := congrArg (RCLike.re (K := ℂ))
        (L2.inner_def (𝕜 := ℂ) (μ := (volume : Measure ℝ)) f f)
      rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
      simpa only [inner_self_eq_norm_sq] using h
    rw [hnorm_sq, ← integral_const_mul]
    refine integral_mono (hf_int.const_mul (1 / 16)) hw_int012 fun ξ ↦ ?_
    dsimp only
    set r : ℝ := ξ - ⌊ξ⌋
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le ξ)
    have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)
    have hs0 : ξ - 0 - ⌊ξ - 0⌋ = r := by simp [r]
    have hs16 : lem21TentReal (ξ - 1 / 6 - ⌊ξ - 1 / 6⌋) =
        if r < 1 / 6 then lem21TentReal (r + 5 / 6) else lem21TentReal (r - 1 / 6) := by
      split_ifs with hlt
      · have hfl : ⌊ξ - 1 / 6⌋ = ⌊ξ⌋ - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        congr 1; rw [hfl]; push_cast; linarith [show r = ξ - ⌊ξ⌋ from rfl]
      · have hfl : ⌊ξ - 1 / 6⌋ = ⌊ξ⌋ :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        congr 1; rw [hfl]; linarith [show r = ξ - ⌊ξ⌋ from rfl]
    have hs12 : lem21TentReal (ξ - 1 / 2 - ⌊ξ - 1 / 2⌋) =
        if r < 1 / 2 then lem21TentReal (r + 1 / 2) else lem21TentReal (r - 1 / 2) := by
      split_ifs with hlt
      · have hfl : ⌊ξ - 1 / 2⌋ = ⌊ξ⌋ - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        congr 1; rw [hfl]; push_cast; linarith [show r = ξ - ⌊ξ⌋ from rfl]
      · have hfl : ⌊ξ - 1 / 2⌋ = ⌊ξ⌋ :=
          Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        congr 1; rw [hfl]; linarith [show r = ξ - ⌊ξ⌋ from rfl]
    rw [hs0, hs16, hs12, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (lem21_three_shift_lower r hr0 hr1) (sq_nonneg _)

/-! ### 5. Counterexample to dilation-stability claim in Proof of Corollary 3.3 -/

/-- Odd window `x ↦ gaussianWindow (x - 1/4) - gaussianWindow (x + 1/4)` in `W₀` with stable
`2ℤ`-shifts whose `1/2`-dilation `x ↦ g(x / 2)` does not have stable `ℤ`-shifts. -/
def cor33CounterWindow (x : ℝ) : ℂ :=
  Gabor.gaussianWindow (x - 1 / 4) - Gabor.gaussianWindow (x + 1 / 4)

/-- Definitional equation for `cor33CounterWindow`. -/
theorem cor33CounterWindow_def :
    cor33CounterWindow = fun x : ℝ ↦
      Gabor.gaussianWindow (x - 1 / 4) - Gabor.gaussianWindow (x + 1 / 4) := by rfl

/-- Evaluation formula for `cor33CounterWindow`. -/
@[simp, grind =]
theorem cor33CounterWindow_apply (x : ℝ) :
    cor33CounterWindow x =
      Gabor.gaussianWindow (x - 1 / 4) - Gabor.gaussianWindow (x + 1 / 4) := by rfl

private lemma isContWiener_cor33CounterWindow : Gabor.IsContWiener cor33CounterWindow := by
  have hcont : Continuous cor33CounterWindow := by
    rw [cor33CounterWindow_def]
    exact (Gabor.continuous_gaussianWindow.comp (continuous_id.sub continuous_const)).sub
      (Gabor.continuous_gaussianWindow.comp (continuous_id.add continuous_const))
  have h1 : Gabor.MemWienerShiftSpace (fun x : ℝ ↦ Gabor.gaussianWindow (x - 1 / 4)) := by
    obtain ⟨w, hw0, hwsum, hwbdd⟩ := (Gabor.memWienerShiftSpace_iff.mp
      Gabor.memWienerShiftSpace_gaussianWindow).2
    have hwsum' : Summable fun k : ℤ ↦ w (k - 1) :=
      (Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum
    refine Gabor.memWienerShiftSpace_iff.mpr
      ⟨(Gabor.continuous_gaussianWindow.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable,
        fun k ↦ w (k - 1) + w k, fun k ↦ add_nonneg (hw0 _) (hw0 _),
        hwsum'.add hwsum, fun k x hx ↦ ?_⟩
    by_cases hlt : x < 1 / 4
    · have hmem : (x + 3 / 4) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have heq : x + (k : ℝ) - 1 / 4 = (x + 3 / 4) + ((k - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq]; linarith [hwbdd (k - 1) (x + 3 / 4) hmem, hw0 k]
    · have hmem : (x - 1 / 4) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have heq : x + (k : ℝ) - 1 / 4 = (x - 1 / 4) + (k : ℝ) := by ring
      rw [heq]; linarith [hwbdd k (x - 1 / 4) hmem, hw0 (k - 1)]
  have h2 : Gabor.MemWienerShiftSpace
      (fun x : ℝ ↦ (-1 : ℂ) * Gabor.gaussianWindow (x + 1 / 4)) := by
    have hneg := h1.comp_neg
    have heq : (fun x : ℝ ↦ (-1 : ℂ) * Gabor.gaussianWindow (x + 1 / 4)) =
        fun x : ℝ ↦ (-1 : ℂ) * Gabor.gaussianWindow (-x - 1 / 4) := by
      funext x; rw [show -x - 1 / 4 = -(x + 1 / 4) by ring, Gabor.gaussianWindow_neg]
    rw [heq]; exact hneg.const_mul (-1)
  refine Gabor.isContWiener_iff.mpr ⟨hcont, ?_⟩
  have heq : cor33CounterWindow = fun x : ℝ ↦
      Gabor.gaussianWindow (x - 1 / 4) + (-1 : ℂ) * Gabor.gaussianWindow (x + 1 / 4) := by
    funext x; simp [cor33CounterWindow_apply, sub_eq_add_neg]
  rw [heq]; exact h1.add h2

private lemma fourier_cor33CounterWindow (η : ℝ) :
    𝓕 cor33CounterWindow η =
      (Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * η) -
        Complex.exp (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * η)) *
        Gabor.gaussianWindow η := by
  have heq : cor33CounterWindow =
      Gabor.translateFun (1 / 4) Gabor.gaussianWindow -
        Gabor.translateFun (-1 / 4) Gabor.gaussianWindow := by
    funext x
    simp only [cor33CounterWindow_apply, Pi.sub_apply, Gabor.translateFun_apply]
    congr 2; ring
  have hint1 : Integrable (Gabor.translateFun (1 / 4) Gabor.gaussianWindow) volume := by
    rw [Gabor.translateFun_def]
    exact Gabor.integrable_gaussianWindow.comp_sub_right (1 / 4)
  have hint2 : Integrable (Gabor.translateFun (-1 / 4) Gabor.gaussianWindow) volume := by
    rw [Gabor.translateFun_def]
    exact Gabor.integrable_gaussianWindow.comp_sub_right (-1 / 4)
  rw [heq, hint1.fourier_sub hint2, Pi.sub_apply,
    Gabor.fourier_translateFun, Gabor.fourier_translateFun,
    Gabor.fourier_gaussianWindow, sub_mul]

/-- **Counterexample to dilation-stability step in Proof of Corollary 3.3 (`arxiv.tex:262`)**:
`cor33CounterWindow ∈ W₀` is odd and has stable `2ℤ`-shifts (`β = 2`), yet the dilated window
`g_β(x) = cor33CounterWindow(x / 2)` fails to have stable `ℤ`-shifts. -/
theorem errata_cor33_proof_counterexample :
    Gabor.IsContWiener cor33CounterWindow ∧
      Function.Odd cor33CounterWindow ∧
      Gabor.HasStableScaledShifts cor33CounterWindow 2 ∧
      ¬ Gabor.HasStableIntegerShifts (fun x : ℝ ↦ cor33CounterWindow (x / 2)) := by
  have hcw := isContWiener_cor33CounterWindow
  refine ⟨hcw, fun x ↦ ?_, ?_, ?_⟩
  · simp only [cor33CounterWindow_apply]
    rw [show -x - 1 / 4 = -(x + 1 / 4) by ring, show -x + 1 / 4 = -(x - 1 / 4) by ring,
      Gabor.gaussianWindow_neg, Gabor.gaussianWindow_neg, neg_sub]
  · rw [Gabor.hasStableScaledShifts_iff_fourier_ne_zero two_pos hcw.continuous
      hcw.memWienerShiftSpace]
    intro ξ _
    by_contra! hall
    have h0 := hall 0
    have h2 := hall 2
    rw [fourier_cor33CounterWindow, mul_eq_zero] at h0 h2
    have he0 :
        Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * (((ξ + (0 : ℤ)) / 2 : ℝ) : ℂ)) =
          Complex.exp
            (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * (((ξ + (0 : ℤ)) / 2 : ℝ) : ℂ)) :=
      sub_eq_zero.mp (h0.resolve_right (Gabor.gaussianWindow_ne_zero _))
    have he2 :
        Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * (((ξ + (2 : ℤ)) / 2 : ℝ) : ℂ)) =
          Complex.exp
            (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * (((ξ + (2 : ℤ)) / 2 : ℝ) : ℂ)) :=
      sub_eq_zero.mp (h2.resolve_right (Gabor.gaussianWindow_ne_zero _))
    have hsplit1 :
        (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * (((ξ + (2 : ℤ)) / 2 : ℝ) : ℂ)) =
          (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * (((ξ + (0 : ℤ)) / 2 : ℝ) : ℂ)) +
            (-(Real.pi * Complex.I / 2)) := by push_cast; ring
    have hsplit2 :
        (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * (((ξ + (2 : ℤ)) / 2 : ℝ) : ℂ)) =
          (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * (((ξ + (0 : ℤ)) / 2 : ℝ) : ℂ)) +
            (Real.pi * Complex.I / 2) := by push_cast; ring
    rw [hsplit1, hsplit2, Complex.exp_add, Complex.exp_add, he0] at he2
    have hpi2 := mul_left_cancel₀ (Complex.exp_ne_zero _) he2
    have hpi : Complex.exp (Real.pi * Complex.I) = 1 := by
      calc Complex.exp (Real.pi * Complex.I)
          = Complex.exp (Real.pi * Complex.I / 2) *
              Complex.exp (Real.pi * Complex.I / 2) := by
            rw [← Complex.exp_add]; congr 1; ring
        _ = Complex.exp (-(Real.pi * Complex.I / 2)) *
              Complex.exp (Real.pi * Complex.I / 2) := by rw [← hpi2]
        _ = Complex.exp 0 := by rw [← Complex.exp_add]; congr 1; ring
        _ = 1 := Complex.exp_zero
    rw [Complex.exp_pi_mul_I] at hpi
    norm_num at hpi
  · have hdil : (fun x : ℝ ↦ cor33CounterWindow (x / 2)) =
        fun x : ℝ ↦ cor33CounterWindow ((1 / 2 : ℝ) * x) := by
      funext x; congr 1; ring
    rw [hdil, ← Gabor.hasStableScaledShifts_iff,
      Gabor.hasStableScaledShifts_iff_fourier_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
        hcw.continuous hcw.memWienerShiftSpace]
    intro hall
    obtain ⟨n, hn⟩ := hall 0 ⟨le_rfl, zero_lt_one⟩
    apply hn
    rw [fourier_cor33CounterWindow]
    have harg :
        (-2 * Real.pi * Complex.I * (1 / 4 : ℝ) * (((0 + (n : ℝ)) / (1 / 2) : ℝ) : ℂ)) =
          (-2 * Real.pi * Complex.I * (-1 / 4 : ℝ) * (((0 + (n : ℝ)) / (1 / 2) : ℝ) : ℂ)) +
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_mul]

end Papers.arxiv_2606_31450
