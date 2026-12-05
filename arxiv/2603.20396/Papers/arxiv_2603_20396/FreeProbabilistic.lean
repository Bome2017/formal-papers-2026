module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2603_20396.Defs
public import Papers.arxiv_2603_20396.FreeProbabilisticDensity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2603_20396.FreePolynomial

/-!
# Probabilistic Sparse Macros Give Superlinear Expansion in Free Monoids

This module completes the formalization of Theorem 5 and
Remark 4 (`arxiv_version.tex:710-816`) of *Compression is all you need: Modeling Mathematics*
(`arXiv:2603.20396v1`), building on `FreeProbabilisticDensity.lean`:

- **Early substrings and the halving lemma**: `halvingWindow C r` and `earlySubstrings C r w`,
  with union bound + Borel–Cantelli showing that almost surely every sufficiently long word
  `w ∈ S_r` contains an early substring in `P ∪ R(ω)`.
- **Recursive halving (`freeAugLength_le_of_halving`)**: `B_G(r) ⊆ B_{G'}(⌊K (log r)^2⌋)` for
  all sufficiently large `r`, yielding `f_{G'}(s) ≥ exp(c √s)` and `f_{G'}(s) / s → ⊤`.
- **Main theorems**: `ae_randomMacro_superlinear`, `free_probabilistic_superlinear_expansion`,
  and `exists_randomMacro_asymptotic_density_erratum` (jointly witnessing superlinear expansion
  together with the exact `~ 1 / log r` sphere density refuting Remark 5's `~ 2 / log r` claim).

All proofs are formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_20396.halvingWindow`, `halvingWindow_def`, `earlySubstrings`,
  `earlySubstrings_def`, `mem_earlySubstrings_iff`
- `Papers.arxiv_2603_20396.ae_randomMacro_superlinear`
- `Papers.arxiv_2603_20396.free_probabilistic_superlinear_expansion`
- `Papers.arxiv_2603_20396.exists_randomMacro_asymptotic_density_erratum`

## Source correspondence

- Theorem 5 (`\label{thm:free-probabilistic}`, `arxiv_version.tex:710-806`): `halvingWindow`,
  `earlySubstrings`, and `free_probabilistic_superlinear_expansion`.
- Remark 4 (`arxiv_version.tex:808-810`): `ae_randomMacro_superlinear`.
- Remark 5 (`arxiv_version.tex:812-816, 1105`) and Table 1 (`arxiv_version.tex:374`):
  `exists_randomMacro_asymptotic_density_erratum`.

## Formalization Notes

- Remark 5 (`arxiv_version.tex:812-816, 1105`) claims
  `|M ∩ S_r| / |S_r| ~ 2 / log r` and `|M ∩ S_r| ~ 2 n^r / log r` for `M = P ∪ R` with
  inclusion probability `p_l = 1 / log(e + l)`; `ae_randomMacro_asymptotic_density` and
  `exists_randomMacro_asymptotic_density_erratum` prove `~ 1 / log r` almost surely.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2603_20396

open scoped Papers.arxiv_2603_20396

/-! ### 1. Early Substrings and the Halving Lemma -/

/-- The early-substring starting window `k(r) = ⌈C log(e + r)⌉`. -/
noncomputable def halvingWindow (C : ℝ) (r : ℕ) : ℕ := Nat.ceil (C * Real.log (Real.exp 1 + r))

/-- Definitional unfolding of `halvingWindow`. -/
theorem halvingWindow_def (C : ℝ) (r : ℕ) :
    halvingWindow C r = Nat.ceil (C * Real.log (Real.exp 1 + r)) := by
  unfold halvingWindow
  rfl

private noncomputable def earlyIdx (C : ℝ) (r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (halvingWindow C r)).biUnion fun i ↦
    (Finset.Icc ((r + 1) / 2) (r - i)).image (fun l ↦ (i, l))

private def substringAt {n : ℕ} (w : FreeMonoid (Fin n)) (p : ℕ × ℕ) : FreeMonoid (Fin n) :=
  FreeMonoid.ofList ((w.toList.drop p.1).take p.2)

/-- The finite set `C_r(w)` of long early substrings of `w` starting within the first
`k(r) = ⌈C log(e + r)⌉` positions and having length at least `⌈r / 2⌉`. -/
noncomputable def earlySubstrings {n : ℕ} (C : ℝ) (r : ℕ)
    (w : FreeMonoid (Fin n)) : Finset (FreeMonoid (Fin n)) :=
  @Finset.image _ _ (Classical.decEq _) (substringAt w) (earlyIdx C r)

/-- Definitional unfolding of `earlySubstrings`. -/
theorem earlySubstrings_def {n : ℕ} (C : ℝ) (r : ℕ) (w : FreeMonoid (Fin n)) :
    earlySubstrings C r w =
      @Finset.image _ _ (Classical.decEq _)
        (fun p ↦ FreeMonoid.ofList ((w.toList.drop p.1).take p.2))
        ((Finset.range (halvingWindow C r)).biUnion fun i ↦
          (Finset.Icc ((r + 1) / 2) (r - i)).image (fun l ↦ (i, l))) := by
  unfold earlySubstrings earlyIdx substringAt
  rfl

private theorem freeLength_substringAt {n r : ℕ} {w : FreeMonoid (Fin n)}
    (hw : w ∈ freeSphere n r) {i l : ℕ} (hil : i + l ≤ r) :
    freeLength (substringAt w (i, l)) = l := by
  rw [mem_freeSphere_iff, freeLength_def] at hw
  simp only [substringAt, freeLength_ofList, List.length_take, List.length_drop]; omega

/-- Membership characterization for `earlySubstrings C r w`. -/
theorem mem_earlySubstrings_iff {n r : ℕ} {C : ℝ} {w u : FreeMonoid (Fin n)} :
    u ∈ earlySubstrings C r w ↔
      ∃ i < halvingWindow C r, ∃ l,
        (r + 1) / 2 ≤ l ∧ l ≤ r - i ∧ FreeMonoid.ofList ((w.toList.drop i).take l) = u := by
  dsimp only [earlySubstrings, earlyIdx, substringAt]
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
  exact ⟨by rintro ⟨_, ⟨i, hi, l, ⟨h1, h2⟩, rfl⟩, rfl⟩; exact ⟨i, hi, l, h1, h2, rfl⟩,
    by rintro ⟨i, hi, l, h1, h2, rfl⟩; exact ⟨(i, l), ⟨i, hi, l, ⟨h1, h2⟩, rfl⟩, rfl⟩⟩

private theorem collision_ordered_mem_logPeriodicSet {n r : ℕ} (hr : 4 ≤ r)
    {w : FreeMonoid (Fin n)} {C B : ℝ} (hw : w ∈ freeSphere n r) (hC : 0 < C)
    (hwin_bound : C * Real.log (Real.exp 1 + r) + 1 ≤
      B * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)))
    {i₁ i₂ l : ℕ} (hi₁_lt : i₁ < halvingWindow C r) (hi₂_lt : i₂ < halvingWindow C r)
    (hl_lo : (r + 1) / 2 ≤ l) (hl₂_hi : l ≤ r - i₂)
    (hlt : i₁ < i₂) (heq : substringAt w (i₁, l) = substringAt w (i₂, l)) :
    ∃ u ∈ earlySubstrings C r w, u ∈ logPeriodicSet n B := by
  have hr_half : 2 ≤ (r + 1) / 2 := by omega
  let d := i₂ - i₁; let u := substringAt w (i₁, l + d)
  have hu_mem : u ∈ earlySubstrings C r w := mem_earlySubstrings_iff.mpr
    ⟨i₁, hi₁_lt, l + d, by dsimp only [d]; omega, by dsimp only [d]; omega, rfl⟩
  have hu_len : freeLength u = l + d :=
    freeLength_substringAt hw (by dsimp only [u, d]; omega)
  have hw_len : w.toList.length = r := by rw [mem_freeSphere_iff, freeLength_def] at hw; exact hw
  have hper : hasPeriod u d := by
    refine ⟨by dsimp only [d]; omega, by dsimp only [d]; omega, fun j hj ↦ ?_⟩; rw [hu_len] at hj
    have hget := congrArg (fun xs : List (Fin n) ↦ xs[j]?) (congrArg FreeMonoid.toList heq)
    simp only [substringAt, FreeMonoid.toList_ofList, List.getElem?_take,
      show j < l by dsimp only [d] at hj; omega, ↓reduceIte, List.getElem?_drop,
      List.getElem?_eq_getElem (by dsimp only [d] at hj; omega : i₁ + j < w.toList.length),
      List.getElem?_eq_getElem (by dsimp only [d] at hj; omega : i₂ + j < w.toList.length),
      Option.some.injEq] at hget
    apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    simp only [u, substringAt, FreeMonoid.toList_ofList, List.getElem?_take,
      show j < l + d by dsimp only [d] at hj; omega,
      show j + d < l + d by dsimp only [d] at hj; omega, ↓reduceIte, List.getElem?_drop,
      List.getElem?_eq_getElem (by dsimp only [d] at hj; omega : i₁ + j < w.toList.length),
      List.getElem?_eq_getElem (by dsimp only [d] at hj; omega : i₁ + (j + d) < w.toList.length)]
    exact congrArg some (hget.trans (by congr 1; dsimp only [d]; omega))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlog_r0 : 0 ≤ Real.log (Real.exp 1 + r) := Real.log_nonneg (by
    have := Real.one_le_exp zero_le_one; linarith)
  have hd_le_win : (d : ℝ) ≤ C * Real.log (Real.exp 1 + r) + 1 := by
    have hceil : (halvingWindow C r : ℝ) < C * Real.log (Real.exp 1 + r) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have : (d : ℝ) < (halvingWindow C r : ℝ) := Nat.cast_lt.mpr (by dsimp only [d]; omega)
    linarith
  have hlog_mono : B * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)) ≤
      B * Real.log (Real.exp 1 + freeLength u) := by
    have hhalf0 : (0 : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB_nonneg : 0 ≤ B := by
      have : 0 < Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)) := Real.log_pos (by
        have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
      nlinarith [show 0 ≤ C * Real.log (Real.exp 1 + r) from by positivity]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hB_nonneg
    have : (((r + 1) / 2 : ℕ) : ℝ) ≤ (freeLength u : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [d] at hu_len; omega)
    linarith
  exact ⟨u, hu_mem, d, hper, hd_le_win.trans (hwin_bound.trans hlog_mono)⟩

private theorem collision_implies_mem_logPeriodicSet {n r : ℕ} (hr : 4 ≤ r)
    {w : FreeMonoid (Fin n)} {C B : ℝ} (hw : w ∈ freeSphere n r) (hC : 0 < C)
    (hwin_bound : C * Real.log (Real.exp 1 + r) + 1 ≤
      B * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)))
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ earlyIdx C r) (hp₂ : p₂ ∈ earlyIdx C r)
    (hne : p₁ ≠ p₂) (heq : substringAt w p₁ = substringAt w p₂) :
    ∃ u ∈ earlySubstrings C r w, u ∈ logPeriodicSet n B := by
  dsimp only [earlyIdx] at hp₁ hp₂
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hp₁ hp₂
  obtain ⟨i₁, hi₁_lt, l₁, ⟨hl₁_lo, hl₁_hi⟩, rfl⟩ := hp₁
  obtain ⟨i₂, hi₂_lt, l₂, ⟨hl₂_lo, hl₂_hi⟩, rfl⟩ := hp₂
  have hr_half : 2 ≤ (r + 1) / 2 := by omega
  have hl_eq : l₁ = l₂ := by
    rw [← freeLength_substringAt hw (by omega : i₁ + l₁ ≤ r),
      ← freeLength_substringAt hw (by omega : i₂ + l₂ ≤ r), heq]
  subst hl_eq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact collision_ordered_mem_logPeriodicSet hr hw hC hwin_bound hi₁_lt hi₂_lt hl₁_lo
      hl₂_hi hlt heq
  · exact absurd rfl hne
  · exact collision_ordered_mem_logPeriodicSet hr hw hC hwin_bound hi₂_lt hi₁_lt hl₁_lo
      hl₁_hi hgt heq.symm

private theorem prob_disjoint_earlySubstrings {n r : ℕ} (hr : 4 ≤ r) {C : ℝ}
    {w : FreeMonoid (Fin n)} (hw : w ∈ freeSphere n r) :
    (randomMacroMeasure n)
        {ω | Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n))) (randomMacroSet ω)} =
      ∏ u ∈ earlySubstrings C r w, ENNReal.ofReal (1 - (probAtLength (freeLength u) : ℝ)) := by
  classical
  have hlen_bounds : ∀ u ∈ earlySubstrings C r w, 2 ≤ freeLength u ∧ freeLength u ≤ r := by
    intro u hu; obtain ⟨i, _, l, hl_lo, hl_hi, rfl⟩ := mem_earlySubstrings_iff.mp hu
    have hlen : freeLength (FreeMonoid.ofList ((w.toList.drop i).take l)) = l :=
      freeLength_substringAt hw (by omega)
    rw [hlen]; omega
  let filt (l : ℕ) := (earlySubstrings C r w).filter (fun u ↦ freeLength u = l)
  let subAt (l : ℕ) : Finset (LongWord n) :=
    (filt l).attach.image fun x ↦ ⟨x.1, (hlen_bounds x.1 (Finset.mem_of_mem_filter x.1 x.2)).1⟩
  have hevent_eq :
      {ω : ℕ → Set (LongWord n) |
        Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n))) (randomMacroSet ω)} =
      Set.pi (Finset.Icc 2 r)
        (fun l ↦ {s : Set (LongWord n) | Disjoint (↑(subAt l) : Set (LongWord n)) s}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, Set.mem_pi, Finset.mem_Icc]
    constructor
    · intro hdisj l _ u hu hmem
      dsimp only [subAt] at hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      have hx_len : freeLength x.1 = l := (Finset.mem_filter.mp x.2).2
      have hmem' : ⟨x.1, (hlen_bounds x.1 (Finset.mem_filter.mp x.2).1).1⟩ ∈
          ω (freeLength x.1) := by convert hmem
      exact hdisj (Finset.mem_filter.mp x.2).1
        (mem_randomMacroSet_iff.mpr ⟨(hlen_bounds x.1 (Finset.mem_filter.mp x.2).1).1, hmem'⟩)
    · intro hpi w₀ hw₀ hw₀_rand
      obtain ⟨hw₀_2, hw₀_mem⟩ := mem_randomMacroSet_iff.mp hw₀_rand
      refine hpi (freeLength w₀) ⟨hw₀_2, (hlen_bounds w₀ hw₀).2⟩ ?_ hw₀_mem
      dsimp only [subAt]; rw [Finset.mem_image]
      exact ⟨⟨w₀, Finset.mem_filter.mpr ⟨hw₀, rfl⟩⟩, Finset.mem_attach _ _, rfl⟩
  rw [hevent_eq, randomMacroMeasure_def, Measure.infinitePi_pi]
  · have hslice : ∀ l ∈ Finset.Icc 2 r,
        setBer(lengthSlice n l, probAtLength l)
            {s : Set (LongWord n) | Disjoint (↑(subAt l) : Set (LongWord n)) s} =
          ∏ u ∈ filt l, ENNReal.ofReal (1 - (probAtLength (freeLength u) : ℝ)) := by
      intro l _; rw [setBernoulli_apply']
      have hpre : (fun p : LongWord n → Prop ↦ {u | p u}) ⁻¹'
          {s : Set (LongWord n) | Disjoint (↑(subAt l) : Set (LongWord n)) s} =
          Set.pi (subAt l) (fun _ ↦ {False}) := by ext p; simp [Set.disjoint_left]
      rw [hpre, Measure.infinitePi_pi
        (μ := fun i : LongWord n ↦ Ber(i ∈ lengthSlice n l, False, probAtLength l))
        (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hsub_slice : ∀ u ∈ subAt l, u ∈ lengthSlice n l := by
        intro u hu; dsimp only [subAt] at hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        exact mem_lengthSlice_iff.mpr (Finset.mem_filter.mp x.2).2
      have hprod_sub :
          ∏ u ∈ subAt l, (bernoulliMeasure (u ∈ lengthSlice n l) False (probAtLength l)) {False} =
            ∏ _u ∈ subAt l, ENNReal.ofReal (1 - (probAtLength l : ℝ)) := by
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        suffices (unitInterval.toNNReal (σ (probAtLength l)) : ℝ≥0∞) =
            ENNReal.ofReal (1 - (probAtLength l : ℝ)) by
          simpa [hsub_slice u hu, bernoulliMeasure_def] using this
        · rw [ENNReal.ofReal_eq_coe_nnreal]; swap
          · exact sub_nonneg.mpr (probAtLength l).2.2
          · rw [ENNReal.coe_inj]; ext1; simp [unitInterval.coe_symm_eq]
      have hcard_eq : (subAt l).card = (filt l).card := by
        dsimp only [subAt]
        have hinj : Function.Injective
            (fun x : {u // u ∈ filt l} ↦
              (⟨x.1, (hlen_bounds x.1 (Finset.mem_of_mem_filter x.1 x.2)).1⟩ : LongWord n)) := by
          intro a b h; dsimp only at h
          exact Subtype.ext (congrArg (Subtype.val : LongWord n → FreeMonoid (Fin n)) h)
        exact (Finset.card_image_of_injective _ hinj).trans Finset.card_attach
      rw [hprod_sub, Finset.prod_const,
        Finset.prod_congr rfl (fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]),
        Finset.prod_const, hcard_eq]
    rw [Finset.prod_congr rfl hslice,
      ← Finset.prod_fiberwise_of_maps_to (g := freeLength) (t := Finset.Icc 2 r)
        (fun u hu ↦ Finset.mem_Icc.mpr (hlen_bounds u hu))]
  · intro l _
    have hmeas : ∀ u : LongWord n, MeasurableSet {s : Set (LongWord n) | u ∉ s} := fun u ↦ by
      have hm : Measurable (fun s : Set (LongWord n) ↦ u ∈ s) :=
        (measurable_pi_apply u).comp MeasurableEquiv.setOfPred.symm.measurable
      have heq_set : {s : Set (LongWord n) | u ∉ s} =
          ((fun s : Set (LongWord n) ↦ u ∈ s) ⁻¹' {True})ᶜ := by ext s; simp
      rw [heq_set]; exact (hm (MeasurableSet.singleton True)).compl
    have heq_inter : {s : Set (LongWord n) | Disjoint (↑(subAt l) : Set (LongWord n)) s} =
        ⋂ u ∈ subAt l, {s : Set (LongWord n) | u ∉ s} := by ext s; simp [Set.disjoint_left]
    rw [heq_inter]; exact Finset.measurableSet_biInter _ fun u _ ↦ hmeas u

private theorem earlySubstrings_card_ge_of_disjoint {n r : ℕ} {w : FreeMonoid (Fin n)}
    {C B : ℝ} (hw : w ∈ freeSphere n r) (hC : 0 < C)
    (hwin_bound : C * Real.log (Real.exp 1 + r) + 1 ≤
      B * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)))
    (hcard_bound : halvingWindow C r + 4 ≤ r / 12) (hr24 : 24 ≤ r)
    (hdisj : Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n))) (logPeriodicSet n B)) :
    (C / 4) * (r : ℝ) * Real.log (Real.exp 1 + r) ≤ ((earlySubstrings C r w).card : ℝ) := by
  classical
  have hinj : Set.InjOn (substringAt w) (earlyIdx C r) := by
    intro p₁ hp₁ p₂ hp₂ heq; by_contra hne
    obtain ⟨u, hu_mem, hu_P⟩ :=
      collision_implies_mem_logPeriodicSet (by omega) hw hC hwin_bound hp₁ hp₂ hne heq
    exact Set.disjoint_left.mp hdisj hu_mem hu_P
  have hcard_eq : (earlySubstrings C r w).card = (earlyIdx C r).card := by
    dsimp only [earlySubstrings]; convert Finset.card_image_of_injOn hinj
  have hidx_card : halvingWindow C r * (r / 3) ≤ (earlyIdx C r).card := by
    dsimp only [earlyIdx]; rw [Finset.card_biUnion]
    · calc halvingWindow C r * (r / 3)
          = ∑ _i ∈ Finset.range (halvingWindow C r), (r / 3) := by simp
        _ ≤ ∑ i ∈ Finset.range (halvingWindow C r),
              ((Finset.Icc ((r + 1) / 2) (r - i)).image (fun l ↦ (i, l))).card := by
            refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
            omega
    · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      simp only [Finset.mem_image]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
      exact hij (Prod.mk.inj h).1.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 + r) := Real.log_nonneg (by
    have := Real.one_le_exp zero_le_one; linarith)
  have hthird_ge : (r : ℝ) / 4 ≤ ((r / 3 : ℕ) : ℝ) := by
    have h1 : (r : ℝ) ≤ 3 * ((r / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : r ≤ 3 * (r / 3) + 2)
    have h2 : (24 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr24
    linarith [show (0 : ℝ) < 2 from by norm_num]
  calc (C / 4) * (r : ℝ) * Real.log (Real.exp 1 + r)
      = (C * Real.log (Real.exp 1 + r)) * ((r : ℝ) / 4) := by ring
    _ ≤ (halvingWindow C r : ℝ) * ((r / 3 : ℕ) : ℝ) :=
        mul_le_mul (Nat.le_ceil _) hthird_ge (by positivity) (Nat.cast_nonneg _)
    _ ≤ ((earlySubstrings C r w).card : ℝ) := by exact_mod_cast hcard_eq ▸ hidx_card

private theorem ae_eventually_halving_hit {n : ℕ} (hn : 2 ≤ n) :
    ∃ (C B : ℝ), 0 < C ∧ 0 < B ∧
      ∀ᵐ ω ∂randomMacroMeasure n, ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ w ∈ freeSphere n r,
        ∃ u ∈ earlySubstrings C r w, u ∈ logPeriodicSet n B ∪ randomMacroSet ω := by
  classical
  let C : ℝ := 4 * Real.log (n : ℝ) + 4; let B : ℝ := 2 * C
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; exact Real.log_pos (by linarith)
  have hC : 0 < C := by dsimp only [C]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨C, B, hC, hB, ?_⟩
  let bad : ℕ → Set (ℕ → Set (LongWord n)) := fun r ↦
    {ω | ∃ w ∈ freeSphere n r,
      Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n)))
        (logPeriodicSet n B ∪ randomMacroSet ω)}
  have hwin_ev : ∀ᶠ r : ℕ in Filter.atTop,
      C * Real.log (Real.exp 1 + r) + 1 ≤
        B * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 20] with r hr
    have her1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have her3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hhalf_ge : (r : ℝ) / 2 ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
      have : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r ≤ 2 * ((r + 1) / 2))
      linarith
    have hsq : Real.exp 1 * (Real.exp 1 + (r : ℝ)) ≤
        (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)) ^ 2 := by
      nlinarith [show (20 : ℝ) ≤ (r : ℝ) from Nat.cast_le.mpr hr]
    have hlog_sq : 1 + Real.log (Real.exp 1 + r) ≤
        2 * Real.log (Real.exp 1 + (((r + 1) / 2 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp, Real.log_pow] at h1
      linarith
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hC1 : 1 ≤ C := by dsimp only [C]; linarith
    dsimp only [B]; nlinarith
  have hcard_ev : ∀ᶠ r : ℕ in Filter.atTop, halvingWindow C r + 4 ≤ r / 12 := by
    have hlog_atTop : Filter.Tendsto (fun r : ℕ ↦ Real.log (Real.exp 1 + r))
        Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (Real.exp 1) tendsto_natCast_atTop_atTop)
    have ht1 : Filter.Tendsto
        (fun r : ℕ ↦ (2 * C) * (Real.log (Real.exp 1 + r) * Real.exp (-Real.log (Real.exp 1 + r))))
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_const_nhds (x := 2 * C)).mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlog_atTop)
      rw [mul_zero] at h1; exact h1.congr fun r ↦ by simp
    have ht2 : Filter.Tendsto (fun r : ℕ ↦ (10 : ℝ) * Real.exp (-Real.log (Real.exp 1 + r)))
        Filter.atTop (nhds 0) := by
      have h2 := (tendsto_const_nhds (x := (10 : ℝ))).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog_atTop)
      rw [mul_zero] at h2; exact h2
    have htend : Filter.Tendsto
        (fun r : ℕ ↦ (2 * C * Real.log (Real.exp 1 + r) + 10) *
          Real.exp (-Real.log (Real.exp 1 + r))) Filter.atTop (nhds 0) := by
      have hsum := ht1.add ht2; rw [add_zero] at hsum; exact hsum.congr fun r ↦ by ring
    filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24)),
      Filter.eventually_ge_atTop 24] with r hr_lt hr24
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nonneg : 0 ≤ Real.log (Real.exp 1 + r) := Real.log_nonneg (by
      have := Real.one_le_exp zero_le_one; linarith)
    have hceil : (halvingWindow C r : ℝ) < C * Real.log (Real.exp 1 + r) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hexp_le : (r : ℝ)⁻¹ ≤ 2 * Real.exp (-Real.log (Real.exp 1 + r)) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), ← one_div, ← one_div, mul_one_div,
        div_le_div_iff₀ hr_pos (by positivity)]
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hr24_r : (24 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr24
      linarith
    have h1 : (C * Real.log (Real.exp 1 + r) + 5) * (r : ℝ)⁻¹ < 1 / 24 := by
      have h2 : (C * Real.log (Real.exp 1 + r) + 5) * (r : ℝ)⁻¹ ≤
          (2 * C * Real.log (Real.exp 1 + r) + 10) * Real.exp (-Real.log (Real.exp 1 + r)) :=
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)
      exact h2.trans_lt hr_lt
    rw [← div_eq_mul_inv, div_lt_iff₀ hr_pos] at h1
    have h24 : (24 : ℝ) * ((halvingWindow C r + 4 : ℕ) : ℝ) < (r : ℝ) := by push_cast; nlinarith
    have : 24 * (halvingWindow C r + 4) < r := by exact_mod_cast h24
    omega
  obtain ⟨R₁, hR₁⟩ :=
    Filter.eventually_atTop.mp (hwin_ev.and (hcard_ev.and (Filter.eventually_ge_atTop 24)))
  let fBound : ℕ → ℝ := fun r ↦
    if R₁ ≤ r then Real.exp ((r : ℝ) * (Real.log (n : ℝ) - C / 4)) else 1
  have hbad_le : ∀ r : ℕ, (randomMacroMeasure n) (bad r) ≤ ENNReal.ofReal (fBound r) := by
    intro r; dsimp only [fBound]; split_ifs with hrR
    · obtain ⟨hwin_r, hcard_r, hr24⟩ := hR₁ r hrR
      let cand := (freeSphere_finite n r).toFinset.filter fun w ↦
        Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n))) (logPeriodicSet n B)
      have hsub_union : bad r ⊆ ⋃ w ∈ cand,
          {ω | Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n)))
            (randomMacroSet ω)} := by
        intro ω ⟨w, hw_sph, hdisj⟩
        refine Set.mem_iUnion₂.mpr ⟨w, ?_, Disjoint.mono_right Set.subset_union_right hdisj⟩
        dsimp only [cand]; rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hw_sph, Disjoint.mono_right Set.subset_union_left hdisj⟩
      have hterm_le : ∀ w ∈ cand,
          (randomMacroMeasure n)
              {ω | Disjoint (earlySubstrings C r w : Set (FreeMonoid (Fin n)))
                (randomMacroSet ω)} ≤
            ENNReal.ofReal (Real.exp (-(C / 4) * (r : ℝ))) := by
        intro w hw_cand; dsimp only [cand] at hw_cand
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hw_cand
        obtain ⟨hw_sph, hdisj_P⟩ := hw_cand; rw [prob_disjoint_earlySubstrings (by omega) hw_sph]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hlog_pos' : 0 < Real.log (Real.exp 1 + r) := Real.log_pos (by
          have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
        have h1 : ∀ u ∈ earlySubstrings C r w,
            ENNReal.ofReal (1 - (probAtLength (freeLength u) : ℝ)) ≤
              ENNReal.ofReal (Real.exp (-(1 / Real.log (Real.exp 1 + r)))) := by
          intro u hu; refine ENNReal.ofReal_le_ofReal ?_
          have hle_exp : 1 - (probAtLength (freeLength u) : ℝ) ≤
              Real.exp (-(probAtLength (freeLength u) : ℝ)) := by
            have := Real.add_one_le_exp (-(probAtLength (freeLength u) : ℝ)); linarith
          refine hle_exp.trans (Real.exp_le_exp.mpr ?_); rw [neg_le_neg_iff]
          obtain ⟨i, _, l, _, hl_hi, rfl⟩ := mem_earlySubstrings_iff.mp hu
          have hlen : freeLength (FreeMonoid.ofList ((w.toList.drop i).take l)) = l :=
            freeLength_substringAt hw_sph (by omega)
          rw [hlen, coe_probAtLength]
          have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
          refine one_div_le_one_div_of_le (Real.log_pos (by
            have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith))
            (Real.log_le_log (by positivity) ?_)
          have : (l : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega); linarith
        have hcard_ge := earlySubstrings_card_ge_of_disjoint hw_sph hC hwin_r hcard_r hr24 hdisj_P
        calc ∏ u ∈ earlySubstrings C r w, ENNReal.ofReal (1 - (probAtLength (freeLength u) : ℝ))
            ≤ ∏ _u ∈ earlySubstrings C r w,
                ENNReal.ofReal (Real.exp (-(1 / Real.log (Real.exp 1 + r)))) :=
              Finset.prod_le_prod h1
          _ = ENNReal.ofReal
                (Real.exp (-((earlySubstrings C r w).card : ℝ) / Real.log (Real.exp 1 + r))) := by
              rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
              congr 1; ring_nf
          _ ≤ ENNReal.ofReal (Real.exp (-(C / 4) * (r : ℝ))) := by
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              rw [div_le_iff₀ hlog_pos']; linarith
      have hcand_le : cand.card ≤ n ^ r := by
        dsimp only [cand]; exact (Finset.card_filter_le _ _).trans_eq
          ((Set.ncard_eq_toFinset_card _ (freeSphere_finite n r)).symm.trans
            (freeSphere_ncard n r))
      calc (randomMacroMeasure n) (bad r)
          ≤ ∑ _w ∈ cand, ENNReal.ofReal (Real.exp (-(C / 4) * (r : ℝ))) :=
            ((measure_mono hsub_union).trans (measure_biUnion_finset_le _ _)).trans
              (Finset.sum_le_sum hterm_le)
        _ = (cand.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(C / 4) * (r : ℝ))) := by simp
        _ ≤ ((n ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(C / 4) * (r : ℝ))) := by gcongr
        _ = ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.log (n : ℝ) - C / 4))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [Nat.cast_pow, show ((n : ℝ)) ^ r = Real.exp ((r : ℝ) * Real.log (n : ℝ)) by
              rw [Real.exp_nat_mul, Real.exp_log (by positivity)], ← Real.exp_add]
            congr 1; ring
    · exact prob_le_one.trans (by simp)
  have hgeom : Summable (fun r : ℕ ↦ Real.exp (-(r : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-1))
      (Real.exp_lt_one_iff.mpr (by norm_num))).congr fun r ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring
  have hbad_sum : (∑' r : ℕ, (randomMacroMeasure n) (bad r)) ≠ ⊤ := by
    have hsum_f : Summable fBound := by
      rw [← summable_nat_add_iff R₁] at hgeom ⊢
      exact hgeom.congr fun r ↦ by
        dsimp only [fBound, C]
        simp [Nat.le_add_left R₁ r]
        ring
    have hne_top : (∑' r : ℕ, ENNReal.ofReal (fBound r)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun r ↦ by dsimp only [fBound]; split_ifs <;> positivity) hsum_f]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hne_top (tsum_le_tsum hbad_le)
  have hae := MeasureTheory.ae_eventually_notMem hbad_sum
  filter_upwards [hae] with ω hω; obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hω
  refine ⟨r₀, fun r hr w hw ↦ ?_⟩; have hnot := hr₀ r hr
  simp only [bad, Set.mem_ofPred_eq, not_exists, not_and, Set.not_disjoint_iff] at hnot
  exact hnot w hw

/-! ### 2. Recursive Halving and Main Theorem -/

private def halvingSteps : ℕ → ℕ
  | 0 => 0
  | n + 1 => halvingSteps ((n + 1) / 2) + 1

private theorem halvingSteps_mono {a b : ℕ} (hab : a ≤ b) : halvingSteps a ≤ halvingSteps b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases a with
    | zero => simp [halvingSteps]
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [halvingSteps]
        exact Nat.add_le_add_right (ih ((b' + 1) / 2) (by omega) (by omega)) 1

private theorem halvingSteps_le_log : ∀ {m : ℕ}, 1 ≤ m →
    (halvingSteps m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1
  | 0, hm => by omega
  | 1, _ => by simp [halvingSteps]
  | k + 2, _ => by
    have hhalf_pos : 1 ≤ (k + 2) / 2 := by omega
    have ih := halvingSteps_le_log hhalf_pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf_le : (((k + 2) / 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2 := by
      have : (2 : ℝ) * (((k + 2) / 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * ((k + 2) / 2) ≤ k + 2)
      linarith
    have hlog_half : Real.log (((k + 2) / 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log 2 :=
      (Real.log_le_log (Nat.cast_pos.mpr hhalf_pos) hhalf_le).trans_eq
        (Real.log_div (by positivity) (by norm_num))
    conv_lhs => rw [halvingSteps, Nat.cast_add, Nat.cast_one]
    have hdiv : (Real.log ((k + 2 : ℕ) : ℝ) - Real.log 2) / Real.log 2 + 2 =
        Real.log ((k + 2 : ℕ) : ℝ) / Real.log 2 + 1 := by field_simp [hlog2_pos.ne']; ring
    have hdiv_le := div_le_div_of_nonneg_right hlog_half hlog2_pos.le
    linarith

private theorem freeAugLength_le_of_halving {n r₀ r : ℕ} {M : Set (FreeMonoid (Fin n))} {C : ℝ}
    (hC : 0 < C) (hr₀ : 1 ≤ r₀)
    (hhit : ∀ L ≥ r₀, ∀ w ∈ freeSphere n L, ∃ u ∈ earlySubstrings C L w, u ∈ M) :
    ∀ {L : ℕ}, L ≤ r → ∀ w : FreeMonoid (Fin n), freeLength w = L →
      freeAugLength n M w ≤ (halvingWindow C r + 1) * halvingSteps L + r₀ := by
  intro L; induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hLr w hwL
    by_cases hLr₀ : L < r₀
    · exact (freeAugLength_le_freeLength n M w).trans (by omega)
    · obtain ⟨u, hu_early, hu_M⟩ := hhit L (by omega) w hwL
      obtain ⟨i, hi_lt, l, hl_lo, hl_hi, rfl⟩ := mem_earlySubstrings_iff.mp hu_early
      let pref := FreeMonoid.ofList (w.toList.take i)
      let suff := FreeMonoid.ofList (w.toList.drop (i + l))
      have hw_split : w = pref * substringAt w (i, l) * suff := by
        ext1; simp only [pref, substringAt, suff, FreeMonoid.toList_mul]
        rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
      have hw_len : w.toList.length = L := by rw [freeLength_def] at hwL; exact hwL
      have hwin_mono : halvingWindow C L ≤ halvingWindow C r := by
        apply Nat.ceil_mono
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC.le
        have : (L : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hLr; linarith
      have hpref_le : freeAugLength n M pref ≤ halvingWindow C r := by
        have h1 : freeLength pref = i := by
          simp [pref, freeLength_ofList, List.length_take, hw_len]; omega
        exact (freeAugLength_le_freeLength n M pref).trans (by omega)
      have hu_le : freeAugLength n M (substringAt w (i, l)) ≤ 1 := freeAugLength_le_of_rep
        (l := [substringAt w (i, l)])
        (fun y hy ↦ by simp only [List.mem_singleton] at hy; subst hy; exact Or.inr hu_M) (by simp)
      have hsuff_len : freeLength suff = L - (i + l) := by
        simp [suff, freeLength_ofList, List.length_drop, hw_len]
      have hsuff_ih : freeAugLength n M suff ≤
          (halvingWindow C r + 1) * halvingSteps (L / 2) + r₀ :=
        (ih (freeLength suff) (by omega) (by omega) suff rfl).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (halvingSteps_mono (by omega))) r₀)
      have hstep : halvingSteps L = halvingSteps (L / 2) + 1 := by
        obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0); rw [halvingSteps]
      have hmul_le : freeAugLength n M w ≤
          freeAugLength n M pref + freeAugLength n M (substringAt w (i, l)) +
            freeAugLength n M suff := by
        calc freeAugLength n M w = freeAugLength n M (pref * substringAt w (i, l) * suff) :=
              congrArg (freeAugLength n M) hw_split
          _ ≤ freeAugLength n M (pref * substringAt w (i, l)) + freeAugLength n M suff :=
              freeAugLength_mul_le n M _ suff
          _ ≤ freeAugLength n M pref + freeAugLength n M (substringAt w (i, l)) +
                freeAugLength n M suff := Nat.add_le_add_right (freeAugLength_mul_le n M pref _) _
      calc freeAugLength n M w
          ≤ halvingWindow C r + 1 + ((halvingWindow C r + 1) * halvingSteps (L / 2) + r₀) := by
            omega
        _ = (halvingWindow C r + 1) * (halvingSteps (L / 2) + 1) + r₀ := by ring
        _ = (halvingWindow C r + 1) * halvingSteps L + r₀ := by rw [← hstep]

private theorem randomMacro_density_zero_of_upper {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {ω : ℕ → Set (LongWord n)}
    (hω_dens : ∀ᶠ r in Filter.atTop,
      ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) ≤
        2 * ((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)) :
    let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
    Filter.Tendsto
      (fun r ↦ ((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ))
      Filter.atTop (nhds 0) := by
  let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
  have hsum_tend : Filter.Tendsto
      (fun r ↦ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ) +
        2 / Real.log (Real.exp 1 + r)) Filter.atTop (nhds (0 + 0)) := by
    refine (tendsto_logPeriodic_density_zero hn hB.le).add ?_
    have hlog_atTop : Filter.Tendsto (fun r : ℕ ↦ Real.log (Real.exp 1 + r))
        Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop (Real.exp 1) tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun r : ℕ ↦ 2 * (Real.log (Real.exp 1 + r))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    exact h2.congr fun r ↦ (div_eq_mul_inv _ _).symm
  rw [add_zero] at hsum_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hω_dens] with r hr_rand
  have hncard_le : ((M ∩ freeSphere n r).ncard : ℝ) ≤
      ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) +
        ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) := by
    rw [show M ∩ freeSphere n r =
      (logPeriodicSet n B ∩ freeSphere n r) ∪ (randomMacroSet ω ∩ freeSphere n r) from
      Set.union_inter_distrib_right _ _ _]
    exact_mod_cast Set.ncard_union_le _ _
  have hsphere_pos : (0 : ℝ) < ((freeSphere n r).ncard : ℝ) := by
    rw [freeSphere_ncard, Nat.cast_pow]; positivity
  calc ((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)
      ≤ (((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) +
          ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ)) / ((freeSphere n r).ncard : ℝ) :=
        div_le_div_of_nonneg_right hncard_le hsphere_pos.le
    _ = ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ) +
          ((randomMacroSet ω ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ) :=
        add_div _ _ _
    _ ≤ ((logPeriodicSet n B ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ) +
          2 / Real.log (Real.exp 1 + r) := by
        refine add_le_add_right ?_ _; rw [freeSphere_ncard, div_le_iff₀ (by positivity)]
        exact hr_rand.trans_eq (by ring)

private theorem randomMacro_expansion_of_hit {n : ℕ} {C B : ℝ}
    (hC : 0 < C) {ω : ℕ → Set (LongWord n)} {r₀' : ℕ}
    (hr₀' : ∀ r ≥ r₀', ∀ w ∈ freeSphere n r,
      ∃ u ∈ earlySubstrings C r w, u ∈ logPeriodicSet n B ∪ randomMacroSet ω) :
    let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
    let K : ℝ := (2 * C + 2) * (1 / Real.log 2 + 1) + 1
    let c' : ℝ := (1 / Real.sqrt (K + 1)) / 2
    (∀ᶠ r in Filter.atTop,
      freeBall n r ⊆ freeAugBall n M ⌊K * (Real.log r) ^ 2⌋₊) ∧
    (∀ᶠ (s : ℕ) in Filter.atTop,
      ENNReal.ofReal (Real.exp (c' * Real.sqrt s)) ≤ (freeExpansion n M s).toENNReal) ∧
    Filter.Tendsto (fun s : ℕ ↦ (freeExpansion n M s).toENNReal / (s : ℝ≥0∞))
      Filter.atTop (nhds ⊤) := by
  let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
  let r₀ := max r₀' 4; let K : ℝ := (2 * C + 2) * (1 / Real.log 2 + 1) + 1
  have hK : 0 < K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp only [K]; positivity
  have hball : ∀ᶠ r : ℕ in Filter.atTop,
      freeBall n r ⊆ freeAugBall n M ⌊K * (Real.log r) ^ 2⌋₊ := by
    obtain ⟨R_log, hR_log⟩ := exists_nat_ge (Real.exp (Real.sqrt r₀ + 1))
    filter_upwards [Filter.eventually_ge_atTop (max r₀ R_log)] with r hr
    have hr4 : 4 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
    have hr0_1 : 1 ≤ r₀ := (by decide : 1 ≤ 4).trans (le_max_right r₀' 4)
    have hR : Real.exp (Real.sqrt r₀ + 1) ≤ (r : ℝ) :=
      hR_log.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hr))
    have hlog_ge : Real.sqrt r₀ + 1 ≤ Real.log (r : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hR)
    have hlog_ge1 : 1 ≤ Real.log (r : ℝ) := by linarith [Real.sqrt_nonneg r₀]
    have hlog_sq_r0 : (r₀ : ℝ) ≤ (Real.log (r : ℝ)) ^ 2 := by
      have hsq : (Real.sqrt r₀) ^ 2 ≤ (Real.log (r : ℝ)) ^ 2 := by nlinarith [Real.sqrt_nonneg r₀]
      rwa [Real.sq_sqrt (Nat.cast_nonneg r₀)] at hsq
    have hlog_er : Real.log (Real.exp 1 + r) ≤ 2 * Real.log (r : ℝ) := by
      have hsq : Real.exp 1 + (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : (4 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr4; nlinarith
      exact (Real.log_le_log (by positivity) hsq).trans_eq (by rw [Real.log_pow]; ring)
    have hwin_le : (halvingWindow C r + 1 : ℝ) ≤ (2 * C + 2) * Real.log (r : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + r) :=
        Real.log_nonneg (by have := Real.one_le_exp zero_le_one; linarith)
      have hceil : (halvingWindow C r : ℝ) < C * Real.log (Real.exp 1 + r) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hC.le hlog_nn)
      nlinarith
    have hsteps_le : (halvingSteps r : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (r : ℝ) := by
      have h1 := halvingSteps_le_log (by omega : 1 ≤ r)
      have : Real.log (r : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (r : ℝ) := by ring
      nlinarith
    have hbound_real : (((halvingWindow C r + 1) * halvingSteps r + r₀ : ℕ) : ℝ) ≤
        K * (Real.log (r : ℝ)) ^ 2 := by
      push_cast
      have hmul : (halvingWindow C r + 1 : ℝ) * (halvingSteps r : ℝ) ≤
          (2 * C + 2) * (1 / Real.log 2 + 1) * (Real.log (r : ℝ)) ^ 2 := by
        have h := mul_le_mul hwin_le hsteps_le (Nat.cast_nonneg _) (by positivity)
        have hring : ((2 * C + 2) * Real.log (r : ℝ)) * ((1 / Real.log 2 + 1) * Real.log (r : ℝ)) =
            (2 * C + 2) * (1 / Real.log 2 + 1) * (Real.log (r : ℝ)) ^ 2 := by ring
        linarith
      dsimp only [K]; linarith
    intro w hw; rw [mem_freeBall_iff] at hw; rw [mem_freeAugBall_iff_freeAugLength_le]
    have hlen_bound := freeAugLength_le_of_halving hC hr0_1
      (fun L hL w' hw' ↦ hr₀' L ((le_max_left _ _).trans hL) w' hw') hw w rfl
    have hmono_steps : (halvingWindow C r + 1) * halvingSteps (freeLength w) + r₀ ≤
        (halvingWindow C r + 1) * halvingSteps r + r₀ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (halvingSteps_mono hw)) r₀
    exact (hlen_bound.trans hmono_steps).trans (Nat.le_floor hbound_real)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hball
  let c : ℝ := 1 / Real.sqrt (K + 1); have hc : 0 < c := by dsimp only [c]; positivity
  have hexp_bound : ∀ᶠ s : ℕ in Filter.atTop, ∀ r : ℕ,
      (r : ℝ) ≤ Real.exp (c * Real.sqrt s) → (r : ℕ∞) ≤ freeExpansion n M s := by
    filter_upwards [Filter.eventually_ge_atTop (max R₀ 1)] with s hs r hr_exp
    have hsR₀ : R₀ ≤ s := (le_max_left _ _).trans hs
    by_cases hrR₀ : r ≤ R₀
    · exact natCast_le_freeExpansion_of_subset
        ((freeBall_mono (hrR₀.trans hsR₀)).trans (freeBall_subset_freeAugBall n M s))
    · have hr_gt : R₀ < r := Nat.lt_of_not_ge hrR₀
      have hlog_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
      have hlog_le : Real.log (r : ℝ) ≤ c * Real.sqrt s :=
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) hr_exp).trans_eq (Real.log_exp _)
      have hlog_sq : (Real.log (r : ℝ)) ^ 2 ≤ (c * Real.sqrt s) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 2
      have hcsq : (c * Real.sqrt s) ^ 2 = (s : ℝ) / (K + 1) := by
        dsimp only [c]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Nat.cast_nonneg s)]; ring
      have hK_le : K * (Real.log (r : ℝ)) ^ 2 ≤ (s : ℝ) := by
        have h1 : K * (Real.log (r : ℝ)) ^ 2 ≤ K * ((s : ℝ) / (K + 1)) := by
          rw [← hcsq]; exact mul_le_mul_of_nonneg_left hlog_sq hK.le
        have h2 : K * ((s : ℝ) / (K + 1)) ≤ (s : ℝ) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) s]
        exact h1.trans h2
      exact natCast_le_freeExpansion_of_subset
        ((hR₀ r hr_gt.le).trans (freeAugBall_mono (Nat.floor_le_of_le hK_le)))
  let c' : ℝ := c / 2
  have hc' : 0 < c' := half_pos hc
  have hexp_ennreal : ∀ᶠ (s : ℕ) in Filter.atTop,
      ENNReal.ofReal (Real.exp (c' * Real.sqrt s)) ≤ (freeExpansion n M s).toENNReal := by
    obtain ⟨S₁, hS₁⟩ := exists_nat_ge ((1 / c') ^ 2)
    filter_upwards [hexp_bound, Filter.eventually_ge_atTop S₁] with s hs_exp hsS₁
    have hsqrt_ge : 1 / c' ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / c')]
      exact Real.sqrt_le_sqrt (hS₁.trans (Nat.cast_le.mpr hsS₁))
    have hx1 : 1 ≤ c' * Real.sqrt s := by
      have := mul_le_mul_of_nonneg_left hsqrt_ge hc'.le
      rwa [mul_one_div_cancel hc'.ne'] at this
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (c' * Real.sqrt s) := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      exact he1.trans (Real.exp_le_exp.mpr hx1)
    have hexp_add1 :
        Real.exp (c' * Real.sqrt s) + 1 ≤ Real.exp (c * Real.sqrt s) := by
      have hsq : Real.exp (c' * Real.sqrt s) + 1 ≤
          Real.exp (c' * Real.sqrt s) * Real.exp (c' * Real.sqrt s) := by nlinarith
      refine hsq.trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      dsimp only [c']
      ring
    let r : ℕ := ⌈Real.exp (c' * Real.sqrt s)⌉₊
    have hr_le : (r : ℝ) ≤ Real.exp (c * Real.sqrt s) :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le.trans hexp_add1
    have hr_exp : (r : ℝ≥0∞) ≤ (freeExpansion n M s).toENNReal :=
      ENat.natCast_le_toENNReal.mpr (hs_exp r hr_le)
    have hofReal_le : ENNReal.ofReal (Real.exp (c' * Real.sqrt s)) ≤ (r : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    exact hofReal_le.trans hr_exp
  refine ⟨hball, hexp_ennreal, ?_⟩
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro x
  let C' : ℝ := (x : ℝ) + 1
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  have htend_lin : Filter.Tendsto
      (fun s : ℕ ↦ C' * ((Real.sqrt s) ^ 2) * Real.exp (-c' * Real.sqrt s))
      Filter.atTop (nhds 0) := by
    have hbase := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp := hbase.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc')
    have hscale := (tendsto_const_nhds (x := C' / c' ^ 2)).mul hcomp
    rw [mul_zero] at hscale; refine hscale.congr fun s ↦ ?_
    dsimp only [Function.comp_def]; rw [mul_pow, neg_mul]; field_simp [pow_ne_zero 2 hc'.ne']
  filter_upwards [hexp_ennreal, Filter.eventually_ge_atTop 1,
    htend_lin.eventually (gt_mem_nhds zero_lt_one)] with s hs_enn hs1 hs_lin
  have hs_pos_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hCs_pos : 0 < C' * (s : ℝ) := mul_pos hC'_pos hs_pos_real
  have hsq_s : (Real.sqrt s) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
  rw [hsq_s] at hs_lin
  have hexp_pos : 0 < Real.exp (-c' * Real.sqrt s) := Real.exp_pos _
  have hmul : C' * (s : ℝ) ≤ Real.exp (c' * Real.sqrt s) := by
    have hinv : C' * (s : ℝ) ≤ (Real.exp (-c' * Real.sqrt s))⁻¹ := by
      rw [le_inv_comm₀ hCs_pos hexp_pos, ← one_div, le_div_iff₀ hCs_pos]
      linarith
    rwa [← Real.exp_neg, show -(-c' * Real.sqrt s) = c' * Real.sqrt s by ring] at hinv
  have hofReal : ((x : ℝ≥0∞) + 1) * (s : ℝ≥0∞) ≤ (freeExpansion n M s).toENNReal := by
    have h1 : ENNReal.ofReal (C' * (s : ℝ)) ≤ (freeExpansion n M s).toENNReal :=
      (ENNReal.ofReal_le_ofReal hmul).trans hs_enn
    have h2 : ENNReal.ofReal (C' * (s : ℝ)) = ((x : ℝ≥0∞) + 1) * (s : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul hC'_pos.le, ENNReal.ofReal_natCast]
      dsimp only [C']
      rw [ENNReal.ofReal_add x.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_one]
    rwa [h2] at h1
  have hs_ne0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_netop : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s
  have hdiv : (x : ℝ≥0∞) + 1 ≤ (freeExpansion n M s).toENNReal / (s : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hs_ne0) (Or.inl hs_netop)).mpr hofReal
  exact (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero).trans_le hdiv

/-- Almost sure superlinear expansion: for `n ≥ 2`, there exist deterministic constants
`B, K, c > 0` such that almost surely under `randomMacroMeasure n`,
`M(ω) = logPeriodicSet n B ∪ randomMacroSet ω` has vanishing sphere density
`|(M(ω) ∩ S_r)| / |S_r| → 0`, achieves `B_G(r) ⊆ B_{G'}(⌊K (log r)^2⌋)` for large `r`,
`ENNReal.ofReal (exp (c √s)) ≤ (freeExpansion n M(ω) s).toENNReal` for large `s`, and
`freeExpansion n M(ω) s / s → ⊤`. -/
theorem ae_randomMacro_superlinear {n : ℕ} (hn : 2 ≤ n) :
    ∃ B > 0, ∃ K > 0, ∃ c > 0, ∀ᵐ ω ∂randomMacroMeasure n,
      let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
      Filter.Tendsto
        (fun r ↦ ((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ))
        Filter.atTop (nhds 0) ∧
      (∀ᶠ r in Filter.atTop,
        freeBall n r ⊆ freeAugBall n M ⌊K * (Real.log r) ^ 2⌋₊) ∧
      (∀ᶠ (s : ℕ) in Filter.atTop,
        ENNReal.ofReal (Real.exp (c * Real.sqrt s)) ≤ (freeExpansion n M s).toENNReal) ∧
      Filter.Tendsto (fun s : ℕ ↦ (freeExpansion n M s).toENNReal / (s : ℝ≥0∞))
        Filter.atTop (nhds ⊤) := by
  obtain ⟨C, B, hC, hB, hae_hit⟩ := ae_eventually_halving_hit hn
  let K : ℝ := (2 * C + 2) * (1 / Real.log 2 + 1) + 1
  let c' : ℝ := (1 / Real.sqrt (K + 1)) / 2
  have hK : 0 < K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp only [K]; positivity
  have hc' : 0 < c' := by dsimp only [c']; positivity
  refine ⟨B, hB, K, hK, c', hc', ?_⟩
  filter_upwards [ae_eventually_randomMacro_density hn, hae_hit] with ω hω_dens ⟨r₀', hr₀'⟩
  obtain ⟨hball, hexp, htop⟩ := randomMacro_expansion_of_hit hC hr₀'
  exact ⟨randomMacro_density_zero_of_upper hn hB hω_dens, hball, hexp, htop⟩

/-- Superlinear expansion from probabilistic sparse macros: for the free monoid `F_n` with
`n ≥ 2`, there exists a macro set `M ⊆ F_n` (obtained almost surely as `P ∪ R(ω)` under the
product Bernoulli random macro process on `U_n`) such that:
1. `|M ∩ S_r| / |S_r| → 0` as `r → ∞`,
2. there exists `K > 0` such that `B_G(r) ⊆ B_{G'}(⌊K (log r)^2⌋)` for all sufficiently large `r`,
3. there exists `c > 0` such that `ENNReal.ofReal (exp (c √s)) ≤ (freeExpansion n M s).toENNReal`
   for all sufficiently large `s`, and
4. `(freeExpansion n M s).toENNReal / s → ⊤` as `s → ∞`. -/
theorem free_probabilistic_superlinear_expansion {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : Set (FreeMonoid (Fin n)),
      Filter.Tendsto
        (fun r ↦ ((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ))
        Filter.atTop (nhds 0) ∧
      (∃ K > 0, ∀ᶠ r in Filter.atTop,
        freeBall n r ⊆ freeAugBall n M ⌊K * (Real.log r) ^ 2⌋₊) ∧
      (∃ c > 0, ∀ᶠ (s : ℕ) in Filter.atTop,
        ENNReal.ofReal (Real.exp (c * Real.sqrt s)) ≤ (freeExpansion n M s).toENNReal) ∧
      Filter.Tendsto (fun s : ℕ ↦ (freeExpansion n M s).toENNReal / (s : ℝ≥0∞))
        Filter.atTop (nhds ⊤) := by
  obtain ⟨B, _, K, hK, c, hc, hae⟩ := ae_randomMacro_superlinear hn
  obtain ⟨ω, h1, h2, h3, h4⟩ := hae.exists
  exact ⟨logPeriodicSet n B ∪ randomMacroSet ω, h1, ⟨K, hK, h2⟩, ⟨c, hc, h3⟩, h4⟩

/-- Concrete realization witnessing superlinear expansion together with exact asymptotic sphere
density `~ 1 / log r` (refuting both `~ 2 / log r` and `~ 2 n^r / log r`). -/
theorem exists_randomMacro_asymptotic_density_erratum {n : ℕ} (hn : 2 ≤ n) :
    ∃ (B : ℝ) (ω : ℕ → Set (LongWord n)) (K c : ℝ),
      0 < B ∧ 0 < K ∧ 0 < c ∧
      let M : Set (FreeMonoid (Fin n)) := logPeriodicSet n B ∪ randomMacroSet ω
      (Filter.Tendsto
        (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) /
          (((n ^ r : ℕ) : ℝ) / Real.log (Real.exp 1 + r)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun r : ℕ ↦
          (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
            (1 / Real.log r))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun r : ℕ ↦
          (((M ∩ freeSphere n r).ncard : ℝ) / ((freeSphere n r).ncard : ℝ)) /
            (2 / Real.log r))
        Filter.atTop (nhds 1) ∧
      ¬ Filter.Tendsto
        (fun r : ℕ ↦ ((M ∩ freeSphere n r).ncard : ℝ) / (2 * ((n ^ r : ℕ) : ℝ) / Real.log r))
        Filter.atTop (nhds 1)) ∧
      ((∀ᶠ r in Filter.atTop,
        freeBall n r ⊆ freeAugBall n M ⌊K * (Real.log r) ^ 2⌋₊) ∧
      (∀ᶠ (s : ℕ) in Filter.atTop,
        ENNReal.ofReal (Real.exp (c * Real.sqrt s)) ≤ (freeExpansion n M s).toENNReal) ∧
      Filter.Tendsto (fun s : ℕ ↦ (freeExpansion n M s).toENNReal / (s : ℝ≥0∞))
        Filter.atTop (nhds ⊤)) := by
  obtain ⟨B, hB, K, hK, c, hc, hae_sup⟩ := ae_randomMacro_superlinear hn
  have hae_dens := ae_randomMacro_asymptotic_density hn hB.le
  obtain ⟨ω, ⟨_, hball, hexp, htop⟩, hdens⟩ := (hae_sup.and hae_dens).exists
  exact ⟨B, ω, K, c, hB, hK, hc, hdens, hball, hexp, htop⟩

end Papers.arxiv_2603_20396
