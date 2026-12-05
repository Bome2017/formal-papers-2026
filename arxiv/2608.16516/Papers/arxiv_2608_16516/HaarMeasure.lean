module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Sets.Compacts
public import Papers.arxiv_2608_16516.DualDecomposition

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Haar Measures and Character Orthogonality Integrals

This module constructs the normalized Haar measures $\mu$ on `VilenkinGroup p` and $\nu$ on
`VilenkinDual p` and formalizes Lemmas 2.1--2.4 of Lukomskii (`arXiv:2608.16516`):

1. **Normalized Haar measure $\mu$ on $G$**: `vilenkinHaarMeasure p`, normalized by
   $\mu(G_0) = 1$, satisfying $\mu(G_n) = p^{-n}$ for every $n \in \mathbb{Z}$.
2. **Normalized Haar measure $\nu$ on $X = \widehat{G}$**: `vilenkinDualHaarMeasure p`,
   normalized by $\nu(G_0^\bot) = 1$, satisfying $\nu(G_n^\bot) = p^n$ for every $n \in \mathbb{Z}$.
3. **Character orthogonality on subgroups and cosets** (Lemmas 2.1--2.4):
   - `lemma2_1_dual`, `lemma2_1_group`: integrals over $G_0^\bot$ and $G_0$;
   - `lemma2_2_dual`, `lemma2_2_group`: integrals over $G_n^\bot$ and $G_n$;
   - `lemma2_3`: integrals over cosets $G_n^\bot \cdot \chi_0$;
   - `lemma2_4`: integrals over cosets $G_n + h_0$.

## Main declarations

- `Papers.arxiv_2608_16516.vilenkinHaarMeasure`,
  `Papers.arxiv_2608_16516.vilenkinHaarMeasure_filtrationSubgroup`: Haar measure $\mu$ with
  $\mu(G_n) = p^{-n}$.
- `Papers.arxiv_2608_16516.vilenkinDualHaarMeasure`,
  `Papers.arxiv_2608_16516.vilenkinDualHaarMeasure_dualAnnihilatorSubgroup`: Haar measure $\nu$
  with $\nu(G_n^\bot) = p^n$.
- `Papers.arxiv_2608_16516.lemma2_1_dual`, `Papers.arxiv_2608_16516.lemma2_1_group`,
  `Papers.arxiv_2608_16516.lemma2_2_dual`, `Papers.arxiv_2608_16516.lemma2_2_group`,
  `Papers.arxiv_2608_16516.lemma2_3`, `Papers.arxiv_2608_16516.lemma2_4`: Lemmas 2.1--2.4.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 124--171
and Lemmas 2.1--2.4, lines 234--264).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2608_16516

noncomputable section

/-! ### Normalized Haar Measure $\mu$ on `VilenkinGroup p` -/

/-- The compact open subgroup $G_0$ packaged as a `PositiveCompacts (VilenkinGroup p)`. -/
def vilenkinCompactOpen (p : ℕ) [NeZero p] :
    TopologicalSpace.PositiveCompacts (VilenkinGroup p) where
  carrier := (filtrationSubgroup p 0 : Set (VilenkinGroup p))
  isCompact' := isCompact_filtrationSubgroup p 0
  interior_nonempty' := by
    rw [(isOpen_filtrationSubgroup p 0).interior_eq]
    exact ⟨0, zero_mem _⟩

/-- Normalized Haar measure $\mu$ on `VilenkinGroup p` satisfying $\mu(G_0) = 1$. -/
def vilenkinHaarMeasure (p : ℕ) [NeZero p] : Measure (VilenkinGroup p) :=
  Measure.addHaarMeasure (vilenkinCompactOpen p)

instance instIsAddHaarMeasureVilenkinHaarMeasure (p : ℕ) [NeZero p] :
    Measure.IsAddHaarMeasure (vilenkinHaarMeasure p) :=
  Measure.isAddHaarMeasure_addHaarMeasure (vilenkinCompactOpen p)

/-- Normalization $\mu(G_0) = 1$. -/
@[simp]
theorem vilenkinHaarMeasure_filtrationSubgroup_zero (p : ℕ) [NeZero p] :
    vilenkinHaarMeasure p (filtrationSubgroup p 0 : Set (VilenkinGroup p)) = 1 :=
  Measure.addHaarMeasure_self

private lemma add_coset_filtrationSubgroup_eq_preimage (p : ℕ) (n : ℤ) (g : VilenkinGroup p) :
    (fun x ↦ g + x) '' (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      (fun x ↦ (-g) + x) ⁻¹' (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  refine ⟨?_, fun hy ↦ ⟨(-g) + y, hy, add_neg_cancel_left g y⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa [neg_add_cancel_left] using hx

private lemma filtrationSubgroup_eq_biUnion_cosets {p : ℕ} [NeZero p] (hp : 1 < p) (n : ℤ) :
    (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin p)),
        (fun x ↦ j.1 • basicElem p n + x) ''
          (filtrationSubgroup p (n + 1) : Set (VilenkinGroup p)) := by
  have : Fact (1 < p) := ⟨hp⟩
  ext x
  simp only [SetLike.mem_coe, Finset.mem_univ, Set.mem_iUnion, Set.mem_image, exists_prop,
    true_and]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨⟨(x n).val, ZMod.val_lt _⟩, x - (x n).val • basicElem p n, ?_, add_sub_cancel _ _⟩
    intro k hk
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk) with hlt | rfl
    · simp [hx k hlt, nsmul_basicElem_apply_of_ne p _ (ne_of_lt hlt)]
    · simp
  · rintro ⟨j, y, hy, rfl⟩
    exact (filtrationSubgroup p n).add_mem
      ((filtrationSubgroup p n).nsmul_mem (basicElem_mem_filtrationSubgroup p n) j.1)
      (filtrationSubgroup_anti p (le_add_of_nonneg_right zero_le_one) hy)

private lemma pairwiseDisjoint_filtrationSubgroup_cosets {p : ℕ} (hp : 1 < p) (n : ℤ) :
    ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun j : Fin p ↦ (fun x ↦ j.1 • basicElem p n + x) ''
        (filtrationSubgroup p (n + 1) : Set (VilenkinGroup p))) := by
  have : Fact (1 < p) := ⟨hp⟩
  intro i _ j _ hij
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have hcoord := congr_arg (fun z : VilenkinGroup p ↦ z n) hEq
  simp only [RestrictedProduct.add_apply, hx n (lt_add_one n), hy n (lt_add_one n), add_zero,
    nsmul_basicElem_apply_self] at hcoord
  have hval : (i.1 : ZMod p).val = (j.1 : ZMod p).val := congr_arg ZMod.val hcoord.symm
  rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval
  exact hij (Fin.ext hval)

/-- Left cosets $g + G_n$ have the same Haar measure as $G_n$. -/
theorem vilenkinHaarMeasure_coset_filtrationSubgroup (p : ℕ) [NeZero p] (n : ℤ)
    (g : VilenkinGroup p) :
    vilenkinHaarMeasure p ((fun x ↦ g + x) '' (filtrationSubgroup p n : Set (VilenkinGroup p))) =
      vilenkinHaarMeasure p (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
  rw [add_coset_filtrationSubgroup_eq_preimage, measure_preimage_add]

/-- One-step scaling $\mu(G_n) = p \cdot \mu(G_{n+1})$. -/
theorem vilenkinHaarMeasure_filtrationSubgroup_eq_p_mul_succ {p : ℕ} [NeZero p] (hp : 1 < p)
    (n : ℤ) :
    vilenkinHaarMeasure p (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      (p : ℝ≥0∞) *
        vilenkinHaarMeasure p (filtrationSubgroup p (n + 1) : Set (VilenkinGroup p)) := by
  rw [filtrationSubgroup_eq_biUnion_cosets hp n,
    measure_biUnion_finset (pairwiseDisjoint_filtrationSubgroup_cosets hp n)
      (fun j _ ↦ by
        rw [add_coset_filtrationSubgroup_eq_preimage]
        exact measurable_const_add _ (measurableSet_filtrationSubgroup p (n + 1)))]
  simp

/-- Measure of every basic subgroup $G_n$: $\mu(G_n) = p^{-n}$ for all $n \in \mathbb{Z}$. -/
theorem vilenkinHaarMeasure_filtrationSubgroup (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) :
    vilenkinHaarMeasure p (filtrationSubgroup p n : Set (VilenkinGroup p)) =
      ENNReal.ofReal ((p : ℝ) ^ (-n)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep := (vilenkinHaarMeasure_filtrationSubgroup_eq_p_mul_succ hp (k : ℤ)).symm
    rw [ih] at hstep
    have hmul : (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) *
        vilenkinHaarMeasure p (filtrationSubgroup p ((k : ℤ) + 1) : Set (VilenkinGroup p))) =
        (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) :=
      congr_arg ((p : ℝ≥0∞)⁻¹ * ·) hstep
    rw [← mul_assoc, ENNReal.inv_mul_cancel hp_ne hp_top, one_mul] at hmul
    rw [hmul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le)]
    congr 1
    calc
      (p : ℝ)⁻¹ * (p : ℝ) ^ (-(k : ℤ)) = (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (-(k : ℤ)) := by
        rw [zpow_neg_one]
      _ = (p : ℝ) ^ ((-1 : ℤ) + -(k : ℤ)) := (zpow_add₀ hp_pos.ne' _ _).symm
      _ = (p : ℝ) ^ (-((k : ℤ) + 1)) := by ring_nf
  | pred k ih =>
    rw [vilenkinHaarMeasure_filtrationSubgroup_eq_p_mul_succ hp (-(k : ℤ) - 1),
      sub_add_cancel, ih, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp_pos.le]
    congr 1
    calc
      (p : ℝ) * (p : ℝ) ^ (-(-(k : ℤ))) = (p : ℝ) ^ (1 : ℤ) * (p : ℝ) ^ (-(-(k : ℤ))) := by
        rw [zpow_one]
      _ = (p : ℝ) ^ ((1 : ℤ) + -(-(k : ℤ))) := (zpow_add₀ hp_pos.ne' _ _).symm
      _ = (p : ℝ) ^ (-(-(k : ℤ) - 1)) := by ring_nf

/-! ### Normalized Haar Measure $\nu$ on `VilenkinDual p` -/

/-- The compact open subgroup $G_0^\bot$ packaged as a `PositiveCompacts (VilenkinDual p)`. -/
def vilenkinDualCompactOpen (p : ℕ) [NeZero p] :
    TopologicalSpace.PositiveCompacts (VilenkinDual p) where
  carrier := (dualAnnihilatorSubgroup p 0 : Set (VilenkinDual p))
  isCompact' := isCompact_dualAnnihilatorSubgroup p 0
  interior_nonempty' := by
    rw [(isOpen_dualAnnihilatorSubgroup p 0).interior_eq]
    exact ⟨1, one_mem _⟩

/-- Normalized Haar measure $\nu$ on `VilenkinDual p` satisfying $\nu(G_0^\bot) = 1$. -/
def vilenkinDualHaarMeasure (p : ℕ) [NeZero p] : Measure (VilenkinDual p) :=
  Measure.haarMeasure (vilenkinDualCompactOpen p)

instance instIsHaarMeasureVilenkinDualHaarMeasure (p : ℕ) [NeZero p] :
    Measure.IsHaarMeasure (vilenkinDualHaarMeasure p) :=
  Measure.isHaarMeasure_haarMeasure (vilenkinDualCompactOpen p)

/-- Normalization $\nu(G_0^\bot) = 1$. -/
@[simp]
theorem vilenkinDualHaarMeasure_dualAnnihilatorSubgroup_zero (p : ℕ) [NeZero p] :
    vilenkinDualHaarMeasure p (dualAnnihilatorSubgroup p 0 : Set (VilenkinDual p)) = 1 :=
  Measure.haarMeasure_self

private lemma mul_coset_dualAnnihilatorSubgroup_eq_preimage (p : ℕ) (n : ℤ) (χ₀ : VilenkinDual p) :
    (fun ψ ↦ χ₀ * ψ) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      (fun ψ ↦ χ₀⁻¹ * ψ) ⁻¹' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  ext χ
  simp only [Set.mem_image, Set.mem_preimage]
  refine ⟨?_, fun hχ ↦ ⟨χ₀⁻¹ * χ, hχ, mul_inv_cancel_left χ₀ χ⟩⟩
  rintro ⟨ψ, hψ, rfl⟩
  simpa [inv_mul_cancel_left] using hψ

private lemma dualAnnihilatorSubgroup_succ_eq_biUnion_cosets {p : ℕ} [NeZero p] (hp : 1 < p)
    (n : ℤ) :
    (dualAnnihilatorSubgroup p (n + 1) : Set (VilenkinDual p)) =
      ⋃ j ∈ (Finset.univ : Finset (Fin p)),
        (fun ψ ↦ rademacherChar p n ^ j.1 * ψ) ''
          (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  ext χ
  simp only [SetLike.mem_coe, Finset.mem_univ, Set.mem_iUnion, Set.mem_image, exists_prop,
    true_and]
  refine ⟨fun hχ ↦ ?_, ?_⟩
  · obtain ⟨⟨ψ, a⟩, ⟨hψ, ha, hEq⟩, _⟩ :=
      existsUnique_dualAnnihilatorSubgroup_succ_decomp hp n hχ
    exact ⟨⟨a, ha⟩, ψ, hψ, by rw [hEq, mul_comm]⟩
  · rintro ⟨j, ψ, hψ, rfl⟩
    exact (dualAnnihilatorSubgroup p (n + 1)).mul_mem
      ((dualAnnihilatorSubgroup p (n + 1)).pow_mem
        (rademacherChar_mem_dualAnnihilatorSubgroup_succ p n) j.1)
      (dualAnnihilatorSubgroup_mono p (le_add_of_nonneg_right zero_le_one) hψ)

private lemma pairwiseDisjoint_dualAnnihilatorSubgroup_cosets {p : ℕ} [NeZero p] (hp : 1 < p)
    (n : ℤ) :
    ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun j : Fin p ↦ (fun ψ ↦ rademacherChar p n ^ j.1 * ψ) ''
        (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro _ ⟨ψ₁, hψ₁, rfl⟩ ⟨ψ₂, hψ₂, hEq⟩
  have hval := congr_arg (fun χ : VilenkinDual p ↦ charPair p χ (basicElem p n)) hEq
  simp only [charPair_mul_left, charPair_pow_left,
    charPair_rademacherChar_basicElem_self p hp n,
    hψ₁ (basicElem p n) (basicElem_mem_filtrationSubgroup p n),
    hψ₂ (basicElem p n) (basicElem_mem_filtrationSubgroup p n), mul_one] at hval
  exact hij (omegaCircle_pow_injective_fin hp hval.symm)

/-- Left cosets $\chi_0 \cdot G_n^\bot$ have the same Haar measure as $G_n^\bot$. -/
theorem vilenkinDualHaarMeasure_coset_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (n : ℤ)
    (χ₀ : VilenkinDual p) :
    vilenkinDualHaarMeasure p
        ((fun ψ ↦ χ₀ * ψ) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))) =
      vilenkinDualHaarMeasure p (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  rw [mul_coset_dualAnnihilatorSubgroup_eq_preimage, measure_preimage_mul]

/-- One-step scaling $\nu(G_{n+1}^\bot) = p \cdot \nu(G_n^\bot)$. -/
theorem vilenkinDualHaarMeasure_dualAnnihilatorSubgroup_succ_eq_p_mul {p : ℕ} [NeZero p]
    (hp : 1 < p) (n : ℤ) :
    vilenkinDualHaarMeasure p (dualAnnihilatorSubgroup p (n + 1) : Set (VilenkinDual p)) =
      (p : ℝ≥0∞) *
        vilenkinDualHaarMeasure p (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
  rw [dualAnnihilatorSubgroup_succ_eq_biUnion_cosets hp n,
    measure_biUnion_finset (pairwiseDisjoint_dualAnnihilatorSubgroup_cosets hp n)
      (fun j _ ↦ by
        rw [mul_coset_dualAnnihilatorSubgroup_eq_preimage]
        exact measurable_const_mul _ (measurableSet_dualAnnihilatorSubgroup p n))]
  simp

/-- Measure of every annihilator subgroup $G_n^\bot$: $\nu(G_n^\bot) = p^n$ for all
$n \in \mathbb{Z}$. -/
theorem vilenkinDualHaarMeasure_dualAnnihilatorSubgroup (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) :
    vilenkinDualHaarMeasure p (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) =
      ENNReal.ofReal ((p : ℝ) ^ n) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [vilenkinDualHaarMeasure_dualAnnihilatorSubgroup_succ_eq_p_mul hp (k : ℤ), ih,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hp_pos.le]
    congr 1
    calc
      (p : ℝ) * (p : ℝ) ^ (k : ℤ) = (p : ℝ) ^ (1 : ℤ) * (p : ℝ) ^ (k : ℤ) := by rw [zpow_one]
      _ = (p : ℝ) ^ ((1 : ℤ) + (k : ℤ)) := (zpow_add₀ hp_pos.ne' _ _).symm
      _ = (p : ℝ) ^ ((k : ℤ) + 1) := by ring_nf
  | pred k ih =>
    have hstep := vilenkinDualHaarMeasure_dualAnnihilatorSubgroup_succ_eq_p_mul hp (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at hstep
    have hmul : (p : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) =
        (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) *
          vilenkinDualHaarMeasure p
            (dualAnnihilatorSubgroup p (-(k : ℤ) - 1) : Set (VilenkinDual p))) :=
      congr_arg ((p : ℝ≥0∞)⁻¹ * ·) hstep
    rw [← mul_assoc, ENNReal.inv_mul_cancel hp_ne hp_top, one_mul] at hmul
    rw [← hmul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hp_pos.le)]
    congr 1
    calc
      (p : ℝ)⁻¹ * (p : ℝ) ^ (-(k : ℤ)) = (p : ℝ) ^ (-1 : ℤ) * (p : ℝ) ^ (-(k : ℤ)) := by
        rw [zpow_neg_one]
      _ = (p : ℝ) ^ ((-1 : ℤ) + -(k : ℤ)) := (zpow_add₀ hp_pos.ne' _ _).symm
      _ = (p : ℝ) ^ (-(k : ℤ) - 1) := by ring_nf

/-! ### Character Orthogonality Integrals (Lemmas 2.1--2.4) -/

private lemma integrableOn_charPair_dualAnnihilatorSubgroup (p : ℕ) [NeZero p]
    (n : ℤ) (x : VilenkinGroup p) :
    IntegrableOn (fun χ : VilenkinDual p ↦ charPair p χ x)
      (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) (vilenkinDualHaarMeasure p) :=
  (continuous_charPair_left p x).continuousOn.integrableOn_compact
    (isCompact_dualAnnihilatorSubgroup p n)

private lemma exists_dualAnnihilatorSubgroup_charPair_ne_one {p : ℕ} [NeZero p] (hp : 1 < p)
    {n : ℤ} {x : VilenkinGroup p} (hx : x ∉ filtrationSubgroup p n) :
    ∃ χ ∈ dualAnnihilatorSubgroup p n, charPair p χ x ≠ 1 := by
  simp only [mem_filtrationSubgroup_iff, not_forall] at hx
  obtain ⟨k, hkn, hxk⟩ := hx
  refine ⟨rademacherChar p k,
    dualAnnihilatorSubgroup_mono p (Int.add_one_le_iff.mpr hkn)
      (rademacherChar_mem_dualAnnihilatorSubgroup_succ p k), ?_⟩
  rw [charPair_rademacherChar]
  intro h1
  have hfin : (⟨(x k).val, ZMod.val_lt _⟩ : Fin p) = ⟨0, by omega⟩ :=
    omegaCircle_pow_injective_fin hp (by simpa using h1)
  have hval0 : (x k).val = 0 := congr_arg Fin.val hfin
  exact hxk ((ZMod.val_eq_zero (x k)).mp hval0)

/-- **Lemma 2.2 (1)** (`VilenkStepRefFunc.tex`, line 242):
$$\int_{G_n^\bot} (\chi, x)\, d\nu(\chi) = p^n \mathbf{1}_{G_n}(x).$$ -/
theorem lemma2_2_dual (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) (x : VilenkinGroup p) :
    ∫ χ in (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)),
        charPair p χ x ∂vilenkinDualHaarMeasure p =
      ((p : ℝ) ^ n : ℂ) *
        (filtrationSubgroup p n : Set (VilenkinGroup p)).indicator (1 : VilenkinGroup p → ℂ) x := by
  by_cases hx : x ∈ filtrationSubgroup p n
  · have hcongr : Set.EqOn (fun χ : VilenkinDual p ↦ charPair p χ x) (fun _ ↦ (1 : ℂ))
        (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := fun χ hχ ↦ hχ x hx
    rw [setIntegral_congr_fun (measurableSet_dualAnnihilatorSubgroup p n) hcongr,
      setIntegral_const, Complex.real_smul, mul_one,
      Measure.real, vilenkinDualHaarMeasure_dualAnnihilatorSubgroup p hp n,
      ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg p) n),
      Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    push_cast
    rfl
  · rw [Set.indicator_of_notMem hx, mul_zero]
    obtain ⟨χ₀, hχ₀, hne⟩ := exists_dualAnnihilatorSubgroup_charPair_ne_one hp hx
    let f : VilenkinDual p → ℂ :=
      (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)).indicator (fun χ ↦ charPair p χ x)
    have hshift : ∀ ψ : VilenkinDual p, f (χ₀ * ψ) = charPair p χ₀ x * f ψ := by
      intro ψ
      dsimp only [f]
      by_cases hψ : ψ ∈ (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))
      · have hmul_mem : χ₀ * ψ ∈ (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) :=
          (dualAnnihilatorSubgroup p n).mul_mem hχ₀ hψ
        rw [Set.indicator_of_mem hmul_mem, Set.indicator_of_mem hψ, charPair_mul_left]
      · have hmul_nmem : χ₀ * ψ ∉ (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
          intro hm
          have : χ₀⁻¹ * (χ₀ * ψ) ∈ dualAnnihilatorSubgroup p n :=
            (dualAnnihilatorSubgroup p n).mul_mem ((dualAnnihilatorSubgroup p n).inv_mem hχ₀) hm
          rw [inv_mul_cancel_left] at this
          exact hψ this
        rw [Set.indicator_of_notMem hmul_nmem, Set.indicator_of_notMem hψ, mul_zero]
    have hI : ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p =
        charPair p χ₀ x * ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p := by
      calc
        ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p =
            ∫ ψ, f (χ₀ * ψ) ∂vilenkinDualHaarMeasure p :=
          (integral_mul_left_eq_self f χ₀).symm
        _ = ∫ ψ, charPair p χ₀ x * f ψ ∂vilenkinDualHaarMeasure p :=
          integral_congr_ae (ae_of_all _ hshift)
        _ = charPair p χ₀ x * ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p :=
          integral_const_mul _ _
    have h0 : (1 - charPair p χ₀ x) * ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p = 0 := by
      linear_combination hI
    have hfactor : (1 : ℂ) - charPair p χ₀ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hint0 : ∫ ψ, f ψ ∂vilenkinDualHaarMeasure p = 0 :=
      (mul_eq_zero.mp h0).resolve_left hfactor
    rwa [← integral_indicator (measurableSet_dualAnnihilatorSubgroup p n)]

/-- **Lemma 2.2 (2)** (`VilenkStepRefFunc.tex`, line 244):
$$\int_{G_n} (\chi, x)\, d\mu(x) = \frac{1}{p^n} \mathbf{1}_{G_n^\bot}(\chi).$$ -/
theorem lemma2_2_group (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) (χ : VilenkinDual p) :
    ∫ x in (filtrationSubgroup p n : Set (VilenkinGroup p)),
        charPair p χ x ∂vilenkinHaarMeasure p =
      ((p : ℝ) ^ (-n) : ℂ) *
        (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)).indicator
          (1 : VilenkinDual p → ℂ) χ := by
  by_cases hχ : χ ∈ dualAnnihilatorSubgroup p n
  · have hcongr : Set.EqOn (fun x : VilenkinGroup p ↦ charPair p χ x) (fun _ ↦ (1 : ℂ))
        (filtrationSubgroup p n : Set (VilenkinGroup p)) := fun x hx ↦ hχ x hx
    rw [setIntegral_congr_fun (measurableSet_filtrationSubgroup p n) hcongr,
      setIntegral_const, Complex.real_smul, mul_one,
      Measure.real, vilenkinHaarMeasure_filtrationSubgroup p hp n,
      ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg p) (-n)),
      Set.indicator_of_mem hχ, Pi.one_apply, mul_one]
    push_cast
    rfl
  · rw [Set.indicator_of_notMem hχ, mul_zero]
    simp only [mem_dualAnnihilatorSubgroup_iff, not_forall] at hχ
    obtain ⟨g₀, hg₀, hne⟩ := hχ
    let f : VilenkinGroup p → ℂ :=
      (filtrationSubgroup p n : Set (VilenkinGroup p)).indicator (fun x ↦ charPair p χ x)
    have hshift : ∀ y : VilenkinGroup p, f (g₀ + y) = charPair p χ g₀ * f y := by
      intro y
      dsimp only [f]
      by_cases hy : y ∈ (filtrationSubgroup p n : Set (VilenkinGroup p))
      · have hadd_mem : g₀ + y ∈ (filtrationSubgroup p n : Set (VilenkinGroup p)) :=
          (filtrationSubgroup p n).add_mem hg₀ hy
        rw [Set.indicator_of_mem hadd_mem, Set.indicator_of_mem hy, charPair_add_right]
      · have hadd_nmem : g₀ + y ∉ (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
          intro hm
          have : -g₀ + (g₀ + y) ∈ filtrationSubgroup p n :=
            (filtrationSubgroup p n).add_mem ((filtrationSubgroup p n).neg_mem hg₀) hm
          rw [neg_add_cancel_left] at this
          exact hy this
        rw [Set.indicator_of_notMem hadd_nmem, Set.indicator_of_notMem hy, mul_zero]
    have hI : ∫ y, f y ∂vilenkinHaarMeasure p =
        charPair p χ g₀ * ∫ y, f y ∂vilenkinHaarMeasure p := by
      calc
        ∫ y, f y ∂vilenkinHaarMeasure p =
            ∫ y, f (g₀ + y) ∂vilenkinHaarMeasure p :=
          (integral_add_left_eq_self f g₀).symm
        _ = ∫ y, charPair p χ g₀ * f y ∂vilenkinHaarMeasure p :=
          integral_congr_ae (ae_of_all _ hshift)
        _ = charPair p χ g₀ * ∫ y, f y ∂vilenkinHaarMeasure p :=
          integral_const_mul _ _
    have h0 : (1 - charPair p χ g₀) * ∫ y, f y ∂vilenkinHaarMeasure p = 0 := by
      linear_combination hI
    have hfactor : (1 : ℂ) - charPair p χ g₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hint0 : ∫ y, f y ∂vilenkinHaarMeasure p = 0 :=
      (mul_eq_zero.mp h0).resolve_left hfactor
    rwa [← integral_indicator (measurableSet_filtrationSubgroup p n)]

/-- **Lemma 2.1 (1)** (`VilenkStepRefFunc.tex`, line 236):
$$\int_{G_0^\bot} (\chi, x)\, d\nu(\chi) = \mathbf{1}_{G_0}(x).$$ -/
theorem lemma2_1_dual (p : ℕ) [NeZero p] (hp : 1 < p) (x : VilenkinGroup p) :
    ∫ χ in (dualAnnihilatorSubgroup p 0 : Set (VilenkinDual p)),
        charPair p χ x ∂vilenkinDualHaarMeasure p =
      (filtrationSubgroup p 0 : Set (VilenkinGroup p)).indicator (1 : VilenkinGroup p → ℂ) x := by
  simpa using lemma2_2_dual p hp 0 x

/-- **Lemma 2.1 (2)** (`VilenkStepRefFunc.tex`, line 237):
$$\int_{G_0} (\chi, x)\, d\mu(x) = \mathbf{1}_{G_0^\bot}(\chi).$$ -/
theorem lemma2_1_group (p : ℕ) [NeZero p] (hp : 1 < p) (χ : VilenkinDual p) :
    ∫ x in (filtrationSubgroup p 0 : Set (VilenkinGroup p)),
        charPair p χ x ∂vilenkinHaarMeasure p =
      (dualAnnihilatorSubgroup p 0 : Set (VilenkinDual p)).indicator
        (1 : VilenkinDual p → ℂ) χ := by
  simpa using lemma2_2_group p hp 0 χ

/-- **Lemma 2.3** (`VilenkStepRefFunc.tex`, lines 247--255):
$$\int_{G_n^\bot \cdot \chi_0} (\chi, x)\, d\nu(\chi) = p^n (\chi_0, x) \mathbf{1}_{G_n}(x).$$ -/
theorem lemma2_3 (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) (χ₀ : VilenkinDual p)
    (x : VilenkinGroup p) :
    ∫ χ in (fun ψ ↦ ψ * χ₀) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)),
        charPair p χ x ∂vilenkinDualHaarMeasure p =
      ((p : ℝ) ^ n : ℂ) * charPair p χ₀ x *
        (filtrationSubgroup p n : Set (VilenkinGroup p)).indicator (1 : VilenkinGroup p → ℂ) x := by
  have hcoset : ((fun ψ ↦ ψ * χ₀) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))) =
      (fun ψ ↦ χ₀⁻¹ * ψ) ⁻¹' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
    ext χ
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hχ ↦ ⟨χ₀⁻¹ * χ, hχ, by rw [mul_comm, mul_inv_cancel_left]⟩⟩
    rintro ⟨ψ, hψ, rfl⟩
    rw [mul_comm, mul_inv_cancel_right]
    exact hψ
  have hmeas : MeasurableSet
      ((fun ψ ↦ ψ * χ₀) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))) := by
    rw [hcoset]
    exact measurable_const_mul χ₀⁻¹ (measurableSet_dualAnnihilatorSubgroup p n)
  rw [← integral_indicator hmeas]
  have hshift_eq :
      (fun ψ : VilenkinDual p ↦
        ((fun ψ' ↦ ψ' * χ₀) '' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))).indicator
          (fun χ ↦ charPair p χ x) (χ₀ * ψ)) =
      (fun ψ : VilenkinDual p ↦
        charPair p χ₀ x *
          (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)).indicator
            (fun ψ' ↦ charPair p ψ' x) ψ) := by
    ext ψ
    rw [hcoset]
    by_cases hψ : ψ ∈ (dualAnnihilatorSubgroup p n : Set (VilenkinDual p))
    · have hm : χ₀ * ψ ∈
          (fun ψ' ↦ χ₀⁻¹ * ψ') ⁻¹' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
        simpa [inv_mul_cancel_left] using hψ
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hψ, charPair_mul_left]
    · have hm : χ₀ * ψ ∉
          (fun ψ' ↦ χ₀⁻¹ * ψ') ⁻¹' (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)) := by
        simpa [inv_mul_cancel_left] using hψ
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hψ, mul_zero]
  rw [← integral_mul_left_eq_self _ χ₀, hshift_eq, integral_const_mul,
    integral_indicator (measurableSet_dualAnnihilatorSubgroup p n), lemma2_2_dual p hp n x]
  ring

/-- **Lemma 2.4** (`VilenkStepRefFunc.tex`, lines 256--264):
$$\int_{G_n + h_0} (\chi, x)\, d\mu(x) = \frac{1}{p^n} (\chi, h_0) \mathbf{1}_{G_n^\bot}(\chi).$$ -/
theorem lemma2_4 (p : ℕ) [NeZero p] (hp : 1 < p) (n : ℤ) (h₀ : VilenkinGroup p)
    (χ : VilenkinDual p) :
    ∫ x in (fun y ↦ y + h₀) '' (filtrationSubgroup p n : Set (VilenkinGroup p)),
        charPair p χ x ∂vilenkinHaarMeasure p =
      ((p : ℝ) ^ (-n) : ℂ) * charPair p χ h₀ *
        (dualAnnihilatorSubgroup p n : Set (VilenkinDual p)).indicator
          (1 : VilenkinDual p → ℂ) χ := by
  have hcoset : ((fun y ↦ y + h₀) '' (filtrationSubgroup p n : Set (VilenkinGroup p))) =
      (fun y ↦ (-h₀) + y) ⁻¹' (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, fun hx ↦ ⟨(-h₀) + x, hx, by rw [add_comm, add_neg_cancel_left]⟩⟩
    rintro ⟨y, hy, rfl⟩
    rw [add_comm, add_neg_cancel_right]
    exact hy
  have hmeas : MeasurableSet
      ((fun y ↦ y + h₀) '' (filtrationSubgroup p n : Set (VilenkinGroup p))) := by
    rw [hcoset]
    exact measurable_const_add (-h₀) (measurableSet_filtrationSubgroup p n)
  rw [← integral_indicator hmeas]
  have hshift_eq :
      (fun y : VilenkinGroup p ↦
        ((fun y' ↦ y' + h₀) '' (filtrationSubgroup p n : Set (VilenkinGroup p))).indicator
          (fun x ↦ charPair p χ x) (h₀ + y)) =
      (fun y : VilenkinGroup p ↦
        charPair p χ h₀ *
          (filtrationSubgroup p n : Set (VilenkinGroup p)).indicator
            (fun y' ↦ charPair p χ y') y) := by
    ext y
    rw [hcoset]
    by_cases hy : y ∈ (filtrationSubgroup p n : Set (VilenkinGroup p))
    · have hm : h₀ + y ∈
          (fun y' ↦ (-h₀) + y') ⁻¹' (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
        simpa [neg_add_cancel_left] using hy
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hy, charPair_add_right]
    · have hm : h₀ + y ∉
          (fun y' ↦ (-h₀) + y') ⁻¹' (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
        simpa [neg_add_cancel_left] using hy
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hy, mul_zero]
  rw [← integral_add_left_eq_self _ h₀, hshift_eq, integral_const_mul,
    integral_indicator (measurableSet_filtrationSubgroup p n), lemma2_2_group p hp n χ]
  ring

end

end Papers.arxiv_2608_16516
