module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00081.Defs
import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Volume
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2608_00081.SharpFamily
import TauCeti.Analysis.Convex.CoordinateSimplex
import TauCeti.Analysis.Convex.Measure
import TauCeti.Probability.Distributions.IrwinHall.Cdf

/-!
# Quantitative Volume Lower Bound and Exact Relative Volume Formula (`arXiv:2608.00081v1`)

This module establishes Borel measurability, coordinate-chart invariance, the quantitative
normalized-volume lower bound, the clipped-cube inclusion-exclusion volume identity, and the
exact one-dimensional integral formula for the relative volume of the invariant body in Alexey
Yashunsky and Dmitrii Tabalin, *Value distributions for read-once polynomials on finite fields*
(`arXiv:2608.00081v1`), under standard Lean axioms.

## Main Declarations

* `continuous_sortedAtoms`, `isClosed_body`, `measurableSet_coordinateSimplex`,
  `measurableSet_coordinateBody`, and `volume_real_coordinateSimplex`: continuity of the
  descending rearrangement and Borel measurability of the coordinate simplex and pullback body,
  together with the coordinate-simplex volume `((m + 1)!)⁻¹`.
* `volumeFraction_lower_bound` and `volumeFraction_pos`: homothetic-simplex proof that
  `fractionRadius (m + 2) ^ (m + 1) ≤ volumeFraction m` and `0 < volumeFraction m`.
* `volume_real_clippedCube`: exact Lebesgue volume of `{x ∈ [0, w] ^ N | ∑ i, x i ≤ L}` as an
  alternating binomial sum of positive parts via the Irwin-Hall cumulative distribution function.
* `chartPerm`, `measurePreserving_chartPerm`, `volumeFraction_insertNth_chart`, and
  `volumeFraction_eq_exactVolumeIntegral`: volume-preserving coordinate-chart permutations,
  chart independence of relative volume, chamber decomposition away from tie hyperplanes, and the
  exact integral identity `volumeFraction m = exactVolumeIntegral m` for `2 ≤ m`.

## Source Correspondence

* `prop:B-interior`, `eq:B-volume-lower` (`all_q_standalone.tex:524-531`):
  `measurableSet_coordinateSimplex`, `measurableSet_coordinateBody`, `volumeFraction_lower_bound`,
  `volumeFraction_pos`.
* `prop:B-volume-exact`, `eq:B-volume-exact` (`all_q_standalone.tex:2186-2193, 2222-2258`):
  `volume_real_clippedCube`, `volumeFraction_eq_exactVolumeIntegral`.
-/

public section

namespace Papers.arxiv_2608_00081

open MeasureTheory
open scoped BigOperators Interval Pointwise

/-! ## Continuity, closedness, measurability, and coordinate-simplex volume -/

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X]
    {s : Finset α} (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have hit : Continuous (fun x ↦ t.inf' ht (fun b ↦ f b x)) :=
      ih (fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun b ↦ f b x)) =
        fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x)) := by
      ext x
      exact Finset.inf'_cons ht (fun b ↦ f b x)
    rw [heq]
    exact ha.min hit

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X]
    {s : Finset α} (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have hit : Continuous (fun x ↦ t.sup' ht (fun b ↦ f b x)) :=
      ih (fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))
    have heq : (fun x ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun b ↦ f b x)) =
        fun x ↦ max (f a x) (t.sup' ht (fun b ↦ f b x)) := by
      ext x
      exact Finset.sup'_cons ht (fun b ↦ f b x)
    rw [heq]
    exact ha.max hit

private lemma sortedAtoms_eq_sup'_inf' {Q : Type*} [Fintype Q]
    (i : Fin (Fintype.card Q)) :
    ∃ (ℱ : Finset (Finset Q)) (hℱ : ℱ.attach.Nonempty)
      (hS : ∀ S ∈ ℱ, S.Nonempty),
      ∀ μ : Q → ℝ, sortedAtoms μ i =
        ℱ.attach.sup' hℱ (fun S ↦ S.1.inf' (hS S.1 S.2) μ) := by
  classical
  let ℱ : Finset (Finset Q) := Finset.univ.filter (fun S : Finset Q ↦ S.card = i.1 + 1)
  have hS : ∀ S ∈ ℱ, S.Nonempty := by
    intro S hmem
    have hcard := (Finset.mem_filter.mp hmem).2
    exact Finset.card_pos.mp (by omega)
  let e₀ := (Fintype.equivFin Q).symm
  let S_init : Finset Q := (Finset.Iic i).map e₀.toEmbedding
  have hS_init : S_init ∈ ℱ := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.card_map, Fin.card_Iic]
  have hℱ : ℱ.attach.Nonempty := ⟨⟨S_init, hS_init⟩, Finset.mem_attach _ _⟩
  refine ⟨ℱ, hℱ, hS, fun μ ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  apply le_antisymm
  · let S₀ : Finset Q := (Finset.Iic i).map σ.toEmbedding
    have hS₀_mem : S₀ ∈ ℱ := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.card_map, Fin.card_Iic]
    have hle_inf : sortedAtoms μ i ≤ S₀.inf' (hS S₀ hS₀_mem) μ := by
      rw [Finset.le_inf'_iff]
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hji : j ≤ i := Finset.mem_Iic.mp hj
      simpa [hσ] using antitone_sortedAtoms μ hji
    exact hle_inf.trans
      (Finset.le_sup' (fun S : {S // S ∈ ℱ} ↦ S.1.inf' (hS S.1 S.2) μ)
        (Finset.mem_attach ℱ ⟨S₀, hS₀_mem⟩))
  · rw [Finset.sup'_le_iff]
    rintro ⟨S, hS_mem⟩ _
    have hScard : S.card = i.1 + 1 := (Finset.mem_filter.mp hS_mem).2
    let T : Finset Q := (Finset.Iio i).map σ.toEmbedding
    have hTcard : T.card = i.1 := by
      rw [Finset.card_map, Fin.card_Iio]
    have hnot_sub : ¬ S ⊆ T := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨x, hxS, hxT⟩
    let j : Fin (Fintype.card Q) := σ.symm x
    have hij : i ≤ j := by
      by_contra hlt
      push Not at hlt
      apply hxT
      rw [Finset.mem_map]
      exact ⟨j, Finset.mem_Iio.mpr hlt, by simp [j]⟩
    have hinf_le : S.inf' (hS S hS_mem) μ ≤ μ x := Finset.inf'_le μ hxS
    have hμx : μ x = sortedAtoms μ j := by
      have := congr_fun hσ j
      simpa [j] using this.symm
    exact hinf_le.trans (hμx.trans_le (antitone_sortedAtoms μ hij))

/-- Descending atom rearrangement `sortedAtoms` is continuous on `Q → ℝ`. -/
theorem continuous_sortedAtoms {Q : Type*} [Fintype Q] :
    Continuous (sortedAtoms : (Q → ℝ) → Fin (Fintype.card Q) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  obtain ⟨ℱ, hℱ, hS, hrep⟩ := sortedAtoms_eq_sup'_inf' (Q := Q) i
  have heq : (fun μ : Q → ℝ ↦ sortedAtoms μ i) =
      fun μ ↦ ℱ.attach.sup' hℱ (fun S ↦ S.1.inf' (hS S.1 S.2) μ) :=
    funext hrep
  rw [heq]
  exact continuous_finset_sup' hℱ fun S _ ↦
    continuous_finset_inf' (hS S.1 S.2) fun x _ ↦ continuous_apply x

/-- The largest-atom functional `largestAtom` is continuous on `Q → ℝ`. -/
theorem continuous_largestAtom {Q : Type*} [Fintype Q] :
    Continuous (largestAtom : (Q → ℝ) → ℝ) := by
  by_cases hk : 1 ≤ Fintype.card Q
  · have heq : (largestAtom : (Q → ℝ) → ℝ) = fun μ ↦ sortedAtoms μ ⟨0, hk⟩ :=
      funext fun μ ↦ largestAtom_eq_sortedAtoms μ hk
    rw [heq]
    exact (continuous_apply ⟨0, hk⟩).comp continuous_sortedAtoms
  · have hempty : IsEmpty Q := Fintype.card_eq_zero_iff.mp (by omega)
    exact continuous_of_discreteTopology

/-- On a carrier of size at least `2`, `secondLargestAtom` is continuous on `Q → ℝ`. -/
theorem continuous_secondLargestAtom {Q : Type*} [Fintype Q]
    (hk : 2 ≤ Fintype.card Q) :
    Continuous (secondLargestAtom : (Q → ℝ) → ℝ) := by
  have heq : (secondLargestAtom : (Q → ℝ) → ℝ) = fun μ ↦ sortedAtoms μ ⟨1, hk⟩ :=
    funext fun μ ↦ secondLargestAtom_eq_sortedAtoms μ hk
  rw [heq]
  exact (continuous_apply ⟨1, hk⟩).comp continuous_sortedAtoms

/-- The smallest-atom functional `smallestAtom` is continuous on `Q → ℝ`. -/
theorem continuous_smallestAtom {Q : Type*} [Fintype Q] :
    Continuous (smallestAtom : (Q → ℝ) → ℝ) := by
  by_cases hk : 1 ≤ Fintype.card Q
  · let idx : Fin (Fintype.card Q) := ⟨Fintype.card Q - 1, Nat.sub_lt hk zero_lt_one⟩
    have heq : (smallestAtom : (Q → ℝ) → ℝ) = fun μ ↦ sortedAtoms μ idx :=
      funext fun μ ↦ smallestAtom_eq_sortedAtoms μ hk
    rw [heq]
    exact (continuous_apply idx).comp continuous_sortedAtoms
  · have hempty : IsEmpty Q := Fintype.card_eq_zero_iff.mp (by omega)
    exact continuous_of_discreteTopology

/-- The probability simplex `probSimplex Q` is closed in `Q → ℝ` for finite `Q`. -/
theorem isClosed_probSimplex (Q : Type*) [Finite Q] :
    IsClosed (probSimplex Q) := by
  let _ := Fintype.ofFinite Q
  have heq : probSimplex Q =
      (⋂ x : Q, {μ : Q → ℝ | 0 ≤ μ x}) ∩ {μ : Q → ℝ | ∑ x : Q, μ x = 1} := by
    ext μ
    simp [mem_probSimplex_iff]
  rw [heq]
  have hsum_cont : Continuous (fun μ : Q → ℝ ↦ ∑ x : Q, μ x) := by fun_prop
  exact (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
    (isClosed_eq hsum_cont continuous_const)

/-- The invariant body `body Q` is closed in `Q → ℝ` for every finite carrier `Q`. -/
theorem isClosed_body (Q : Type*) [Fintype Q] :
    IsClosed (body Q) := by
  by_cases hk : 2 ≤ Fintype.card Q
  · have heq : body Q =
        probSimplex Q ∩
          {μ : Q → ℝ | psi (Fintype.card Q) (secondLargestAtom μ) ≤ smallestAtom μ} := by
      ext μ
      exact mem_body_iff
    rw [heq]
    exact (isClosed_probSimplex Q).inter
      (isClosed_le ((continuous_psi _).comp (continuous_secondLargestAtom hk))
        continuous_smallestAtom)
  · have hsub : (body Q).Subsingleton := by
      intro μ₁ hμ₁ μ₂ hμ₂
      have hle1 : Fintype.card Q ≤ 1 := by omega
      have hsubQ : Subsingleton Q := Fintype.card_le_one_iff_subsingleton.mp hle1
      funext x
      have h1 := (mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hμ₁)).2
      have h2 := (mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hμ₂)).2
      rw [Fintype.sum_subsingleton _ x] at h1 h2
      exact h1.trans h2.symm
    exact hsub.finite.isClosed

/-- The invariant body `body Q` is Borel measurable in `Q → ℝ`. -/
theorem measurableSet_body (Q : Type*) [Fintype Q] :
    MeasurableSet (body Q) :=
  (isClosed_body Q).measurableSet

/-- The affine coordinate completion `completeLaw m` is continuous. -/
theorem continuous_completeLaw (m : ℕ) :
    Continuous (completeLaw m) := by
  refine continuous_pi (Fin.cases ?_ fun i ↦ ?_)
  · have heq : (fun x : Fin (m + 1) → ℝ ↦ completeLaw m x 0) = fun x ↦ 1 - ∑ k, x k :=
      funext (completeLaw_zero m)
    rw [heq]
    fun_prop
  · have heq : (fun x : Fin (m + 1) → ℝ ↦ completeLaw m x i.succ) = fun x ↦ x i :=
      funext fun x ↦ completeLaw_succ m x i
    rw [heq]
    exact continuous_apply i

/-- The coordinate-chart pullback `coordinateBody m` is closed in `Fin (m + 1) → ℝ`. -/
theorem isClosed_coordinateBody (m : ℕ) :
    IsClosed (coordinateBody m) := by
  rw [coordinateBody_def]
  exact (isClosed_body (Fin (m + 2))).preimage (continuous_completeLaw m)

/-- The standard `(m + 1)`-dimensional coordinate simplex is Borel measurable. -/
theorem measurableSet_coordinateSimplex (m : ℕ) :
    MeasurableSet (TauCeti.coordinateSimplex (Fin (m + 1))) :=
  (TauCeti.isClosed_coordinateSimplex (Fin (m + 1))).measurableSet

/-- The coordinate-chart pullback `coordinateBody m` is Borel measurable. -/
theorem measurableSet_coordinateBody (m : ℕ) :
    MeasurableSet (coordinateBody m) :=
  (isClosed_coordinateBody m).measurableSet

/-- Real Lebesgue volume of the `(m + 1)`-dimensional coordinate simplex equals
`((m + 1)!)⁻¹`. -/
theorem volume_real_coordinateSimplex (m : ℕ) :
    volume.real (TauCeti.coordinateSimplex (Fin (m + 1))) =
      (Nat.factorial (m + 1) : ℝ)⁻¹ := by
  have heq : TauCeti.coordinateSimplex (Fin (m + 1)) =
      {v : Fin (m + 1) → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1} := by
    ext v
    exact TauCeti.mem_coordinateSimplex (Fin (m + 1)) v
  rw [heq]
  exact MvPolynomial.volume_real_stdSimplex_eq_inv_factorial (m + 1)

/-- The standard `(m + 1)`-dimensional coordinate simplex has strictly positive real Lebesgue
volume. -/
theorem volume_real_coordinateSimplex_pos (m : ℕ) :
    0 < volume.real (TauCeti.coordinateSimplex (Fin (m + 1))) := by
  rw [volume_real_coordinateSimplex]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))

/-- The normalized volume fraction equals `(m + 1)!` times the coordinate-chart volume of
`coordinateBody m`. -/
theorem volumeFraction_eq_mul_factorial (m : ℕ) :
    volumeFraction m =
      (Nat.factorial (m + 1) : ℝ) * volume.real (coordinateBody m) := by
  rw [volumeFraction_def, volume_real_coordinateSimplex, div_inv_eq_mul, mul_comm]

/-! ## Quantitative normalized-volume lower bound and strict positivity -/

private lemma completeLaw_affine_comb (m : ℕ) {a b : ℝ} (hab : a + b = 1)
    (x y : Fin (m + 1) → ℝ) :
    completeLaw m (a • x + b • y) = a • completeLaw m x + b • completeLaw m y := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [completeLaw_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination -hab
  · simp [completeLaw_succ]

private lemma completeLaw_uniformChart (m : ℕ) :
    completeLaw m (fun _ : Fin (m + 1) ↦ (((m + 2 : ℕ) : ℝ))⁻¹) =
      uniformLaw (Fin (m + 2)) := by
  have hk_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [completeLaw_zero, uniformLaw_apply, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_ne]
    push_cast
    ring
  · rw [completeLaw_succ, uniformLaw_apply, Fintype.card_fin]

private lemma fractionRadius_le_one (m : ℕ) :
    fractionRadius (m + 2) ≤ 1 := by
  have hk : 2 ≤ m + 2 := by omega
  rw [fractionRadius_eq_half_uniformSlack hk, uniformSlack_def]
  have hu_mem : 1 / ((m + 2 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
    exact_mod_cast (show 1 ≤ m + 2 by omega)
  have hpsi : 0 ≤ psi (m + 2) (1 / ((m + 2 : ℕ) : ℝ)) := psi_nonneg hk hu_mem
  have hu_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 := hu_mem.2
  linarith

/-- Quantitative normalized-volume lower bound: for every `m : ℕ`, the relative volume fraction
of `body (Fin (m + 2))` inside the probability simplex is at least
`fractionRadius (m + 2) ^ (m + 1)`. -/
theorem volumeFraction_lower_bound (m : ℕ) :
    fractionRadius (m + 2) ^ (m + 1) ≤ volumeFraction m := by
  have hk : 2 ≤ m + 2 := by omega
  set r := fractionRadius (m + 2)
  have hr_pos : 0 < r := fractionRadius_pos hk
  have hr_le : r ≤ 1 := fractionRadius_le_one m
  let u₀ : Fin (m + 1) → ℝ := fun _ ↦ (((m + 2 : ℕ) : ℝ))⁻¹
  let H : Set (Fin (m + 1) → ℝ) :=
    ((1 - r) • u₀) +ᵥ (r • TauCeti.coordinateSimplex (Fin (m + 1)))
  have hsub : H ⊆ coordinateBody m := by
    rintro x ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    dsimp only
    rw [vadd_eq_add, mem_coordinateBody_iff]
    have hcomb : completeLaw m ((1 - r) • u₀ + r • q) =
        (1 - r) • uniformLaw (Fin (m + 2)) + r • completeLaw m q := by
      rw [completeLaw_affine_comb m (by ring), completeLaw_uniformChart]
    rw [hcomb]
    have hq_prob : completeLaw m q ∈ probSimplex (Fin (m + 2)) :=
      (completeLaw_mem_probSimplex_iff m q).mpr hq
    have hu_prob : uniformLaw (Fin (m + 2)) ∈ probSimplex (Fin (m + 2)) :=
      uniformLaw_mem_probSimplex
    have hx_prob :
        (1 - r) • uniformLaw (Fin (m + 2)) + r • completeLaw m q ∈
          probSimplex (Fin (m + 2)) :=
      convex_probSimplex (Fin (m + 2)) hu_prob hq_prob (sub_nonneg.mpr hr_le) hr_pos.le (by ring)
    refine mem_body_of_norm_sub_uniformLaw_lt_fractionRadius
      (by simp [Fintype.card_fin]) hx_prob ?_
    rw [Fintype.card_fin]
    have hdiff :
        (1 - r) • uniformLaw (Fin (m + 2)) + r • completeLaw m q - uniformLaw (Fin (m + 2)) =
          r • (completeLaw m q - uniformLaw (Fin (m + 2))) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    refine (pi_norm_lt_iff hr_pos).mpr fun j ↦ ?_
    rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos,
      uniformLaw_apply, Fintype.card_fin]
    have hqj := mem_Icc_of_mem_probSimplex hq_prob j
    have huk_pos : (0 : ℝ) < (((m + 2 : ℕ) : ℝ))⁻¹ := by positivity
    have huk_lt : (((m + 2 : ℕ) : ℝ))⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      exact_mod_cast (show 1 < m + 2 by omega)
    have habs : |completeLaw m q j - (((m + 2 : ℕ) : ℝ))⁻¹| < 1 :=
      abs_lt.mpr ⟨by linarith [hqj.1], by linarith [hqj.2]⟩
    nlinarith
  have hfin_body : volume (coordinateBody m) ≠ ⊤ :=
    ((measure_mono (coordinateBody_subset_coordinateSimplex m)).trans_lt
      (TauCeti.isCompact_coordinateSimplex (Fin (m + 1))).measure_lt_top).ne
  have hvol_H :
      volume H = ENNReal.ofReal (r ^ (m + 1)) *
        volume (TauCeti.coordinateSimplex (Fin (m + 1))) := by
    dsimp [H]
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume hr_pos.le, Module.finrank_fin_fun]
  have hreal_H :
      volume.real H = r ^ (m + 1) * volume.real (TauCeti.coordinateSimplex (Fin (m + 1))) := by
    rw [measureReal_def, hvol_H, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _), ← measureReal_def]
  have hle_real : volume.real H ≤ volume.real (coordinateBody m) :=
    measureReal_mono hsub hfin_body
  rw [volumeFraction_def, le_div_iff₀ (volume_real_coordinateSimplex_pos m), ← hreal_H]
  exact hle_real

/-- Specialization of the quantitative normalized-volume lower bound to orders `k = m + 2 ≥ 4`
(`2 ≤ m`). -/
theorem volumeFraction_lower_bound_of_two_le :
    ∀ m : ℕ, 2 ≤ m → fractionRadius (m + 2) ^ (m + 1) ≤ volumeFraction m :=
  fun m _ ↦ volumeFraction_lower_bound m

/-- The normalized volume fraction `volumeFraction m` is strictly positive for every `m : ℕ`. -/
theorem volumeFraction_pos (m : ℕ) :
    0 < volumeFraction m :=
  (pow_pos (fractionRadius_pos (by omega)) (m + 1)).trans_le (volumeFraction_lower_bound m)

/-- Specialization of strict positivity of `volumeFraction m` to orders `k = m + 2 ≥ 4`
(`2 ≤ m`). -/
theorem volumeFraction_pos_of_two_le :
    ∀ m : ℕ, 2 ≤ m → 0 < volumeFraction m :=
  fun m _ ↦ volumeFraction_pos m

/-! ## Clipped-cube inclusion-exclusion volume identity -/

private lemma volume_clippedCube_zero_width {N : ℕ} (hN : 1 ≤ N) (L : ℝ) :
    volume.real {x : Fin N → ℝ | (∀ i, x i ∈ Set.Icc 0 0) ∧ ∑ i, x i ≤ L} = 0 := by
  have hsub : {x : Fin N → ℝ | (∀ i, x i ∈ Set.Icc 0 0) ∧ ∑ i, x i ≤ L} ⊆
      Set.univ.pi (fun _ : Fin N ↦ ({(0 : ℝ)} : Set ℝ)) := by
    intro x hx i _
    exact Set.mem_singleton_iff.mpr (le_antisymm (hx.1 i).2 (hx.1 i).1)
  have hnull : volume (Set.univ.pi (fun _ : Fin N ↦ ({(0 : ℝ)} : Set ℝ))) = 0 := by
    rw [volume_pi, Measure.pi_pi]
    simp [zero_pow (by omega : N ≠ 0)]
  have hvol : volume {x : Fin N → ℝ | (∀ i, x i ∈ Set.Icc 0 0) ∧ ∑ i, x i ≤ L} = 0 :=
    measure_mono_null hsub hnull
  rw [measureReal_def, hvol, ENNReal.toReal_zero]

private lemma volume_real_unitClippedCube (N : ℕ) (t : ℝ) :
    volume.real {y : Fin N → ℝ | (∀ i, y i ∈ Set.Icc 0 1) ∧ ∑ i, y i ≤ t} =
      ProbabilityTheory.cdf (TauCeti.Probability.irwinHallMeasure N) t := by
  let A : Set (Fin N → ℝ) := (fun y : Fin N → ℝ ↦ ∑ i, y i) ⁻¹' Set.Iic t
  have hA_meas : MeasurableSet A :=
    measurableSet_Iic.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hset : {y : Fin N → ℝ | (∀ i, y i ∈ Set.Icc 0 1) ∧ ∑ i, y i ≤ t} =
      A ∩ Set.Icc (0 : Fin N → ℝ) 1 := by
    ext y
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
      Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun ⟨hI, hS⟩ ↦ ⟨hS, fun i ↦ (hI i).1, fun i ↦ (hI i).2⟩,
      fun ⟨hS, h0, h1⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩, hS⟩⟩
  have hae : (Set.univ.pi fun _ : Fin N ↦ Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.Icc (0 : Fin N → ℝ) 1 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  have hvol_eq : volume (A ∩ Set.Icc (0 : Fin N → ℝ) 1) =
      volume (A ∩ Set.univ.pi fun _ : Fin N ↦ Set.Ioc (0 : ℝ) 1) := by
    refine measure_congr ?_
    filter_upwards [hae] with x hx
    simp only [Set.mem_inter_iff]
    rw [hx]
  have hunif : TauCeti.Probability.uniformMeasure 0 1 =
      (volume : Measure ℝ).restrict (Set.Ioc 0 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    simp
  have hpi : (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1) A =
      volume (A ∩ Set.univ.pi fun _ : Fin N ↦ Set.Ioc (0 : ℝ) 1) := by
    rw [hunif, ← Measure.restrict_pi_pi, ← volume_pi, Measure.restrict_apply hA_meas]
  have hreal :
      volume.real {y : Fin N → ℝ | (∀ i, y i ∈ Set.Icc 0 1) ∧ ∑ i, y i ≤ t} =
        (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).real A := by
    rw [hset, measureReal_def, measureReal_def, hvol_eq, hpi]
  have hsum_meas : Measurable (fun y : Fin N → ℝ ↦ ∑ i, y i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hcdf := Measure.cdf_map
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1)
    (fun y : Fin N → ℝ ↦ ∑ i, y i) hsum_meas.aemeasurable t
  rw [TauCeti.Probability.map_sum_pi_uniformMeasure_zero_one, Fintype.card_fin] at hcdf
  exact hreal.trans hcdf.symm

/-- Inclusion-exclusion volume formula for the clipped hypercube
`{x : Fin N → ℝ | (∀ i, x i ∈ [0, w]) ∧ ∑ i, x i ≤ L}` for `1 ≤ N` and `0 ≤ w`. -/
theorem volume_real_clippedCube {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) (L : ℝ) :
    volume.real {x : Fin N → ℝ | (∀ i, x i ∈ Set.Icc 0 w) ∧ ∑ i, x i ≤ L} =
      (1 / (Nat.factorial N : ℝ)) *
        ∑ j ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ j * (Nat.choose N j : ℝ) * positivePart (L - (j : ℝ) * w) ^ N := by
  rcases eq_or_lt_of_le hw with rfl | hw_pos
  · rw [volume_clippedCube_zero_width hN L]
    have hsum_zero :
        (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (Nat.choose N j : ℝ)) = 0 := by
      have hint := Int.alternating_sum_range_choose_of_ne (show N ≠ 0 by omega)
      exact_mod_cast hint
    have hfactor :
        (∑ j ∈ Finset.range (N + 1),
            (-1 : ℝ) ^ j * (Nat.choose N j : ℝ) * positivePart (L - (j : ℝ) * 0) ^ N) =
          (∑ j ∈ Finset.range (N + 1), (-1 : ℝ) ^ j * (Nat.choose N j : ℝ)) *
            positivePart L ^ N := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hfactor, hsum_zero, zero_mul, mul_zero]
  · let U : Set (Fin N → ℝ) :=
      {y : Fin N → ℝ | (∀ i, y i ∈ Set.Icc 0 1) ∧ ∑ i, y i ≤ L / w}
    have hsmul :
        {x : Fin N → ℝ | (∀ i, x i ∈ Set.Icc 0 w) ∧ ∑ i, x i ≤ L} = w • U := by
      ext x
      constructor
      · rintro ⟨hxI, hxS⟩
        refine ⟨w⁻¹ • x, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
        · refine ⟨mul_nonneg (inv_nonneg.mpr hw_pos.le) (hxI i).1, ?_⟩
          rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hw_pos, mul_one]
          exact (hxI i).2
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hxS (inv_nonneg.mpr hw_pos.le)
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      · rintro ⟨y, ⟨hyI, hyS⟩, rfl⟩
        refine ⟨fun i ↦ ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
          exact ⟨mul_nonneg hw_pos.le (hyI i).1,
            (mul_le_mul_of_nonneg_left (hyI i).2 hw_pos.le).trans_eq (mul_one w)⟩
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hyS hw_pos.le).trans_eq (mul_div_cancel₀ L hw_pos.ne')
    have hvol_smul : volume.real (w • U) = w ^ N * volume.real U := by
      rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hw_pos.le,
        Module.finrank_fin_fun, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hw_pos.le N), ← measureReal_def]
    rw [hsmul, hvol_smul, volume_real_unitClippedCube N (L / w),
      TauCeti.Probability.cdf_irwinHallMeasure_eq (by omega : 0 < N) (L / w)]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        w ^ N * ((-1 : ℝ) ^ j * (N.choose j : ℝ) * max (L / w - (j : ℝ)) 0 ^ N) =
          (-1 : ℝ) ^ j * (N.choose j : ℝ) * positivePart (L - (j : ℝ) * w) ^ N := by
      intro j _
      have hmax : max (L / w - (j : ℝ)) 0 * w = positivePart (L - (j : ℝ) * w) := by
        rw [positivePart_apply, max_mul_of_nonneg _ _ hw_pos.le, zero_mul, sub_mul,
          div_mul_cancel₀ L hw_pos.ne']
      calc
        w ^ N * ((-1 : ℝ) ^ j * (N.choose j : ℝ) * max (L / w - (j : ℝ)) 0 ^ N) =
            (-1 : ℝ) ^ j * (N.choose j : ℝ) * (max (L / w - (j : ℝ)) 0 * w) ^ N := by
          rw [mul_pow]
          ring
        _ = (-1 : ℝ) ^ j * (N.choose j : ℝ) * positivePart (L - (j : ℝ) * w) ^ N := by
          rw [hmax]
    rw [mul_div_assoc', div_eq_inv_mul, Finset.mul_sum, one_div]
    congr 1
    exact Finset.sum_congr rfl hterm

/-! ## Coordinate-chart permutations, measure preservation, and chart invariance -/

/-- Affine coordinate-chart transformation induced by a permutation `σ` of `Fin (m + 2)`,
satisfying `completeLaw m (chartPerm m σ x) = completeLaw m x ∘ σ`. -/
def chartPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (x : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  fun r ↦ completeLaw m x (σ r.succ)

theorem chartPerm_def (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    chartPerm m σ = fun (x : Fin (m + 1) → ℝ) (r : Fin (m + 1)) ↦
      completeLaw m x (σ r.succ) := by rfl

@[simp, grind =]
theorem chartPerm_apply (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) (r : Fin (m + 1)) :
    chartPerm m σ x r = completeLaw m x (σ r.succ) := by rfl

/-- Completing `chartPerm m σ x` permutes the atoms of `completeLaw m x` by `σ`. -/
theorem completeLaw_chartPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) :
    completeLaw m (chartPerm m σ x) = completeLaw m x ∘ σ := by
  funext j
  refine Fin.cases ?_ (fun r ↦ ?_) j
  · rw [completeLaw_zero, Function.comp_apply]
    have hsum : completeLaw m x (σ 0) + ∑ r : Fin (m + 1), completeLaw m x (σ r.succ) = 1 := by
      have h1 := (Fin.sum_univ_succ (fun k : Fin (m + 2) ↦ completeLaw m x (σ k))).symm
      have h2 := Equiv.sum_comp σ (completeLaw m x)
      have h3 := sum_completeLaw m x
      linarith
    simp only [chartPerm_apply]
    linarith
  · rw [completeLaw_succ, chartPerm_apply, Function.comp_apply]

private lemma completeLaw_injective (m : ℕ) :
    Function.Injective (completeLaw m) := by
  intro x y hxy
  funext r
  have := congr_fun hxy r.succ
  simpa [completeLaw_succ] using this

private lemma chartPerm_one (m : ℕ) (x : Fin (m + 1) → ℝ) :
    chartPerm m 1 x = x := by
  apply completeLaw_injective m
  rw [completeLaw_chartPerm]
  rfl

private lemma chartPerm_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) :
    chartPerm m (σ * τ) x = chartPerm m τ (chartPerm m σ x) := by
  apply completeLaw_injective m
  rw [completeLaw_chartPerm, completeLaw_chartPerm, completeLaw_chartPerm]
  rfl

private def chartLinear (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun x := chartPerm m σ x - chartPerm m σ 0
  map_add' x y := by
    funext r
    simp only [Pi.sub_apply, Pi.add_apply, chartPerm_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) (σ r.succ)
    · simp only [completeLaw_zero, Pi.add_apply, Pi.zero_apply, Finset.sum_add_distrib,
        Finset.sum_const_zero]
      ring
    · simp only [completeLaw_succ, Pi.add_apply, Pi.zero_apply]
      ring
  map_smul' c x := by
    funext r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, chartPerm_apply]
    refine Fin.cases ?_ (fun i ↦ ?_) (σ r.succ)
    · simp only [completeLaw_zero, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        ← Finset.mul_sum, Finset.sum_const_zero]
      ring
    · simp only [completeLaw_succ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring

private lemma chartPerm_eq_add_chartLinear (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) :
    chartPerm m σ x = chartPerm m σ 0 + chartLinear m σ x := by
  change chartPerm m σ x = chartPerm m σ 0 + (chartPerm m σ x - chartPerm m σ 0)
  abel

private lemma chartLinear_one (m : ℕ) :
    chartLinear m 1 = 1 := by
  refine LinearMap.ext fun x ↦ ?_
  change chartPerm m 1 x - chartPerm m 1 0 = x
  rw [chartPerm_one, chartPerm_one, sub_zero]

private lemma chartLinear_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 2))) :
    chartLinear m (σ * τ) = chartLinear m τ * chartLinear m σ := by
  refine LinearMap.ext fun x ↦ ?_
  change chartPerm m (σ * τ) x - chartPerm m (σ * τ) 0 = chartLinear m τ (chartLinear m σ x)
  rw [chartPerm_mul, chartPerm_mul, chartPerm_eq_add_chartLinear m τ (chartPerm m σ x),
    chartPerm_eq_add_chartLinear m τ (chartPerm m σ 0),
    chartPerm_eq_add_chartLinear m σ x, map_add]
  abel

private lemma chartLinear_pow (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) (n : ℕ) :
    chartLinear m σ ^ n = chartLinear m (σ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, chartLinear_one]
  | succ n ih =>
    rw [pow_succ, pow_succ', chartLinear_mul, ih]

private lemma abs_det_chartLinear_eq_one (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    |LinearMap.det (chartLinear m σ)| = 1 := by
  let K := Fintype.card (Equiv.Perm (Fin (m + 2)))
  have hK : K ≠ 0 := Fintype.card_ne_zero
  have hpow_id : chartLinear m σ ^ K = 1 := by
    rw [chartLinear_pow, pow_card_eq_one, chartLinear_one]
  have hdet_pow : LinearMap.det (chartLinear m σ) ^ K = 1 := by
    rw [← map_pow, hpow_id, map_one]
  have habs_pow : |LinearMap.det (chartLinear m σ)| ^ K = 1 := by
    rw [← abs_pow, hdet_pow, abs_one]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hK).mp habs_pow

/-- Every permutation `σ : Equiv.Perm (Fin (m + 2))` induces a Lebesgue volume-preserving affine
transformation `chartPerm m σ` on `Fin (m + 1) → ℝ`. -/
theorem measurePreserving_chartPerm (m : ℕ) (σ : Equiv.Perm (Fin (m + 2))) :
    MeasurePreserving (chartPerm m σ) volume volume := by
  have hcont : Continuous (chartPerm m σ) :=
    continuous_pi fun r ↦ (continuous_apply (σ r.succ)).comp (continuous_completeLaw m)
  refine ⟨hcont.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hcont.measurable hs]
  have hpre : chartPerm m σ ⁻¹' s =
      chartLinear m σ ⁻¹' ((-chartPerm m σ 0) +ᵥ s) := by
    ext x
    constructor
    · intro hx
      refine ⟨chartPerm m σ x, hx, ?_⟩
      funext r
      change -chartPerm m σ 0 r + chartPerm m σ x r = chartPerm m σ x r - chartPerm m σ 0 r
      ring
    · rintro ⟨y, hy, heq⟩
      have hxy : chartPerm m σ x = y := by
        funext r
        have hr := congr_fun heq r
        change -chartPerm m σ 0 r + y r = chartPerm m σ x r - chartPerm m σ 0 r at hr
        linarith
      change chartPerm m σ x ∈ s
      rwa [hxy]
  have habs := abs_det_chartLinear_eq_one m σ
  have hdet_ne : LinearMap.det (chartLinear m σ) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    norm_num at habs
  rw [hpre, Measure.addHaar_preimage_linearMap volume hdet_ne, abs_inv, habs, inv_one,
    ENNReal.ofReal_one, one_mul, measure_vadd]

/-- Coordinate-chart permutations preserve `TauCeti.coordinateSimplex (Fin (m + 1))`. -/
theorem chartPerm_mem_coordinateSimplex_iff (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) :
    chartPerm m σ x ∈ TauCeti.coordinateSimplex (Fin (m + 1)) ↔
      x ∈ TauCeti.coordinateSimplex (Fin (m + 1)) := by
  rw [← completeLaw_mem_probSimplex_iff, ← completeLaw_mem_probSimplex_iff,
    completeLaw_chartPerm]
  simp only [mem_probSimplex_iff, Function.comp_apply]
  have hsum := Equiv.sum_comp σ (completeLaw m x)
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, hsum.symm.trans h.2⟩,
    fun h ↦ ⟨fun j ↦ h.1 (σ j), hsum.trans h.2⟩⟩
  simpa using h.1 (σ.symm j)

/-- Coordinate-chart permutations preserve `coordinateBody m`. -/
theorem chartPerm_mem_coordinateBody_iff (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (x : Fin (m + 1) → ℝ) :
    chartPerm m σ x ∈ coordinateBody m ↔ x ∈ coordinateBody m := by
  rw [mem_coordinateBody_iff, mem_coordinateBody_iff, completeLaw_chartPerm,
    comp_equiv_mem_body_iff]

/-- Chart independence of relative volume: omitting any vertex `v : Fin (m + 2)` via
`v.insertNth (1 - ∑ i, x i) x` yields the exact same relative volume ratio `volumeFraction m`. -/
theorem volumeFraction_insertNth_chart (m : ℕ) (v : Fin (m + 2)) :
    volume.real
        ((fun x : Fin (m + 1) → ℝ ↦ v.insertNth (1 - ∑ i, x i) x) ⁻¹' body (Fin (m + 2))) /
      volume.real ((fun x : Fin (m + 1) → ℝ ↦ v.insertNth (1 - ∑ i, x i) x) ⁻¹'
        probSimplex (Fin (m + 2))) =
      volumeFraction m := by
  let e : Equiv.Perm (Fin (m + 2)) :=
    (finSuccEquiv' v).trans (finSuccEquiv (m + 1)).symm
  have hchart : ∀ x : Fin (m + 1) → ℝ,
      v.insertNth (1 - ∑ i, x i) x = completeLaw m x ∘ e := by
    intro x
    funext j
    refine v.succAboveCases ?_ (fun i ↦ ?_) j
    · simp [e, completeLaw_zero]
    · simp [e, completeLaw_succ]
  have hbody :
      (fun x : Fin (m + 1) → ℝ ↦ v.insertNth (1 - ∑ i, x i) x) ⁻¹' body (Fin (m + 2)) =
        coordinateBody m := by
    ext x
    rw [Set.mem_preimage, hchart x, comp_equiv_mem_body_iff, mem_coordinateBody_iff]
  have hprob :
      (fun x : Fin (m + 1) → ℝ ↦ v.insertNth (1 - ∑ i, x i) x) ⁻¹' probSimplex (Fin (m + 2)) =
        TauCeti.coordinateSimplex (Fin (m + 1)) := by
    ext x
    rw [Set.mem_preimage, hchart x, ← completeLaw_mem_probSimplex_iff]
    simp only [mem_probSimplex_iff, Function.comp_apply]
    have hsum := Equiv.sum_comp e (completeLaw m x)
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, hsum.symm.trans h.2⟩,
      fun h ↦ ⟨fun j ↦ h.1 (e j), hsum.trans h.2⟩⟩
    simpa using h.1 (e.symm j)
  rw [hbody, hprob, volumeFraction_def]

/-! ## Chamber decomposition and exact one-dimensional volume integral -/

private def completeLawCoordAffine (m : ℕ) (j : Fin (m + 2)) :
    (Fin (m + 1) → ℝ) →ᵃ[ℝ] ℝ :=
  Fin.cases
    (AffineMap.const ℝ (Fin (m + 1) → ℝ) (1 : ℝ) -
      (∑ i : Fin (m + 1), LinearMap.proj i).toAffineMap)
    (fun i ↦ (LinearMap.proj i).toAffineMap) j

private lemma completeLawCoordAffine_apply (m : ℕ) (j : Fin (m + 2))
    (x : Fin (m + 1) → ℝ) :
    completeLawCoordAffine m j x = completeLaw m x j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [completeLawCoordAffine, completeLaw_zero, sub_eq_add_neg]
  · simp [completeLawCoordAffine, completeLaw_succ]

private lemma volume_tieHyperplane_eq_zero (m : ℕ) {i j : Fin (m + 2)} (hij : i ≠ j) :
    volume {x : Fin (m + 1) → ℝ | completeLaw m x i = completeLaw m x j} = 0 := by
  let g : (Fin (m + 1) → ℝ) →ᵃ[ℝ] ℝ :=
    completeLawCoordAffine m i - completeLawCoordAffine m j
  let S : AffineSubspace ℝ (Fin (m + 1) → ℝ) := (affineSpan ℝ {(0 : ℝ)}).comap g
  have hcoe : (S : Set (Fin (m + 1) → ℝ)) =
      {x : Fin (m + 1) → ℝ | completeLaw m x i = completeLaw m x j} := by
    ext x
    simp [S, g, AffineSubspace.coe_comap, AffineSubspace.affineSpan_singleton,
      completeLawCoordAffine_apply, sub_eq_zero]
  have hwitness : ∃ x₀ : Fin (m + 1) → ℝ, completeLaw m x₀ i ≠ completeLaw m x₀ j := by
    revert hij
    refine Fin.cases ?_ (fun r ↦ ?_) i <;> refine Fin.cases ?_ (fun s ↦ ?_) j <;> intro hij
    · exact (hij rfl).elim
    · exact ⟨0, by simp [completeLaw_zero, completeLaw_succ]⟩
    · exact ⟨0, by simp [completeLaw_zero, completeLaw_succ]⟩
    · have hrs : r ≠ s := fun h ↦ hij (congr_arg Fin.succ h)
      exact ⟨Pi.single r 1, by simp [completeLaw_succ, Pi.single_eq_of_ne hrs.symm]⟩
  have hne_top : S ≠ ⊤ := by
    rcases hwitness with ⟨x₀, hx₀⟩
    intro htop
    have hmem : x₀ ∈ (S : Set (Fin (m + 1) → ℝ)) := by simp [htop]
    rw [hcoe] at hmem
    exact hx₀ hmem
  rw [← hcoe]
  exact Measure.addHaar_affineSubspace volume S hne_top

private def tieSet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  ⋃ (i : Fin (m + 2)) (j : Fin (m + 2)) (_ : i ≠ j),
    {x : Fin (m + 1) → ℝ | completeLaw m x i = completeLaw m x j}

private lemma measurableSet_tieSet (m : ℕ) :
    MeasurableSet (tieSet m) := by
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  exact (isClosed_eq ((continuous_apply i).comp (continuous_completeLaw m))
    ((continuous_apply j).comp (continuous_completeLaw m))).measurableSet

private lemma volume_tieSet_eq_zero (m : ℕ) :
    volume (tieSet m) = 0 := by
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ volume_tieHyperplane_eq_zero m hij

private lemma mem_tieSet_iff (m : ℕ) (x : Fin (m + 1) → ℝ) :
    x ∈ tieSet m ↔
      ∃ i j : Fin (m + 2), i ≠ j ∧ completeLaw m x i = completeLaw m x j := by
  simp [tieSet]

private noncomputable def strictChamber (m : ℕ) (i₁ i₂ : Fin (m + 2)) :
    Set (Fin (m + 1) → ℝ) :=
  {x ∈ coordinateBody m \ tieSet m |
    completeLaw m x i₂ < completeLaw m x i₁ ∧
      ∀ j : Fin (m + 2), j ≠ i₁ → j ≠ i₂ → completeLaw m x j < completeLaw m x i₂}

private lemma measurableSet_strictChamber (m : ℕ) (i₁ i₂ : Fin (m + 2)) :
    MeasurableSet (strictChamber m i₁ i₂) := by
  have h1 : MeasurableSet (coordinateBody m \ tieSet m) :=
    (measurableSet_coordinateBody m).diff (measurableSet_tieSet m)
  have h2 : MeasurableSet {x : Fin (m + 1) → ℝ | completeLaw m x i₂ < completeLaw m x i₁} :=
    (isOpen_lt ((continuous_apply i₂).comp (continuous_completeLaw m))
      ((continuous_apply i₁).comp (continuous_completeLaw m))).measurableSet
  have h3 : MeasurableSet {x : Fin (m + 1) → ℝ |
      ∀ j : Fin (m + 2), j ≠ i₁ → j ≠ i₂ → completeLaw m x j < completeLaw m x i₂} := by
    have heq : {x : Fin (m + 1) → ℝ |
        ∀ j : Fin (m + 2), j ≠ i₁ → j ≠ i₂ → completeLaw m x j < completeLaw m x i₂} =
        ⋂ (j : Fin (m + 2)) (_ : j ≠ i₁) (_ : j ≠ i₂),
          {x : Fin (m + 1) → ℝ | completeLaw m x j < completeLaw m x i₂} := by
      ext x
      simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦
        (isOpen_lt ((continuous_apply j).comp (continuous_completeLaw m))
          ((continuous_apply i₂).comp (continuous_completeLaw m))).measurableSet
  exact h1.inter (h2.inter h3)

private lemma pairwise_disjoint_strictChamber (m : ℕ) :
    Pairwise (fun p q : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2} ↦
      Disjoint (strictChamber m p.1.1 p.1.2) (strictChamber m q.1.1 q.1.2)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases hxp with ⟨_, hp12, hprest⟩
  rcases hxq with ⟨_, hq12, hqrest⟩
  have hmax_p : ∀ j : Fin (m + 2), j ≠ p.1.1 →
      completeLaw m x j < completeLaw m x p.1.1 := by
    intro j hj
    by_cases hj2 : j = p.1.2
    · exact hj2 ▸ hp12
    · exact (hprest j hj hj2).trans hp12
  have hmax_q : ∀ j : Fin (m + 2), j ≠ q.1.1 →
      completeLaw m x j < completeLaw m x q.1.1 := by
    intro j hj
    by_cases hj2 : j = q.1.2
    · exact hj2 ▸ hq12
    · exact (hqrest j hj hj2).trans hq12
  have h1 : p.1.1 = q.1.1 := by
    by_contra hne
    exact lt_asymm (hmax_p q.1.1 (Ne.symm hne)) (hmax_q p.1.1 hne)
  have h2 : p.1.2 = q.1.2 := by
    by_contra hne
    have hqp1 : q.1.2 ≠ p.1.1 := by rw [h1]; exact q.2.symm
    have hpq1 : p.1.2 ≠ q.1.1 := by rw [← h1]; exact p.2.symm
    exact lt_asymm (hprest q.1.2 hqp1 (Ne.symm hne)) (hqrest p.1.2 hpq1 hne)
  exact hpq (Subtype.ext (Prod.ext h1 h2))

private lemma iUnion_strictChamber_eq_diff (m : ℕ) :
    (⋃ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2},
        strictChamber m p.1.1 p.1.2) =
      coordinateBody m \ tieSet m := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨p, hx⟩ ↦ hx.1, fun hx ↦ ?_⟩
  set μ := completeLaw m x
  have hnotie : ∀ i j : Fin (m + 2), i ≠ j → μ i ≠ μ j := by
    intro i j hij heq
    exact hx.2 ((mem_tieSet_iff m x).mpr ⟨i, j, hij, heq⟩)
  obtain ⟨σ, hσ⟩ := exists_equiv_sortedAtoms μ
  let c : Fin (Fintype.card (Fin (m + 2))) ≃ Fin (m + 2) := finCongr (Fintype.card_fin _)
  let a₀ : Fin (Fintype.card (Fin (m + 2))) := c.symm 0
  let a₁ : Fin (Fintype.card (Fin (m + 2))) := c.symm (0 : Fin (m + 1)).succ
  have ha_ne : a₀ ≠ a₁ := fun h ↦ Fin.succ_ne_zero 0 (c.symm.injective h).symm
  let i₁ : Fin (m + 2) := σ a₀
  let i₂ : Fin (m + 2) := σ a₁
  have hi_ne : i₁ ≠ i₂ := fun h ↦ ha_ne (σ.injective h)
  refine ⟨⟨(i₁, i₂), hi_ne⟩, hx, ?_, ?_⟩
  · have hle : μ i₂ ≤ μ i₁ := by
      have ha_le : a₀ ≤ a₁ := by
        change (0 : ℕ) ≤ ((0 : Fin (m + 1)).succ : Fin (m + 2)).1
        omega
      simpa [hσ, i₁, i₂] using antitone_sortedAtoms μ ha_le
    exact lt_of_le_of_ne hle (hnotie i₂ i₁ hi_ne.symm)
  · intro j hj1 hj2
    let b := σ.symm j
    have hb0 : b ≠ a₀ := by
      intro h
      apply hj1
      change j = σ a₀
      rw [← h]
      exact (σ.apply_symm_apply j).symm
    have hb1 : b ≠ a₁ := by
      intro h
      apply hj2
      change j = σ a₁
      rw [← h]
      exact (σ.apply_symm_apply j).symm
    have ha1_le : a₁ ≤ b := by
      change 1 ≤ b.1
      have hv0 : b.1 ≠ 0 := fun h ↦ hb0 (Fin.ext h)
      omega
    have hle : μ j ≤ μ i₂ := by
      have := antitone_sortedAtoms μ ha1_le
      simpa [hσ, b, i₂] using this
    exact lt_of_le_of_ne hle (hnotie j i₂ hj2)

private lemma preimage_chartPerm_strictChamber (m : ℕ)
    {i₁ i₂ : Fin (m + 2)} (hi : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin (m + 2)),
      chartPerm m σ ⁻¹' strictChamber m 0 (0 : Fin (m + 1)).succ =
        strictChamber m i₁ i₂ := by
  let u₀ : Fin (m + 2) := 0
  let u₁ : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have hu : u₀ ≠ u₁ := (Fin.succ_ne_zero 0).symm
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap u₀ i₁
  have h1 : i₁ ≠ τ₁ u₁ := fun h ↦
    hu (τ₁.injective ((Equiv.swap_apply_left u₀ i₁).trans h))
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (τ₁ u₁) i₂
  let σ : Equiv.Perm (Fin (m + 2)) := τ₁.trans τ₂
  have hσ0 : σ u₀ = i₁ := by
    change τ₂ (τ₁ u₀) = i₁
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1 hi
  have hσ1 : σ u₁ = i₂ := by
    change τ₂ (τ₁ u₁) = i₂
    exact Equiv.swap_apply_left _ _
  refine ⟨σ, ?_⟩
  ext x
  have hbody := chartPerm_mem_coordinateBody_iff m σ x
  have htie : chartPerm m σ x ∈ tieSet m ↔ x ∈ tieSet m := by
    simp only [mem_tieSet_iff, completeLaw_chartPerm, Function.comp_apply]
    refine ⟨fun ⟨a, b, hab, heq⟩ ↦ ⟨σ a, σ b, fun h ↦ hab (σ.injective h), heq⟩,
      fun ⟨a, b, hab, heq⟩ ↦
        ⟨σ.symm a, σ.symm b, fun h ↦ hab (σ.symm.injective h), by simpa using heq⟩⟩
  change ((chartPerm m σ x ∈ coordinateBody m ∧ chartPerm m σ x ∉ tieSet m) ∧
      completeLaw m (chartPerm m σ x) u₁ < completeLaw m (chartPerm m σ x) u₀ ∧
      ∀ k : Fin (m + 2), k ≠ u₀ → k ≠ u₁ →
        completeLaw m (chartPerm m σ x) k < completeLaw m (chartPerm m σ x) u₁) ↔
    ((x ∈ coordinateBody m ∧ x ∉ tieSet m) ∧
      completeLaw m x i₂ < completeLaw m x i₁ ∧
      ∀ j : Fin (m + 2), j ≠ i₁ → j ≠ i₂ → completeLaw m x j < completeLaw m x i₂)
  rw [hbody, htie, completeLaw_chartPerm, Function.comp_apply, Function.comp_apply, hσ0, hσ1]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h j hj1 hj2 ↦ ?_, fun h k hk0 hk1 ↦ ?_⟩
  · have hk0 : σ.symm j ≠ u₀ := fun h0 ↦ hj1 (by rw [← hσ0, ← h0]; simp)
    have hk1 : σ.symm j ≠ u₁ := fun h1' ↦ hj2 (by rw [← hσ1, ← h1']; simp)
    simpa [Function.comp_apply, hσ1] using h (σ.symm j) hk0 hk1
  · have hlt := h (σ k)
      (fun h0 ↦ hk0 (σ.injective (h0.trans hσ0.symm)))
      (fun h1' ↦ hk1 (σ.injective (h1'.trans hσ1.symm)))
    simpa [Function.comp_apply, hσ1] using hlt

private lemma card_offDiag_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
  let D := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hcompl : S = Dᶜ := by
    ext p
    simp [S, D]
  have hDcard : D.card = n := by
    have heq : D = Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp [D, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun i j h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  change S.card = n * (n - 1)
  rw [hcompl, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, hDcard]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hle : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
    zify [hle]
    ring

private lemma volume_real_coordinateBody_eq_mul_strictChamber (m : ℕ) :
    volume.real (coordinateBody m) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        volume.real (strictChamber m 0 (0 : Fin (m + 1)).succ) := by
  have hdiff : volume (coordinateBody m) = volume (coordinateBody m \ tieSet m) :=
    (measure_sdiff_null (volume_tieSet_eq_zero m)).symm
  rw [measureReal_def, hdiff, ← iUnion_strictChamber_eq_diff m,
    measure_iUnion (pairwise_disjoint_strictChamber m)
      (fun p ↦ measurableSet_strictChamber m p.1.1 p.1.2)]
  have hchamber_eq : ∀ p : {p : Fin (m + 2) × Fin (m + 2) // p.1 ≠ p.2},
      volume (strictChamber m p.1.1 p.1.2) =
        volume (strictChamber m 0 (0 : Fin (m + 1)).succ) := by
    intro p
    obtain ⟨σ, hσ⟩ := preimage_chartPerm_strictChamber m p.2
    rw [← hσ, (measurePreserving_chartPerm m σ).measure_preimage
      (measurableSet_strictChamber m 0 (0 : Fin (m + 1)).succ).nullMeasurableSet]
  simp_rw [hchamber_eq]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_offDiag_fin (m + 2),
    show m + 2 - 1 = m + 1 by omega]
  simp only [nsmul_eq_mul, Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← measureReal_def]

private noncomputable def closedBaseChamber (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {x : Fin (m + 1) → ℝ |
    x 0 ∈ Set.Icc 0 (1 / 2) ∧
      (∀ r : Fin m, x r.succ ∈ Set.Icc (psi (m + 2) (x 0)) (x 0)) ∧
      ∑ r : Fin m, x r.succ ≤ 1 - 2 * x 0}

private lemma strictChamber_zero_one_eq_closedBaseChamber_diff (m : ℕ) :
    strictChamber m 0 (0 : Fin (m + 1)).succ = closedBaseChamber m \ tieSet m := by
  let u₀ : Fin (m + 2) := 0
  let u₁ : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have hu : u₀ ≠ u₁ := (Fin.succ_ne_zero 0).symm
  have hk2 : 2 ≤ Fintype.card (Fin (m + 2)) := by simp
  ext x
  have hμ0 : completeLaw m x u₀ = 1 - x 0 - ∑ r : Fin m, x r.succ := by
    change completeLaw m x 0 = 1 - x 0 - ∑ r : Fin m, x r.succ
    rw [completeLaw_zero, Fin.sum_univ_succ]
    ring
  have hμ1 : completeLaw m x u₁ = x 0 := completeLaw_succ m x 0
  constructor
  · rintro ⟨⟨hx_body_chart, hx_notie⟩, h01, hrest⟩
    have hx_body : completeLaw m x ∈ body (Fin (m + 2)) :=
      (mem_coordinateBody_iff m x).mp hx_body_chart
    refine ⟨⟨?_, ?_, ?_⟩, hx_notie⟩
    · have hprob := mem_probSimplex_iff.mp (mem_probSimplex_of_mem_body hx_body)
      have hx0_nn : 0 ≤ x 0 := hμ1 ▸ hprob.1 u₁
      have hsum_nn : 0 ≤ ∑ r : Fin m, x r.succ :=
        Finset.sum_nonneg fun r _ ↦ by
          simpa [completeLaw_succ] using hprob.1 r.succ.succ
      have h01' : x 0 < 1 - x 0 - ∑ r : Fin m, x r.succ := by
        have hlt : completeLaw m x u₁ < completeLaw m x u₀ := h01
        rwa [hμ0, hμ1] at hlt
      exact ⟨hx0_nn, by linarith⟩
    · have hsec : secondLargestAtom (completeLaw m x) = x 0 := by
        rw [← hμ1]
        exact secondLargestAtom_eq_of_top_two hk2 hu h01.le fun j hj0 hj1 ↦
          (hrest j hj0 hj1).le
      have hbody_ineq := (mem_body_iff.mp hx_body).2
      rw [Fintype.card_fin, hsec] at hbody_ineq
      intro r
      have hr0 : r.succ.succ ≠ u₀ := Fin.succ_ne_zero _
      have hr1 : r.succ.succ ≠ u₁ := fun h ↦ Fin.succ_ne_zero r (Fin.succ_inj.mp h)
      have hlt : x r.succ < x 0 := by
        have h := hrest r.succ.succ hr0 hr1
        rwa [completeLaw_succ, hμ1] at h
      have hge : psi (m + 2) (x 0) ≤ x r.succ :=
        hbody_ineq.trans (by
          simpa [completeLaw_succ] using smallestAtom_le (completeLaw m x) r.succ.succ)
      exact ⟨hge, hlt.le⟩
    · have hlt : completeLaw m x u₁ < completeLaw m x u₀ := h01
      rw [hμ0, hμ1] at hlt
      linarith
  · rintro ⟨⟨hx0, hx_mid, hx_sum⟩, hx_notie⟩
    have hnotie : ∀ i j : Fin (m + 2), i ≠ j → completeLaw m x i ≠ completeLaw m x j := by
      intro i j hij heq
      exact hx_notie ((mem_tieSet_iff m x).mpr ⟨i, j, hij, heq⟩)
    have hx0_Icc : x 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.1, hx0.2.trans (by norm_num)⟩
    have hpsi_nn : 0 ≤ psi (m + 2) (x 0) := psi_nonneg (by omega) hx0_Icc
    have hpsi_le : psi (m + 2) (x 0) ≤ x 0 := psi_le_self (by omega) hx0_Icc
    have h01_le : completeLaw m x u₁ ≤ completeLaw m x u₀ := by
      rw [hμ0, hμ1]
      linarith
    have h01 : completeLaw m x u₁ < completeLaw m x u₀ :=
      lt_of_le_of_ne h01_le (hnotie u₁ u₀ hu.symm)
    have hrest : ∀ j : Fin (m + 2), j ≠ u₀ → j ≠ u₁ →
        completeLaw m x j < completeLaw m x u₁ := by
      intro j
      refine Fin.cases ?_ (fun s ↦ ?_) j
      · intro hj0 _
        exact (hj0 rfl).elim
      · refine Fin.cases ?_ (fun r ↦ ?_) s
        · intro _ hj1
          exact (hj1 rfl).elim
        · intro _ hj1
          have hle : completeLaw m x r.succ.succ ≤ completeLaw m x u₁ := by
            rw [completeLaw_succ, hμ1]
            exact (hx_mid r).2
          exact lt_of_le_of_ne hle (hnotie r.succ.succ u₁ hj1)
    have hprob : completeLaw m x ∈ probSimplex (Fin (m + 2)) := by
      rw [mem_probSimplex_iff]
      refine ⟨Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun r ↦ ?_) s), sum_completeLaw m x⟩
      · exact hx0.1.trans (hμ1.symm.trans_le h01_le)
      · rw [completeLaw_succ]
        exact hx0.1
      · rw [completeLaw_succ]
        exact hpsi_nn.trans (hx_mid r).1
    have hsec : secondLargestAtom (completeLaw m x) = x 0 := by
      rw [← hμ1]
      exact secondLargestAtom_eq_of_top_two hk2 hu h01_le fun j hj0 hj1 ↦
        (hrest j hj0 hj1).le
    have hbody : x ∈ coordinateBody m := by
      rw [mem_coordinateBody_iff, mem_body_iff, Fintype.card_fin, hsec, le_smallestAtom_iff]
      refine ⟨hprob, Fin.cases ?_ (fun s ↦ Fin.cases ?_ (fun r ↦ ?_) s)⟩
      · exact hpsi_le.trans (hμ1.symm.trans_le h01_le)
      · rw [completeLaw_succ]
        exact hpsi_le
      · rw [completeLaw_succ]
        exact (hx_mid r).1
    exact ⟨⟨hbody, hx_notie⟩, h01, hrest⟩

/-- The exact-volume integrand `exactVolumeIntegrand m` is continuous on `ℝ`. -/
theorem continuous_exactVolumeIntegrand (m : ℕ) :
    Continuous (exactVolumeIntegrand m) := by
  rw [exactVolumeIntegrand_def]
  have hterm : ∀ j : ℕ, Continuous (fun t : ℝ ↦
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * positivePart (volumeSliceTerm m j t) ^ m) := by
    intro j
    have hslice : Continuous (volumeSliceTerm m j) := by
      rw [volumeSliceTerm_def]
      exact (continuous_const.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_psi (m + 2)))
    have hpos : Continuous (fun t ↦ positivePart (volumeSliceTerm m j t)) := by
      simp_rw [positivePart_apply]
      exact hslice.max continuous_const
    exact continuous_const.mul (hpos.pow m)
  fun_prop

private noncomputable def fiberSlice (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {ξ : Fin m → ℝ |
    (∀ r : Fin m, ξ r ∈ Set.Icc (psi (m + 2) t) t) ∧ ∑ r : Fin m, ξ r ≤ 1 - 2 * t}

private lemma volume_real_fiberSlice_eq {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    volume.real (fiberSlice m t) =
      (1 / (Nat.factorial m : ℝ)) * exactVolumeIntegrand m t := by
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  set w := t - psi (m + 2) t
  set L := 1 - 2 * t - (m : ℝ) * psi (m + 2) t
  have hw : 0 ≤ w := sub_nonneg.mpr (psi_le_self (by omega) ht_Icc)
  let C : Set (Fin m → ℝ) :=
    {η : Fin m → ℝ | (∀ r : Fin m, η r ∈ Set.Icc 0 w) ∧ ∑ r : Fin m, η r ≤ L}
  have hvadd : (fun _ : Fin m ↦ psi (m + 2) t) +ᵥ C = fiberSlice m t := by
    ext ξ
    constructor
    · rintro ⟨η, ⟨hηI, hηS⟩, rfl⟩
      refine ⟨fun r ↦ ?_, ?_⟩
      · simp only [vadd_eq_add, Pi.add_apply, Set.mem_Icc]
        exact ⟨by linarith [(hηI r).1], by linarith [(hηI r).2]⟩
      · simp only [vadd_eq_add, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp [L] at hηS
        linarith
    · rintro ⟨hξI, hξS⟩
      refine ⟨fun r ↦ ξ r - psi (m + 2) t, ⟨fun r ↦ ?_, ?_⟩, ?_⟩
      · exact ⟨sub_nonneg.mpr (hξI r).1, sub_le_sub_right (hξI r).2 _⟩
      · simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        dsimp [L]
        linarith
      · ext r
        simp [vadd_eq_add]
  have hvol_C : volume.real (fiberSlice m t) = volume.real C := by
    rw [← hvadd, measureReal_def, measure_vadd, ← measureReal_def]
  rw [hvol_C, volume_real_clippedCube hm hw L, exactVolumeIntegrand_eq]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hslice_eq : L - (j : ℝ) * w = volumeSliceTerm m j t := by
    rw [volumeSliceTerm_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hj_le]
    dsimp [L, w]
    ring
  rw [hslice_eq]

/-- For `1 ≤ m` and `t ∈ [0, 1 / 2]`, `exactVolumeIntegrand m t` is nonnegative. -/
theorem exactVolumeIntegrand_nonneg {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ exactVolumeIntegrand m t := by
  have hvol := volume_real_fiberSlice_eq hm ht
  have hnn : 0 ≤ volume.real (fiberSlice m t) := measureReal_nonneg
  have hfac_pos : 0 < 1 / (Nat.factorial m : ℝ) := by positivity
  rw [hvol] at hnn
  exact nonneg_of_mul_nonneg_right hnn hfac_pos

private lemma volume_fiberSlice_eq_ofReal {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    volume (fiberSlice m t) =
      ENNReal.ofReal ((1 / (Nat.factorial m : ℝ)) * exactVolumeIntegrand m t) := by
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hpsi_nn : 0 ≤ psi (m + 2) t := psi_nonneg (by omega) ht_Icc
  have hsub : fiberSlice m t ⊆ Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
    intro ξ hξ r _
    exact ⟨hpsi_nn.trans (hξ.1 r).1, (hξ.1 r).2.trans ht_Icc.2⟩
  have hfin : volume (fiberSlice m t) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top).ne
  rw [← volume_real_fiberSlice_eq hm ht, measureReal_def, ENNReal.ofReal_toReal hfin]

private lemma volume_real_closedBaseChamber_eq {m : ℕ} (hm : 1 ≤ m) :
    volume.real (closedBaseChamber m) =
      (1 / (Nat.factorial m : ℝ)) *
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), exactVolumeIntegrand m t := by
  let P : Set (ℝ × (Fin m → ℝ)) :=
    {q : ℝ × (Fin m → ℝ) | q.1 ∈ Set.Icc 0 (1 / 2) ∧ q.2 ∈ fiberSlice m q.1}
  have hP_closed : IsClosed P := by
    have heq : P =
        {q : ℝ × (Fin m → ℝ) | 0 ≤ q.1} ∩
        {q : ℝ × (Fin m → ℝ) | q.1 ≤ 1 / 2} ∩
        (⋂ r : Fin m, {q : ℝ × (Fin m → ℝ) | psi (m + 2) q.1 ≤ q.2 r}) ∩
        (⋂ r : Fin m, {q : ℝ × (Fin m → ℝ) | q.2 r ≤ q.1}) ∩
        {q : ℝ × (Fin m → ℝ) | ∑ r : Fin m, q.2 r ≤ 1 - 2 * q.1} := by
      ext q
      simp only [P, fiberSlice, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_Icc, forall_and]
      tauto
    rw [heq]
    have hsum_cont : Continuous (fun q : ℝ × (Fin m → ℝ) ↦ ∑ r : Fin m, q.2 r) := by
      fun_prop
    refine ((((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_iInter fun r ↦ isClosed_le
        ((continuous_psi (m + 2)).comp continuous_fst)
        ((continuous_apply r).comp continuous_snd))).inter
      (isClosed_iInter fun r ↦ isClosed_le
        ((continuous_apply r).comp continuous_snd) continuous_fst)).inter
      (isClosed_le hsum_cont
        (continuous_const.sub (continuous_const.mul continuous_fst)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' P = closedBaseChamber m := by
    ext x
    simp [P, e, closedBaseChamber, fiberSlice, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.tail_def]
  have hvol_eq : volume (closedBaseChamber m) = volume P := by
    rw [← hpre, (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).measure_preimage
      hP_closed.measurableSet.nullMeasurableSet]
  let g : ℝ → ℝ := fun t ↦ (1 / (Nat.factorial m : ℝ)) * exactVolumeIntegrand m t
  have hg_cont : Continuous g := continuous_const.mul (continuous_exactVolumeIntegrand m)
  have hslice_vol : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' P) =
        (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun s ↦ ENNReal.ofReal (g s)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)
    · have hpre_t : Prod.mk t ⁻¹' P = fiberSlice m t := by
        ext ξ
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
      rw [hpre_t, Set.indicator_of_mem ht, volume_fiberSlice_eq_ofReal hm ht]
    · have hpre_t : Prod.mk t ⁻¹' P = ∅ := by
        ext ξ
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1
      rw [hpre_t, Set.indicator_of_notMem ht, measure_empty]
  have hvol_P : volume P = ENNReal.ofReal (∫ t in Set.Icc (0 : ℝ) (1 / 2), g t) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hP_closed.measurableSet]
    simp_rw [hslice_vol]
    rw [lintegral_indicator measurableSet_Icc]
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / 2))] g := by
      change ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ g t
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun t ht ↦
        mul_nonneg (by positivity) (exactVolumeIntegrand_nonneg hm ht)
    exact (ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc hg_nn).symm
  have hint_nn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) (1 / 2), g t :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      mul_nonneg (by positivity) (exactVolumeIntegrand_nonneg hm ht)
  rw [measureReal_def, hvol_eq, hvol_P, ENNReal.toReal_ofReal hint_nn,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  exact intervalIntegral.integral_const_mul (1 / (Nat.factorial m : ℝ)) (exactVolumeIntegrand m)

private lemma volumeFraction_eq_exactVolumeIntegral_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    volumeFraction m = exactVolumeIntegral m := by
  have hchamber : volume.real (strictChamber m 0 (0 : Fin (m + 1)).succ) =
      volume.real (closedBaseChamber m) := by
    rw [strictChamber_zero_one_eq_closedBaseChamber_diff m, measureReal_def,
      measure_sdiff_null (volume_tieSet_eq_zero m), ← measureReal_def]
  rw [volumeFraction_eq_mul_factorial, volume_real_coordinateBody_eq_mul_strictChamber,
    hchamber, volume_real_closedBaseChamber_eq hm, exactVolumeIntegral_def,
    Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac_ne]

/-- Exact normalized-volume formula: for every `m ≥ 2` (`k = m + 2 ≥ 4`), the relative volume
fraction `volumeFraction m` of `body (Fin (m + 2))` equals the one-dimensional integral
`exactVolumeIntegral m`. -/
theorem volumeFraction_eq_exactVolumeIntegral {m : ℕ} (hm : 2 ≤ m) :
    volumeFraction m = exactVolumeIntegral m :=
  volumeFraction_eq_exactVolumeIntegral_of_one_le (by omega)

end Papers.arxiv_2608_00081

end
