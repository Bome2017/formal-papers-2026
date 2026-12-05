module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers

import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The $p$-adic Schneider Continued-Fraction Map and Cylinder Geometry

Metric, measure-theoretic, and symbolic-branch foundations of the $p$-adic Schneider map
$T_p : p\mathbb{Z}_p \to p\mathbb{Z}_p$ under standard Lean axioms, modeled on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`:
1. **Ambient geometry, Haar measure, and Hausdorff dimension**: clopenness/compactness of
   `IsLocalRing.maximalIdeal ℤ_[p]`, probability Haar measure `padicHaar p`, ball volumes $p^{-k}$,
   `NullSingletonClass`, and `dimH Set.univ = 1`.
2. **Digits, $T_p$, inverse branches, and length-$1$ cylinders**: `digitA`, `digitB`,
   `schneiderMap`, `iterDigitA`, `iterDigitB`, `SchneiderSymbol`, `invBranch`, `cylinder1`,
   expansion rate $p^{a_1}$, continuity off $0$, and Borel measurability.
3. **Finite-word cylinders**: `wordCylinder`, `wordSumA`, `wordBranch`, ultrametric ball
   identities, exact diameter $p^{-(\mathrm{wordSumA}(w)+1)}$, and Haar volume
   $p^{-\mathrm{wordSumA}(w)}$.

## Main declarations
- `Papers.arxiv_2601_05915.mem_maximalIdeal_iff_norm_lt_one`,
  `Papers.arxiv_2601_05915.norm_lt_one_iff_norm_le_inv`,
  `Papers.arxiv_2601_05915.mem_maximalIdeal_iff_norm_le_inv`,
  `Papers.arxiv_2601_05915.dist_le_inv`,
  `Papers.arxiv_2601_05915.ball_zpow_neg_eq_closedBall`,
  `Papers.arxiv_2601_05915.padicHaar`, `Papers.arxiv_2601_05915.padicHaar_closedBall`,
  `Papers.arxiv_2601_05915.padicHaar_ball`,
  `Papers.arxiv_2601_05915.dimH_univ_maximalIdeal`,
  `Papers.arxiv_2601_05915.dimH_le_one`, `Papers.arxiv_2601_05915.dimH_lt_top`.
- `Papers.arxiv_2601_05915.digitA`, `Papers.arxiv_2601_05915.digitB`,
  `Papers.arxiv_2601_05915.schneiderMap`, `Papers.arxiv_2601_05915.iterDigitA`,
  `Papers.arxiv_2601_05915.iterDigitB`, `Papers.arxiv_2601_05915.SchneiderSymbol`,
  `Papers.arxiv_2601_05915.invBranch`, `Papers.arxiv_2601_05915.cylinder1`,
  `Papers.arxiv_2601_05915.wordCylinder`, `Papers.arxiv_2601_05915.wordSumA`,
  `Papers.arxiv_2601_05915.wordBranch`, `Papers.arxiv_2601_05915.diam_wordCylinder`,
  `Papers.arxiv_2601_05915.padicHaar_wordCylinder`.

## Source correspondence
Sections 1--2 of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- Section 1: `mem_maximalIdeal_iff_norm_lt_one`, `norm_lt_one_iff_norm_le_inv`,
  `mem_maximalIdeal_iff_norm_le_inv`, `coe_maximalIdeal_eq_closedBall`, `isClopen_maximalIdeal`,
  `padicHaar`, `digitA`, `digitB`, `schneiderMap`, `iterDigitA`, `iterDigitB`, `cylinder1`.
- `\label{HAUSDORFF}`, `\label{Equation1}`: `dimH_univ_maximalIdeal`, `SchneiderSymbol`,
  `invBranch`, `dist_schneiderMap_of_mem_cylinder1`, `dist_invBranch`, `wordCylinder`, `wordSumA`,
  `wordCylinder_eq_iInter`, `diam_wordCylinder`, `padicHaar_wordCylinder`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2601_05915

/-- Borel measurable space on the ring of $p$-adic integers `ℤ_[p]`. -/
noncomputable scoped instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] := borel ℤ_[p]

/-- `ℤ_[p]` is a Borel measurable space with respect to its $p$-adic metric topology. -/
scoped instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] : BorelSpace ℤ_[p] := ⟨rfl⟩

/-! ### Ambient Geometry, Normalized Haar Measure, and Hausdorff Dimension -/

section AmbientGeometry
variable {p : ℕ} [hp : Fact p.Prime]
/-- Membership of `x : ℤ_[p]` in `IsLocalRing.maximalIdeal ℤ_[p]` is equivalent to `‖x‖ < 1`. -/
theorem mem_maximalIdeal_iff_norm_lt_one {x : ℤ_[p]} :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
/-- In `ℤ_[p]`, `‖x‖ < 1` is equivalent to `‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹`. -/
theorem norm_lt_one_iff_norm_le_inv (x : ℤ_[p]) : ‖x‖ < 1 ↔ ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h := PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one x 0
  rw [PadicInt.norm_coe]; simpa using h
/-- Membership of `x : ℤ_[p]` in `IsLocalRing.maximalIdeal ℤ_[p]` is equivalent to
`‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹`. -/
theorem mem_maximalIdeal_iff_norm_le_inv {x : ℤ_[p]} :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ :=
  mem_maximalIdeal_iff_norm_lt_one.trans (norm_lt_one_iff_norm_le_inv x)
variable (p) in
/-- The maximal ideal $p\mathbb{Z}_p$ equals `Metric.closedBall 0 (p : ℝ)⁻¹` in `ℤ_[p]`. -/
theorem coe_maximalIdeal_eq_closedBall :
    (IsLocalRing.maximalIdeal ℤ_[p] : Set ℤ_[p]) = Metric.closedBall 0 (p : ℝ)⁻¹ := by
  ext x; rw [SetLike.mem_coe, mem_maximalIdeal_iff_norm_le_inv, PadicInt.norm_coe,
    Metric.mem_closedBall, dist_zero_right]
variable (p) in
/-- The maximal ideal $p\mathbb{Z}_p$ is clopen in `ℤ_[p]`. -/
theorem isClopen_maximalIdeal : IsClopen (IsLocalRing.maximalIdeal ℤ_[p] : Set ℤ_[p]) := by
  rw [coe_maximalIdeal_eq_closedBall]; exact ⟨Metric.isClosed_closedBall,
    IsUltrametricDist.isOpen_closedBall 0 (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero))⟩
variable (p) in
/-- The maximal ideal `↥(IsLocalRing.maximalIdeal ℤ_[p])` is a compact space. -/
scoped instance instCompactSpaceMaximalIdeal : CompactSpace ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  isCompact_iff_compactSpace.mp (isClopen_maximalIdeal p).isClosed.isCompact
private lemma dist_maximalIdeal_eq (x y : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    dist x y = ‖(x : ℤ_[p]) - (y : ℤ_[p])‖ := dist_eq_norm (x : ℤ_[p]) (y : ℤ_[p])
private lemma norm_coe_le_inv (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ‖(x : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  have h := mem_maximalIdeal_iff_norm_le_inv.mp x.2; rwa [PadicInt.norm_coe] at h
/-- Any two points in `↥(IsLocalRing.maximalIdeal ℤ_[p])` have distance at most `(p : ℝ)⁻¹`. -/
theorem dist_le_inv (x y : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : dist x y ≤ (p : ℝ)⁻¹ := by
  rw [dist_maximalIdeal_eq, sub_eq_add_neg]; exact (PadicInt.nonarchimedean _ _).trans
    (max_le (norm_coe_le_inv x) ((norm_neg _).trans_le (norm_coe_le_inv y)))
/-- In `↥(IsLocalRing.maximalIdeal ℤ_[p])`, the open ball of radius `p ^ (-k)` coincides with the
closed ball of radius `p ^ (-(k + 1))`. -/
theorem ball_zpow_neg_eq_closedBall (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    Metric.ball x ((p : ℝ) ^ (-(k : ℤ))) = Metric.closedBall x ((p : ℝ) ^ (-(k + 1 : ℤ))) := by
  ext y; simp only [Metric.mem_ball, Metric.mem_closedBall, dist_maximalIdeal_eq]
  rw [PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one, show -(k : ℤ) - 1 = -(k + 1 : ℤ) by ring]
/-- The closed ball of radius `p ^ (-1)` in `↥(IsLocalRing.maximalIdeal ℤ_[p])` is `Set.univ`. -/
theorem closedBall_zpow_neg_one_eq_univ (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    Metric.closedBall x ((p : ℝ) ^ (-1 : ℤ)) = Set.univ := by
  ext y; simp only [Metric.mem_closedBall, Set.mem_univ, iff_true, zpow_neg_one]
  exact dist_le_inv y x
private noncomputable def divUniformizer (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℤ_[p] :=
  Padic.lift (((x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p])) <| by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (mem_maximalIdeal_iff_norm_le_inv.mp x.2) hp0.le).trans_eq
      (inv_mul_cancel₀ hp0.ne')
private lemma mul_divUniformizer (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    (p : ℤ_[p]) * divUniformizer x = (x : ℤ_[p]) := by
  apply PadicInt.ext
  simp [divUniformizer, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℚ_[p]) ≠ 0)]
private noncomputable def cosetRep (k : ℕ) (a : ZMod (p ^ k)) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨(p : ℤ_[p]) * (a.val : ℤ_[p]), by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]; exact dvd_mul_right _ _⟩
private lemma mem_closedBall_cosetRep_iff (k : ℕ) (a : ZMod (p ^ k))
    (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    x ∈ Metric.closedBall (cosetRep k a) ((p : ℝ) ^ (-(k + 1 : ℤ))) ↔
      PadicInt.toZModPow k (divUniformizer x) = a := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [Metric.mem_closedBall, dist_maximalIdeal_eq, ← mul_divUniformizer x]
  change ‖(p : ℤ_[p]) * divUniformizer x - (p : ℤ_[p]) * (a.val : ℤ_[p])‖ ≤
    (p : ℝ) ^ (-(k + 1 : ℤ)) ↔ _
  rw [← mul_sub, norm_mul, PadicInt.norm_p,
    show (-(k + 1 : ℤ)) = -1 + (-(k : ℤ)) by omega, zpow_add₀ hp0.ne', zpow_neg_one,
    mul_le_mul_iff_right₀ (inv_pos.mpr hp0), PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
    sub_eq_zero]
private lemma pairwiseDisjoint_closedBall_cosetRep (k : ℕ) :
    (Set.univ : Set (ZMod (p ^ k))).PairwiseDisjoint fun a ↦
      Metric.closedBall (cosetRep (p := p) k a) ((p : ℝ) ^ (-(k + 1 : ℤ))) :=
  fun a _ b _ hab ↦ Set.disjoint_left.mpr fun x hxa hxb ↦ hab <|
    ((mem_closedBall_cosetRep_iff k a x).mp hxa).symm.trans
      ((mem_closedBall_cosetRep_iff k b x).mp hxb)
private lemma iUnion_closedBall_cosetRep (k : ℕ) : (⋃ a : ZMod (p ^ k),
      Metric.closedBall (cosetRep (p := p) k a) ((p : ℝ) ^ (-(k + 1 : ℤ)))) = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr
    ⟨PadicInt.toZModPow k (divUniformizer x), (mem_closedBall_cosetRep_iff k _ x).mpr rfl⟩⟩
section
variable (p)
/-- The normalized additive Haar probability measure $\mu_p$ on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`, scaled so that $\mu_p(p\mathbb{Z}_p) = 1$. -/
noncomputable def padicHaar : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  MeasureTheory.Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts ↥(IsLocalRing.maximalIdeal ℤ_[p]))
lemma padicHaar_def : padicHaar p = MeasureTheory.Measure.addHaarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts ↥(IsLocalRing.maximalIdeal ℤ_[p])) := rfl
/-- `padicHaar p` is an additive Haar measure on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
instance instIsAddHaarMeasurePadicHaar : (padicHaar p).IsAddHaarMeasure := by
  rw [padicHaar_def]; infer_instance
/-- The normalized Haar measure `padicHaar p` assigns measure `1` to `Set.univ`. -/
@[grind =] theorem padicHaar_univ : padicHaar p Set.univ = 1 :=
  MeasureTheory.Measure.addHaarMeasure_self
/-- `padicHaar p` is a probability measure on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
instance instIsProbabilityMeasurePadicHaar : IsProbabilityMeasure (padicHaar p) :=
  ⟨padicHaar_univ p⟩
end
private lemma padicHaar_closedBall_eq_zero_center (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (r : ℝ) :
    padicHaar p (Metric.closedBall x r) = padicHaar p (Metric.closedBall 0 r) := by
  have hpre : (fun y : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ -x + y) ⁻¹'
      Metric.closedBall 0 r = Metric.closedBall x r := by
    ext y; simp [Metric.mem_closedBall, dist_maximalIdeal_eq, sub_eq_add_neg, add_comm]
  rw [← hpre, measure_preimage_add]
/-- Exact Haar measure of a closed ball of radius `p ^ (-(k + 1))` in
`↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem padicHaar_closedBall (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    padicHaar p (Metric.closedBall x ((p : ℝ) ^ (-(k + 1 : ℤ)))) =
      ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hsum : ∑ a : ZMod (p ^ k),
      padicHaar p (Metric.closedBall (cosetRep k a) ((p : ℝ) ^ (-(k + 1 : ℤ)))) = 1 := by
    rw [← measure_biUnion_finset
      (fun a _ b _ hab ↦ pairwiseDisjoint_closedBall_cosetRep k trivial trivial hab)
      (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet)]
    have hu : (⋃ a ∈ (Finset.univ : Finset (ZMod (p ^ k))),
        Metric.closedBall (cosetRep k a) ((p : ℝ) ^ (-(k + 1 : ℤ)))) = Set.univ := by
      simpa using iUnion_closedBall_cosetRep (p := p) k
    rw [hu, padicHaar_univ]
  have hconst : ∀ a : ZMod (p ^ k),
      padicHaar p (Metric.closedBall (cosetRep k a) ((p : ℝ) ^ (-(k + 1 : ℤ)))) =
        padicHaar p (Metric.closedBall x ((p : ℝ) ^ (-(k + 1 : ℤ)))) := fun a ↦ by
    rw [padicHaar_closedBall_eq_zero_center (cosetRep k a), padicHaar_closedBall_eq_zero_center x]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hcard0 : ((p ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.out.ne_zero)
  have hcard_top : ((p ^ k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have heq : padicHaar p (Metric.closedBall x ((p : ℝ) ^ (-(k + 1 : ℤ)))) =
      (((p ^ k : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [← one_mul (padicHaar p _), ← ENNReal.inv_mul_cancel hcard0 hcard_top, mul_assoc, hsum,
      mul_one]
  rw [heq, zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos hp0 k)]
  congr 1; rw [← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]
/-- Real-valued Haar measure of a closed ball of radius `p ^ (-(k + 1))`. -/
theorem padicHaar_real_closedBall (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    (padicHaar p).real (Metric.closedBall x ((p : ℝ) ^ (-(k + 1 : ℤ)))) = (p : ℝ) ^ (-(k : ℤ)) := by
  rw [Measure.real, padicHaar_closedBall,
    ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_pos.mpr hp.out.pos).le _)]
/-- Exact Haar measure of an open ball of radius `p ^ (-k)`. -/
theorem padicHaar_ball (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    padicHaar p (Metric.ball x ((p : ℝ) ^ (-(k : ℤ)))) = ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := by
  rw [ball_zpow_neg_eq_closedBall, padicHaar_closedBall]
/-- Real-valued Haar measure of an open ball of radius `p ^ (-k)`. -/
theorem padicHaar_real_ball (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) (k : ℕ) :
    (padicHaar p).real (Metric.ball x ((p : ℝ) ^ (-(k : ℤ)))) = (p : ℝ) ^ (-(k : ℤ)) := by
  rw [ball_zpow_neg_eq_closedBall, padicHaar_real_closedBall]
private lemma tendsto_ofReal_zpow_neg :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ)))) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have h1 : Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp1)
  have h2 : (fun k : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ)))) =
      fun k : ℕ ↦ ENNReal.ofReal (((p : ℝ)⁻¹) ^ k) := by
    ext k; rw [inv_pow, zpow_neg, zpow_natCast]
  rw [h2, ← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp h1
variable (p) in
/-- `padicHaar p` is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassPadicHaar : NullSingletonClass (padicHaar p) where
  measure_singleton x := by
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
    have hle : ∀ k : ℕ, padicHaar p {x} ≤ ENNReal.ofReal ((p : ℝ) ^ (-(k : ℤ))) := fun k ↦
      (measure_mono (Set.singleton_subset_iff.mpr <| by
        simp [Metric.mem_closedBall, zpow_nonneg hp0.le])).trans_eq (padicHaar_closedBall x k)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto tendsto_ofReal_zpow_neg (Eventually.of_forall hle))
private lemma ediam_closedBall_le_ofReal (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) {r : ℝ}
    (_hr : 0 ≤ r) : ediam (Metric.closedBall x r) ≤ ENNReal.ofReal r :=
  ediam_le fun y hy z hz ↦ edist_dist y z ▸ ENNReal.ofReal_le_ofReal
    ((IsUltrametricDist.dist_triangle_max y x z).trans (max_le hy (by rwa [dist_comm])))
variable (p) in
/-- The Hausdorff dimension of $p\mathbb{Z}_p$ (`Set.univ : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])`)
is equal to `1`. -/
theorem dimH_univ_maximalIdeal : dimH (Set.univ : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) = 1 := by
  classical
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  refine le_antisymm ?_ ?_
  · have hH : μH[(1 : ℝ≥0)] (Set.univ : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) ≠ ∞ := by
      have hr : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k + 1 : ℤ)))) atTop (𝓝 0) :=
        ((tendsto_ofReal_zpow_neg (p := p)).comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; congr 2
      have hle := Measure.hausdorffMeasure_le_liminf_sum (d := (1 : ℝ≥0))
        (s := (Set.univ : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])))
        (r := fun k : ℕ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k + 1 : ℤ)))) hr (fun k (a : ZMod (p ^ k)) ↦
          Metric.closedBall (cosetRep (p := p) k a) ((p : ℝ) ^ (-(k + 1 : ℤ))))
        (Eventually.of_forall fun _ _ ↦ ediam_closedBall_le_ofReal _ (zpow_nonneg hp0.le _))
        (Eventually.of_forall fun k ↦ (iUnion_closedBall_cosetRep (p := p) k).ge)
      have hsum_le : ∀ k : ℕ, (∑ a : ZMod (p ^ k), ediam (Metric.closedBall (cosetRep (p := p) k a)
              ((p : ℝ) ^ (-(k + 1 : ℤ)))) ^ ((1 : ℝ≥0) : ℝ)) ≤ ENNReal.ofReal (p : ℝ)⁻¹ := by
        intro k; let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
        refine (Finset.sum_le_sum fun _ _ ↦ by
          simpa using ediam_closedBall_le_ofReal _ (zpow_nonneg hp0.le _)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1
        rw [Nat.cast_pow, show -1 + -(k : ℤ) = -(k : ℤ) + (-1) by omega, zpow_add₀ hp0.ne',
          zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ hp0.ne'), zpow_neg_one]
      exact ((hle.trans
        (Filter.liminf_le_of_frequently_le' (Frequently.of_forall hsum_le))).trans_lt
        ENNReal.ofReal_lt_top).ne
    simpa using dimH_le_of_hausdorffMeasure_ne_top hH
  · have hball_mul : ∀ x : ↥(IsLocalRing.maximalIdeal ℤ_[p]), ∀ᶠ r in 𝓝[>] (0 : ℝ),
          padicHaar p (Metric.ball x r) ≤ ENNReal.ofReal ((p : ℝ) * r ^ (1 : ℝ)) := fun x ↦ by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      have hex : ∃ k : ℕ, (p : ℝ) ^ (-(k + 1 : ℤ)) < r :=
        let ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hr0
        ⟨m, (zpow_le_zpow_right₀ hp1.le (by omega)).trans_lt hm⟩
      let k : ℕ := Nat.find hex
      have hr_le : r ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · simpa [hk0] using hr1.le
        · have hmin := Nat.find_min hex (Nat.sub_one_lt hk0); push Not at hmin
          exact hmin.trans_eq (by rw [show (-(((k - 1 : ℕ) : ℤ) + 1)) = -(k : ℤ) by omega])
      rw [Real.rpow_one]; refine (measure_mono (Metric.ball_subset_ball hr_le)).trans ?_
      rw [padicHaar_ball, show (-(k : ℤ)) = 1 + (-(k + 1 : ℤ)) by omega, zpow_add₀ hp0.ne',
        zpow_one]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Nat.find_spec hex).le hp0.le)
    simpa using MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul
      (μ := padicHaar p) (s := 1) (by simp) fun x _ ↦ ⟨p, hp0, hball_mul x⟩
/-- Every subset of `↥(IsLocalRing.maximalIdeal ℤ_[p])` has Hausdorff dimension at most `1`. -/
theorem dimH_le_one (s : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) : dimH s ≤ 1 :=
  (dimH_mono (Set.subset_univ s)).trans_eq (dimH_univ_maximalIdeal p)
/-- Every subset of `↥(IsLocalRing.maximalIdeal ℤ_[p])` has finite Hausdorff dimension. -/
theorem dimH_lt_top (s : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) : dimH s < ⊤ :=
  (dimH_le_one s).trans_lt ENNReal.one_lt_top
@[simp] theorem dimH_image_coe_padicInt (s : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    dimH (((↑) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) → ℤ_[p]) '' s) = dimH s :=
  isometry_subtype_coe.dimH_image s
@[simp] theorem dimH_image_coe_padic (s : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    dimH (((↑) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) → ℚ_[p]) '' s) = dimH s :=
  (isometry_subtype_coe.comp isometry_subtype_coe).dimH_image s

end AmbientGeometry

/-! ### Valuation and Residue Digits and the Schneider Map $T_p$ -/

section DigitsAndMap
variable {p : ℕ} [hp : Fact p.Prime]
private lemma coe_ne_zero_of_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    (x : ℤ_[p]) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hx
/-- First valuation digit $a_1(x) = v_p(x)$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])`, taking value
`0` at `0`. -/
noncomputable def digitA (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ := (x : ℤ_[p]).valuation
lemma digitA_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitA x = (x : ℤ_[p]).valuation := rfl
@[simp, grind =] theorem digitA_zero : digitA (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = 0 :=
  PadicInt.valuation_zero
/-- Every nonzero element `x` in `↥(IsLocalRing.maximalIdeal ℤ_[p])` satisfies `1 ≤ digitA x`. -/
theorem one_le_digitA_of_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    1 ≤ digitA x := by
  rw [digitA_def, ← PadicInt.norm_le_pow_iff_le_valuation (x : ℤ_[p]) (coe_ne_zero_of_ne_zero hx) 1]
  simpa using norm_coe_le_inv x
@[simp] theorem digitA_eq_zero_iff {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} : digitA x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; have := one_le_digitA_of_ne_zero hx; omega, fun h ↦ h ▸ digitA_zero⟩
theorem digitA_pos_iff {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} : 0 < digitA x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans digitA_eq_zero_iff.not
/-- For `x ≠ 0` in `↥(IsLocalRing.maximalIdeal ℤ_[p])`, `‖((x : ℤ_[p]) : ℚ_[p])‖` equals
`(p : ℝ) ^ (-(digitA x : ℤ))`. -/
theorem norm_padic_eq_zpow_neg_digitA {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    ‖((x : ℤ_[p]) : ℚ_[p])‖ = (p : ℝ) ^ (-(digitA x : ℤ)) := by
  rw [PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation (coe_ne_zero_of_ne_zero hx),
    digitA_def]
/-- For `x ≠ 0` in `↥(IsLocalRing.maximalIdeal ℤ_[p])`, `‖(x : ℤ_[p])‖` equals
`(p : ℝ) ^ (-(digitA x : ℤ))`. -/
theorem norm_coe_eq_zpow_neg_digitA {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    ‖(x : ℤ_[p])‖ = (p : ℝ) ^ (-(digitA x : ℤ)) := by
  rw [← PadicInt.norm_coe, norm_padic_eq_zpow_neg_digitA hx]
private lemma coe_padic_inv_unitCoeff {x : ℤ_[p]} (hx : x ≠ 0) :
    ((((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ x.valuation / (x : ℚ_[p]) := by
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hx
  have hx' : (x : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hx
  have hmul : ((u : ℤ_[p]) : ℚ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  have hspec : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation := by
    simpa [u] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) (PadicInt.unitCoeff_spec hx)
  rw [eq_div_iff hx', hspec]
  calc (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * (((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation)
      = (((u : ℤ_[p]) : ℚ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) *
          (p : ℚ_[p]) ^ x.valuation := by ring
    _ = (p : ℚ_[p]) ^ x.valuation := by rw [hmul, one_mul]
/-- First residue digit $b_1(x) \in \{1, \dots, p - 1\}$ on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`, uniquely determined for $x \ne 0$ by
$p^{a_1(x)} / x \equiv b_1(x) \pmod{p}$, and equal to `0` at `0`. -/
noncomputable def digitB (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ := by
  classical
  exact if hx : (x : ℤ_[p]) = 0 then 0 else (((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr
lemma digitB_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitB x = (by
      classical
      exact if hx : (x : ℤ_[p]) = 0 then 0
        else (((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr) := rfl
@[simp, grind =] theorem digitB_zero : digitB (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p])) = 0 := by
  simp [digitB_def]
/-- For `x ≠ 0`, the residue digit satisfies `1 ≤ digitB x`. -/
theorem one_le_digitB_of_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    1 ≤ digitB x := by
  classical
  have hx' := coe_ne_zero_of_ne_zero hx
  rw [digitB_def, dite_eq_right hx']
  exact Nat.one_le_iff_ne_zero.mpr (PadicInt.zmodRepr_units_ne_zero (PadicInt.unitCoeff hx')⁻¹)
/-- Every `x` satisfies `digitB x < p`. -/
theorem digitB_lt_p (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitB x < p := by
  classical
  rw [digitB_def]; split_ifs with hx
  · exact hp.out.pos
  · exact PadicInt.zmodRepr_lt_p _
/-- Every `x` satisfies `digitB x ≤ p - 1`. -/
theorem digitB_le_sub_one (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitB x ≤ p - 1 :=
  Nat.le_sub_one_of_lt (digitB_lt_p x)
/-- Congruence characterization of `digitB x` for `x ≠ 0`. -/
theorem norm_pow_div_sub_digitB_lt_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    ‖(p : ℚ_[p]) ^ digitA x / ((x : ℤ_[p]) : ℚ_[p]) - (digitB x : ℚ_[p])‖ < 1 := by
  classical
  have hx' := coe_ne_zero_of_ne_zero hx
  rw [digitA_def, ← coe_padic_inv_unitCoeff hx', digitB_def, dite_eq_right hx']
  have h := PadicInt.norm_sub_zmodRepr_lt_one (((PadicInt.unitCoeff hx')⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  rwa [← PadicInt.norm_coe] at h
/-- Uniqueness of the residue digit $b < p$ satisfying
`‖(p : ℚ_[p]) ^ digitA x / ((x : ℤ_[p]) : ℚ_[p]) - (b : ℚ_[p])‖ < 1` for `x ≠ 0`. -/
theorem eq_digitB_of_norm_pow_div_sub_lt_one {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ≠ 0) {b : ℕ} (hb : b < p)
    (hnorm : ‖(p : ℚ_[p]) ^ digitA x / ((x : ℤ_[p]) : ℚ_[p]) - (b : ℚ_[p])‖ < 1) :
    b = digitB x := by
  classical
  have hx' := coe_ne_zero_of_ne_zero hx
  rw [digitA_def, ← coe_padic_inv_unitCoeff hx'] at hnorm; rw [digitB_def, dite_eq_right hx']
  refine (PadicInt.zmodRepr_unique (((PadicInt.unitCoeff hx')⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) b hb ?_).symm
  rw [mem_maximalIdeal_iff_norm_lt_one, ← PadicInt.norm_coe]; simpa using hnorm
section
variable (p)
/-- The $p$-adic Schneider continued-fraction map $T_p$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
noncomputable def schneiderMap (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ↥(IsLocalRing.maximalIdeal ℤ_[p]) := by
  classical
  exact if hx : (x : ℤ_[p]) = 0 then 0
    else ⟨(((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) -
        (((((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr : ℕ) : ℤ_[p]),
      PadicInt.sub_zmodRepr_mem _⟩
lemma schneiderMap_def (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : schneiderMap p x = (by
      classical
      exact if hx : (x : ℤ_[p]) = 0 then 0
        else ⟨(((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) -
            (((((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr : ℕ) : ℤ_[p]),
          PadicInt.sub_zmodRepr_mem _⟩) := rfl
@[simp, grind =] theorem schneiderMap_zero : schneiderMap p 0 = 0 := by simp [schneiderMap_def]
/-- The $(k + 1)$-st valuation digit $a_{k+1}(x) = a_1(T_p^k x)$. -/
noncomputable def iterDigitA (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ :=
  digitA ((schneiderMap p)^[k] x)
lemma iterDigitA_def (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitA p k x = digitA ((schneiderMap p)^[k] x) := rfl
@[simp, grind =] theorem iterDigitA_zero (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitA p 0 x = digitA x := rfl
@[simp, grind =] theorem iterDigitA_succ (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitA p (k + 1) x = iterDigitA p k (schneiderMap p x) := by
  rw [iterDigitA_def, Function.iterate_succ_apply, ← iterDigitA_def]
theorem iterDigitA_add (j k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitA p (j + k) x = iterDigitA p j ((schneiderMap p)^[k] x) := by
  rw [iterDigitA_def, Function.iterate_add_apply, ← iterDigitA_def]
/-- The $(k + 1)$-st residue digit $b_{k+1}(x) = b_1(T_p^k x)$. -/
noncomputable def iterDigitB (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℕ :=
  digitB ((schneiderMap p)^[k] x)
lemma iterDigitB_def (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitB p k x = digitB ((schneiderMap p)^[k] x) := rfl
@[simp, grind =] theorem iterDigitB_zero (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitB p 0 x = digitB x := rfl
@[simp, grind =] theorem iterDigitB_succ (k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitB p (k + 1) x = iterDigitB p k (schneiderMap p x) := by
  rw [iterDigitB_def, Function.iterate_succ_apply, ← iterDigitB_def]
theorem iterDigitB_add (j k : ℕ) (x : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    iterDigitB p (j + k) x = iterDigitB p j ((schneiderMap p)^[k] x) := by
  rw [iterDigitB_def, Function.iterate_add_apply, ← iterDigitB_def]
end
/-- Explicit `ℚ_[p]` formula for `schneiderMap p x` when `x ≠ 0`. -/
theorem coe_padic_schneiderMap_of_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    ((schneiderMap p x : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ digitA x / ((x : ℤ_[p]) : ℚ_[p]) - (digitB x : ℚ_[p]) := by
  classical
  have hx' := coe_ne_zero_of_ne_zero hx
  rw [schneiderMap_def, dite_eq_right hx', digitB_def, dite_eq_right hx', digitA_def]
  simp [coe_padic_inv_unitCoeff hx']
/-- Multiplicative clearing identity `(x : ℤ_[p]) * (digitB x + schneiderMap p x) = p ^ digitA x`
for `x ≠ 0`. -/
theorem mul_digitB_add_schneiderMap_of_ne_zero {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ≠ 0) : (x : ℤ_[p]) * ((digitB x : ℤ_[p]) + (schneiderMap p x : ℤ_[p])) =
      (p : ℤ_[p]) ^ digitA x := by
  classical
  have hx' := coe_ne_zero_of_ne_zero hx; let u : ℤ_[p]ˣ := PadicInt.unitCoeff hx'
  have hsum : (digitB x : ℤ_[p]) + (schneiderMap p x : ℤ_[p]) = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [schneiderMap_def, dite_eq_right hx', digitB_def, dite_eq_right hx']; simp [u]
  rw [hsum, digitA_def]; conv_lhs => rw [PadicInt.unitCoeff_spec hx']
  rw [mul_right_comm, Units.mul_inv, one_mul]
end DigitsAndMap

/-! ### Symbolic Alphabet, Inverse Branches, and Length-$1$ Cylinders -/

section InverseBranchesAndCylinders
/-- Countable symbolic alphabet $E = \mathbb{N}_{\ge 1} \times \{1, \dots, p - 1\}$ of the
$p$-adic Schneider continued-fraction expansion. -/
def SchneiderSymbol (p : ℕ) : Type := {a : ℕ // 1 ≤ a} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}
/-- Decidable equality on `SchneiderSymbol p`. -/
instance instDecidableEqSchneiderSymbol (p : ℕ) : DecidableEq (SchneiderSymbol p) :=
  inferInstanceAs (DecidableEq ({a : ℕ // 1 ≤ a} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}))
/-- Discrete topology on `SchneiderSymbol p`. -/
instance instTopologicalSpaceSchneiderSymbol (p : ℕ) : TopologicalSpace (SchneiderSymbol p) := ⊥
/-- `SchneiderSymbol p` carries the discrete topology. -/
instance instDiscreteTopologySchneiderSymbol (p : ℕ) : DiscreteTopology (SchneiderSymbol p) := ⟨rfl⟩
/-- Discrete (`⊤`) measurable space on `SchneiderSymbol p`. -/
instance instMeasurableSpaceSchneiderSymbol (p : ℕ) : MeasurableSpace (SchneiderSymbol p) := ⊤
/-- `SchneiderSymbol p` has the discrete measurable space. -/
instance instDiscreteMeasurableSpaceSchneiderSymbol (p : ℕ) :
    DiscreteMeasurableSpace (SchneiderSymbol p) := ⟨fun _ ↦ trivial⟩
/-- `SchneiderSymbol p` is a Borel space for its discrete topology. -/
instance instBorelSpaceSchneiderSymbol (p : ℕ) : BorelSpace (SchneiderSymbol p) :=
  ⟨(borel_eq_top_of_discrete (α := SchneiderSymbol p)).symm⟩
/-- `SchneiderSymbol p` is countable. -/
instance instCountableSchneiderSymbol (p : ℕ) : Countable (SchneiderSymbol p) :=
  inferInstanceAs (Countable ({a : ℕ // 1 ≤ a} × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}))
/-- For a prime `p`, `SchneiderSymbol p` is nonempty (witnessed by `(1, 1)`). -/
instance instNonemptySchneiderSymbol (p : ℕ) [hp : Fact p.Prime] : Nonempty (SchneiderSymbol p) :=
  ⟨(⟨1, le_rfl⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩)⟩
/-- For a prime `p`, `SchneiderSymbol p` is nontrivial (witnessed by `(1, 1) ≠ (2, 1)`). -/
instance instNontrivialSchneiderSymbol (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (SchneiderSymbol p) :=
  ⟨(⟨1, le_rfl⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩),
    (⟨2, by omega⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩),
    fun h ↦ by have h1 : (1 : ℕ) = 2 := congrArg (fun s : SchneiderSymbol p ↦ s.1.1) h; omega⟩
variable {p : ℕ} [hp : Fact p.Prime]
/-- For `s : SchneiderSymbol p` and `z ∈ pℤ_p`, `s.2.1 + z` has $p$-adic norm `1`. -/
theorem norm_symbol_add_eq_one (s : SchneiderSymbol p) (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    ‖((s.2.1 : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p]))‖ = 1 := by
  have hb_lt : s.2.1 < p := Nat.lt_of_le_of_lt s.2.2.2 (Nat.sub_lt hp.out.pos zero_lt_one)
  have hcop : p.Coprime s.2.1 :=
    hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ (Nat.le_of_dvd s.2.2.1 hdvd).not_gt hb_lt
  have hb1 : ‖(s.2.1 : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hcop
  have hz_lt : ‖(z : ℤ_[p])‖ < 1 := mem_maximalIdeal_iff_norm_lt_one.mp z.2
  have hsum : ‖(s.2.1 : ℤ_[p]) + (z : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (by linarith), hb1, max_eq_left hz_lt.le]
  rw [← PadicInt.coe_natCast, ← PadicInt.coe_add, PadicInt.norm_coe]; exact hsum
/-- Contractive inverse branch $h_{(a,b)}(z) = p^a / (b + z)$ of `schneiderMap p` associated to a
symbol `s : SchneiderSymbol p`. -/
noncomputable def invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  ⟨(p : ℤ_[p]) ^ s.1.1 * (((PadicInt.mkUnits (norm_symbol_add_eq_one s z))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), by
    rw [mem_maximalIdeal_iff_norm_lt_one, norm_mul, PadicInt.norm_units, mul_one,
      PadicInt.norm_p_pow]
    exact zpow_lt_one_of_neg₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
      (neg_lt_zero.mpr (Nat.cast_pos.mpr s.1.2))⟩
private noncomputable def denomUnit (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ℤ_[p]ˣ :=
  PadicInt.mkUnits (norm_symbol_add_eq_one s z)
private lemma coe_denomUnit (s : SchneiderSymbol p) (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    (denomUnit s z : ℤ_[p]) = (s.2.1 : ℤ_[p]) + (z : ℤ_[p]) := by
  apply PadicInt.ext; simp [denomUnit]
private lemma invBranch_coe_eq (s : SchneiderSymbol p) (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    (invBranch s z : ℤ_[p]) = (p : ℤ_[p]) ^ s.1.1 * (((denomUnit s z)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := rfl
@[simp] theorem coe_padic_invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ((invBranch s z : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ s.1.1 / ((s.2.1 : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p])) := by
  have hne : ((s.2.1 : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p])) ≠ 0 := by
    intro h0; have := norm_symbol_add_eq_one s z; simp [h0] at this
  have hmul : ((((denomUnit s z)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
      ((s.2.1 : ℚ_[p]) + ((z : ℤ_[p]) : ℚ_[p])) = 1 := by
    rw [← PadicInt.coe_natCast, ← PadicInt.coe_add, ← coe_denomUnit, ← PadicInt.coe_mul,
      Units.inv_mul, PadicInt.coe_one]
  rw [eq_div_iff hne, invBranch_coe_eq]; push_cast; rw [mul_assoc, hmul, mul_one]
@[simp] theorem invBranch_ne_zero (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : invBranch s z ≠ 0 := by
  intro h; have h0 : (invBranch s z : ℤ_[p]) = 0 := congrArg Subtype.val h
  rw [invBranch_coe_eq] at h0
  exact Units.ne_zero (denomUnit s z)⁻¹ ((mul_eq_zero.mp h0).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
@[simp, grind =] theorem digitA_invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitA (invBranch s z) = s.1.1 := by
  rw [digitA_def, invBranch_coe_eq, PadicInt.valuation_p_pow_mul s.1.1 _ (Units.ne_zero _),
    PadicInt.valuation_eq_zero_of_isUnit (Units.isUnit _), add_zero]
private lemma inv_unitCoeff_invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    (((PadicInt.unitCoeff (coe_ne_zero_of_ne_zero (invBranch_ne_zero s z)))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
      (s.2.1 : ℤ_[p]) + (z : ℤ_[p]) := by
  set hx := coe_ne_zero_of_ne_zero (invBranch_ne_zero s z)
  have hspec' : (p : ℤ_[p]) ^ s.1.1 * (((denomUnit s z)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
      (p : ℤ_[p]) ^ s.1.1 * (PadicInt.unitCoeff hx : ℤ_[p]) := by
    rw [← invBranch_coe_eq s z, mul_comm ((p : ℤ_[p]) ^ s.1.1),
      ← (digitA_invBranch s z : (invBranch s z : ℤ_[p]).valuation = s.1.1)]
    exact PadicInt.unitCoeff_spec hx
  have hu : PadicInt.unitCoeff hx = (denomUnit s z)⁻¹ := Units.ext
    (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hspec').symm
  rw [hu, inv_inv, coe_denomUnit]
@[simp, grind =] theorem digitB_invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : digitB (invBranch s z) = s.2.1 := by
  classical
  have hx := coe_ne_zero_of_ne_zero (invBranch_ne_zero s z)
  rw [digitB_def, dite_eq_right hx, inv_unitCoeff_invBranch]
  exact PadicInt.zmodRepr_unique _ s.2.1
    (Nat.lt_of_le_of_lt s.2.2.2 (Nat.sub_lt hp.out.pos zero_lt_one))
    (by rw [add_sub_cancel_left]; exact z.2)
@[simp, grind =] theorem schneiderMap_invBranch (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : schneiderMap p (invBranch s z) = z := by
  classical
  have hx := coe_ne_zero_of_ne_zero (invBranch_ne_zero s z)
  have hb : ((((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr : ℕ) = s.2.1 := by
    have := digitB_invBranch s z; rwa [digitB_def, dite_eq_right hx] at this
  apply Subtype.ext; rw [schneiderMap_def, dite_eq_right hx]
  change (((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) -
    (((((PadicInt.unitCoeff hx)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).zmodRepr : ℕ) : ℤ_[p]) = (z : ℤ_[p])
  rw [hb, inv_unitCoeff_invBranch, add_sub_cancel_left]
/-- On points with `x ≠ 0`, `digitA x = s.1.1`, and `digitB x = s.2.1`, `invBranch s` is a left
inverse to `schneiderMap p`. -/
theorem invBranch_schneiderMap {s : SchneiderSymbol p} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])}
    (hx : x ≠ 0) (ha : digitA x = s.1.1) (hb : digitB x = s.2.1) :
    invBranch s (schneiderMap p x) = x := by
  apply Subtype.ext; let u : ℤ_[p]ˣ := denomUnit s (schneiderMap p x)
  have hmul := mul_digitB_add_schneiderMap_of_ne_zero hx
  rw [ha, hb, ← coe_denomUnit s (schneiderMap p x)] at hmul
  rw [invBranch_coe_eq, ← hmul, mul_assoc, Units.mul_inv, mul_one]
/-- Exact similarity `dist (invBranch s z) (invBranch s w) = p ^ (-s.1.1) * dist z w`. -/
theorem dist_invBranch (s : SchneiderSymbol p) (z w : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    dist (invBranch s z) (invBranch s w) = (p : ℝ) ^ (-(s.1.1 : ℤ)) * dist z w := by
  let uz : ℤ_[p]ˣ := denomUnit s z; let uw : ℤ_[p]ˣ := denomUnit s w
  rw [dist_maximalIdeal_eq, dist_maximalIdeal_eq, invBranch_coe_eq, invBranch_coe_eq,
    ← mul_sub, norm_mul, PadicInt.norm_p_pow]; congr 1
  have hunit : (uz : ℤ_[p]) * (uw : ℤ_[p]) *
      (((uz⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((uw⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = (w : ℤ_[p]) - (z : ℤ_[p]) := by
    calc (uz : ℤ_[p]) * (uw : ℤ_[p]) * (((uz⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((uw⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
        = ((uz : ℤ_[p]) * ((uz⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * (uw : ℤ_[p]) -
            (uz : ℤ_[p]) * ((uw : ℤ_[p]) * ((uw⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
      _ = (w : ℤ_[p]) - (z : ℤ_[p]) := by
          rw [Units.mul_inv, Units.mul_inv, one_mul, mul_one]; simp [uz, uw, coe_denomUnit]
  have hnorm := congrArg norm hunit
  rwa [norm_mul, norm_mul, PadicInt.norm_units, PadicInt.norm_units, one_mul, one_mul,
    norm_sub_rev (w : ℤ_[p]) (z : ℤ_[p])] at hnorm
/-- Length-$1$ cylinder $I_{(a,b)}$ associated to `s : SchneiderSymbol p`. -/
def cylinder1 (s : SchneiderSymbol p) : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  {x | x ≠ 0 ∧ digitA x = s.1.1 ∧ digitB x = s.2.1}
lemma cylinder1_def (s : SchneiderSymbol p) :
    cylinder1 s = {x | x ≠ 0 ∧ digitA x = s.1.1 ∧ digitB x = s.2.1} := rfl
@[simp, grind =] lemma mem_cylinder1 {s : SchneiderSymbol p}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ cylinder1 s ↔ x ≠ 0 ∧ digitA x = s.1.1 ∧ digitB x = s.2.1 := Iff.rfl
theorem mem_cylinder1_iff {s : SchneiderSymbol p} {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} :
    x ∈ cylinder1 s ↔ digitA x = s.1.1 ∧ digitB x = s.2.1 :=
  ⟨fun h ↦ h.2, fun ⟨ha, hb⟩ ↦ ⟨fun h0 ↦ by
    rw [h0, digitA_zero] at ha; exact (s.1.2.trans_eq ha.symm).not_gt zero_lt_one, ha, hb⟩⟩
/-- The inverse branch `invBranch s` maps every element into `cylinder1 s`. -/
theorem invBranch_mem_cylinder1 (s : SchneiderSymbol p)
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : invBranch s z ∈ cylinder1 s :=
  ⟨invBranch_ne_zero s z, digitA_invBranch s z, digitB_invBranch s z⟩
/-- `cylinder1 s` equals `Set.range (invBranch s)`. -/
theorem cylinder1_eq_range_invBranch (s : SchneiderSymbol p) :
    cylinder1 s = Set.range (invBranch s) :=
  Set.ext fun x ↦ ⟨fun ⟨hx, ha, hb⟩ ↦ ⟨schneiderMap p x, invBranch_schneiderMap hx ha hb⟩,
    fun ⟨z, hz⟩ ↦ hz ▸ invBranch_mem_cylinder1 s z⟩
/-- `cylinder1 s` is the closed ball of radius `p ^ (-(s.1.1 + 1))` centered at `invBranch s 0`. -/
theorem cylinder1_eq_closedBall_invBranch_zero (s : SchneiderSymbol p) :
    cylinder1 s = Metric.closedBall (invBranch s 0) ((p : ℝ) ^ (-(s.1.1 + 1 : ℤ))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  ext y; simp only [Metric.mem_closedBall]; constructor
  · rw [cylinder1_eq_range_invBranch]; rintro ⟨z, rfl⟩
    rw [dist_invBranch, show (-(s.1.1 + 1 : ℤ)) = (-(s.1.1 : ℤ)) + (-1) by omega,
      zpow_add₀ hp0.ne', zpow_neg_one]
    exact mul_le_mul_of_nonneg_left (dist_le_inv z 0) (zpow_nonneg hp0.le _)
  · intro hy
    have hnorm0 : ‖(invBranch s 0 : ℤ_[p])‖ = (p : ℝ) ^ (-(s.1.1 : ℤ)) := by
      simpa using norm_coe_eq_zpow_neg_digitA (invBranch_ne_zero s 0)
    have hlt : ‖(y : ℤ_[p]) - (invBranch s 0 : ℤ_[p])‖ < ‖(invBranch s 0 : ℤ_[p])‖ := by
      rw [← dist_maximalIdeal_eq, hnorm0]; exact hy.trans_lt (zpow_lt_zpow_right₀ hp1 (by omega))
    have hnorm_y : ‖(y : ℤ_[p])‖ = (p : ℝ) ^ (-(s.1.1 : ℤ)) := by
      have hsub : ‖((y : ℤ_[p]) - (invBranch s 0 : ℤ_[p])) + (invBranch s 0 : ℤ_[p])‖ =
          ‖(invBranch s 0 : ℤ_[p])‖ := by
        rw [PadicInt.norm_add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]
      exact (by simpa using hsub : ‖(y : ℤ_[p])‖ = _).trans hnorm0
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      rw [h0, ZeroMemClass.coe_zero, norm_zero] at hnorm_y
      exact (zpow_pos hp0 (-(s.1.1 : ℤ))).ne hnorm_y
    have ha : digitA y = s.1.1 := by
      have := (zpow_right_inj₀ hp0 hp1.ne').mp
        ((norm_coe_eq_zpow_neg_digitA hy_ne).symm.trans hnorm_y)
      omega
    refine ⟨hy_ne, ha, (eq_digitB_of_norm_pow_div_sub_lt_one hy_ne
      (Nat.lt_of_le_of_lt s.2.2.2 (Nat.sub_lt hp.out.pos zero_lt_one)) ?_).symm⟩
    have hy_q : ((y : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr (coe_ne_zero_of_ne_zero hy_ne)
    have hb_q : (s.2.1 : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp s.2.2.1)
    have h0_eq : ((invBranch s 0 : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ s.1.1 / (s.2.1 : ℚ_[p]) := by
      simp
    have hid : (p : ℚ_[p]) ^ digitA y / ((y : ℤ_[p]) : ℚ_[p]) - (s.2.1 : ℚ_[p]) =
        ((s.2.1 : ℚ_[p]) / ((y : ℤ_[p]) : ℚ_[p])) *
          (((invBranch s 0 : ℤ_[p]) : ℚ_[p]) - ((y : ℤ_[p]) : ℚ_[p])) := by
      rw [ha, h0_eq]; field_simp
    have hb1 : ‖(s.2.1 : ℚ_[p])‖ = 1 := by simpa using norm_symbol_add_eq_one s 0
    rw [hid, norm_mul, norm_div, hb1, PadicInt.norm_coe, hnorm_y, ← PadicInt.coe_sub,
      PadicInt.norm_coe, norm_sub_rev, ← dist_maximalIdeal_eq, one_div, ← zpow_neg, neg_neg]
    refine (mul_le_mul_of_nonneg_left hy (zpow_nonneg hp0.le _)).trans_lt ?_
    rw [← zpow_add₀ hp0.ne', show (s.1.1 : ℤ) + -(s.1.1 + 1 : ℤ) = -1 by omega, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hp1
/-- Every length-$1$ cylinder `cylinder1 s` is clopen in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem isClopen_cylinder1 (s : SchneiderSymbol p) : IsClopen (cylinder1 s) := by
  rw [cylinder1_eq_closedBall_invBranch_zero]; exact ⟨Metric.isClosed_closedBall,
    IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_pos.mpr hp.out.pos).ne')⟩
theorem isOpen_cylinder1 (s : SchneiderSymbol p) : IsOpen (cylinder1 s) :=
  (isClopen_cylinder1 s).isOpen
theorem isClosed_cylinder1 (s : SchneiderSymbol p) : IsClosed (cylinder1 s) :=
  (isClopen_cylinder1 s).isClosed
theorem measurableSet_cylinder1 (s : SchneiderSymbol p) : MeasurableSet (cylinder1 s) :=
  (isClosed_cylinder1 s).measurableSet
/-- Distinct symbols give disjoint length-$1$ cylinders. -/
theorem disjoint_cylinder1 {s₁ s₂ : SchneiderSymbol p} (hne : s₁ ≠ s₂) :
    Disjoint (cylinder1 s₁) (cylinder1 s₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| Prod.ext (Subtype.ext (hx₁.2.1.symm.trans hx₂.2.1))
      (Subtype.ext (hx₁.2.2.symm.trans hx₂.2.2))
/-- The length-$1$ cylinders partition `{0}ᶜ` in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem iUnion_cylinder1 : (⋃ s : SchneiderSymbol p, cylinder1 s) =
      ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ := by
  ext x; simp only [Set.mem_iUnion, mem_cylinder1, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx, _, _⟩ ↦ hx, fun hx ↦ ⟨(⟨digitA x, one_le_digitA_of_ne_zero hx⟩,
      ⟨digitB x, one_le_digitB_of_ne_zero hx, digitB_le_sub_one x⟩), hx, rfl, rfl⟩⟩
/-- Local expansion of `schneiderMap p` on `cylinder1 s`:
for `x, y ∈ cylinder1 s`, `dist (schneiderMap p x) (schneiderMap p y) = p ^ s.1.1 * dist x y`. -/
theorem dist_schneiderMap_of_mem_cylinder1 {s : SchneiderSymbol p}
    {x y : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ cylinder1 s) (hy : y ∈ cylinder1 s) :
    dist (schneiderMap p x) (schneiderMap p y) = (p : ℝ) ^ s.1.1 * dist x y := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hd : dist x y = (p : ℝ) ^ (-(s.1.1 : ℤ)) * dist (schneiderMap p x) (schneiderMap p y) := by
    conv_lhs =>
      rw [← invBranch_schneiderMap hx.1 hx.2.1 hx.2.2, ← invBranch_schneiderMap hy.1 hy.2.1 hy.2.2]
    exact dist_invBranch s (schneiderMap p x) (schneiderMap p y)
  rw [hd, ← mul_assoc, ← zpow_natCast (p : ℝ) s.1.1, ← zpow_add₀ hp0.ne',
    add_neg_cancel, zpow_zero, one_mul]
/-- `schneiderMap p` is continuous at every nonzero point `x ≠ 0`. -/
theorem continuousAt_schneiderMap {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ≠ 0) :
    ContinuousAt (schneiderMap p) x := by
  have hx_mem : x ∈ ⋃ s : SchneiderSymbol p, cylinder1 s := iUnion_cylinder1 (p := p) ▸ hx
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx_mem
  have hp0 : (0 : ℝ) < (p : ℝ) ^ s.1.1 := pow_pos (Nat.cast_pos.mpr hp.out.pos) _
  obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_cylinder1 s).mem_nhds hs)
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min r (ε / (p : ℝ) ^ s.1.1), lt_min hr0 (div_pos hε hp0), fun {y} hy ↦ ?_⟩
  rw [dist_schneiderMap_of_mem_cylinder1 (hr_sub (hy.trans_le (min_le_left _ _))) hs]
  exact (mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hp0).trans_eq
    (mul_div_cancel₀ ε hp0.ne')
/-- `schneiderMap p` is continuous on `{0}ᶜ`. -/
theorem continuousOn_schneiderMap_compl_singleton_zero :
    ContinuousOn (schneiderMap p) ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ :=
  fun _ hx ↦ (continuousAt_schneiderMap hx).continuousWithinAt
variable (p) in
/-- `schneiderMap p` is Borel measurable on `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem measurable_schneiderMap : Measurable (schneiderMap p) := by
  intro B hB; let U : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
    ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ
  have hU_meas : MeasurableSet U := isClosed_singleton.isOpen_compl.measurableSet
  have hcont : Continuous (U.domRestrict (schneiderMap p)) :=
    continuousOn_iff_continuous_domRestrict.mp continuousOn_schneiderMap_compl_singleton_zero
  have hmeas_U : MeasurableSet (schneiderMap p ⁻¹' B ∩ U) := by
    have heq : schneiderMap p ⁻¹' B ∩ U = ((↑) : ↥U → ↥(IsLocalRing.maximalIdeal ℤ_[p])) ''
          (U.domRestrict (schneiderMap p) ⁻¹' B) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
        Set.domRestrict_apply, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hxB, hxU⟩ ↦ ⟨hxU, hxB⟩, fun ⟨hxU, hxB⟩ ↦ ⟨hxB, hxU⟩⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hU_meas).measurableSet_image.mpr (hcont.measurable hB)
  have hmeas_0 : MeasurableSet (schneiderMap p ⁻¹' B ∩ {0}) :=
    (Set.subsingleton_singleton.anti Set.inter_subset_right).measurableSet
  have hunion : schneiderMap p ⁻¹' B =
      (schneiderMap p ⁻¹' B ∩ U) ∪ (schneiderMap p ⁻¹' B ∩ {0}) := by
    ext x; by_cases hx : x = 0 <;> simp [U, hx]
  exact hunion ▸ hmeas_U.union hmeas_0

end InverseBranchesAndCylinders

/-! ### Finite-Word Cylinders, Ultrametric Balls, Diameters, and Haar Volumes -/

section WordCylinders
variable {p : ℕ} [hp : Fact p.Prime]
/-- Finite-word cylinder $I_w \subseteq p\mathbb{Z}_p$ for `w : List (SchneiderSymbol p)`. -/
noncomputable def wordCylinder : List (SchneiderSymbol p) → Set ↥(IsLocalRing.maximalIdeal ℤ_[p])
  | [] => Set.univ
  | s :: w => cylinder1 s ∩ schneiderMap p ⁻¹' wordCylinder w
@[simp, grind =] theorem wordCylinder_nil :
    wordCylinder ([] : List (SchneiderSymbol p)) = Set.univ := rfl
@[simp, grind =] theorem wordCylinder_cons (s : SchneiderSymbol p) (w : List (SchneiderSymbol p)) :
    wordCylinder (s :: w) = cylinder1 s ∩ schneiderMap p ⁻¹' wordCylinder w := rfl
/-- A length-one word cylinder `wordCylinder [s]` equals `cylinder1 s`. -/
theorem wordCylinder_singleton (s : SchneiderSymbol p) :
    wordCylinder [s] = cylinder1 s := by simp [wordCylinder]
/-- Sum $\sum_{i=1}^m a_i$ of valuation digits along `w : List (SchneiderSymbol p)`. -/
def wordSumA {p : ℕ} (w : List (SchneiderSymbol p)) : ℕ := (w.map fun s ↦ s.1.1).sum
lemma wordSumA_def {p : ℕ} (w : List (SchneiderSymbol p)) :
    wordSumA w = (w.map fun s ↦ s.1.1).sum := rfl
@[simp, grind =] theorem wordSumA_nil {p : ℕ} : wordSumA ([] : List (SchneiderSymbol p)) = 0 := rfl
@[simp, grind =] theorem wordSumA_cons {p : ℕ} (s : SchneiderSymbol p)
    (w : List (SchneiderSymbol p)) : wordSumA (s :: w) = s.1.1 + wordSumA w := rfl
@[simp] theorem wordSumA_append {p : ℕ} (w₁ w₂ : List (SchneiderSymbol p)) :
    wordSumA (w₁ ++ w₂) = wordSumA w₁ + wordSumA w₂ := by simp [wordSumA_def]
/-- Since every symbol has `1 ≤ s.1.1`, `w.length ≤ wordSumA w`. -/
theorem length_le_wordSumA {p : ℕ} (w : List (SchneiderSymbol p)) : w.length ≤ wordSumA w := by
  induction w with
  | nil => simp
  | cons s w ih => simp only [List.length_cons, wordSumA_cons]; have := s.1.2; omega
/-- Intersection representation
`wordCylinder w = ⋂ k : Fin w.length, (schneiderMap p)^[k.1] ⁻¹' cylinder1 (w.get k)`. -/
theorem wordCylinder_eq_iInter (w : List (SchneiderSymbol p)) :
    wordCylinder w = ⋂ k : Fin w.length, (schneiderMap p)^[k.1] ⁻¹' cylinder1 (w.get k) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [wordCylinder_cons, ih, Set.preimage_iInter]; ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun ⟨hx0, hxw⟩ ⟨k, hk⟩ ↦ ?_, fun h ↦
      ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun j ↦ by
        simpa [Function.iterate_succ_apply] using h j.succ⟩⟩
    cases k with
    | zero => simpa using hx0
    | succ j => simpa [Function.iterate_succ_apply] using hxw ⟨j, Nat.lt_of_succ_lt_succ hk⟩
/-- Concatenation formula for `wordCylinder (w₁ ++ w₂)`. -/
theorem wordCylinder_append (w₁ w₂ : List (SchneiderSymbol p)) : wordCylinder (w₁ ++ w₂) =
      wordCylinder w₁ ∩ (schneiderMap p)^[w₁.length] ⁻¹' wordCylinder w₂ := by
  induction w₁ with
  | nil => simp
  | cons s w₁ ih =>
    simp only [List.cons_append, wordCylinder_cons, ih, Set.preimage_inter, Set.inter_assoc,
      List.length_cons, Function.iterate_succ, Set.preimage_comp]
/-- Monotonicity of `wordCylinder` under taking prefixes. -/
theorem wordCylinder_subset_take (w : List (SchneiderSymbol p)) (k : ℕ) :
    wordCylinder w ⊆ wordCylinder (w.take k) := by
  conv_lhs => rw [← List.take_append_drop k w, wordCylinder_append]
  exact Set.inter_subset_left
/-- Composite inverse branch map associated to `w : List (SchneiderSymbol p)`. -/
noncomputable def wordBranch (w : List (SchneiderSymbol p))
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  w.foldr invBranch z
lemma wordBranch_def (w : List (SchneiderSymbol p)) (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    wordBranch w z = w.foldr invBranch z := rfl
@[simp, grind =] theorem wordBranch_nil (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    wordBranch [] z = z := rfl
@[simp, grind =] theorem wordBranch_cons (s : SchneiderSymbol p) (w : List (SchneiderSymbol p))
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    wordBranch (s :: w) z = invBranch s (wordBranch w z) := rfl
@[simp] theorem wordBranch_append (w₁ w₂ : List (SchneiderSymbol p))
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    wordBranch (w₁ ++ w₂) z = wordBranch w₁ (wordBranch w₂ z) := by simp [wordBranch_def]
/-- `wordBranch w` coincides with `w.foldr (fun s f ↦ invBranch s ∘ f) id`. -/
theorem wordBranch_eq_foldr_comp (w : List (SchneiderSymbol p)) :
    wordBranch w = w.foldr (fun s f ↦ invBranch s ∘ f) id := by
  induction w with | nil => rfl | cons s w ih => ext z; simp [ih]
/-- Exact ultrametric similarity of `wordBranch w`. -/
theorem dist_wordBranch (w : List (SchneiderSymbol p)) (z y : ↥(IsLocalRing.maximalIdeal ℤ_[p])) :
    dist (wordBranch w z) (wordBranch w y) = (p : ℝ) ^ (-(wordSumA w : ℤ)) * dist z y := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [wordBranch_cons, wordBranch_cons, dist_invBranch, ih, wordSumA_cons, ← mul_assoc,
      show -((s.1.1 + wordSumA w : ℕ) : ℤ) = -(s.1.1 : ℤ) + -(wordSumA w : ℤ) by omega,
      zpow_add₀ hp0.ne']
/-- `wordCylinder w` is the exact range of `wordBranch w` (`fun z ↦ w.foldr invBranch z`). -/
theorem wordCylinder_eq_range_wordBranch (w : List (SchneiderSymbol p)) :
    wordCylinder w = Set.range (wordBranch w) := by
  induction w with
  | nil => ext x; simp
  | cons s w ih =>
    rw [wordCylinder_cons, ih]; ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, wordBranch_cons]
    refine ⟨fun ⟨hxs, z, hz⟩ ↦ ⟨z, ?_⟩, fun ⟨z, hx⟩ ↦ ?_⟩
    · rw [hz, invBranch_schneiderMap hxs.1 hxs.2.1 hxs.2.2]
    · subst hx; exact ⟨invBranch_mem_cylinder1 s _, z, (schneiderMap_invBranch s _).symm⟩
/-- `wordCylinder w` equals `Set.range (w.foldr (fun s f ↦ invBranch s ∘ f) id)`. -/
theorem wordCylinder_eq_range_foldr_invBranch (w : List (SchneiderSymbol p)) :
    wordCylinder w = Set.range (w.foldr (fun s f ↦ invBranch s ∘ f) id) := by
  rw [← wordBranch_eq_foldr_comp, wordCylinder_eq_range_wordBranch]
theorem wordBranch_mem_wordCylinder (w : List (SchneiderSymbol p))
    (z : ↥(IsLocalRing.maximalIdeal ℤ_[p])) : wordBranch w z ∈ wordCylinder w :=
  wordCylinder_eq_range_wordBranch w ▸ ⟨z, rfl⟩
/-- Every finite-word cylinder `wordCylinder w` is nonempty. -/
theorem nonempty_wordCylinder (w : List (SchneiderSymbol p)) : (wordCylinder w).Nonempty :=
  ⟨wordBranch w 0, wordBranch_mem_wordCylinder w 0⟩
/-- `wordCylinder w` equals `Metric.closedBall (wordBranch w 0) (p ^ (-(wordSumA w + 1)))`. -/
theorem wordCylinder_eq_closedBall_wordBranch_zero (w : List (SchneiderSymbol p)) : wordCylinder w =
      Metric.closedBall (wordBranch w 0) ((p : ℝ) ^ (-(wordSumA w + 1 : ℤ))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  induction w with
  | nil =>
    simpa [wordBranch_nil, wordSumA_nil] using
      (closedBall_zpow_neg_one_eq_univ (0 : ↥(IsLocalRing.maximalIdeal ℤ_[p]))).symm
  | cons s w ih =>
    rw [wordCylinder_eq_range_wordBranch]; ext y
    simp only [Set.mem_range, wordBranch_cons, Metric.mem_closedBall]; constructor
    · rintro ⟨z, rfl⟩
      rw [dist_invBranch, dist_wordBranch, wordSumA_cons,
        show -(((s.1.1 + wordSumA w : ℕ) : ℤ) + 1) =
          -(s.1.1 : ℤ) + (-(wordSumA w : ℤ) + -1) by omega,
        zpow_add₀ hp0.ne', zpow_add₀ hp0.ne', zpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (dist_le_inv z 0) (zpow_nonneg hp0.le _)) (zpow_nonneg hp0.le _)
    · intro hy
      have hy_s : y ∈ cylinder1 s := by
        rw [cylinder1_eq_closedBall_invBranch_zero, Metric.mem_closedBall]
        refine (IsUltrametricDist.dist_triangle_max _ (invBranch s (wordBranch w 0)) _).trans
          (max_le (hy.trans (zpow_le_zpow_right₀ hp1.le (by simp [wordSumA_cons]; omega))) ?_)
        rw [dist_invBranch, show (-(s.1.1 + 1 : ℤ)) = -(s.1.1 : ℤ) + -1 by omega,
          zpow_add₀ hp0.ne', zpow_neg_one]
        exact mul_le_mul_of_nonneg_left (dist_le_inv _ _) (zpow_nonneg hp0.le _)
      obtain ⟨z', rfl⟩ := cylinder1_eq_range_invBranch s ▸ hy_s
      rw [dist_invBranch, wordSumA_cons, show -(((s.1.1 + wordSumA w : ℕ) : ℤ) + 1) =
          -(s.1.1 : ℤ) + -((wordSumA w : ℤ) + 1) by omega, zpow_add₀ hp0.ne'] at hy
      have hz' : z' ∈ wordCylinder w := ih.symm ▸
        Metric.mem_closedBall.mpr ((mul_le_mul_iff_right₀ (zpow_pos hp0 _)).mp hy)
      obtain ⟨z, rfl⟩ := wordCylinder_eq_range_wordBranch w ▸ hz'; exact ⟨z, rfl⟩
/-- Ultrametric closed-ball identity for `x ∈ wordCylinder w`. -/
theorem wordCylinder_eq_closedBall {w : List (SchneiderSymbol p)}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ wordCylinder w) :
    wordCylinder w = Metric.closedBall x ((p : ℝ) ^ (-(wordSumA w + 1 : ℤ))) := by
  rw [wordCylinder_eq_closedBall_wordBranch_zero] at hx ⊢
  exact IsUltrametricDist.closedBall_eq_of_mem hx
/-- Ultrametric open-ball identity for `x ∈ wordCylinder w`. -/
theorem wordCylinder_eq_ball {w : List (SchneiderSymbol p)}
    {x : ↥(IsLocalRing.maximalIdeal ℤ_[p])} (hx : x ∈ wordCylinder w) :
    wordCylinder w = Metric.ball x ((p : ℝ) ^ (-(wordSumA w : ℤ))) := by
  rw [ball_zpow_neg_eq_closedBall, ← wordCylinder_eq_closedBall hx]
/-- Every finite-word cylinder `wordCylinder w` is clopen. -/
theorem isClopen_wordCylinder (w : List (SchneiderSymbol p)) : IsClopen (wordCylinder w) := by
  rw [wordCylinder_eq_closedBall_wordBranch_zero]; exact ⟨Metric.isClosed_closedBall,
    IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_pos.mpr hp.out.pos).ne')⟩
theorem isOpen_wordCylinder (w : List (SchneiderSymbol p)) : IsOpen (wordCylinder w) :=
  (isClopen_wordCylinder w).isOpen
theorem isClosed_wordCylinder (w : List (SchneiderSymbol p)) : IsClosed (wordCylinder w) :=
  (isClopen_wordCylinder w).isClosed
theorem isCompact_wordCylinder (w : List (SchneiderSymbol p)) : IsCompact (wordCylinder w) :=
  (isClosed_wordCylinder w).isCompact
theorem measurableSet_wordCylinder (w : List (SchneiderSymbol p)) :
    MeasurableSet (wordCylinder w) := (isClosed_wordCylinder w).measurableSet
/-- Distinct finite words of the same length have disjoint cylinders. -/
theorem disjoint_wordCylinder_of_length_eq {w₁ w₂ : List (SchneiderSymbol p)}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (wordCylinder w₁) (wordCylinder w₂) := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons s₁ w₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons s₂ w₂ =>
      rw [wordCylinder_cons, wordCylinder_cons]
      by_cases hs : s₁ = s₂
      · subst hs; exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ Set.disjoint_left.mp
          (ih (Nat.succ.inj hlen) fun h ↦ hne (congrArg (s₁ :: ·) h)) hx₁.2 hx₂.2
      · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
          Set.disjoint_left.mp (disjoint_cylinder1 hs) hx₁.1 hx₂.1
/-- Exact extended-metric diameter of `wordCylinder w`. -/
theorem ediam_wordCylinder (w : List (SchneiderSymbol p)) :
    ediam (wordCylinder w) = ENNReal.ofReal ((p : ℝ) ^ (-(wordSumA w + 1 : ℤ))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  refine le_antisymm (wordCylinder_eq_closedBall_wordBranch_zero w ▸
    ediam_closedBall_le_ofReal _ (zpow_nonneg hp0.le _)) ?_
  let pElem : ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
    ⟨(p : ℤ_[p]), by rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]⟩
  have hdist : dist (wordBranch w pElem) (wordBranch w 0) = (p : ℝ) ^ (-(wordSumA w + 1 : ℤ)) := by
    rw [dist_wordBranch, dist_maximalIdeal_eq]
    simp only [ZeroMemClass.coe_zero, sub_zero, pElem, PadicInt.norm_p]
    rw [show -((wordSumA w : ℤ) + 1) = -(wordSumA w : ℤ) + -1 by omega, zpow_add₀ hp0.ne',
      zpow_neg_one]
  rw [← hdist, ← edist_dist]; exact edist_le_ediam_of_mem (wordBranch_mem_wordCylinder w pElem)
    (wordBranch_mem_wordCylinder w 0)
/-- Exact metric diameter of `wordCylinder w`. -/
theorem diam_wordCylinder (w : List (SchneiderSymbol p)) :
    Metric.diam (wordCylinder w) = (p : ℝ) ^ (-(wordSumA w + 1 : ℤ)) := by
  rw [Metric.diam, ediam_wordCylinder,
    ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_pos.mpr hp.out.pos).le _)]
/-- Exact Haar measure of `wordCylinder w`. -/
theorem padicHaar_wordCylinder (w : List (SchneiderSymbol p)) :
    padicHaar p (wordCylinder w) = ENNReal.ofReal ((p : ℝ) ^ (-(wordSumA w : ℤ))) := by
  rw [wordCylinder_eq_closedBall_wordBranch_zero, padicHaar_closedBall]
theorem padicHaar_real_wordCylinder (w : List (SchneiderSymbol p)) :
    (padicHaar p).real (wordCylinder w) = (p : ℝ) ^ (-(wordSumA w : ℤ)) := by
  rw [wordCylinder_eq_closedBall_wordBranch_zero, padicHaar_real_closedBall]

end WordCylinders

end Papers.arxiv_2601_05915
