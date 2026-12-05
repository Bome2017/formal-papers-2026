module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "Counterexamples to a
   dimension-free variant of Erdős's diameter conjecture for separated distances",
   arXiv:2604.15305, https://arxiv.org/abs/2604.15305. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_15305.FourierProfile
public import Papers.arxiv_2604_15305.SingerProfile

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Counterexamples and Asymptotic Diameter for Erdős's Separated-Distance Conjecture

This module formalizes the geometric constructions, asymptotic diameter evaluation, main
counterexample theorem, and remarks from Boon Suan Ho's note on `arXiv:2604.15305`:

- **Constructed configurations (`erdos670.tex`, Section 3 & \eqref{eq:diam-lambda})**:
  - `unscaledPointVec`, `unscaledPointSet`: embedding of the Singer difference set `D` into
    `EuclideanSpace ℝ (Fin (2 * N))` with folded one-frequency weights `W_r`, realizing pairwise
    distances `d_s = profileG ε (2π s / m)`.
  - `scaleFactor`, `scaledPointVec`, `scaledPointSet`, `counterexampleSet`: rescaling by
    `λ_m = 1 / (d_N - d_{N-1})` and isometric transport to `ℝ^{(q + 1)^2 - (q + 1)}`, proving
    `IsSeparatedDistances` (`\eqref{eq:sep-condition}`) and exact diameter `d_N / (d_N - d_{N-1})`.
- **Asymptotic diameter (`\label{prop:asymptotic-diameter}`, Section 4)**:
  `primePowAtTop`, `diam_scaledPointSet_div_m_tendsto`, `diam_counterexampleSet_tendsto_m`,
  `diam_counterexampleSet_tendsto_n_sq`, and `diam_counterexampleSet_isLittleO` establish
  `diam(X_m) = (1 - 8 ε / π^2 + o(1)) m = (1 - 8 ε / π^2 + o(1)) n^2` as `q → ∞` over prime
  powers for every `|ε| < π / 4`.
- **Main theorem and disproof (`\label{thm:main}`, Section 1 & Section 4)**:
  `cStar`, `main_theorem`, `counterexampleSet_primePow_mem`, and
  `not_dimensionFreeErdosDiameterConjecture` prove `c_* = 1 - 1 / π^2 = 0.89867... < 1` and
  refute `DimensionFreeErdosDiameterConjecture` (`\eqref{eq:erdos-conjecture}`).
- **Remarks (`erdos670.tex`, Section 5)**:
  `FixedDimErdosDiameterConjecture` (Remark 9, fixed-dimension open question) and
  `asymptoticConst_epsStar_eq`, `remark_epsStar_counterexample` (Remark 10, optimal
  one-frequency constant `1 - 8 ε_* / π^2 = (π + √(π^2 - 4)) / (2π) = 0.885589...`).

## Source correspondence

- `erdos670.tex` (`arXiv:2604.15305`):
  - Section 3 point sets and scaling (`erdos670.tex:201-205, 330-341`, `\eqref{eq:diam-lambda}`):
    `Papers.arxiv_2604_15305.unscaledPointVec`, `Papers.arxiv_2604_15305.unscaledPointSet`,
    `Papers.arxiv_2604_15305.scaleFactor`, `Papers.arxiv_2604_15305.scaledPointSet`,
    `Papers.arxiv_2604_15305.counterexampleSet`,
    `Papers.arxiv_2604_15305.isSeparatedDistances_scaledPointSet`,
    `Papers.arxiv_2604_15305.diam_scaledPointSet`.
  - `Proposition 8` (`\label{prop:asymptotic-diameter}`, `erdos670.tex:347-353`):
    `Papers.arxiv_2604_15305.primePowAtTop`,
    `Papers.arxiv_2604_15305.diam_counterexampleSet_tendsto_m`,
    `Papers.arxiv_2604_15305.diam_counterexampleSet_tendsto_n_sq`,
    `Papers.arxiv_2604_15305.diam_counterexampleSet_isLittleO`.
  - `Theorem 1` (`\label{thm:main}`, `erdos670.tex:89-104, 394-401`):
    `Papers.arxiv_2604_15305.cStar`, `Papers.arxiv_2604_15305.cStar_bounds`,
    `Papers.arxiv_2604_15305.main_theorem`,
    `Papers.arxiv_2604_15305.not_dimensionFreeErdosDiameterConjecture`.
  - `Remark 9` & `Remark 10` (`erdos670.tex:405-433`):
    `Papers.arxiv_2604_15305.FixedDimErdosDiameterConjecture`,
    `Papers.arxiv_2604_15305.asymptoticConst_epsStar_eq`,
    `Papers.arxiv_2604_15305.remark_epsStar_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15305

open Asymptotics Filter Finset Metric Real Set
open scoped Topology

/-! ### 1. Constructed Point Sets `Y_m` and `X_m` -/

/-- Embedding of `t : ZMod (singerM q)` in `ℝ^{2 N}` using folded weights
`foldedWeight ε (singerM q)`. -/
noncomputable def unscaledPointVec (ε : ℝ) (q : ℕ) (t : ZMod (singerM q)) :
    EuclideanSpace ℝ (Fin (2 * singerPairCount q)) :=
  cyclicProfileVec (foldedWeight ε (singerM q)) (singerM q) (singerPairCount q) t

lemma unscaledPointVec_def (ε : ℝ) (q : ℕ) (t : ZMod (singerM q)) :
    unscaledPointVec ε q t =
      cyclicProfileVec (foldedWeight ε (singerM q)) (singerM q) (singerPairCount q) t := by
  rw [unscaledPointVec]

lemma unscaledPointVec_apply (ε : ℝ) (q : ℕ) (t : ZMod (singerM q))
    (j : Fin (2 * singerPairCount q)) :
    unscaledPointVec ε q t j =
      cyclicProfileVec (foldedWeight ε (singerM q)) (singerM q) (singerPairCount q) t j := by
  rw [unscaledPointVec_def]

/-- Unscaled configuration `Y_m = {v_t : t ∈ D} ⊂ ℝ^{2 N}` for order `q` (`m = q^2 + q + 1`). -/
noncomputable def unscaledPointSet (ε : ℝ) (q : ℕ) :
    Finset (EuclideanSpace ℝ (Fin (2 * singerPairCount q))) :=
  (singerSet q).image (unscaledPointVec ε q)

lemma unscaledPointSet_def (ε : ℝ) (q : ℕ) :
    unscaledPointSet ε q = (singerSet q).image (unscaledPointVec ε q) := by
  rw [unscaledPointSet]

@[simp]
lemma mem_unscaledPointSet (ε : ℝ) (q : ℕ)
    (v : EuclideanSpace ℝ (Fin (2 * singerPairCount q))) :
    v ∈ unscaledPointSet ε q ↔ ∃ t ∈ singerSet q, unscaledPointVec ε q t = v := by
  rw [unscaledPointSet_def, Finset.mem_image]

/-- Grid distance `d_s = G(2π s / m)` for cyclic separation `s`. -/
@[expose] noncomputable def gridDist (ε : ℝ) (q s : ℕ) : ℝ :=
  profileG ε (2 * Real.pi * (s : ℝ) / (singerM q : ℝ))

lemma gridDist_def (ε : ℝ) (q s : ℕ) :
    gridDist ε q s = profileG ε (2 * Real.pi * (s : ℝ) / (singerM q : ℝ)) := rfl

lemma gridDist_nonneg (ε : ℝ) (q s : ℕ) : 0 ≤ gridDist ε q s := by
  rw [gridDist_def, profileG_def]
  exact Real.sqrt_nonneg _

lemma profileDist_foldedWeight_eq_gridDist (ε : ℝ) (q s : ℕ) :
    profileDist (foldedWeight ε (singerM q)) (singerM q) (singerPairCount q) s =
      gridDist ε q s := by
  rw [profileDist_def, gridDist_def, profileG_def,
    profileH_grid_eq_sum ε (singerM_eq_two_mul_add_one q) s]

lemma dist_unscaledPointVec_eq {ε : ℝ} (hε : ε ≤ 1) {q s : ℕ} {t u : ZMod (singerM q)}
    (h : t - u = (s : ZMod (singerM q)) ∨ t - u = -(s : ZMod (singerM q))) :
    dist (unscaledPointVec ε q t) (unscaledPointVec ε q u) = gridDist ε q s := by
  dsimp only [unscaledPointVec]
  rw [dist_cyclicProfileVec_eq (fun r _ ↦ foldedWeight_nonneg hε (singerM q) r) h,
    profileDist_foldedWeight_eq_gridDist]

lemma dist_unscaledPointVec_cyclicSep {ε : ℝ} (hε : ε ≤ 1) (q : ℕ) (t u : ZMod (singerM q)) :
    dist (unscaledPointVec ε q t) (unscaledPointVec ε q u) =
      gridDist ε q (cyclicSep (singerM q) t u) :=
  dist_unscaledPointVec_eq hε sub_eq_cyclicSep_or_neg

private lemma abs_lt_pi_div_four_le_one {ε : ℝ} (hε : |ε| < Real.pi / 4) : ε ≤ 1 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have h1 : ε ≤ |ε| := le_abs_self ε
  linarith

lemma gridDist_pos {ε : ℝ} (hε : |ε| < Real.pi / 4) {q s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ singerPairCount q) : 0 < gridDist ε q s := by
  rw [gridDist_def, profileG_def]
  have hmem := profileG_grid_mem_Ioo (singerM_eq_two_mul_add_one q) hs1 hs2
  exact Real.sqrt_pos.mpr (profileH_pos_of_mem_Ioc hε (Set.Ioo_subset_Ioc_self hmem))

lemma unscaledPointVec_injective {ε : ℝ} (hε : |ε| < Real.pi / 4) (q : ℕ) :
    Function.Injective (unscaledPointVec ε q) := by
  intro t u htu
  by_contra hne
  have hmem : cyclicSep (singerM q) t u ∈ Finset.Icc 1 (singerPairCount q) := by
    rw [singerPairCount_def]
    exact cyclicSep_mem_Icc (singerM_odd q) hne
  rw [Finset.mem_Icc] at hmem
  have hd_pos : 0 < gridDist ε q (cyclicSep (singerM q) t u) := gridDist_pos hε hmem.1 hmem.2
  have hd_zero : dist (unscaledPointVec ε q t) (unscaledPointVec ε q u) = 0 := by
    rw [htu, dist_self]
  rw [dist_unscaledPointVec_cyclicSep (abs_lt_pi_div_four_le_one hε)] at hd_zero
  linarith

lemma card_unscaledPointSet {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    #(unscaledPointSet ε q) = q + 1 := by
  rw [unscaledPointSet, Finset.card_image_of_injective _ (unscaledPointVec_injective hε q),
    card_singerSet hq]

/-- Multiset of pairwise distances of `unscaledPointSet ε q` equals `{d_1, ..., d_N}`. -/
theorem pairwiseDistances_unscaledPointSet_multiset {ε : ℝ} (hε : ε ≤ 1) {q : ℕ}
    (hq : IsPrimePow q) :
    ((singerSet q).powersetCard 2).val.map (pairDistOn (unscaledPointVec ε q)) =
      (Finset.Icc 1 (singerPairCount q)).val.map (gridDist ε q) := by
  have h1 := pairwiseDistances_multiset_eq (isDifferenceSet_singerSet hq)
    (fun r _ ↦ foldedWeight_nonneg hε (singerM q) r)
  have hfun : profileDist (foldedWeight ε (singerM q)) (singerM q) (singerPairCount q) =
      gridDist ε q := funext fun s ↦ profileDist_foldedWeight_eq_gridDist ε q s
  rw [hfun] at h1
  exact h1

/-- Scaling factor `λ_m = 1 / (d_N - d_{N-1})`. -/
@[expose] noncomputable def scaleFactor (ε : ℝ) (q : ℕ) : ℝ :=
  1 / (gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1))

lemma scaleFactor_def (ε : ℝ) (q : ℕ) :
    scaleFactor ε q =
      1 / (gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1)) := rfl

lemma scaleFactor_pos {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    0 < scaleFactor ε q := by
  rw [scaleFactor_def]
  have hN : 3 ≤ singerPairCount q := singerPairCount_ge_three hq
  have hlt : gridDist ε q (singerPairCount q - 1) < gridDist ε q (singerPairCount q) :=
    profileG_grid_strictMono hε (singerM_eq_two_mul_add_one q) (by omega) le_rfl (by omega)
  exact one_div_pos.mpr (sub_pos.mpr hlt)

/-- Rescaled point `λ_m • v_t` in `ℝ^{2 N}`. -/
noncomputable def scaledPointVec (ε : ℝ) (q : ℕ) (t : ZMod (singerM q)) :
    EuclideanSpace ℝ (Fin (2 * singerPairCount q)) :=
  scaleFactor ε q • unscaledPointVec ε q t

lemma scaledPointVec_def (ε : ℝ) (q : ℕ) (t : ZMod (singerM q)) :
    scaledPointVec ε q t = scaleFactor ε q • unscaledPointVec ε q t := by
  rw [scaledPointVec]

lemma scaledPointVec_apply (ε : ℝ) (q : ℕ) (t : ZMod (singerM q))
    (j : Fin (2 * singerPairCount q)) :
    scaledPointVec ε q t j = scaleFactor ε q * unscaledPointVec ε q t j := by
  rw [scaledPointVec_def]
  rfl

/-- Rescaled configuration `X_m = λ_m Y_m ⊂ ℝ^{2 N}`. -/
noncomputable def scaledPointSet (ε : ℝ) (q : ℕ) :
    Finset (EuclideanSpace ℝ (Fin (2 * singerPairCount q))) :=
  (singerSet q).image (scaledPointVec ε q)

lemma scaledPointSet_def (ε : ℝ) (q : ℕ) :
    scaledPointSet ε q = (singerSet q).image (scaledPointVec ε q) := by
  rw [scaledPointSet]

@[simp]
lemma mem_scaledPointSet (ε : ℝ) (q : ℕ) (v : EuclideanSpace ℝ (Fin (2 * singerPairCount q))) :
    v ∈ scaledPointSet ε q ↔ ∃ t ∈ singerSet q, scaledPointVec ε q t = v := by
  rw [scaledPointSet_def, Finset.mem_image]

lemma scaledPointSet_eq_image_smul (ε : ℝ) (q : ℕ) :
    scaledPointSet ε q = (unscaledPointSet ε q).image (fun v ↦ scaleFactor ε q • v) := by
  rw [scaledPointSet, unscaledPointSet, Finset.image_image]
  rfl

lemma scaledPointVec_injective {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    Function.Injective (scaledPointVec ε q) := by
  have hlam : scaleFactor ε q ≠ 0 := (scaleFactor_pos hε hq).ne'
  intro t u htu
  exact unscaledPointVec_injective hε q (smul_right_injective _ hlam htu)

lemma card_scaledPointSet {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    #(scaledPointSet ε q) = q + 1 := by
  rw [scaledPointSet, Finset.card_image_of_injective _ (scaledPointVec_injective hε hq),
    card_singerSet hq]

lemma dist_scaledPointVec_eq {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q)
    (t u : ZMod (singerM q)) :
    dist (scaledPointVec ε q t) (scaledPointVec ε q u) =
      scaleFactor ε q * gridDist ε q (cyclicSep (singerM q) t u) := by
  rw [scaledPointVec, scaledPointVec, dist_smul₀, Real.norm_of_nonneg (scaleFactor_pos hε hq).le,
    dist_unscaledPointVec_cyclicSep (abs_lt_pi_div_four_le_one hε)]

/-- The rescaled set `X_m` has mutually `1`-separated pairwise distances whenever
`0 < ε ≤ ε_*` and `q` is a prime power. -/
theorem isSeparatedDistances_scaledPointSet {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar)
    {q : ℕ} (hq : IsPrimePow q) : IsSeparatedDistances (scaledPointSet ε q) := by
  have hε_abs : |ε| < Real.pi / 4 :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], hε.trans_lt epsStar_lt_pi_div_four⟩
  have hN : 3 ≤ singerPairCount q := singerPairCount_ge_three hq
  have hlam_pos : 0 < scaleFactor ε q := scaleFactor_pos hε_abs hq
  intro x hx y hy hxy x' hx' y' hy' hxy' hneq
  rw [scaledPointSet, Finset.mem_image] at hx hy hx' hy'
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  rcases hx' with ⟨a', ha', rfl⟩
  rcases hy' with ⟨b', hb', rfl⟩
  have hab : a ≠ b := fun h ↦ hxy (congrArg _ h)
  have hab' : a' ≠ b' := fun h ↦ hxy' (congrArg _ h)
  have hpair_ne : ({a, b} : Finset (ZMod (singerM q))) ≠ {a', b'} := by
    intro heq
    have ha_mem : a ∈ ({a', b'} : Finset (ZMod (singerM q))) := heq ▸ mem_insert_self a {b}
    have hb_mem : b ∈ ({a', b'} : Finset (ZMod (singerM q))) :=
      heq ▸ mem_insert_of_mem (mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with h1 | h2
    · exact hab h1.symm
    · exact hneq (Or.inl ⟨rfl, congrArg _ h2⟩)
    · exact hneq (Or.inr ⟨rfl, congrArg _ h1⟩)
    · exact hab h2.symm
  set s : ℕ := cyclicSep (singerM q) a b
  set s' : ℕ := cyclicSep (singerM q) a' b'
  have hs_mem : s ∈ Finset.Icc 1 (singerPairCount q) := by
    rw [singerPairCount_def]; exact cyclicSep_mem_Icc (singerM_odd q) hab
  have hs'_mem : s' ∈ Finset.Icc 1 (singerPairCount q) := by
    rw [singerPairCount_def]; exact cyclicSep_mem_Icc (singerM_odd q) hab'
  have hss' : s ≠ s' := by
    intro hseq
    have huniq := separations_unique (isDifferenceSet_singerSet hq) hs_mem
    have h1 : ({a, b} : Finset (ZMod (singerM q))) ∈ (singerSet q).powersetCard 2 ∧
        HasPairSeparation ({a, b} : Finset (ZMod (singerM q))) s :=
      ⟨mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩,
        card_pair hab⟩, hasPairSeparation_cyclicSep hab⟩
    have h2 : ({a', b'} : Finset (ZMod (singerM q))) ∈ (singerSet q).powersetCard 2 ∧
        HasPairSeparation ({a', b'} : Finset (ZMod (singerM q))) s :=
      ⟨mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
          ⟨ha', Finset.singleton_subset_iff.mpr hb'⟩, card_pair hab'⟩,
        hseq ▸ hasPairSeparation_cyclicSep hab'⟩
    exact hpair_ne (huniq.unique h1 h2)
  rw [dist_scaledPointVec_eq hε_abs hq, dist_scaledPointVec_eq hε_abs hq]
  have hgap : gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1) ≤
      |gridDist ε q s - gridDist ε q s'| := by
    rw [Finset.mem_Icc] at hs_mem hs'_mem
    rcases lt_or_gt_of_ne hss' with hlt | hgt
    · have hsm := profileG_grid_smallest_gap hε0 hε (singerM_eq_two_mul_add_one q) (by omega)
        hs_mem.1 hlt hs'_mem.2
      rw [gridDist_def, gridDist_def, gridDist_def, gridDist_def]
      exact hsm.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hsm := profileG_grid_smallest_gap hε0 hε (singerM_eq_two_mul_add_one q) (by omega)
        hs'_mem.1 hgt hs_mem.2
      rw [gridDist_def, gridDist_def, gridDist_def, gridDist_def]
      exact hsm.trans (le_abs_self _)
  have hdiff_pos : 0 < gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1) := by
    have hlt := profileG_grid_strictMono hε_abs (singerM_eq_two_mul_add_one q)
      (by omega : 1 ≤ singerPairCount q - 1) le_rfl (by omega)
    exact sub_pos.mpr hlt
  have hmul_abs : |scaleFactor ε q * gridDist ε q s - scaleFactor ε q * gridDist ε q s'| =
      scaleFactor ε q * |gridDist ε q s - gridDist ε q s'| := by
    rw [← mul_sub, abs_mul, abs_of_pos hlam_pos]
  rw [hmul_abs]
  calc
    (1 : ℝ) = scaleFactor ε q *
        (gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1)) := by
      rw [scaleFactor_def, one_div_mul_cancel hdiff_pos.ne']
    _ ≤ scaleFactor ε q * |gridDist ε q s - gridDist ε q s'| :=
      mul_le_mul_of_nonneg_left hgap hlam_pos.le

/-- Exact diameter formula for the rescaled configuration: `diam(X_m) = d_N / (d_N - d_{N-1})`. -/
theorem diam_scaledPointSet {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    Metric.diam (scaledPointSet ε q : Set (EuclideanSpace ℝ (Fin (2 * singerPairCount q)))) =
      gridDist ε q (singerPairCount q) /
        (gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1)) := by
  have hN : 3 ≤ singerPairCount q := singerPairCount_ge_three hq
  have hlam_pos : 0 < scaleFactor ε q := scaleFactor_pos hε hq
  have htarget :
      scaleFactor ε q * gridDist ε q (singerPairCount q) =
        gridDist ε q (singerPairCount q) /
          (gridDist ε q (singerPairCount q) - gridDist ε q (singerPairCount q - 1)) := by
    rw [scaleFactor_def, one_div_mul_eq_div]
  rw [← htarget]
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le
      (mul_nonneg hlam_pos.le (gridDist_nonneg _ _ _)) fun x hx y hy ↦ ?_
    rw [Finset.mem_coe, scaledPointSet, Finset.mem_image] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    by_cases hab : a = b
    · subst hab
      rw [dist_self]
      exact mul_nonneg hlam_pos.le (gridDist_nonneg _ _ _)
    · rw [dist_scaledPointVec_eq hε hq]
      have hmem : cyclicSep (singerM q) a b ∈ Finset.Icc 1 (singerPairCount q) := by
        rw [singerPairCount_def]
        exact cyclicSep_mem_Icc (singerM_odd q) hab
      rw [Finset.mem_Icc] at hmem
      have hle : gridDist ε q (cyclicSep (singerM q) a b) ≤ gridDist ε q (singerPairCount q) := by
        rcases eq_or_lt_of_le hmem.2 with heq | hlt
        · rw [heq]
        · exact (profileG_grid_strictMono hε (singerM_eq_two_mul_add_one q)
            hmem.1 le_rfl hlt).le
      exact mul_le_mul_of_nonneg_left hle hlam_pos.le
  · have hN_mem : singerPairCount q ∈ Finset.Icc 1 (singerPairCount q) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rcases (separations_unique (isDifferenceSet_singerSet hq) hN_mem).exists with
      ⟨P, hPmem, hPsep⟩
    rcases hPsep with ⟨a, b, hab, rfl, hsub⟩
    rw [Finset.mem_powersetCard] at hPmem
    have ha : a ∈ singerSet q := hPmem.1 (mem_insert_self a {b})
    have hb : b ∈ singerSet q := hPmem.1 (mem_insert_of_mem (mem_singleton_self b))
    have hxa : scaledPointVec ε q a ∈ (scaledPointSet ε q : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    have hxb : scaledPointVec ε q b ∈ (scaledPointSet ε q : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
    have hsep_eq : cyclicSep (singerM q) a b = singerPairCount q :=
      cyclicSep_eq_of_sub_eq (by omega) (by rw [singerPairCount_def]) hsub
    have hdist : dist (scaledPointVec ε q a) (scaledPointVec ε q b) =
        scaleFactor ε q * gridDist ε q (singerPairCount q) := by
      rw [dist_scaledPointVec_eq hε hq, hsep_eq]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (scaledPointSet ε q).finite_toSet.isBounded hxa hxb

/-- Canonical linear isometry equivalence identifying `ℝ^{2 N}` with `ℝ^{(q+1)^2 - (q+1)}`. -/
noncomputable def counterexampleEquiv (q : ℕ) :
    EuclideanSpace ℝ (Fin (2 * singerPairCount q)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul_singerPairCount_eq q))

lemma counterexampleEquiv_def (q : ℕ) :
    counterexampleEquiv q =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (two_mul_singerPairCount_eq q)) := by
  rw [counterexampleEquiv]

lemma counterexampleEquiv_apply (q : ℕ) (v : EuclideanSpace ℝ (Fin (2 * singerPairCount q)))
    (i : Fin ((q + 1) ^ 2 - (q + 1))) :
    counterexampleEquiv q v i = v ((finCongr (two_mul_singerPairCount_eq q)).symm i) := by
  rw [counterexampleEquiv_def]
  rfl

/-- Counterexample configuration `X_n ⊂ ℝ^{n^2 - n}` (`n = q + 1`) transported via
`counterexampleEquiv q`. -/
noncomputable def counterexampleSet (ε : ℝ) (q : ℕ) :
    Finset (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1)))) :=
  (scaledPointSet ε q).image (counterexampleEquiv q)

lemma counterexampleSet_def (ε : ℝ) (q : ℕ) :
    counterexampleSet ε q = (scaledPointSet ε q).image (counterexampleEquiv q) := by
  rw [counterexampleSet]

@[simp]
lemma mem_counterexampleSet (ε : ℝ) (q : ℕ)
    (x : EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1)))) :
    x ∈ counterexampleSet ε q ↔ ∃ v ∈ scaledPointSet ε q, counterexampleEquiv q v = x := by
  rw [counterexampleSet_def, Finset.mem_image]

lemma card_counterexampleSet {ε : ℝ} (hε : |ε| < Real.pi / 4) {q : ℕ} (hq : IsPrimePow q) :
    #(counterexampleSet ε q) = q + 1 := by
  rw [counterexampleSet, Finset.card_image_of_injective _ (counterexampleEquiv q).injective,
    card_scaledPointSet hε hq]

lemma isSeparatedDistances_counterexampleSet {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar)
    {q : ℕ} (hq : IsPrimePow q) : IsSeparatedDistances (counterexampleSet ε q) := by
  have hsep := isSeparatedDistances_scaledPointSet hε0 hε hq
  intro x hx y hy hxy x' hx' y' hy' hxy' hneq
  rw [counterexampleSet, Finset.mem_image] at hx hy hx' hy'
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rcases hx' with ⟨u', hu', rfl⟩
  rcases hy' with ⟨v', hv', rfl⟩
  have huv : u ≠ v := fun h ↦ hxy (congrArg _ h)
  have huv' : u' ≠ v' := fun h ↦ hxy' (congrArg _ h)
  have hneq' : ¬ ((u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hneq (Or.inl ⟨rfl, rfl⟩)
    · exact hneq (Or.inr ⟨rfl, rfl⟩)
  rw [(counterexampleEquiv q).dist_map, (counterexampleEquiv q).dist_map]
  exact hsep u hu v hv huv u' hu' v' hv' huv' hneq'

lemma diam_counterexampleSet_eq_scaledPointSet (ε : ℝ) (q : ℕ) :
    Metric.diam
        (counterexampleSet ε q : Set (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))))) =
      Metric.diam
        (scaledPointSet ε q : Set (EuclideanSpace ℝ (Fin (2 * singerPairCount q)))) := by
  rw [counterexampleSet, Finset.coe_image]
  exact (counterexampleEquiv q).isometry.diam_image _

/-! ### 2. Asymptotic Diameter Evaluation -/

/-- General one-frequency asymptotic constant `1 - 8 ε / π^2`. -/
@[expose] noncomputable def asymptoticConst (ε : ℝ) : ℝ :=
  1 - 8 * ε / Real.pi ^ 2

lemma asymptoticConst_def (ε : ℝ) : asymptoticConst ε = 1 - 8 * ε / Real.pi ^ 2 := rfl

/-- Baseline asymptotic constant `c_* = 1 - 1 / π^2`. -/
@[expose] noncomputable def cStar : ℝ :=
  1 - 1 / Real.pi ^ 2

lemma cStar_def : cStar = 1 - 1 / Real.pi ^ 2 := rfl

lemma asymptoticConst_eps0 : asymptoticConst eps0 = cStar := by
  rw [asymptoticConst_def, eps0_def, cStar_def]
  ring

lemma cStar_lt_one : cStar < 1 := by
  rw [cStar_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith [one_div_pos.mpr (sq_pos_of_pos hpi)]

/-- Numerical bounds `0.89867 < c_* < 0.89868`. -/
theorem cStar_bounds : 0.89867 < cStar ∧ cStar < 0.89868 := by
  rw [cStar_def]
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  constructor
  · have h1 : 1 < 0.10133 * Real.pi ^ 2 := by nlinarith
    have h2 : 1 / Real.pi ^ 2 < 0.10133 := (div_lt_iff₀ hsq_pos).mpr h1
    linarith
  · have h1 : 0.10132 * Real.pi ^ 2 < 1 := by nlinarith
    have h2 : 0.10132 < 1 / Real.pi ^ 2 := (lt_div_iff₀ hsq_pos).mpr h1
    linarith

/-- Filter of prime powers tending to infinity: `atTop ⊓ 𝓟 {q | IsPrimePow q}`. -/
@[expose] noncomputable def primePowAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q}

lemma primePowAtTop_def :
    primePowAtTop = Filter.atTop ⊓ Filter.principal {q : ℕ | IsPrimePow q} := rfl

lemma mem_primePowAtTop_iff {s : Set ℕ} :
    s ∈ primePowAtTop ↔ ∃ N : ℕ, ∀ q ≥ N, IsPrimePow q → q ∈ s := by
  simp only [primePowAtTop_def, Filter.mem_inf_principal, Filter.mem_atTop_sets,
    Set.mem_ofPred_eq]

lemma eventually_primePowAtTop_iff {P : ℕ → Prop} :
    (∀ᶠ q : ℕ in primePowAtTop, P q) ↔ ∃ N : ℕ, ∀ q ≥ N, IsPrimePow q → P q :=
  mem_primePowAtTop_iff

lemma eventually_isPrimePow_primePowAtTop : ∀ᶠ q : ℕ in primePowAtTop, IsPrimePow q :=
  Filter.mem_inf_of_right (Filter.mem_principal_self _)

/-- Characterization of filter convergence along `primePowAtTop`. -/
theorem tendsto_primePowAtTop_iff {α : Type*} {f : ℕ → α} {l : Filter α} :
    Tendsto f primePowAtTop l ↔ ∀ s ∈ l, ∃ N : ℕ, ∀ q ≥ N, IsPrimePow q → f q ∈ s :=
  forall₂_congr fun _ _ ↦ mem_primePowAtTop_iff

/-- Any sequence of prime powers tending to infinity pulls back `primePowAtTop` limits to
`atTop`. -/
theorem tendsto_comp_primePowAtTop {α : Type*} {f : ℕ → α} {l : Filter α}
    (hf : Tendsto f primePowAtTop l) {q : ℕ → ℕ} (hq_top : Tendsto q atTop atTop)
    (hq_pp : ∀ k : ℕ, IsPrimePow (q k)) :
    Tendsto (fun k ↦ f (q k)) atTop l := by
  refine hf.comp ?_
  rw [primePowAtTop_def, Filter.tendsto_inf, Filter.tendsto_principal]
  exact ⟨hq_top, Filter.Eventually.of_forall hq_pp⟩

/-- The filter `primePowAtTop` of arbitrarily large prime powers is nontrivial (`NeBot`). -/
instance instNeBotPrimePowAtTop : Filter.NeBot primePowAtTop := by
  rw [primePowAtTop, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨a, ha⟩
  rcases Nat.exists_infinite_primes a with ⟨p, hap, hp⟩
  exact ⟨p, ha p hap, hp.isPrimePow⟩

/-- For every `|ε| < π / 4`, `diam(X_m) / m → 1 - 8 ε / π^2` as `q → ∞` along prime powers. -/
theorem diam_scaledPointSet_div_m_tendsto {ε : ℝ} (hε : |ε| < Real.pi / 4) :
    Tendsto
      (fun q : ℕ ↦
        Metric.diam
          (scaledPointSet ε q : Set (EuclideanSpace ℝ (Fin (2 * singerPairCount q)))) /
          (singerM q : ℝ))
      primePowAtTop (nhds (asymptoticConst ε)) := by
  have hm_top : Tendsto (fun q : ℕ ↦ (singerM q : ℝ)) primePowAtTop atTop := by
    refine tendsto_atTop_mono (fun q ↦ ?_)
      ((tendsto_natCast_atTop_atTop).mono_left inf_le_left)
    exact_mod_cast (by rw [singerM_def]; omega : q ≤ singerM q)
  have hinv_m : Tendsto (fun q : ℕ ↦ (singerM q : ℝ)⁻¹) primePowAtTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hm_top
  let θN : ℕ → ℝ := fun q ↦ 2 * Real.pi * (singerPairCount q : ℝ) / (singerM q : ℝ)
  let θN1 : ℕ → ℝ := fun q ↦ 2 * Real.pi * ((singerPairCount q - 1 : ℕ) : ℝ) / (singerM q : ℝ)
  have hθN_eq : ∀ q : ℕ, 1 ≤ singerPairCount q →
      θN q = Real.pi - Real.pi / (singerM q : ℝ) := by
    intro q _
    have hm : singerM q = 2 * singerPairCount q + 1 := singerM_eq_two_mul_add_one q
    have hm_pos : (0 : ℝ) < (singerM q : ℝ) := by exact_mod_cast (by omega : 0 < singerM q)
    dsimp [θN]
    have h2N : (2 : ℝ) * (singerPairCount q : ℝ) = (singerM q : ℝ) - 1 := by
      have hcast : (2 * singerPairCount q + 1 : ℝ) = (singerM q : ℝ) := by exact_mod_cast hm.symm
      linarith
    calc
      2 * Real.pi * (singerPairCount q : ℝ) / (singerM q : ℝ)
          = Real.pi * (2 * (singerPairCount q : ℝ)) / (singerM q : ℝ) := by ring
      _ = Real.pi * ((singerM q : ℝ) - 1) / (singerM q : ℝ) := by rw [h2N]
      _ = Real.pi - Real.pi / (singerM q : ℝ) := by field_simp
  have hθN1_eq : ∀ q : ℕ, 2 ≤ singerPairCount q →
      θN1 q = Real.pi - 3 * Real.pi / (singerM q : ℝ) := by
    intro q hN2
    have hm : singerM q = 2 * singerPairCount q + 1 := singerM_eq_two_mul_add_one q
    have hm_pos : (0 : ℝ) < (singerM q : ℝ) := by exact_mod_cast (by omega : 0 < singerM q)
    dsimp [θN1]
    have h2N1 : (2 : ℝ) * ((singerPairCount q - 1 : ℕ) : ℝ) = (singerM q : ℝ) - 3 := by
      have hnat : 2 * (singerPairCount q - 1) + 3 = singerM q := by omega
      have hcast : ((2 * (singerPairCount q - 1) + 3 : ℕ) : ℝ) = (singerM q : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    calc
      2 * Real.pi * ((singerPairCount q - 1 : ℕ) : ℝ) / (singerM q : ℝ)
          = Real.pi * (2 * ((singerPairCount q - 1 : ℕ) : ℝ)) / (singerM q : ℝ) := by ring
      _ = Real.pi * ((singerM q : ℝ) - 3) / (singerM q : ℝ) := by rw [h2N1]
      _ = Real.pi - 3 * Real.pi / (singerM q : ℝ) := by field_simp
  have hprime_ev : ∀ᶠ q : ℕ in primePowAtTop, IsPrimePow q :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hθN_tend : Tendsto θN primePowAtTop (nhds Real.pi) := by
    have hlim : Tendsto (fun q : ℕ ↦ Real.pi - Real.pi * (singerM q : ℝ)⁻¹)
        primePowAtTop (nhds Real.pi) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_m)
    refine hlim.congr' ?_
    filter_upwards [hprime_ev] with q hq
    have hN3 := singerPairCount_ge_three hq
    rw [hθN_eq q (by omega), div_eq_mul_inv]
  have hθN1_tend : Tendsto θN1 primePowAtTop (nhds Real.pi) := by
    have hlim : Tendsto (fun q : ℕ ↦ Real.pi - 3 * Real.pi * (singerM q : ℝ)⁻¹)
        primePowAtTop (nhds Real.pi) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_m)
    refine hlim.congr' ?_
    filter_upwards [hprime_ev] with q hq
    have hN3 := singerPairCount_ge_three hq
    rw [hθN1_eq q (by omega), div_eq_mul_inv]
  let g0 : ℝ → ℝ := fun t ↦ Real.sqrt (profileHClosed ε t)
  let g1 : ℝ → ℝ := fun t ↦ (Real.pi / 4 - ε * Real.sin t) / (2 * Real.sqrt (profileHClosed ε t))
  have hmvt : ∀ q : ℕ, IsPrimePow q → ∃ c ∈ Set.Ioo (θN1 q) (θN q),
      g1 c = (g0 (θN q) - g0 (θN1 q)) / (θN q - θN1 q) := by
    intro q hq
    have hN3 := singerPairCount_ge_three hq
    have hm_ge := singerM_ge_seven hq
    have hm_pos : (0 : ℝ) < (singerM q : ℝ) := by exact_mod_cast (by omega : 0 < singerM q)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt : θN1 q < θN q := by
      dsimp [θN1, θN]
      refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ (by positivity)) hm_pos
      exact_mod_cast (by omega : singerPairCount q - 1 < singerPairCount q)
    have hθN1_pos : 0 < θN1 q := by
      dsimp [θN1]
      exact div_pos
        (mul_pos (by positivity) (by exact_mod_cast (by omega : 0 < singerPairCount q - 1)))
        hm_pos
    have hcont : ContinuousOn g0 (Set.Icc (θN1 q) (θN q)) :=
      (Continuous.sqrt (by
        change Continuous fun t : ℝ ↦ Real.pi * t / 4 - ε * (1 - Real.cos t)
        fun_prop)).continuousOn
    have hderiv : ∀ x ∈ Set.Ioo (θN1 q) (θN q), HasDerivAt g0 (g1 x) x :=
      fun x hx ↦ hasDerivAt_profileGClosed hε (hθN1_pos.trans hx.1)
    exact exists_hasDerivAt_eq_slope g0 g1 hlt hcont hderiv
  let ξ : ℕ → ℝ := fun q ↦
    if hq : IsPrimePow q then (hmvt q hq).choose else Real.pi
  have hξ_tend : Tendsto ξ primePowAtTop (nhds Real.pi) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hθN1_tend hθN_tend ?_ ?_
    · filter_upwards [hprime_ev] with q hq
      dsimp [ξ]
      simp only [hq, ↓reduceDIte]
      exact (hmvt q hq).choose_spec.1.1.le
    · filter_upwards [hprime_ev] with q hq
      dsimp [ξ]
      simp only [hq, ↓reduceDIte]
      exact (hmvt q hq).choose_spec.1.2.le
  have hHpi_pos : 0 < profileHClosed ε Real.pi := profileHClosed_pos_of_pos hε Real.pi_pos
  have hg0_cont : ContinuousAt g0 Real.pi := by
    refine ContinuousAt.sqrt ?_
    change ContinuousAt (fun t : ℝ ↦ Real.pi * t / 4 - ε * (1 - Real.cos t)) Real.pi
    fun_prop
  have hg1_cont : ContinuousAt g1 Real.pi := by
    refine ContinuousAt.div ?_ (continuousAt_const.mul hg0_cont) ?_
    · fun_prop
    · exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hHpi_pos).ne'
  have hg0_tend : Tendsto (fun q ↦ g0 (θN q)) primePowAtTop (nhds (g0 Real.pi)) :=
    hg0_cont.tendsto.comp hθN_tend
  have hg1_tend : Tendsto (fun q ↦ g1 (ξ q)) primePowAtTop (nhds (g1 Real.pi)) :=
    hg1_cont.tendsto.comp hξ_tend
  have hden_ne : 2 * Real.pi * g1 Real.pi ≠ 0 := by
    have hsin : Real.sin Real.pi = 0 := Real.sin_pi
    have hsq_pos : 0 < Real.sqrt (profileHClosed ε Real.pi) := Real.sqrt_pos.mpr hHpi_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [g1]
    rw [hsin, mul_zero, sub_zero]
    positivity
  have hquot_tend : Tendsto (fun q ↦ g0 (θN q) / (2 * Real.pi * g1 (ξ q)))
      primePowAtTop (nhds (g0 Real.pi / (2 * Real.pi * g1 Real.pi))) :=
    hg0_tend.div (tendsto_const_nhds.mul hg1_tend) hden_ne
  have hlim_eq : g0 Real.pi / (2 * Real.pi * g1 Real.pi) = asymptoticConst ε := by
    dsimp [g0, g1]
    have hsin : Real.sin Real.pi = 0 := Real.sin_pi
    have hsq : Real.sqrt (profileHClosed ε Real.pi) ^ 2 = profileHClosed ε Real.pi :=
      Real.sq_sqrt hHpi_pos.le
    have hsqrt_ne : Real.sqrt (profileHClosed ε Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hHpi_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hsin, mul_zero, sub_zero]
    calc
      Real.sqrt (profileHClosed ε Real.pi) /
          (2 * Real.pi * (Real.pi / 4 / (2 * Real.sqrt (profileHClosed ε Real.pi))))
          = 4 * Real.sqrt (profileHClosed ε Real.pi) ^ 2 / Real.pi ^ 2 := by
            field_simp
      _ = 4 * profileHClosed ε Real.pi / Real.pi ^ 2 := by rw [hsq]
      _ = 4 * (Real.pi * Real.pi / 4 - ε * (1 - Real.cos Real.pi)) / Real.pi ^ 2 := by
            rw [profileHClosed_def]
      _ = 1 - 8 * ε / Real.pi ^ 2 := by
            rw [Real.cos_pi]; field_simp; ring
      _ = asymptoticConst ε := (asymptoticConst_def ε).symm
  rw [hlim_eq] at hquot_tend
  refine hquot_tend.congr' ?_
  filter_upwards [hprime_ev] with q hq
  have hN3 := singerPairCount_ge_three hq
  have hm_ge := singerM_ge_seven hq
  have hm_pos : (0 : ℝ) < (singerM q : ℝ) := by exact_mod_cast (by omega : 0 < singerM q)
  have hmemN := profileG_grid_mem_Ioo (singerM_eq_two_mul_add_one q)
    (by omega : 1 ≤ singerPairCount q) le_rfl
  have hmemN1 := profileG_grid_mem_Ioo (singerM_eq_two_mul_add_one q)
    (by omega : 1 ≤ singerPairCount q - 1) (by omega)
  have hdN_eq : gridDist ε q (singerPairCount q) = g0 (θN q) := by
    rw [gridDist_def, profileG_def, profileH_eq_closed ε hmemN.1.le hmemN.2.le]
  have hdN1_eq : gridDist ε q (singerPairCount q - 1) = g0 (θN1 q) := by
    rw [gridDist_def, profileG_def, profileH_eq_closed ε hmemN1.1.le hmemN1.2.le]
  have hξ_spec : g1 (ξ q) = (g0 (θN q) - g0 (θN1 q)) / (θN q - θN1 q) := by
    dsimp [ξ]
    simp only [hq, ↓reduceDIte]
    exact (hmvt q hq).choose_spec.2
  have hθ_diff : θN q - θN1 q = 2 * Real.pi / (singerM q : ℝ) := by
    rw [hθN_eq q (by omega), hθN1_eq q (by omega)]
    ring
  have hdiff_g : g0 (θN q) - g0 (θN1 q) = (2 * Real.pi / (singerM q : ℝ)) * g1 (ξ q) := by
    rw [hξ_spec, hθ_diff]
    have h2pi_ne : 2 * Real.pi / (singerM q : ℝ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hm_pos.ne'
    field_simp
  rw [diam_scaledPointSet hε hq, hdN_eq, hdN1_eq, hdiff_g]
  field_simp

/-- Asymptotic diameter of `counterexampleSet ε q` at the scale `m = q^2 + q + 1`:
`diam(counterexampleSet ε q) / singerM q → 1 - 8 ε / π^2` along `primePowAtTop`. -/
theorem diam_counterexampleSet_tendsto_m {ε : ℝ} (hε : |ε| < Real.pi / 4) :
    Tendsto
      (fun q : ℕ ↦
        Metric.diam
          (counterexampleSet ε q : Set (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))))) /
          (singerM q : ℝ))
      primePowAtTop (nhds (asymptoticConst ε)) := by
  simpa only [diam_counterexampleSet_eq_scaledPointSet] using diam_scaledPointSet_div_m_tendsto hε

/-- Asymptotic diameter of `X_n` at the scale `n^2 = (q + 1)^2`: for `|ε| < π / 4`,
`diam(X_n) / n^2 → 1 - 8 ε / π^2` as `q → ∞` along prime powers (`n = q + 1`). -/
theorem diam_counterexampleSet_tendsto_n_sq {ε : ℝ} (hε : |ε| < Real.pi / 4) :
    Tendsto
      (fun q : ℕ ↦
        Metric.diam
          (counterexampleSet ε q : Set (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))))) /
          ((q + 1 : ℝ) ^ 2))
      primePowAtTop (nhds (asymptoticConst ε)) := by
  have hratio : Tendsto (fun q : ℕ ↦ (singerM q : ℝ) / ((q + 1 : ℝ) ^ 2))
      primePowAtTop (nhds 1) := by
    have hq_top : Tendsto (fun q : ℕ ↦ (q + 1 : ℝ)) primePowAtTop atTop :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_left inf_le_left
    have hinv : Tendsto (fun q : ℕ ↦ ((q + 1 : ℝ)⁻¹)) primePowAtTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hq_top
    have hdiv : Tendsto (fun q : ℕ ↦ (1 : ℝ) - (q : ℝ) / ((q + 1 : ℝ) ^ 2))
        primePowAtTop (nhds 1) := by
      have hterm0 : Tendsto (fun q : ℕ ↦ (q : ℝ) / ((q + 1 : ℝ) ^ 2)) primePowAtTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv ?_ ?_
        · intro q
          positivity
        · intro q
          have hpos : (0 : ℝ) < (q + 1 : ℝ) := by positivity
          calc
            (q : ℝ) / ((q + 1 : ℝ) ^ 2)
                ≤ (q + 1 : ℝ) / ((q + 1 : ℝ) ^ 2) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = (q + 1 : ℝ)⁻¹ := by field_simp
      simpa using tendsto_const_nhds.sub hterm0
    refine hdiv.congr fun q ↦ ?_
    rw [singerM_def]
    push_cast
    have hne : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hmul := (diam_counterexampleSet_tendsto_m hε).mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with q hq
  have hm_pos : (0 : ℝ) < (singerM q : ℝ) := by
    have := singerM_ge_seven hq
    exact_mod_cast (by omega : 0 < singerM q)
  field_simp [hm_pos.ne']

/-- Little-o asymptotic diameter on prime powers:
`diam(X_n) - (1 - 8 ε / π^2) n^2 = o(n^2)` along `primePowAtTop`. -/
theorem diam_counterexampleSet_isLittleO {ε : ℝ} (hε : |ε| < Real.pi / 4) :
    (fun q : ℕ ↦
        Metric.diam
          (counterexampleSet ε q : Set (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))))) -
          asymptoticConst ε * ((q + 1 : ℝ) ^ 2)) =o[primePowAtTop]
      (fun q : ℕ ↦ (q + 1 : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto
        (fun q : ℕ ↦
          Metric.diam
            (counterexampleSet ε q : Set (EuclideanSpace ℝ (Fin ((q + 1) ^ 2 - (q + 1))))) /
            ((q + 1 : ℝ) ^ 2) - asymptoticConst ε)
        primePowAtTop (nhds 0) := by
      simpa using (diam_counterexampleSet_tendsto_n_sq hε).sub
        (tendsto_const_nhds (x := asymptoticConst ε))
    refine hsub.congr fun q ↦ ?_
    have hne : (q + 1 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
  · exact Eventually.of_forall fun q hq0 ↦ (absurd hq0 (by positivity))

/-! ### 3. Main Theorem and Disproof of Erdős's Conjecture -/

/-- Prime-power family of counterexamples for the baseline perturbation `ε = 1/8`:
for every prime power `q`, `counterexampleSet eps0 q ⊂ ℝ^{(q+1)^2 - (q+1)}` has `q + 1` points
and mutually `1`-separated pairwise distances. -/
theorem counterexampleSet_primePow_mem {q : ℕ} (hq : IsPrimePow q) :
    #(counterexampleSet eps0 q) = q + 1 ∧
      IsSeparatedDistances (counterexampleSet eps0 q) :=
  ⟨card_counterexampleSet (abs_lt.mpr ⟨by linarith [Real.pi_pos, eps0_pos],
      eps0_le_epsStar.trans_lt epsStar_lt_pi_div_four⟩) hq,
    isSeparatedDistances_counterexampleSet eps0_pos eps0_le_epsStar hq⟩

private theorem counterexample_family_of_le_epsStar {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ epsStar) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ X : ∀ k : ℕ, Finset (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k))),
        (∀ k : ℕ, #(X k) = n k) ∧
        (∀ k : ℕ, IsSeparatedDistances (X k)) ∧
        Tendsto
          (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) /
              ((n k : ℝ) ^ 2))
          atTop (nhds (asymptoticConst ε)) ∧
        (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) -
              asymptoticConst ε * ((n k : ℝ) ^ 2)) =o[atTop]
          (fun k : ℕ ↦ (n k : ℝ) ^ 2) := by
  let p : ℕ → ℕ := Nat.rec (Nat.exists_infinite_primes 2).choose
    fun _ prev ↦ (Nat.exists_infinite_primes (prev + 1)).choose
  have hp_prime : ∀ k : ℕ, (p k).Prime := by
    intro k
    cases k with
    | zero => exact (Nat.exists_infinite_primes 2).choose_spec.2
    | succ k => exact (Nat.exists_infinite_primes (p k + 1)).choose_spec.2
  have hp_strictMono : StrictMono p := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hge : p k + 1 ≤ (Nat.exists_infinite_primes (p k + 1)).choose :=
      (Nat.exists_infinite_primes (p k + 1)).choose_spec.1
    change p k + 1 ≤ p (k + 1) at hge
    omega
  have hp_tend : Tendsto p atTop primePowAtTop := by
    rw [primePowAtTop, tendsto_inf]
    refine ⟨hp_strictMono.tendsto_atTop, ?_⟩
    rw [tendsto_principal]
    exact Eventually.of_forall fun k ↦ (hp_prime k).isPrimePow
  let n : ℕ → ℕ := fun k ↦ p k + 1
  have hn_strictMono : StrictMono n := fun a b hab ↦ Nat.add_lt_add_right (hp_strictMono hab) 1
  let X : ∀ k : ℕ, Finset (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k))) :=
    fun k ↦ counterexampleSet ε (p k)
  have hε_abs : |ε| < Real.pi / 4 :=
    abs_lt.mpr ⟨by linarith [Real.pi_pos], hε.trans_lt epsStar_lt_pi_div_four⟩
  refine ⟨n, hn_strictMono, X, ?_, ?_, ?_, ?_⟩
  · intro k
    exact card_counterexampleSet hε_abs (hp_prime k).isPrimePow
  · intro k
    exact isSeparatedDistances_counterexampleSet hε0 hε (hp_prime k).isPrimePow
  · have hcomp := (diam_counterexampleSet_tendsto_n_sq hε_abs).comp hp_tend
    convert hcomp using 1
    ext k
    simp [n, X]
  · have hcomp := (diam_counterexampleSet_isLittleO hε_abs).comp_tendsto hp_tend
    convert hcomp using 1 <;> ext k <;> simp [n, X]

/-- Existence of a strictly increasing sequence `n(k)` and sets `X_k ⊂ ℝ^{n(k)^2 - n(k)}` of
cardinality `n(k)` with mutually `1`-separated distances such that
`diam(X_k) / n(k)^2 → c_* = 1 - 1 / π^2` (hence `diam(X_k) - c_* n(k)^2 = o(n(k)^2)`). -/
theorem main_theorem :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ X : ∀ k : ℕ, Finset (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k))),
        (∀ k : ℕ, #(X k) = n k) ∧
        (∀ k : ℕ, IsSeparatedDistances (X k)) ∧
        Tendsto
          (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) /
              ((n k : ℝ) ^ 2))
          atTop (nhds cStar) ∧
        (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) -
              cStar * ((n k : ℝ) ^ 2)) =o[atTop]
          (fun k : ℕ ↦ (n k : ℝ) ^ 2) := by
  simpa only [asymptoticConst_eps0] using
    counterexample_family_of_le_epsStar eps0_pos eps0_le_epsStar

/-- Refutation of Erdős's dimension-free diameter conjecture: since `c_* = 1 - 1 / π^2 < 1`,
the `(1 + o(1)) n^2` lower bound fails uniformly in ambient dimension. -/
theorem not_dimensionFreeErdosDiameterConjecture : ¬ DimensionFreeErdosDiameterConjecture := by
  intro hconj
  rcases main_theorem with ⟨n, hn_mono, X, hcard, hsep, htend, _⟩
  let δ : ℝ := (1 - cStar) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [cStar_lt_one]
  rcases hconj δ hδ with ⟨N, hN⟩
  have hev_N : ∀ᶠ k : ℕ in atTop, max N 1 ≤ n k :=
    hn_mono.tendsto_atTop.eventually (Filter.eventually_ge_atTop (max N 1))
  have hev_lt : ∀ᶠ k : ℕ in atTop,
      Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) / ((n k : ℝ) ^ 2) <
        1 - δ :=
    htend.eventually (gt_mem_nhds (by dsimp [δ]; linarith [cStar_lt_one]))
  rcases (hev_N.and hev_lt).exists with ⟨k, hkN, hklt⟩
  have hlow := hN (n k) (le_trans (le_max_left _ _) hkN) ((n k) ^ 2 - n k) (X k) (hcard k) (hsep k)
  have h0 : 0 < n k := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hkN)
  have hnk_pos : (0 : ℝ) < (n k : ℝ) ^ 2 := by positivity
  have hlow_div : 1 - δ ≤
      Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) / ((n k : ℝ) ^ 2) :=
    (le_div_iff₀ hnk_pos).mpr hlow
  linarith

/-! ### 4. Remarks 9 and 10 (`erdos670.tex`, Section 5) -/

/-- Fixed-dimension variant of Erdős's separated-distance diameter conjecture: for fixed `d`,
every sufficiently large `1`-separated `n`-point set in `ℝ^d` has diameter at least
`(1 - ε) n^2`. -/
@[expose] def FixedDimErdosDiameterConjecture (d : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
    ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
      #C = n → IsSeparatedDistances C →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (C : Set (EuclideanSpace ℝ (Fin d)))

lemma fixedDimErdosDiameterConjecture_def (d : ℕ) :
    FixedDimErdosDiameterConjecture d =
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
          #C = n → IsSeparatedDistances C →
            (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (C : Set (EuclideanSpace ℝ (Fin d)))) :=
  rfl

lemma dimensionFree_implies_fixedDim :
    DimensionFreeErdosDiameterConjecture → ∀ d : ℕ, FixedDimErdosDiameterConjecture d := by
  intro h d ε hε
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn C hC hsep ↦ hN n hn d C hC hsep⟩

/-- Closed form of the optimal one-frequency asymptotic constant:
`1 - 8 ε_* / π^2 = (π + √(π^2 - 4)) / (2 π)`. -/
theorem asymptoticConst_epsStar_eq :
    asymptoticConst epsStar = (Real.pi + Real.sqrt (Real.pi ^ 2 - 4)) / (2 * Real.pi) := by
  rw [asymptoticConst_def, epsStar_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Numerical bounds `0.885588 < 1 - 8 ε_* / π^2 < 0.885589`. -/
theorem asymptoticConst_epsStar_bounds :
    0.885588 < asymptoticConst epsStar ∧ asymptoticConst epsStar < 0.885589 := by
  rw [asymptoticConst_epsStar_eq]
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq1 : 3.141592 ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq2 : Real.pi ^ 2 < 3.141593 ^ 2 := by nlinarith
  have hs_lo : 0.771176 * Real.pi < Real.sqrt (Real.pi ^ 2 - 4) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  have hs_hi : Real.sqrt (Real.pi ^ 2 - 4) < 0.771178 * Real.pi := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

lemma asymptoticConst_epsStar_lt_cStar : asymptoticConst epsStar < cStar :=
  asymptoticConst_epsStar_bounds.2.trans (by linarith [cStar_bounds.1])

/-- With the optimal one-frequency parameter `ε_*`, the counterexample sets achieve
`diam(X_k) / n(k)^2 → 1 - 8 ε_* / π^2 = (π + √(π^2 - 4)) / (2 π) < c_*`. -/
theorem remark_epsStar_counterexample :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      ∃ X : ∀ k : ℕ, Finset (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k))),
        (∀ k : ℕ, #(X k) = n k) ∧
        (∀ k : ℕ, IsSeparatedDistances (X k)) ∧
        Tendsto
          (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) /
              ((n k : ℝ) ^ 2))
          atTop (nhds (asymptoticConst epsStar)) ∧
        (fun k : ℕ ↦
            Metric.diam (X k : Set (EuclideanSpace ℝ (Fin ((n k) ^ 2 - n k)))) -
              asymptoticConst epsStar * ((n k : ℝ) ^ 2)) =o[atTop]
          (fun k : ℕ ↦ (n k : ℝ) ^ 2) :=
  counterexample_family_of_le_epsStar epsStar_pos le_rfl

end Papers.arxiv_2604_15305
