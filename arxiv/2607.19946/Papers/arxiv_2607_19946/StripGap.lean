module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Didin, Vsevolod Voronov, "The
   chromatic number of Euclidean space with dense color classes", arXiv:2607.19946,
   https://arxiv.org/abs/2607.19946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19946.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Section 3: Strip and Box Chromatic Gaps (`χ = 3` vs. `χ_ed ≥ k + 3`)

Formalization of Section 3 (`main.tex:299-365`) of Didin and Voronov (2026), *"The chromatic
number of Euclidean space with dense color classes"* (`arXiv:2607.19946`), under standard Lean
axioms:

1. **Strip/box carriers (`stripBox`, `openStripBox`, `strip2DEquiv`)**: `ℝ × [0, ε]^k` and
   `ℝ × (0, ε)^k` in `EuclideanSpace ℝ (Fin (k + 1))`, with isometry `strip2DEquiv` from
   `WithLp 2 (ℝ × Set.Icc 0 ε)` to `↥(stripBox 1 ε)`.
2. **Ordinary chromatic number (`stripThreeColoring`, `chromaticNumber_unitDistGraph_stripBox`,
   `chromaticNumber_unitDistGraph_strip`)**: `χ(ℝ × [0, ε]^k) = 3` when `0 < ε` and
   `(k : ℝ) * ε ^ 2 ≤ 3 / 4` (including `ε ≤ Real.sqrt 3 / 2` for `k = 1`).
3. **Everywhere-dense lower bounds (`claim4_le_denseUnitChromaticNumber_stripBox`,
   `claim3_four_le_denseUnitChromaticNumber_strip`,
   `claim3_four_le_denseUnitChromaticNumber_strip2D`)**: embeds an odd cycle with `k` pendant
   vertices per cycle vertex inside `openStripBox k ε`, checks full rank of the Jacobian via
   normal vectors `n_-` and `n_+`, and applies `HasStrictFDerivAt.implicitFunctionOfProdDomain` to
   obtain `χ_ed(ℝ × [0, ε]^k) ≥ k + 3` for `ε > 0`, `k ≥ 1` (`χ_ed(ℝ × [0, ε]) ≥ 4` for `k = 1`).

## Main declarations

- `Papers.arxiv_2607_19946.stripBox`, `Papers.arxiv_2607_19946.openStripBox`,
  `Papers.arxiv_2607_19946.strip2DEquiv`
- `Papers.arxiv_2607_19946.stripThreeColoring`,
  `Papers.arxiv_2607_19946.isProperUnitColoring_stripThreeColoring_on`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_stripBox`,
  `Papers.arxiv_2607_19946.chromaticNumber_unitDistGraph_strip`
- `Papers.arxiv_2607_19946.claim4_le_denseUnitChromaticNumber_stripBox`,
  `Papers.arxiv_2607_19946.claim3_four_le_denseUnitChromaticNumber_strip`,
  `Papers.arxiv_2607_19946.claim3_four_le_denseUnitChromaticNumber_strip2D`

## Source correspondence

- `main.tex:301-304`, `360-364`: `stripBox`, `stripThreeColoring`,
  `chromaticNumber_unitDistGraph_stripBox`, `chromaticNumber_unitDistGraph_strip`.
- `main.tex:306-311` (Claim 3): `claim3_four_le_denseUnitChromaticNumber_strip`,
  `claim3_four_le_denseUnitChromaticNumber_strip2D`.
- `main.tex:338-343` (Claim 4): `claim4_le_denseUnitChromaticNumber_stripBox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19946

open SimpleGraph Filter
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Strip and Box Carriers -/

section StripCarriers

/-- Closed `(k + 1)`-dimensional strip-box `ℝ × [0, ε]^k` in `EuclideanSpace ℝ (Fin (k + 1))`. -/
def stripBox (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | ∀ j : Fin k, x j.succ ∈ Set.Icc 0 ε}

/-- Definitional expansion of `stripBox`. -/
theorem stripBox_def (k : ℕ) (ε : ℝ) :
    stripBox k ε = {x : EuclideanSpace ℝ (Fin (k + 1)) | ∀ j : Fin k, x j.succ ∈ Set.Icc 0 ε} :=
  rfl

@[simp, grind =]
theorem mem_stripBox_iff {k : ℕ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))} :
    x ∈ stripBox k ε ↔ ∀ j : Fin k, x j.succ ∈ Set.Icc 0 ε := Iff.rfl

/-- Open `(k + 1)`-dimensional strip-box `ℝ × (0, ε)^k` in `EuclideanSpace ℝ (Fin (k + 1))`. -/
def openStripBox (k : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | ∀ j : Fin k, x j.succ ∈ Set.Ioo 0 ε}

/-- Definitional expansion of `openStripBox`. -/
theorem openStripBox_def (k : ℕ) (ε : ℝ) :
    openStripBox k ε =
      {x : EuclideanSpace ℝ (Fin (k + 1)) | ∀ j : Fin k, x j.succ ∈ Set.Ioo 0 ε} :=
  rfl

@[simp, grind =]
theorem mem_openStripBox_iff {k : ℕ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))} :
    x ∈ openStripBox k ε ↔ ∀ j : Fin k, x j.succ ∈ Set.Ioo 0 ε := Iff.rfl

/-- Inclusion `openStripBox k ε ⊆ stripBox k ε`. -/
theorem openStripBox_subset_stripBox (k : ℕ) (ε : ℝ) :
    openStripBox k ε ⊆ stripBox k ε := fun _ hx j ↦
  Set.Ioo_subset_Icc_self (hx j)

/-- `openStripBox k ε` is open in `EuclideanSpace ℝ (Fin (k + 1))`. -/
theorem isOpen_openStripBox (k : ℕ) (ε : ℝ) : IsOpen (openStripBox k ε) := by
  have heq : openStripBox k ε =
      ⋂ j : Fin k, (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x j.succ) ⁻¹' Set.Ioo 0 ε := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin (k + 1) ↦ ℝ) j.succ)

/-- Canonical isometry equivalence between `WithLp 2 (ℝ × Set.Icc 0 ε)` (Euclidean `L²` metric
on `ℝ × [0, ε]`) and `↥(stripBox 1 ε)`. -/
noncomputable def strip2DEquiv (ε : ℝ) :
    WithLp 2 (ℝ × Set.Icc (0 : ℝ) ε) ≃ᵢ ↥(stripBox 1 ε) where
  toFun p := ⟨WithLp.toLp 2 ![p.fst, p.snd.1], mem_stripBox_iff.mpr fun j ↦ by
    fin_cases j; exact p.snd.2⟩
  invFun x := WithLp.toLp 2 (x.1 0, ⟨x.1 1, (mem_stripBox_iff.mp x.2) 0⟩)
  left_inv p := WithLp.ofLp_injective 2 (by ext <;> rfl)
  right_inv x := Subtype.ext (WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> rfl))
  isometry_toFun p q := by
    rw [Subtype.edist_eq, PiLp.edist_eq_sum (by norm_num), Fin.sum_univ_two,
      WithLp.prod_edist_eq_add (by norm_num) p q]
    simp [Subtype.edist_eq]

@[simp, grind =]
theorem strip2DEquiv_apply (ε : ℝ) (p : WithLp 2 (ℝ × Set.Icc (0 : ℝ) ε)) :
    (strip2DEquiv ε p : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![p.fst, p.snd.1] := rfl

@[simp, grind =]
theorem strip2DEquiv_symm_apply (ε : ℝ) (x : ↥(stripBox 1 ε)) :
    (strip2DEquiv ε).symm x =
      WithLp.toLp 2 (x.1 0, ⟨x.1 1, (mem_stripBox_iff.mp x.2) 0⟩) := rfl

end StripCarriers

/-! ### 2. Ordinary Chromatic Number of Thin Strip-Boxes (`χ = 3`) -/

section OrdinaryChromaticNumber

/-- Proper unit-distance `3`-coloring of `ℝ × [0, ε]^k` when `k * ε ^ 2 ≤ 3 / 4`: strips of width
`1 / 2` along coordinate `0` colored cyclically modulo `3`. -/
noncomputable def stripThreeColoring (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) : Fin 3 :=
  ⟨(⌊2 * x 0⌋.emod 3).toNat, by
    have h0 : 0 ≤ ⌊2 * x 0⌋.emod 3 := Int.emod_nonneg _ (by decide)
    have h3 : ⌊2 * x 0⌋.emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

/-- Definitional expansion of `stripThreeColoring`. -/
theorem stripThreeColoring_def (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    stripThreeColoring k x = ⟨(⌊2 * x 0⌋.emod 3).toNat, by
      have h0 : 0 ≤ ⌊2 * x 0⌋.emod 3 := Int.emod_nonneg _ (by decide)
      have h3 : ⌊2 * x 0⌋.emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      omega⟩ := rfl

private lemma euclidean_norm_sq_succ {k : ℕ} (z : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + ∑ j : Fin k, (z j.succ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]

/-- Whenever `(k : ℝ) * ε ^ 2 ≤ 3 / 4`, `stripThreeColoring k` restricts to a proper
unit-distance `3`-coloring on `stripBox k ε`. -/
theorem isProperUnitColoring_stripThreeColoring_on {k : ℕ} {ε : ℝ}
    (hkε : (k : ℝ) * ε ^ 2 ≤ 3 / 4) :
    IsProperUnitColoring (fun x : ↥(stripBox k ε) ↦ stripThreeColoring k x.1) := by
  intro x y hd heq
  have hmod : ⌊2 * x.1 0⌋.emod 3 = ⌊2 * y.1 0⌋.emod 3 := by
    have hval := congrArg Fin.val heq
    have hx0 : 0 ≤ ⌊2 * x.1 0⌋.emod 3 := Int.emod_nonneg _ (by norm_num)
    have hy0 : 0 ≤ ⌊2 * y.1 0⌋.emod 3 := Int.emod_nonneg _ (by norm_num)
    change (⌊2 * x.1 0⌋.emod 3).toNat = (⌊2 * y.1 0⌋.emod 3).toNat at hval; omega
  have hdist1 : ‖x.1 - y.1‖ ^ 2 = 1 := by
    have hdx : Dist.dist x.1 y.1 = 1 := by simpa [Subtype.dist_eq] using hd
    rw [dist_eq_norm] at hdx; rw [hdx, one_pow]
  have hx_lo : ((⌊2 * x.1 0⌋ : ℤ) : ℝ) ≤ 2 * x.1 0 := Int.floor_le _
  have hx_hi : 2 * x.1 0 < ((⌊2 * x.1 0⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hy_lo : ((⌊2 * y.1 0⌋ : ℤ) : ℝ) ≤ 2 * y.1 0 := Int.floor_le _
  have hy_hi : 2 * y.1 0 < ((⌊2 * y.1 0⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hsum := euclidean_norm_sq_succ (x.1 - y.1)
  simp only [PiLp.sub_apply] at hsum
  by_cases hfl : ⌊2 * x.1 0⌋ = ⌊2 * y.1 0⌋
  · have hflR : ((⌊2 * x.1 0⌋ : ℤ) : ℝ) = ((⌊2 * y.1 0⌋ : ℤ) : ℝ) := by rw [hfl]
    have hsq4 : (2 * (x.1 0 - y.1 0)) ^ 2 < 1 ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by decide)
    have hsq_tail : ∑ j : Fin k, (x.1 j.succ - y.1 j.succ) ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
      calc ∑ j : Fin k, (x.1 j.succ - y.1 j.succ) ^ 2
          ≤ ∑ _j : Fin k, ε ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have habs : |x.1 j.succ - y.1 j.succ| ≤ ε :=
              abs_le.mpr ⟨by linarith [(x.2 j).1, (y.2 j).2], by linarith [(x.2 j).2, (y.2 j).1]⟩
            rw [← sq_abs (x.1 j.succ - y.1 j.succ)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (k : ℝ) * ε ^ 2 := by simp
    linarith
  · obtain ⟨q, hq⟩ : (3 : ℤ) ∣ ⌊2 * x.1 0⌋ - ⌊2 * y.1 0⌋ := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
      change (⌊2 * x.1 0⌋.emod 3 - ⌊2 * y.1 0⌋.emod 3) % 3 = 0
      rw [hmod, sub_self, Int.zero_emod]
    have hq0 : q ≠ 0 := fun h0 ↦ hfl (by subst h0; linarith)
    have hq_abs : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    have hqR : ((⌊2 * x.1 0⌋ : ℤ) : ℝ) - ((⌊2 * y.1 0⌋ : ℤ) : ℝ) = 3 * (q : ℝ) := by
      exact_mod_cast hq
    have hfl_abs : (3 : ℝ) ≤ |((⌊2 * x.1 0⌋ : ℤ) : ℝ) - ((⌊2 * y.1 0⌋ : ℤ) : ℝ)| := by
      rw [hqR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have h2diff : (2 : ℝ) < |2 * (x.1 0 - y.1 0)| := by
      rcases le_abs.mp hfl_abs with hpos | hneg
      · exact lt_of_lt_of_le (by linarith : 2 < 2 * (x.1 0 - y.1 0)) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith : 2 < -(2 * (x.1 0 - y.1 0))) (neg_le_abs _)
    have h1diff : (1 : ℝ) < |x.1 0 - y.1 0| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2diff; linarith
    have hsq0 : (1 : ℝ) < (x.1 0 - y.1 0) ^ 2 := by rw [← sq_abs]; nlinarith
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun j : Fin k ↦ (x.1 j.succ - y.1 j.succ) ^ 2) (fun _ _ ↦ sq_nonneg _)]

private lemma odd_cycle_not_colorable_two {L : ℕ} (hL : 3 ≤ L) (hOdd : Odd L) :
    ¬ (cycleGraph L).Colorable 2 := fun hcol ↦ by
  have hle := hcol.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd L (by omega) hOdd] at hle; norm_cast at hle

/-- Ordinary chromatic number upper bound `χ(unitDistGraph ↥(stripBox k ε)) ≤ 3` whenever
`(k : ℝ) * ε ^ 2 ≤ 3 / 4`. -/
theorem chromaticNumber_unitDistGraph_stripBox_le_three {k : ℕ} {ε : ℝ}
    (hkε : (k : ℝ) * ε ^ 2 ≤ 3 / 4) :
    (unitDistGraph ↥(stripBox k ε)).chromaticNumber ≤ 3 :=
  (isProperUnitColoring_stripThreeColoring_on hkε).toColoring.colorable.chromaticNumber_le

end OrdinaryChromaticNumber

/-! ### 3. Odd-Cycle-with-Pendants Realization and Implicit Function Perturbation -/

section StripLowerBound

private noncomputable def basisVec (k : ℕ) (idx : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  EuclideanSpace.single idx (1 : ℝ)

private lemma basisVec_apply {k : ℕ} (idx i : Fin (k + 1)) :
    basisVec k idx i = if i = idx then 1 else 0 := by simp [basisVec, PiLp.single_apply]

private lemma inner_basisVec_left {k : ℕ} (idx : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    ⟪basisVec k idx, v⟫_ℝ = v idx := by simp [basisVec, EuclideanSpace.inner_single_left]

private lemma norm_sq_linComb2 {k : ℕ} {i₁ i₂ : Fin (k + 1)} (hne : i₁ ≠ i₂) (s₁ s₂ : ℝ) :
    ‖s₁ • basisVec k i₁ + s₂ • basisVec k i₂‖ ^ 2 = s₁ ^ 2 + s₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  have hrest : ∑ idx ∈ (Finset.univ.erase i₁).erase i₂,
      ((s₁ • basisVec k i₁ + s₂ • basisVec k i₂) idx) ^ 2 = 0 :=
    Finset.sum_eq_zero fun idx hidx ↦ by
      have h1 : idx ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
      have h2 : idx ≠ i₂ := (Finset.mem_erase.mp hidx).1
      simp [basisVec_apply, h1, h2]
  rw [hrest, add_zero]; simp [basisVec_apply, hne, hne.symm]

private lemma norm_sq_smul_basisVec {k : ℕ} (i₀ : Fin (k + 1)) (s : ℝ) :
    ‖s • basisVec k i₀‖ ^ 2 = s ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show ‖basisVec k i₀‖ = 1 by simp [basisVec, PiLp.norm_single]]; ring

private lemma exists_stripCycle_params {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ), 2 ≤ m ∧
      let δ : ℝ := min (ε / 8) (1 / 4)
      let a : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ))
      Real.sqrt (1 - a ^ 2) < min (ε / 8) (δ / 4) := by
  let δ : ℝ := min (ε / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  let t : ℝ := min (ε / 8) (δ / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (by positivity : 0 < t ^ 2)
  let m : ℕ := max 2 (m₀ + 1)
  refine ⟨m, le_max_left 2 (m₀ + 1), ?_⟩
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_inv : 1 / (m : ℝ) < t ^ 2 :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast le_max_right 2 (m₀ + 1))).trans_lt hm₀
  have hlt : (4 * (m : ℝ) - 1) / (4 * (m : ℝ) ^ 2) < 1 / (m : ℝ) := by
    rw [show (4 * (m : ℝ) - 1) / (4 * (m : ℝ) ^ 2) = 1 / (m : ℝ) - 1 / (4 * (m : ℝ) ^ 2) by
      field_simp]
    linarith [show 0 < 1 / (4 * (m : ℝ) ^ 2) by positivity]
  rw [show 1 - ((2 * (m : ℝ) - 1) / (2 * (m : ℝ))) ^ 2 = (4 * (m : ℝ) - 1) / (4 * (m : ℝ) ^ 2) by
    field_simp; ring]
  exact Real.sqrt_lt' ht_pos |>.mpr (hlt.trans hm_inv)

private noncomputable def stripCenter (k : ℕ) (ε : ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun _ : Fin k ↦ ε / 2))

private noncomputable def stripCycleVert (k : ℕ) (hk : 1 ≤ k) (ε a h : ℝ) (m : ℕ)
    (i : Fin (4 * m - 1)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  if (i : ℕ) ≤ 2 * m then
    stripCenter k ε + (((i : ℕ) : ℝ) * a) • basisVec k 0 +
      (if (i : ℕ) % 2 = 0 then (0 : ℝ) else h) • basisVec k ⟨1, by omega⟩
  else
    stripCenter k ε + ((4 * m - 1 - (i : ℕ) : ℕ) : ℝ) • basisVec k 0

private lemma stripCycleVert_succ_bounds {k : ℕ} (hk : 1 ≤ k) (ε a : ℝ) {h : ℝ}
    (hh0 : 0 ≤ h) (hhε : h < ε / 8) {m : ℕ} (i : Fin (4 * m - 1)) (j : Fin k) :
    ε / 2 - ε / 8 < stripCycleVert k hk ε a h m i j.succ ∧
      stripCycleVert k hk ε a h m i j.succ < ε / 2 + ε / 8 := by
  have hcj : stripCenter k ε j.succ = ε / 2 := rfl
  by_cases hi : (i : ℕ) ≤ 2 * m <;>
  · simp only [stripCycleVert, hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcj,
      basisVec_apply, Fin.succ_ne_zero, mul_zero, add_zero]
    try split_ifs
    all_goals exact ⟨by linarith, by linarith⟩

private lemma stripCycleVert_succ_mem {k : ℕ} (hk : 1 ≤ k) {ε a h : ℝ}
    (hh0 : 0 ≤ h) (hhε : h < ε / 8) {m : ℕ} (i : Fin (4 * m - 1)) :
    stripCycleVert k hk ε a h m i ∈ openStripBox k ε := by
  rw [mem_openStripBox_iff]; intro j
  obtain ⟨hlo, hhi⟩ := stripCycleVert_succ_bounds hk ε a hh0 hhε i j
  exact ⟨by linarith, by linarith⟩

private lemma stripCycleVert_diff {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (a h : ℝ) (ha : a = (2 * (m : ℝ) - 1) / (2 * (m : ℝ))) (i : Fin (4 * m - 1)) :
    stripCycleVert k hk ε a h m i -
        stripCycleVert k hk ε a h m (i + ⟨1, by omega⟩) =
      if (i : ℕ) < 2 * m then
        (-a) • basisVec k 0 + (if (i : ℕ) % 2 = 0 then -h else h) • basisVec k ⟨1, by omega⟩
      else (1 : ℝ) • basisVec k 0 := by
  have hi_lt : (i : ℕ) < 4 * m - 1 := i.isLt
  have hval_lt : ∀ (hi : (i : ℕ) + 1 < 4 * m - 1),
      ((i + ⟨1, by omega⟩ : Fin (4 * m - 1)) : ℕ) = (i : ℕ) + 1 :=
    fun hi ↦ Fin.val_add_eq_of_add_lt hi
  by_cases hi1 : (i : ℕ) < 2 * m
  · have hi_le : (i : ℕ) ≤ 2 * m := hi1.le
    have hadd_le : (i : ℕ) + 1 ≤ 2 * m := by omega
    simp only [stripCycleVert, hi_le, hi1, ↓reduceIte, hval_lt (by omega), hadd_le]
    by_cases hev : (i : ℕ) % 2 = 0
    · simp only [hev, show ¬(((i : ℕ) + 1) % 2 = 0) by omega, ↓reduceIte]; ext idx
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
    · simp only [hev, show ((i : ℕ) + 1) % 2 = 0 by omega, ↓reduceIte]; ext idx
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_one]; ring
  · simp only [hi1, ↓reduceIte]
    by_cases hi_eq : (i : ℕ) = 2 * m
    · simp only [stripCycleVert, hi_eq, le_refl, hval_lt (by omega), ↓reduceIte,
        show ¬(2 * m + 1 ≤ 2 * m) by omega, show (2 * m) % 2 = 0 by omega]
      have ha_mul : ((2 * m : ℕ) : ℝ) * a = ((4 * m - 1 - (2 * m + 1) : ℕ) : ℝ) + 1 := by
        rw [show 4 * m - 1 - (2 * m + 1) = 2 * m - 2 by omega, Nat.cast_sub (by omega : 2 ≤ 2 * m)]
        push_cast; rw [ha]; have hm0 : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm0]; ring
      ext idx; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
      rw [ha_mul]; ring
    · have hi_gt : ¬((i : ℕ) ≤ 2 * m) := by omega
      by_cases hi_last : (i : ℕ) + 1 = 4 * m - 1
      · have hadd_zero : i + ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [Fin.val_add]; change ((i : ℕ) + 1) % (4 * m - 1) = 0; rw [hi_last, Nat.mod_self]
        rw [hadd_zero]
        simp only [stripCycleVert, hi_gt, show 4 * m - 1 - (i : ℕ) = 1 by omega, ↓reduceIte,
          Nat.zero_le, Nat.zero_mod]
        ext idx; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]; ring
      · simp only [stripCycleVert, hi_gt, hval_lt (by omega), ↓reduceIte,
          show ¬((i : ℕ) + 1 ≤ 2 * m) by omega]
        have hcast : ((4 * m - 1 - (i : ℕ) : ℕ) : ℝ) -
            ((4 * m - 1 - ((i : ℕ) + 1) : ℕ) : ℝ) = 1 := by
          rw [show 4 * m - 1 - (i : ℕ) = (4 * m - 1 - ((i : ℕ) + 1)) + 1 by omega, Nat.cast_add,
            Nat.cast_one]; ring
        ext idx; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
        linear_combination (basisVec k 0 idx) * hcast

private lemma stripCycleVert_norm_sq_diff {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {a h : ℝ} (ha : a = (2 * (m : ℝ) - 1) / (2 * (m : ℝ))) (hh : h = Real.sqrt (1 - a ^ 2))
    (i : Fin (4 * m - 1)) :
    ‖stripCycleVert k hk ε a h m i - stripCycleVert k hk ε a h m (i + ⟨1, by omega⟩)‖ ^ 2 = 1 := by
  rw [stripCycleVert_diff hk ε hm a h ha i]
  have h1ne0 : (0 : Fin (k + 1)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have ha_le1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; linarith [show (0 : ℝ) < m by positivity]
  have ha_nn : 0 ≤ a := by
    rw [ha]; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_nonneg (by linarith) (by linarith)
  have h1ma : 0 ≤ 1 - a ^ 2 := by nlinarith
  split_ifs with hi hev
  · rw [norm_sq_linComb2 h1ne0 (-a) (-h), hh, neg_sq, neg_sq, Real.sq_sqrt h1ma]; ring
  · rw [norm_sq_linComb2 h1ne0 (-a) h, hh, neg_sq, Real.sq_sqrt h1ma]; ring
  · rw [norm_sq_smul_basisVec, one_pow]

private def cycleGraphHomOfAdj {L : ℕ} (hL3 : 3 ≤ L) {V : Type*} {G : SimpleGraph V}
    (u : Fin L → V) (hadj : ∀ i : Fin L, G.Adj (u i) (u (i + ⟨1, by omega⟩))) :
    cycleGraph L →g G where
  toFun := u
  map_rel' := by
    intro x y hxy
    have : NeZero L := ⟨by omega⟩
    rcases cycleGraph_adj'.mp hxy with heq | heq
    · have hx : x = ⟨1, by omega⟩ + y := eq_add_of_sub_eq (Fin.ext heq)
      rw [hx, add_comm]; exact (hadj y).symm
    · have hy : y = ⟨1, by omega⟩ + x := eq_add_of_sub_eq (Fin.ext heq)
      rw [hy, add_comm]; exact hadj x

/-- Ordinary chromatic number lower bound `3 ≤ χ(unitDistGraph ↥(stripBox k ε))` whenever
`1 ≤ k` and `0 < ε`. -/
theorem three_le_chromaticNumber_unitDistGraph_stripBox {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    3 ≤ (unitDistGraph ↥(stripBox k ε)).chromaticNumber := by
  obtain ⟨m, hm, hlt⟩ := exists_stripCycle_params hε
  dsimp only at hlt
  let a : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ))
  let h : ℝ := Real.sqrt (1 - a ^ 2)
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hhε : h < ε / 8 := lt_of_lt_of_le hlt (min_le_left _ _)
  let L : ℕ := 4 * m - 1
  have hL3 : 3 ≤ L := by omega
  have hLodd : Odd L := ⟨2 * m - 1, by omega⟩
  let u : Fin L → ↥(stripBox k ε) := fun i ↦
    ⟨stripCycleVert k hk ε a h m i,
      openStripBox_subset_stripBox k ε (stripCycleVert_succ_mem hk hh0 hhε i)⟩
  have hadj : ∀ i : Fin L, (unitDistGraph ↥(stripBox k ε)).Adj (u i) (u (i + ⟨1, by omega⟩)) :=
    fun i ↦ by
      rw [unitDistGraph_adj, Subtype.dist_eq, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
        stripCycleVert_norm_sq_diff hk ε hm (rfl : a = _) (rfl : h = _) i, Real.sqrt_one]
  let hom : cycleGraph L →g unitDistGraph ↥(stripBox k ε) := cycleGraphHomOfAdj hL3 u hadj
  by_contra! hlt3
  exact odd_cycle_not_colorable_two hL3 hLodd
    ((chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt3)).of_hom hom)

/-- Exact ordinary chromatic number `χ(unitDistGraph ↥(stripBox k ε)) = 3` whenever `1 ≤ k`,
`0 < ε`, and `(k : ℝ) * ε ^ 2 ≤ 3 / 4`. -/
theorem chromaticNumber_unitDistGraph_stripBox {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) (hkε : (k : ℝ) * ε ^ 2 ≤ 3 / 4) :
    (unitDistGraph ↥(stripBox k ε)).chromaticNumber = 3 :=
  le_antisymm (chromaticNumber_unitDistGraph_stripBox_le_three hkε)
    (three_le_chromaticNumber_unitDistGraph_stripBox hk hε)

/-- Exact ordinary chromatic number `χ(unitDistGraph ↥(stripBox 1 ε)) = 3` of the 2D thin strip
whenever `0 < ε` and `ε ≤ Real.sqrt 3 / 2`. -/
theorem chromaticNumber_unitDistGraph_strip {ε : ℝ}
    (hε : 0 < ε) (hε_hi : ε ≤ Real.sqrt 3 / 2) :
    (unitDistGraph ↥(stripBox 1 ε)).chromaticNumber = 3 := by
  have hsq : (1 : ℕ) * ε ^ 2 ≤ 3 / 4 := by
    have h1 : ε ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := pow_le_pow_left₀ hε.le hε_hi 2
    have h2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simpa using h1.trans_eq h2
  exact chromaticNumber_unitDistGraph_stripBox (by omega) hε hsq

private noncomputable def stripPendantOffset (k m : ℕ) (c δ : ℝ)
    (i : Fin (4 * m - 1)) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  c • basisVec k 0 + (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then -δ else δ) • basisVec k j.succ

private noncomputable def stripPendantVert (k : ℕ) (hk : 1 ≤ k) (ε a h c δ : ℝ) (m : ℕ)
    (ij : Fin (4 * m - 1) × Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  stripCycleVert k hk ε a h m ij.1 + stripPendantOffset k m c δ ij.1 ij.2

private lemma stripPendantVert_mem_openStripBox {k : ℕ} (hk : 1 ≤ k) {m : ℕ} {ε a h c δ : ℝ}
    (hh0 : 0 ≤ h) (hhε : h < ε / 8) (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε / 8)
    (ij : Fin (4 * m - 1) × Fin k) :
    stripPendantVert k hk ε a h c δ m ij ∈ openStripBox k ε := by
  rw [mem_openStripBox_iff]; intro j'
  obtain ⟨hlo, hhi⟩ := stripCycleVert_succ_bounds hk ε a hh0 hhε ij.1 j'
  have hoff_abs : |stripPendantOffset k m c δ ij.1 ij.2 j'.succ| ≤ δ := by
    simp only [stripPendantOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec_apply,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
    split_ifs <;> simp [abs_of_nonneg hδ0, hδ0]
  have hoff_bnd := abs_le.mp hoff_abs
  simp only [stripPendantVert, PiLp.add_apply]; exact ⟨by linarith, by linarith⟩

private lemma stripPendantOffset_norm_sq {k m : ℕ} {c δ : ℝ} (hc : c = Real.sqrt (1 - δ ^ 2))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : Fin (4 * m - 1)) (j : Fin k) :
    ‖stripPendantOffset k m c δ i j‖ ^ 2 = 1 := by
  rw [stripPendantOffset, norm_sq_linComb2 (Fin.succ_ne_zero j).symm]
  split_ifs <;> rw [hc, Real.sq_sqrt (by nlinarith)] <;> ring

private noncomputable def stripConstraintMap (k L : ℕ) [NeZero L] :
    (Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1))) ×
      (Fin L → EuclideanSpace ℝ (Fin (k + 1))) → (Fin L × Fin k → ℝ) × (Fin L → ℝ) :=
  fun (p, u) ↦ (fun (i, j) ↦ ‖u i - p (i, j)‖ ^ 2 - 1, fun i ↦ ‖u i - u (i + 1)‖ ^ 2 - 1)

private noncomputable def stripConstraintDeriv {k L : ℕ} [NeZero L]
    (p : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)))
    (u : Fin L → EuclideanSpace ℝ (Fin (k + 1))) :
    (Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1))) ×
      (Fin L → EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] (Fin L × Fin k → ℝ) × (Fin L → ℝ) :=
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let fstL := ContinuousLinearMap.fst ℝ (Fin L × Fin k → E) (Fin L → E)
  let sndL := ContinuousLinearMap.snd ℝ (Fin L × Fin k → E) (Fin L → E)
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun ij : Fin L × Fin k ↦
      ((2 : ℕ) • innerSL ℝ (u ij.1 - p ij)).comp
        ((ContinuousLinearMap.proj ij.1).comp sndL - (ContinuousLinearMap.proj ij).comp fstL))
    (ContinuousLinearMap.pi fun i : Fin L ↦
      ((2 : ℕ) • innerSL ℝ (u i - u (i + 1))).comp
        ((ContinuousLinearMap.proj i).comp sndL - (ContinuousLinearMap.proj (i + 1)).comp sndL))

private lemma hasStrictFDerivAt_stripConstraintMap {k L : ℕ} [NeZero L]
    (p : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)))
    (u : Fin L → EuclideanSpace ℝ (Fin (k + 1))) :
    HasStrictFDerivAt (stripConstraintMap k L) (stripConstraintDeriv p u) (p, u) := by
  let E := EuclideanSpace ℝ (Fin (k + 1))
  let P1 := Fin L × Fin k → E
  let P2 := Fin L → E
  refine HasStrictFDerivAt.prodMk ?_ ?_
  · refine hasStrictFDerivAt_pi.mpr fun ij ↦ ?_
    have h2 : HasStrictFDerivAt (fun x : P1 × P2 ↦ x.2 ij.1)
        ((ContinuousLinearMap.proj ij.1).comp (ContinuousLinearMap.snd ℝ P1 P2)) (p, u) :=
      (hasStrictFDerivAt_apply ij.1 u).comp (p, u) (hasStrictFDerivAt_snd (𝕜 := ℝ))
    have h1 : HasStrictFDerivAt (fun x : P1 × P2 ↦ x.1 ij)
        ((ContinuousLinearMap.proj ij).comp (ContinuousLinearMap.fst ℝ P1 P2)) (p, u) :=
      (hasStrictFDerivAt_apply ij p).comp (p, u) (hasStrictFDerivAt_fst (𝕜 := ℝ))
    exact ((hasStrictFDerivAt_norm_sq _).comp (p, u) (h2.sub h1)).sub_const 1
  · refine hasStrictFDerivAt_pi.mpr fun i ↦ ?_
    have h2a : HasStrictFDerivAt (fun x : P1 × P2 ↦ x.2 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ P1 P2)) (p, u) :=
      (hasStrictFDerivAt_apply i u).comp (p, u) (hasStrictFDerivAt_snd (𝕜 := ℝ))
    have h2b : HasStrictFDerivAt (fun x : P1 × P2 ↦ x.2 (i + 1))
        ((ContinuousLinearMap.proj (i + 1)).comp (ContinuousLinearMap.snd ℝ P1 P2)) (p, u) :=
      (hasStrictFDerivAt_apply (i + 1) u).comp (p, u) (hasStrictFDerivAt_snd (𝕜 := ℝ))
    exact ((hasStrictFDerivAt_norm_sq _).comp (p, u) (h2a.sub h2b)).sub_const 1

private lemma stripConstraintDeriv_snd_injective {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m)
    [NeZero (4 * m - 1)] {ε a h c δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hh_pos : 0 < h)
    (hh_lt : h < δ / 4) (ha : a = (2 * (m : ℝ) - 1) / (2 * (m : ℝ)))
    (hc : c = Real.sqrt (1 - δ ^ 2)) :
    Function.Injective
      (stripConstraintDeriv
        (fun ij : Fin (4 * m - 1) × Fin k ↦ stripPendantVert k hk ε a h c δ m ij)
        (stripCycleVert k hk ε a h m) ∘L
          ContinuousLinearMap.inr ℝ
            (Fin (4 * m - 1) × Fin k → EuclideanSpace ℝ (Fin (k + 1)))
            (Fin (4 * m - 1) → EuclideanSpace ℝ (Fin (k + 1)))) := by
  let L := 4 * m - 1
  have hL3 : 3 ≤ L := by omega
  let u := stripCycleVert k hk ε a h m
  let p := fun ij : Fin L × Fin k ↦ stripPendantVert k hk ε a h c δ m ij
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hc_pos : 0 < c := by rw [hc]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hp_eq : ∀ (i : Fin L) (j : Fin k), u i - p (i, j) = -stripPendantOffset k m c δ i j :=
    fun i j ↦ by simp only [p, u, stripPendantVert]; abel
  have hv_pend : ∀ (i : Fin L) (j : Fin k), ⟪stripPendantOffset k m c δ i j, v i⟫_ℝ = 0 := by
    intro i j
    have hfst := congrFun (congrArg Prod.fst hv) (i, j)
    simp only [stripConstraintDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, sub_zero, Prod.fst_zero,
      Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hfst
    have hfst' : 2 * ⟪-stripPendantOffset k m c δ i j, v i⟫_ℝ = 0 := by rwa [← hp_eq i j]
    rw [inner_neg_left] at hfst'; linarith
  have hv_edge : ∀ i : Fin L, ⟪u i - u (i + 1), v i - v (i + 1)⟫_ℝ = 0 := fun i ↦ by
    have hsnd := congrFun (congrArg Prod.snd hv) i
    simp only [stripConstraintDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, Prod.snd_zero, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hsnd
    linarith
  have hv_coord : ∀ (i : Fin L) (j : Fin k),
      v i j.succ = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (c / δ) * v i 0 else -(c / δ) * v i 0 := by
    intro i j
    have h0 := hv_pend i j
    rw [stripPendantOffset, inner_add_left, inner_smul_left, inner_smul_left, inner_basisVec_left,
      inner_basisVec_left] at h0
    simp only [conj_trivial] at h0
    have hδne : δ ≠ 0 := hδ_pos.ne'
    split_ifs at h0 ⊢ <;> · field_simp; linarith
  let α : Fin L → ℝ := fun i ↦ v i 0 / δ
  have hv_i0 : ∀ (i : Fin L), v i 0 = α i * δ := fun i ↦ by
    dsimp only [α]; field_simp [hδ_pos.ne']
  have hv_i1 : ∀ (i : Fin L),
      v i ⟨1, by omega⟩ = if (i : ℕ) = 0 then α i * c else -(α i * c) := by
    intro i
    have hco := hv_coord i ⟨0, hk⟩
    change v i ⟨1, by omega⟩ =
        if (i : ℕ) = 0 ∧ 0 = 0 then c / δ * v i 0 else -(c / δ) * v i 0 at hco
    rw [hv_i0 i] at hco; have hδne : δ ≠ 0 := hδ_pos.ne'
    split_ifs with hi0
    · simp only [hi0, and_self, ↓reduceIte] at hco; rw [hco]; field_simp
    · simp only [hi0, false_and, ↓reduceIte] at hco; rw [hco]; field_simp
  have h1_val : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h1_eq_mk : (1 : Fin L) = ⟨1, by omega⟩ := Fin.ext h1_val
  have hdiff_eq : ∀ i : Fin L, u i - u (i + 1) =
      if (i : ℕ) < 2 * m then
        (-a) • basisVec k 0 + (if (i : ℕ) % 2 = 0 then -h else h) • basisVec k ⟨1, by omega⟩
      else (1 : ℝ) • basisVec k 0 := fun i ↦ by
    have h1 := stripCycleVert_diff hk ε hm a h ha i; rwa [← h1_eq_mk] at h1
  have hinner_nz : ∀ (i q : Fin L), (q : ℕ) ≠ 0 →
      ⟪u i - u (i + 1), v q⟫_ℝ =
        α q * (if (i : ℕ) < 2 * m then -a * δ + (if (i : ℕ) % 2 = 0 then c * h else -(c * h))
          else δ) := fun i q hq0 ↦ by
    rw [hdiff_eq i]
    split_ifs with hlt hev <;>
    · simp only [inner_add_left, inner_smul_left, inner_basisVec_left, conj_trivial, hv_i0 q,
        hv_i1 q, hq0, ↓reduceIte]; ring
  have hinner_edge_0 : ⟪u 0 - u 1, v 0⟫_ℝ = α 0 * (-a * δ - c * h) := by
    have hdiff := hdiff_eq 0
    simp only [show (0 : Fin L) + 1 = 1 from zero_add 1,
      show ((0 : Fin L) : ℕ) < 2 * m by simp; omega,
      show ((0 : Fin L) : ℕ) % 2 = 0 by simp, ↓reduceIte] at hdiff
    rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left, inner_basisVec_left,
      inner_basisVec_left]
    simp only [conj_trivial, hv_i0 0, hv_i1 0, Fin.val_zero, ↓reduceIte]; ring
  have ha_ge : (3 : ℝ) / 4 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity)]
    linarith [show (2 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hc_lt1 : c ≤ 1 := by rw [hc]; exact Real.sqrt_le_one.mpr (by nlinarith)
  have hcoeff_ne : ∀ (i : Fin L),
      (if (i : ℕ) < 2 * m then -a * δ + (if (i : ℕ) % 2 = 0 then c * h else -(c * h))
        else δ) ≠ 0 := fun i ↦ by
    split_ifs
    · have : c * h < δ / 4 := by nlinarith
      have : (3 / 4 : ℝ) * δ ≤ a * δ := by nlinarith
      linarith
    · have : 0 < c * h := mul_pos hc_pos hh_pos
      have : 0 < a * δ := mul_pos (by linarith) hδ_pos
      linarith
    · exact hδ_pos.ne'
  have hα_step : ∀ (i : Fin L), 1 ≤ (i : ℕ) → (i : ℕ) + 1 < L → α i = α (i + 1) := by
    intro i hi1 hil
    have he := hv_edge i; rw [inner_sub_right, sub_eq_zero] at he
    have hi1_ne0 : (i + 1 : Fin L).val ≠ 0 := by
      have hval : (i + 1 : Fin L).val = (i : ℕ) + 1 := by
        rw [h1_eq_mk]; exact Fin.val_add_eq_of_add_lt hil
      omega
    rw [hinner_nz i i (by omega), hinner_nz i (i + 1) hi1_ne0] at he
    exact mul_right_cancel₀ (hcoeff_ne i) he
  have hα_chain : ∀ (n : ℕ) (hn : n < L), 1 ≤ n → α ⟨n, hn⟩ = α ⟨1, by omega⟩ := fun n hn hn1 ↦ by
    induction n with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hn1 with h1 | hr
      · cases h1; rfl
      · have hr1 : 1 ≤ r := by omega
        have hrL : r < L := by omega
        have hstep := hα_step ⟨r, hrL⟩ hr1 hn
        rw [show (⟨r, hrL⟩ : Fin L) + 1 = ⟨r + 1, hn⟩ by
          ext; rw [h1_eq_mk]; exact Fin.val_add_eq_of_add_lt hn] at hstep
        exact hstep.symm.trans (ih hrL hr1)
  let last : Fin L := ⟨L - 1, by omega⟩
  have hlast_nlt : ¬((last : ℕ) < 2 * m) := by simp [last, L]; omega
  have hlast_add : last + 1 = 0 := by
    ext; rw [Fin.val_add, h1_val, show (last : ℕ) + 1 = L by simp [last, L]; omega,
      Nat.mod_self, Fin.val_zero]
  have hα_last_eq_0 : α last = α 0 := by
    have he := hv_edge last
    rw [inner_sub_right, sub_eq_zero, hinner_nz last last (by simp [last, L]; omega),
      hlast_add] at he
    have hdiff := hdiff_eq last
    simp only [hlast_nlt, ↓reduceIte, hlast_add] at hdiff
    have hrhs : ⟪u last - u 0, v 0⟫_ℝ = α 0 * δ := by
      rw [hdiff, inner_smul_left, inner_basisVec_left]
      simp only [conj_trivial, one_mul]; exact hv_i0 0
    simp only [hlast_nlt, ↓reduceIte, hrhs] at he
    exact mul_right_cancel₀ hδ_pos.ne' he
  have hα_1_eq_0 : α ⟨1, by omega⟩ = α 0 :=
    (hα_chain (L - 1) (by omega) (by omega)).symm.trans hα_last_eq_0
  have hα0_zero : α 0 = 0 := by
    have he0 := hv_edge 0; rw [inner_sub_right, sub_eq_zero] at he0
    have hinner1 : ⟪u 0 - u 1, v 1⟫_ℝ = α 0 * (-a * δ + c * h) := by
      have h0n := hinner_nz 0 1 (by rw [h1_val]; omega)
      simp only [show ((0 : Fin L) : ℕ) < 2 * m by simp; omega,
        show ((0 : Fin L) : ℕ) % 2 = 0 by simp, ↓reduceIte, h1_eq_mk, hα_1_eq_0, zero_add] at h0n
      rwa [← h1_eq_mk] at h0n
    rw [show (0 : Fin L) + 1 = 1 from zero_add 1, hinner_edge_0, hinner1] at he0
    exact (mul_eq_zero.mp (by linarith : α 0 * (2 * c * h) = 0)).resolve_right (by positivity)
  have hα_zero : ∀ i : Fin L, α i = 0 := fun i ↦ by
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi_ne0
    · have hi : i = 0 := Fin.ext (by simpa using hi0)
      rw [hi, hα0_zero]
    · rw [show i = ⟨(i : ℕ), i.isLt⟩ from rfl, hα_chain (i : ℕ) i.isLt (Nat.pos_of_ne_zero hi_ne0),
        hα_1_eq_0, hα0_zero]
  ext i idx
  rcases Fin.eq_zero_or_eq_succ idx with rfl | ⟨j, rfl⟩
  · simp [hv_i0 i, hα_zero i]
  · simp [hv_coord i j, hv_i0 i, hα_zero i]

private lemma stripConstraintDeriv_snd_isInvertible {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 2 ≤ m)
    [NeZero (4 * m - 1)] (ε : ℝ) {a h c δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hh_pos : 0 < h) (hh_lt : h < δ / 4) (ha : a = (2 * (m : ℝ) - 1) / (2 * (m : ℝ)))
    (hc : c = Real.sqrt (1 - δ ^ 2)) :
    (stripConstraintDeriv
      (fun ij : Fin (4 * m - 1) × Fin k ↦ stripPendantVert k hk ε a h c δ m ij)
      (stripCycleVert k hk ε a h m) ∘L ContinuousLinearMap.inr ℝ
        (Fin (4 * m - 1) × Fin k → EuclideanSpace ℝ (Fin (k + 1)))
        (Fin (4 * m - 1) → EuclideanSpace ℝ (Fin (k + 1)))).IsInvertible := by
  let L := 4 * m - 1
  let D2 := stripConstraintDeriv
      (fun ij : Fin L × Fin k ↦ stripPendantVert k hk ε a h c δ m ij)
      (stripCycleVert k hk ε a h m) ∘L ContinuousLinearMap.inr ℝ
        (Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)))
        (Fin L → EuclideanSpace ℝ (Fin (k + 1)))
  have hinj : Function.Injective D2 :=
    stripConstraintDeriv_snd_injective hk hm hδ_pos hδ_le hh_pos hh_lt ha hc
  have hdim : Module.finrank ℝ (Fin L → EuclideanSpace ℝ (Fin (k + 1))) =
      Module.finrank ℝ ((Fin L × Fin k → ℝ) × (Fin L → ℝ)) := by
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, smul_eq_mul]; ring
  let eCL := ((D2 : (Fin L → EuclideanSpace ℝ (Fin (k + 1))) →ₗ[ℝ] _).linearEquivOfInjective
      hinj hdim).toContinuousLinearEquiv
  change D2.IsInvertible
  rw [show D2 = eCL by ext <;> rfl]
  exact ContinuousLinearMap.isInvertible_equiv

/-- **Claim 4 (`main.tex:338-343`)**: For every `ε > 0` and every `k ≥ 1`, any proper
everywhere-dense coloring of `ℝ × [0, ε]^k` requires at least `k + 3` colors. -/
theorem claim4_le_denseUnitChromaticNumber_stripBox {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    ((k + 3 : ℕ) : ℕ∞) ≤ denseUnitChromaticNumber ↥(stripBox k ε) := by
  rw [le_denseUnitChromaticNumber_iff]
  intro N col hcol_prop hcol_dense
  by_contra! hN_lt
  have hN_le : N ≤ k + 2 := Nat.lt_succ_iff.mp (by exact_mod_cast hN_lt)
  obtain ⟨m, hm, hlt⟩ := exists_stripCycle_params hε
  dsimp only at hlt
  let δ : ℝ := min (ε / 8) (1 / 4)
  let a : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ))
  let h : ℝ := Real.sqrt (1 - a ^ 2)
  let c : ℝ := Real.sqrt (1 - δ ^ 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have ha_lt : a < 1 := by rw [div_lt_one (by positivity)]; linarith
    have ha_nn : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    nlinarith)
  have hh_lt_eps : h < ε / 8 := lt_of_lt_of_le hlt (min_le_left _ _)
  let L : ℕ := 4 * m - 1
  have hL3 : 3 ≤ L := by omega
  have hLodd : Odd L := ⟨2 * m - 1, by omega⟩
  have : NeZero L := ⟨by omega⟩
  let u0 : Fin L → EuclideanSpace ℝ (Fin (k + 1)) := stripCycleVert k hk ε a h m
  let p0 : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun ij ↦ stripPendantVert k hk ε a h c δ m ij
  have h1eq : (1 : Fin L) = ⟨1, by omega⟩ := by
    ext; rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hF0 : stripConstraintMap k L (p0, u0) = 0 := by
    ext ij
    · simp only [stripConstraintMap, Prod.fst_zero, Pi.zero_apply]
      have hsub : u0 ij.1 - p0 ij = -stripPendantOffset k m c δ ij.1 ij.2 := by
        simp only [u0, p0, stripPendantVert]; abel
      have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
      rw [hsub, norm_neg,
        stripPendantOffset_norm_sq (rfl : c = _) hδ_pos.le (by linarith) ij.1 ij.2, sub_self]
    · simp only [stripConstraintMap, Prod.snd_zero, Pi.zero_apply]
      have h1 := stripCycleVert_norm_sq_diff hk ε hm (rfl : a = _) (rfl : h = _) ij
      change ‖u0 ij - u0 (ij + 1)‖ ^ 2 - 1 = 0
      rw [h1eq, h1, sub_self]
  let D := stripConstraintDeriv p0 u0
  have hDF : HasStrictFDerivAt (stripConstraintMap k L) D (p0, u0) :=
    hasStrictFDerivAt_stripConstraintMap p0 u0
  have hInv := stripConstraintDeriv_snd_isInvertible hk hm ε hδ_pos (min_le_right _ _) hh_pos
    (lt_of_lt_of_le hlt (min_le_right _ _)) (rfl : a = _) (rfl : c = _)
  let g := hDF.implicitFunctionOfProdDomain hInv
  have hopen_u : IsOpen {f : Fin L → EuclideanSpace ℝ (Fin (k + 1)) |
      ∀ i : Fin L, f i ∈ openStripBox k ε} := by
    rw [show {f : Fin L → EuclideanSpace ℝ (Fin (k + 1)) | ∀ i : Fin L, f i ∈ openStripBox k ε} =
        Set.univ.pi (fun _ ↦ openStripBox k ε) by ext; simp]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_openStripBox k ε
  have hopen_p : IsOpen {f : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)) |
      ∀ ij : Fin L × Fin k, f ij ∈ openStripBox k ε} := by
    rw [show {f : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)) |
          ∀ ij : Fin L × Fin k, f ij ∈ openStripBox k ε} =
        Set.univ.pi (fun _ ↦ openStripBox k ε) by ext; simp]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_openStripBox k ε
  have hp0_mem : ∀ ij : Fin L × Fin k, p0 ij ∈ openStripBox k ε := fun ij ↦
    stripPendantVert_mem_openStripBox hk hh_pos.le hh_lt_eps hδ_pos.le (min_le_left _ _) ij
  have hjoint : ∀ᶠ p' in 𝓝 p0,
      stripConstraintMap k L (p', g p') = 0 ∧
      (∀ ij : Fin L × Fin k, p' ij ∈ openStripBox k ε) ∧
      (∀ i : Fin L, g p' i ∈ openStripBox k ε) := by
    have hu0_mem : ∀ i : Fin L, u0 i ∈ openStripBox k ε := fun i ↦
      stripCycleVert_succ_mem hk hh_pos.le hh_lt_eps i
    filter_upwards [hDF.eventually_apply_implicitFunctionOfProdDomain hInv,
      hopen_p.mem_nhds hp0_mem,
      hDF.tendsto_implicitFunctionOfProdDomain hInv (hopen_u.mem_nhds hu0_mem)]
      with p' hFp' hp' hg'
    exact ⟨hF0 ▸ hFp', hp', hg'⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hjoint
  have hN_pos : 0 < N := (col ⟨p0 (0, ⟨0, hk⟩),
    openStripBox_subset_stripBox k ε (hp0_mem _)⟩).pos
  have hpick : ∀ ij : Fin L × Fin k, ∃ q : ↥(stripBox k ε),
      q.1 ∈ openStripBox k ε ∩ Metric.ball (p0 ij) r ∧ (col q : ℕ) = (ij.2 : ℕ) % N := fun ij ↦ by
    let c_j : Fin N := ⟨ij.2.1 % N, Nat.mod_lt _ hN_pos⟩
    let U : Set (EuclideanSpace ℝ (Fin (k + 1))) := openStripBox k ε ∩ Metric.ball (p0 ij) r
    have hsubU_open : IsOpen ((Subtype.val : ↥(stripBox k ε) → _) ⁻¹' U) :=
      ((isOpen_openStripBox k ε).inter Metric.isOpen_ball).preimage continuous_subtype_val
    have hsubU_ne : ((Subtype.val : ↥(stripBox k ε) → _) ⁻¹' U).Nonempty :=
      ⟨⟨p0 ij, openStripBox_subset_stripBox k ε (hp0_mem ij)⟩, hp0_mem ij,
        Metric.mem_ball_self hr_pos⟩
    obtain ⟨q, hqU, hqc⟩ := (hcol_dense c_j).inter_open_nonempty _ hsubU_open hsubU_ne
    exact ⟨q, hqU, by simpa [c_j] using congrArg Fin.val hqc⟩
  let q_sub : Fin L × Fin k → ↥(stripBox k ε) := fun ij ↦ (hpick ij).choose
  let p' : Fin L × Fin k → EuclideanSpace ℝ (Fin (k + 1)) := fun ij ↦ (q_sub ij).1
  obtain ⟨hFp', _, hg'_open⟩ := hr_ball p'
    (Metric.mem_ball.mpr ((dist_pi_lt_iff hr_pos).mpr fun ij ↦ ((hpick ij).choose_spec.1).2))
  let u' : Fin L → ↥(stripBox k ε) := fun i ↦
    ⟨g p' i, openStripBox_subset_stripBox k ε (hg'_open i)⟩
  have hcol_ne_mod : ∀ (i : Fin L) (j : Fin k), (col (u' i) : ℕ) ≠ (j : ℕ) % N := fun i j heq ↦ by
    have h0 := congrFun (congrArg Prod.fst hFp') (i, j)
    simp only [stripConstraintMap, Prod.fst_zero, Pi.zero_apply] at h0
    have hd1 : Dist.dist (u' i) (q_sub (i, j)) = 1 := by
      rw [Subtype.dist_eq, dist_eq_norm]; change ‖g p' i - p' (i, j)‖ = 1
      rw [← Real.sqrt_sq (norm_nonneg _), show ‖g p' i - p' (i, j)‖ ^ 2 = 1 by linarith,
        Real.sqrt_one]
    exact hcol_prop hd1 (Fin.ext (heq.trans (hpick (i, j)).choose_spec.2.symm))
  have hN_ge_k : k ≤ N := by
    by_contra! hN_lt_k
    exact hcol_ne_mod 0 ⟨(col (u' 0) : ℕ), (col (u' 0)).isLt.trans hN_lt_k⟩
      (Nat.mod_eq_of_lt (col (u' 0)).isLt).symm
  have hcol_ge_k : ∀ i : Fin L, k ≤ (col (u' i) : ℕ) := fun i ↦ by
    by_contra! hlt_k
    exact hcol_ne_mod i ⟨(col (u' i) : ℕ), hlt_k⟩
      (Nat.mod_eq_of_lt (hlt_k.trans_le hN_ge_k)).symm
  have hadj_u' : ∀ i : Fin L,
      (unitDistGraph ↥(stripBox k ε)).Adj (u' i) (u' (i + ⟨1, by omega⟩)) := fun i ↦ by
    rw [unitDistGraph_adj, Subtype.dist_eq, dist_eq_norm]
    have h0 := congrFun (congrArg Prod.snd hFp') i
    simp only [stripConstraintMap, Prod.snd_zero, Pi.zero_apply] at h0
    rw [h1eq] at h0; change ‖g p' i - g p' (i + ⟨1, by omega⟩)‖ = 1
    rw [← Real.sqrt_sq (norm_nonneg _),
      show ‖g p' i - g p' (i + ⟨1, by omega⟩)‖ ^ 2 = 1 by linarith, Real.sqrt_one]
  let hom : cycleGraph L →g unitDistGraph ↥(stripBox k ε) := cycleGraphHomOfAdj hL3 u' hadj_u'
  let c2 : (cycleGraph L).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨(col (u' i) : ℕ) - k, by
      have h1 := hcol_ge_k i; have h2 := Fin.isLt (col (u' i)); omega⟩) fun {x y} hxy heq ↦ by
    have h1 := hcol_ge_k x; have h2 := hcol_ge_k y
    have hval : (col (u' x) : ℕ) - k = (col (u' y) : ℕ) - k := congrArg Fin.val heq
    have hcol_eq : col (u' x) = col (u' y) := Fin.ext (by omega)
    exact hcol_prop (hom.map_rel hxy) hcol_eq
  exact odd_cycle_not_colorable_two hL3 hLodd ⟨c2⟩

/-- **Claim 3 (`main.tex:306-311`)**: For every `ε > 0`, any proper everywhere-dense coloring of
`stripBox 1 ε` (`ℝ × [0, ε]` inside `EuclideanSpace ℝ (Fin 2)`) requires at least `4` colors. -/
theorem claim3_four_le_denseUnitChromaticNumber_strip {ε : ℝ} (hε : 0 < ε) :
    (4 : ℕ∞) ≤ denseUnitChromaticNumber ↥(stripBox 1 ε) := by
  simpa using claim4_le_denseUnitChromaticNumber_stripBox (k := 1) le_rfl hε

/-- **Claim 3 on `WithLp 2 (ℝ × Set.Icc 0 ε)`**: Isometric reformulation on `ℝ × [0, ε]` equipped
with the Euclidean `L²` metric via `strip2DEquiv ε`. -/
theorem claim3_four_le_denseUnitChromaticNumber_strip2D {ε : ℝ} (hε : 0 < ε) :
    (4 : ℕ∞) ≤ denseUnitChromaticNumber (WithLp 2 (ℝ × Set.Icc (0 : ℝ) ε)) := by
  rw [(strip2DEquiv ε).denseUnitChromaticNumber_eq]
  exact claim3_four_le_denseUnitChromaticNumber_strip hε

end StripLowerBound

end Papers.arxiv_2607_19946
