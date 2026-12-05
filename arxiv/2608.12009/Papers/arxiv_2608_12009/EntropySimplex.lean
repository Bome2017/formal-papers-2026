/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.Variance
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.StdSimplex

import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import PaperLib.InformationTheory.Entropy.FannesAudenaert
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Example `ex:entropy`: `ℓ₁ / ℓ_∞` Simplex Geometry, Pinsker Strong Convexity, and Softmax Prox

Formalizes Example `ex:entropy` (`sections/03_theory.tex:42-44`) and the entropic mirror /
Kullback--Leibler projection update (`sections/04_experiment.tex:79-83`) on the canonical finite-
dimensional `ℓ₁` normed vector space `L1Space d := PiLp 1 (fun _ : Fin d ↦ ℝ)`:

- Exact `ℓ_∞` dual-norm characterization on `StrongDual ℝ (L1Space d)` and explicit failure of the
  parallelogram identity (`2 ≤ d`), proving no `InnerProductSpace ℝ (L1Space d)` structure exists.
- The probability simplex `simplexSet d` (`Δ`), its strict interior `simplexPosSet d` (`Δ⁺`),
  compactness, convexity, bridge to `Convexity.StdSimplex`, and the proper lower-semicontinuous
  convex indicator `simplexIndicator d` (`h = ι_Δ`).
- Negative entropy `negEntropy x = ∑ i, x i * Real.log (x i)`, its continuity on `L1Space d`, its
  Fréchet derivative on `{x | ∀ i, x i ≠ 0}` (in particular `simplexPosSet d`), exact KL Bregman
  divergence `bregmanDivergence negEntropy x y = ∑ i, x i * Real.log (x i / y i)`, asymmetry of KL
  divergence (`2 ≤ d`), and `1`-strong convexity wrt `‖·‖₁` via Pinsker's inequality
  (`TauCeti.etvDist_sq_le_two_mul_klDiv`), extending by continuity from `Δ⁺` to `Δ` to yield
  `IsDGFOn (simplexSet d) (simplexPosSet d) negEntropy`.
- Closed-form softmax renormalization `softmaxProx` and its exact equality with `bregmanProx`.
- Sharp counterexample `not_samplingSecondMoment_l1Space_one` (`d = 2, n = 4, b = 2`) proving that
  `σ_b > 1` is genuinely necessary in the `ℓ₁ / ℓ_∞` geometry.

## Main declarations

- `L1Space`, `basisVec`, `strongDual_l1_apply_eq_sum`, `strongDual_l1_opNorm_le_iff`,
  `strongDual_l1_norm_eq`, `strongDual_l1_norm_eq_ciSup`, `l1Space_not_parallelogram`,
  `not_innerProductSpace_l1Space`.
- `simplexSet`, `simplexPosSet`, `simplexUniform`, `simplexSet_iff_stdSimplex`,
  `convex_simplexSet`, `convex_simplexPosSet`, `isClosed_simplexSet`, `isCompact_simplexSet`,
  `simplexIndicator`, `isProper_simplexIndicator`, `lowerSemicontinuous_simplexIndicator`,
  `convex_epigraph_simplexIndicator`.
- `negEntropy`, `negEntropyGrad`, `continuous_negEntropy`, `hasFDerivAt_negEntropy`,
  `fderiv_negEntropy_apply`, `continuousOn_fderiv_negEntropy`, `bregmanDivergence_negEntropy_eq_kl`,
  `half_norm_sq_le_bregmanDivergence_negEntropy`, `isDGFOn_negEntropy`,
  `bregmanDivergence_negEntropy_asymm`.
- `softmaxProx`, `softmaxProx_mem_simplexPosSet`, `isBregmanProxMin_softmaxProx`,
  `bregmanProx_negEntropy_eq_softmaxProx`.
- `four_thirds_le_of_samplingSecondMoment_l1Space`, `not_samplingSecondMoment_l1Space_one`.

## Source correspondence

- `sections/03_theory.tex` (, lines 42–44): `ℓ₁ / ℓ_∞` pairing, simplex
  indicator `ι_Δ`, negative-entropy kernel, Pinsker `1`-strong convexity, KL divergence asymmetry,
  lack of inner-product polarization, and strict `σ_b > 1`.
- `sections/04_experiment.tex` (, lines 78–84): closed-form entropic mirror /
  KL-projection softmax update.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_12009

private lemma continuous_sum_finset {α M ι : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {α M ι : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {t : Set α} (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### `ℓ₁ / ℓ_∞` normed dual geometry and non-Hilbert structure -/

section L1DualGeometry

/-- Finite-dimensional real `ℓ₁` normed vector space `(ℝ^d, ‖·‖₁)`. -/
abbrev L1Space (d : ℕ) : Type :=
  PiLp 1 (fun _ : Fin d ↦ ℝ)

/-- Canonical `i`-th standard basis vector `e_i` in `L1Space d`. -/
def basisVec {d : ℕ} (i : Fin d) : L1Space d :=
  (WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single i 1)

/-- Definitional unfolding of `basisVec`. -/
theorem basisVec_def {d : ℕ} (i : Fin d) :
    basisVec i = (WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single i 1) :=
  (rfl)

theorem basisVec_eq_single {d : ℕ} (i : Fin d) :
    basisVec i = PiLp.single 1 i (1 : ℝ) :=
  (rfl)

@[simp]
theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then 1 else 0 := by
  rw [basisVec_eq_single, PiLp.single_apply]

@[simp]
theorem norm_basisVec {d : ℕ} (i : Fin d) : ‖basisVec i‖ = 1 := by
  rw [basisVec_eq_single, PiLp.norm_single, norm_one]

/-- Every vector `x : L1Space d` decomposes in the canonical basis as `∑ i, x i • basisVec i`. -/
theorem eq_sum_smul_basisVec {d : ℕ} (x : L1Space d) :
    x = ∑ i : Fin d, x i • basisVec i := by
  refine PiLp.ext fun j ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin d, (x i • basisVec i).ofLp j = if i = j then x j else 0 := by
    intro i
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change x i * basisVec i j = if i = j then x j else 0
    rw [basisVec_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- Coordinate evaluation of a continuous linear functional `g : StrongDual ℝ (L1Space d)`. -/
theorem strongDual_l1_apply_eq_sum {d : ℕ} (g : StrongDual ℝ (L1Space d)) (x : L1Space d) :
    g x = ∑ i : Fin d, x i * g (basisVec i) := by
  conv_lhs => rw [eq_sum_smul_basisVec x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Dual-norm bound `‖g‖ ≤ C` on `StrongDual ℝ (L1Space d)` in terms of coordinate values
`|g (basisVec i)| ≤ C` (`0 ≤ C`). -/
theorem strongDual_l1_opNorm_le_iff {d : ℕ} (g : StrongDual ℝ (L1Space d)) {C : ℝ}
    (hC : 0 ≤ C) :
    ‖g‖ ≤ C ↔ ∀ i : Fin d, |g (basisVec i)| ≤ C := by
  constructor
  · intro hg i
    have h := g.le_opNorm (basisVec i)
    rw [Real.norm_eq_abs, norm_basisVec, mul_one] at h
    exact h.trans hg
  · intro hcoord
    refine ContinuousLinearMap.opNorm_le_bound g hC fun x ↦ ?_
    rw [Real.norm_eq_abs, strongDual_l1_apply_eq_sum, PiLp.norm_eq_of_L1]
    calc |∑ i : Fin d, x i * g (basisVec i)|
        ≤ ∑ i : Fin d, |x i * g (basisVec i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |x i| * |g (basisVec i)| := by
          refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin d, |x i| * C := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
      _ = C * ∑ i : Fin d, ‖x i‖ := by
          rw [← Finset.sum_mul, mul_comm]
          simp only [Real.norm_eq_abs]

/-- When `d = 0`, `L1Space 0` is trivial so every `g : StrongDual ℝ (L1Space 0)` has `‖g‖ = 0`. -/
theorem strongDual_l1_norm_zero {g : StrongDual ℝ (L1Space 0)} : ‖g‖ = 0 := by
  have hle : ‖g‖ ≤ 0 := (strongDual_l1_opNorm_le_iff g le_rfl).mpr fun i ↦ Fin.elim0 i
  exact le_antisymm hle (norm_nonneg g)

/-- **Dual-norm `ℓ_∞` characterization (`sup'` form)** (`sections/03_theory.tex:43`): for `0 < d`,
the dual norm on `StrongDual ℝ (L1Space d)` equals the maximum coordinate modulus on basis
vectors. -/
theorem strongDual_l1_norm_eq {d : ℕ} (hd : 0 < d) (g : StrongDual ℝ (L1Space d)) :
    ‖g‖ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd))
        (fun i : Fin d ↦ |g ((WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single i 1))|) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  let S : ℝ := Finset.univ.sup' hne (fun i : Fin d ↦ |g (basisVec i)|)
  have hS_nn : 0 ≤ S := by
    let i₀ : Fin d := ⟨0, hd⟩
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun i : Fin d ↦ |g (basisVec i)|) (Finset.mem_univ i₀))
  have hle : ‖g‖ ≤ S :=
    (strongDual_l1_opNorm_le_iff g hS_nn).mpr fun i ↦
      Finset.le_sup' (f := fun j : Fin d ↦ |g (basisVec j)|) (Finset.mem_univ i)
  have hge : S ≤ ‖g‖ :=
    Finset.sup'_le hne _ fun i _ ↦
      (strongDual_l1_opNorm_le_iff g (norm_nonneg g)).mp le_rfl i
  exact le_antisymm hle hge

/-- **Dual-norm `ℓ_∞` characterization (`iSup` form)** (`sections/03_theory.tex:43`): valid for
every `d : ℕ` (including `d = 0`, where both sides vanish). -/
theorem strongDual_l1_norm_eq_ciSup {d : ℕ} (g : StrongDual ℝ (L1Space d)) :
    ‖g‖ = ⨆ i : Fin d, |g ((WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single i 1))| := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [strongDual_l1_norm_zero, Real.iSup_of_isEmpty]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [strongDual_l1_norm_eq hd g]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      exact le_ciSup (Finite.bddAbove_range
        (fun j : Fin d ↦ |g ((WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single j 1))|)) i
    · refine ciSup_le fun i ↦ ?_
      exact Finset.le_sup'
        (f := fun j : Fin d ↦ |g ((WithLp.equiv 1 (Fin d → ℝ)).symm (Pi.single j 1))|)
        (Finset.mem_univ i)

/-- **Failure of the parallelogram law in `L1Space d` (`2 ≤ d`)**: the `ℓ₁` norm violates the
parallelogram identity on `e₀, e₁` (`8 ≠ 4`). -/
theorem l1Space_not_parallelogram {d : ℕ} (hd : 2 ≤ d) :
    ∃ x y : L1Space d, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e₀ : L1Space d := basisVec i₀
  let e₁ : L1Space d := basisVec i₁
  have hplus : ‖e₀ + e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1,
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun i ↦ ‖(e₀ + e₁) i‖)
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ ‖(e₀ + e₁) i‖)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have hi₀ : ‖(e₀ + e₁) i₀‖ = 1 := by simp [e₀, e₁, PiLp.add_apply, hne]
    have hi₁ : ‖(e₀ + e₁) i₁‖ = 1 := by simp [e₀, e₁, PiLp.add_apply, hne.symm]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖(e₀ + e₁) i‖ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [e₀, e₁, PiLp.add_apply, h0, h1]
    rw [hi₀, hi₁, hrest]
    norm_num
  have hminus : ‖e₀ - e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1,
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun i ↦ ‖(e₀ - e₁) i‖)
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ ‖(e₀ - e₁) i‖)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have hi₀ : ‖(e₀ - e₁) i₀‖ = 1 := by simp [e₀, e₁, PiLp.sub_apply, hne]
    have hi₁ : ‖(e₀ - e₁) i₁‖ = 1 := by simp [e₀, e₁, PiLp.sub_apply, hne.symm]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ‖(e₀ - e₁) i‖ = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have h0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [e₀, e₁, PiLp.sub_apply, h0, h1]
    rw [hi₀, hi₁, hrest]
    norm_num
  refine ⟨e₀, e₁, ?_⟩
  rw [hplus, hminus, norm_basisVec, norm_basisVec]
  norm_num

/-- **Non-Hilbert theorem (`sections/03_theory.tex:43`)**: for `2 ≤ d`, `L1Space d` admits no
`InnerProductSpace ℝ (L1Space d)` structure compatible with its `ℓ₁` norm. -/
theorem not_innerProductSpace_l1Space {d : ℕ} (hd : 2 ≤ d)
    (inst : InnerProductSpace ℝ (L1Space d)) : False := by
  obtain ⟨x, y, hne⟩ := l1Space_not_parallelogram hd
  exact hne (@parallelogram_law_with_norm ℝ (L1Space d) _ _ inst x y)

end L1DualGeometry

/-! ### Probability simplex `Δ`, interior `Δ⁺`, and indicator `h = ι_Δ` -/

section Simplex

/-- The closed probability simplex `Δ = {x ∈ ℓ₁^d : x ≥ 0, ∑ i, x_i = 1}`
(`sections/03_theory.tex:43`). -/
def simplexSet (d : ℕ) : Set (L1Space d) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1}

/-- Membership characterization for `simplexSet d`. -/
@[simp]
theorem mem_simplexSet_iff {d : ℕ} {x : L1Space d} :
    x ∈ simplexSet d ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1 :=
  Iff.rfl

/-- The strictly positive relative interior `Δ⁺ = {x ∈ ℓ₁^d : x > 0, ∑ i, x_i = 1}` of the
probability simplex. -/
def simplexPosSet (d : ℕ) : Set (L1Space d) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i : Fin d, x i = 1}

/-- Membership characterization for `simplexPosSet d`. -/
@[simp]
theorem mem_simplexPosSet_iff {d : ℕ} {x : L1Space d} :
    x ∈ simplexPosSet d ↔ (∀ i, 0 < x i) ∧ ∑ i : Fin d, x i = 1 :=
  Iff.rfl

/-- Equivalence between `simplexSet d` and Mathlib's `Convexity.StdSimplex ℝ (Fin d)` weight
vectors. -/
theorem simplexSet_iff_stdSimplex {d : ℕ} {x : L1Space d} :
    x ∈ simplexSet d ↔
      WithLp.equiv 1 (Fin d → ℝ) x ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin d) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff, Set.mem_iInter]
  simp [mem_simplexSet_iff]

/-- Every point of `simplexPosSet d` lies in `simplexSet d`. -/
theorem simplexPosSet_subset_simplexSet (d : ℕ) : simplexPosSet d ⊆ simplexSet d :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2⟩

/-- Uniform probability vector `(1/d, …, 1/d)` in `L1Space d`. -/
def simplexUniform (d : ℕ) : L1Space d :=
  (WithLp.equiv 1 (Fin d → ℝ)).symm (fun _ ↦ (d : ℝ)⁻¹)

@[simp]
theorem simplexUniform_apply {d : ℕ} (i : Fin d) :
    simplexUniform d i = (d : ℝ)⁻¹ :=
  (rfl)

/-- For `0 < d`, `simplexUniform d` belongs to the positive simplex interior `simplexPosSet d`. -/
theorem simplexUniform_mem_simplexPosSet {d : ℕ} (hd : 0 < d) :
    simplexUniform d ∈ simplexPosSet d := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun _ ↦ inv_pos.mpr hdpos, ?_⟩
  simp [mul_inv_cancel₀ hdpos.ne']

/-- For `0 < d`, `simplexPosSet d` is nonempty. -/
theorem nonempty_simplexPosSet {d : ℕ} (hd : 0 < d) : (simplexPosSet d).Nonempty :=
  ⟨simplexUniform d, simplexUniform_mem_simplexPosSet hd⟩

/-- For `0 < d`, `simplexSet d` is nonempty. -/
theorem nonempty_simplexSet {d : ℕ} (hd : 0 < d) : (simplexSet d).Nonempty :=
  ⟨simplexUniform d, simplexPosSet_subset_simplexSet d (simplexUniform_mem_simplexPosSet hd)⟩

/-- `simplexSet d` is convex. -/
theorem convex_simplexSet (d : ℕ) : Convex ℝ (simplexSet d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- `simplexPosSet d` is convex. -/
theorem convex_simplexPosSet (d : ℕ) : Convex ℝ (simplexPosSet d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      simpa using mul_pos hb_pos (hy.1 i)
    · have hax : 0 < a * x i := mul_pos ha_pos (hx.1 i)
      have hby : 0 ≤ b * y i := mul_nonneg hb (hy.1 i).le
      linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- `simplexSet d` is closed in `L1Space d`. -/
theorem isClosed_simplexSet (d : ℕ) : IsClosed (simplexSet d) := by
  have hset : simplexSet d =
      (⋂ i : Fin d, {x : L1Space d | 0 ≤ x i}) ∩ {x : L1Space d | ∑ i : Fin d, x i = 1} := by
    ext x
    simp [simplexSet]
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun i ↦ ?_) ?_
  · exact isClosed_le continuous_const (PiLp.continuous_apply 1 _ i)
  · exact isClosed_eq
      (continuous_sum_finset Finset.univ fun i _ ↦ PiLp.continuous_apply 1 _ i)
      continuous_const

/-- Every point of `simplexSet d` has `ℓ₁` norm equal to `1`. -/
theorem norm_eq_one_of_mem_simplexSet {d : ℕ} {x : L1Space d} (hx : x ∈ simplexSet d) :
    ‖x‖ = 1 := by
  rw [PiLp.norm_eq_of_L1]
  have hterm : ∑ i : Fin d, ‖x i‖ = ∑ i : Fin d, x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  rw [hterm, hx.2]

/-- `simplexSet d` is compact in `L1Space d`. -/
theorem isCompact_simplexSet (d : ℕ) : IsCompact (simplexSet d) := by
  have hsub : simplexSet d ⊆ Metric.closedBall (0 : L1Space d) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_one_of_mem_simplexSet hx]
  exact (isCompact_closedBall (0 : L1Space d) 1).of_isClosed_subset
    (isClosed_simplexSet d) hsub

/-- Extended-real indicator function `h = ι_Δ` of the probability simplex `simplexSet d`
(`sections/03_theory.tex:43`). -/
def simplexIndicator (d : ℕ) (x : L1Space d) : EReal :=
  @ite EReal (x ∈ simplexSet d) (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `simplexIndicator`. -/
theorem simplexIndicator_def (d : ℕ) (x : L1Space d) :
    simplexIndicator d x = @ite EReal (x ∈ simplexSet d) (Classical.propDecidable _) 0 ⊤ :=
  (rfl)

@[simp]
theorem simplexIndicator_of_mem {d : ℕ} {x : L1Space d} (hx : x ∈ simplexSet d) :
    simplexIndicator d x = 0 := by
  simp [simplexIndicator_def, hx]

@[simp]
theorem simplexIndicator_of_notMem {d : ℕ} {x : L1Space d} (hx : x ∉ simplexSet d) :
    simplexIndicator d x = ⊤ := by
  simp [simplexIndicator_def, hx]

@[simp]
theorem setOf_simplexIndicator_ne_top (d : ℕ) :
    {u : L1Space d | simplexIndicator d u ≠ ⊤} = simplexSet d := by
  ext u
  by_cases hu : u ∈ simplexSet d <;> simp [hu]

/-- For `0 < d`, `simplexIndicator d` is proper (`TauCeti.IsProper`). -/
theorem isProper_simplexIndicator {d : ℕ} (hd : 0 < d) :
    TauCeti.IsProper (simplexIndicator d) := by
  refine TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ simplexSet d <;> simp [hx]
  · obtain ⟨x₀, hx₀⟩ := nonempty_simplexSet hd
    exact ⟨x₀, by simp [hx₀]⟩

/-- `simplexIndicator d` is lower semicontinuous on `L1Space d`. -/
theorem lowerSemicontinuous_simplexIndicator (d : ℕ) :
    LowerSemicontinuous (simplexIndicator d) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  change IsOpen {x : L1Space d | y < simplexIndicator d x}
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · simp
  · rcases eq_or_ne y ⊥ with rfl | hy_bot
    · have huniv : {x : L1Space d | (⊥ : EReal) < simplexIndicator d x} = Set.univ := by
        ext x
        by_cases hx : x ∈ simplexSet d <;> simp [hx]
      rw [huniv]
      exact isOpen_univ
    · have hy_coe : ((y.toReal : ℝ) : EReal) = y := EReal.coe_toReal hy_top hy_bot
      by_cases hy0 : y.toReal < 0
      · have huniv : {x : L1Space d | y < simplexIndicator d x} = Set.univ := by
          ext x
          rw [Set.mem_ofPred_eq, ← hy_coe]
          by_cases hx : x ∈ simplexSet d
          · simp only [hx, simplexIndicator_of_mem, Set.mem_univ, iff_true]
            exact EReal.coe_lt_coe_iff.mpr hy0
          · simp [hx, lt_top_iff_ne_top]
        rw [huniv]
        exact isOpen_univ
      · push Not at hy0
        have hcomp : {x : L1Space d | y < simplexIndicator d x} = (simplexSet d)ᶜ := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_compl_iff]
          by_cases hx : x ∈ simplexSet d
          · simp only [hx, simplexIndicator_of_mem, not_true_eq_false, iff_false, not_lt]
            rw [← hy_coe]
            exact EReal.coe_le_coe_iff.mpr hy0
          · simp [hx, lt_top_iff_ne_top.mpr hy_top]
        rw [hcomp]
        exact (isClosed_simplexSet d).isOpen_compl

/-- The epigraph of `simplexIndicator d` is convex. -/
theorem convex_epigraph_simplexIndicator (d : ℕ) :
    Convex ℝ {p : L1Space d × ℝ | simplexIndicator d p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_mem : p.1 ∈ simplexSet d ∧ 0 ≤ p.2 := by
    by_cases h1 : p.1 ∈ simplexSet d
    · simp only [simplexIndicator_of_mem h1] at hp
      exact ⟨h1, EReal.coe_nonneg.mp hp⟩
    · simp [h1] at hp
  have hq_mem : q.1 ∈ simplexSet d ∧ 0 ≤ q.2 := by
    by_cases h1 : q.1 ∈ simplexSet d
    · simp only [simplexIndicator_of_mem h1] at hq
      exact ⟨h1, EReal.coe_nonneg.mp hq⟩
    · simp [h1] at hq
  have hcomb : (a • p + b • q).1 ∈ simplexSet d :=
    convex_simplexSet d hp_mem.1 hq_mem.1 ha hb hab
  have hval : 0 ≤ (a • p + b • q).2 := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hp_mem.2) (mul_nonneg hb hq_mem.2)
  rw [simplexIndicator_of_mem hcomb]
  exact EReal.coe_nonneg.mpr hval

end Simplex

/-! ### Negative entropy kernel, KL Bregman divergence, Pinsker convexity, and asymmetry -/

section NegativeEntropy

/-- Negative Shannon entropy kernel `ψ(x) = ∑ i, x_i * log x_i` on `L1Space d`
(`sections/03_theory.tex:43`). -/
def negEntropy {d : ℕ} (x : L1Space d) : ℝ :=
  ∑ i : Fin d, x i * Real.log (x i)

/-- Definitional unfolding of `negEntropy`. -/
theorem negEntropy_def {d : ℕ} (x : L1Space d) :
    negEntropy x = ∑ i : Fin d, x i * Real.log (x i) :=
  (rfl)

/-- `negEntropy` is continuous everywhere on `L1Space d`. -/
theorem continuous_negEntropy {d : ℕ} : Continuous (@negEntropy d) := by
  have heq : (@negEntropy d) = fun x : L1Space d ↦ ∑ i : Fin d, x i * Real.log (x i) := rfl
  rw [heq]
  refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
  exact Real.continuous_mul_log.comp (PiLp.continuous_apply 1 _ i)

/-- Formal Fréchet gradient functional `v ↦ ∑ i, (log (x_i) + 1) * v_i` of `negEntropy` at `x`. -/
def negEntropyGrad {d : ℕ} (x : L1Space d) : StrongDual ℝ (L1Space d) :=
  ∑ i : Fin d, (Real.log (x i) + 1) • PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i

/-- Definitional unfolding of `negEntropyGrad`. -/
theorem negEntropyGrad_def {d : ℕ} (x : L1Space d) :
    negEntropyGrad x = ∑ i : Fin d, (Real.log (x i) + 1) • PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i :=
  (rfl)

@[simp]
theorem negEntropyGrad_apply {d : ℕ} (x v : L1Space d) :
    negEntropyGrad x v = ∑ i : Fin d, (Real.log (x i) + 1) * v i := by
  simp [negEntropyGrad_def, smul_apply, PiLp.proj_apply, smul_eq_mul]

/-- Fréchet derivative of `negEntropy` at any point `x : L1Space d` with all coordinates nonzero. -/
theorem hasFDerivAt_negEntropy {d : ℕ} {x : L1Space d} (hx : ∀ i : Fin d, x i ≠ 0) :
    HasFDerivAt negEntropy (negEntropyGrad x) x := by
  have heq : negEntropy = ∑ i : Fin d, fun z : L1Space d ↦ z i * Real.log (z i) := by
    ext z
    simp [negEntropy_def]
  rw [heq]
  refine HasFDerivAt.sum fun i _ ↦ ?_
  have hd_mul : HasDerivAt (fun r : ℝ ↦ r * Real.log r) (Real.log (x i) + 1) (x i) := by
    have h := (hasDerivAt_id (x i)).mul (Real.hasDerivAt_log (hx i))
    have hfun : (id * Real.log : ℝ → ℝ) = fun r : ℝ ↦ r * Real.log r := rfl
    have hval : 1 * Real.log (x i) + id (x i) * (x i)⁻¹ = Real.log (x i) + 1 := by
      simp [hx i]
    rw [hfun, hval] at h
    exact h
  have hp : HasFDerivAt (fun z : L1Space d ↦ z i) (PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i) x :=
    (PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i : L1Space d →L[ℝ] ℝ).hasFDerivAt
  exact hd_mul.comp_hasFDerivAt x hp

/-- `negEntropy` is Fréchet differentiable at every `x` with all coordinates nonzero. -/
theorem differentiableAt_negEntropy {d : ℕ} {x : L1Space d} (hx : ∀ i : Fin d, x i ≠ 0) :
    DifferentiableAt ℝ negEntropy x :=
  (hasFDerivAt_negEntropy hx).differentiableAt

/-- `negEntropy` is Fréchet differentiable at every interior simplex point `x ∈ simplexPosSet d`. -/
theorem differentiableAt_negEntropy_of_mem {d : ℕ} {x : L1Space d} (hx : x ∈ simplexPosSet d) :
    DifferentiableAt ℝ negEntropy x :=
  differentiableAt_negEntropy fun i ↦ (hx.1 i).ne'

/-- Coordinate evaluation of `fderiv ℝ negEntropy x` at any point with all coordinates nonzero. -/
theorem fderiv_negEntropy_apply {d : ℕ} {x : L1Space d} (hx : ∀ i : Fin d, x i ≠ 0)
    (v : L1Space d) :
    fderiv ℝ negEntropy x v = ∑ i : Fin d, (Real.log (x i) + 1) * v i := by
  rw [(hasFDerivAt_negEntropy hx).fderiv, negEntropyGrad_apply]

/-- `fderiv ℝ negEntropy` is continuous on the positive simplex interior `simplexPosSet d`. -/
theorem continuousOn_fderiv_negEntropy {d : ℕ} :
    ContinuousOn (fderiv ℝ negEntropy) (simplexPosSet d) := by
  have hcongr : EqOn (fderiv ℝ negEntropy) negEntropyGrad (simplexPosSet d) := by
    intro x hx
    exact (hasFDerivAt_negEntropy fun i ↦ (hx.1 i).ne').fderiv
  refine ContinuousOn.congr ?_ hcongr
  refine continuousOn_sum_finset Finset.univ fun i _ ↦ ?_
  have hcoeff : ContinuousOn (fun x : L1Space d ↦ Real.log (x i) + 1) (simplexPosSet d) :=
    ((PiLp.continuous_apply 1 (fun _ : Fin d ↦ ℝ) i).continuousOn.log
      fun _ hx ↦ (hx.1 i).ne').add continuousOn_const
  rw [show (fun x : L1Space d ↦ (Real.log (x i) + 1) • PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i) =
      (fun x : L1Space d ↦ Real.log (x i) + 1) •
        (fun _ : L1Space d ↦ PiLp.proj 1 (fun _ : Fin d ↦ ℝ) i) from rfl]
  exact hcoeff.smul continuousOn_const

/-- **Exact Kullback--Leibler Bregman divergence** (`sections/03_theory.tex:43`): for
`x ∈ simplexSet d` and `y ∈ simplexPosSet d`,
`bregmanDivergence negEntropy x y = ∑ i, x_i * log (x_i / y_i)`. -/
theorem bregmanDivergence_negEntropy_eq_kl {d : ℕ} {x y : L1Space d}
    (hx : x ∈ simplexSet d) (hy : y ∈ simplexPosSet d) :
    bregmanDivergence negEntropy x y = ∑ i : Fin d, x i * Real.log (x i / y i) := by
  rw [bregmanDivergence_def, negEntropy_def, negEntropy_def,
    fderiv_negEntropy_apply (fun i ↦ (hy.1 i).ne')]
  simp_rw [PiLp.sub_apply]
  have hsub :
      (∑ i : Fin d, x i * Real.log (x i)) - (∑ i : Fin d, y i * Real.log (y i)) -
        ∑ i : Fin d, (Real.log (y i) + 1) * (x i - y i) =
      ∑ i : Fin d, (x i * Real.log (x i) - y i * Real.log (y i) -
        (Real.log (y i) + 1) * (x i - y i)) := by
    simp_rw [← Finset.sum_sub_distrib]
  rw [hsub]
  have hterm : ∀ i : Fin d,
      x i * Real.log (x i) - y i * Real.log (y i) - (Real.log (y i) + 1) * (x i - y i) =
        x i * Real.log (x i / y i) - (x i - y i) := by
    intro i
    by_cases hxi : x i = 0
    · simp [hxi]
      ring
    · rw [Real.log_div hxi (hy.1 i).ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, hx.2, hy.2, sub_self, sub_zero]

private noncomputable def simplexPMF {d : ℕ} {x : L1Space d} (hx : x ∈ simplexSet d) :
    PMF (Fin d) :=
  PMF.ofFintype (fun i : Fin d ↦ ENNReal.ofReal (x i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx.1 i), hx.2, ENNReal.ofReal_one])

private lemma simplexPMF_toMeasure_real_singleton {d : ℕ} {x : L1Space d} (hx : x ∈ simplexSet d)
    (i : Fin d) :
    (simplexPMF hx).toMeasure.real {i} = x i := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i)]
  simp only [simplexPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (hx.1 i)

private lemma simplexPMF_toMeasure_singleton_ne_zero {d : ℕ} {y : L1Space d}
    (hy : y ∈ simplexPosSet d) (i : Fin d) :
    (simplexPMF (simplexPosSet_subset_simplexSet d hy)).toMeasure {i} ≠ 0 := by
  rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i)]
  simp only [simplexPMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hy.1 i

/-- Nonnegativity of the KL divergence sum `∑ i, x_i * log (x_i / y_i)` via Gibbs' inequality. -/
private lemma kl_sum_nonneg {d : ℕ} {x y : L1Space d} (hx : x ∈ simplexSet d)
    (hy : y ∈ simplexPosSet d) :
    0 ≤ ∑ i : Fin d, x i * Real.log (x i / y i) := by
  have hterm : ∀ i : Fin d, x i - y i ≤ x i * Real.log (x i / y i) := by
    intro i
    rcases (hx.1 i).eq_or_lt with hxi0 | hxi_pos
    · rw [← hxi0, zero_mul, zero_sub]
      linarith [hy.1 i]
    · have hlog : Real.log (y i / x i) ≤ y i / x i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hy.1 i) hxi_pos)
      have hneg : Real.log (y i / x i) = -Real.log (x i / y i) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hxi_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hxi_pos.ne', mul_one, mul_neg] at hmul
      linarith
  have hsum : ∑ i : Fin d, (x i - y i) ≤ ∑ i : Fin d, x i * Real.log (x i / y i) :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [Finset.sum_sub_distrib, hx.2, hy.2, sub_self] at hsum
  exact hsum

/-- **Pinsker quadratic lower bound (`sections/03_theory.tex:43`)**: for `x ∈ simplexSet d` and
`y ∈ simplexPosSet d`, `(1 / 2) * ‖x - y‖₁^2 ≤ D_ψ(x, y)`. -/
theorem half_norm_sq_le_bregmanDivergence_negEntropy {d : ℕ} {x y : L1Space d}
    (hx : x ∈ simplexSet d) (hy : y ∈ simplexPosSet d) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ bregmanDivergence negEntropy x y := by
  let μ := (simplexPMF hx).toMeasure
  let ν := (simplexPMF (simplexPosSet_subset_simplexSet d hy)).toMeasure
  have hkl : InformationTheory.klDiv μ ν =
      ENNReal.ofReal (bregmanDivergence negEntropy x y) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (simplexPMF_toMeasure_singleton_ne_zero hy)]
    have hμ_univ : μ.real Set.univ = 1 := probReal_univ
    have hν_univ : ν.real Set.univ = 1 := probReal_univ
    have hsum : (∑ i : Fin d, μ.real {i} * Real.log (μ.real {i} / ν.real {i})) =
        bregmanDivergence negEntropy x y := by
      rw [bregmanDivergence_negEntropy_eq_kl hx hy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [simplexPMF_toMeasure_real_singleton hx i,
        simplexPMF_toMeasure_real_singleton (simplexPosSet_subset_simplexSet d hy) i]
    rw [hsum, hμ_univ, hν_univ, add_sub_cancel_right]
  have htv : etvDist μ ν = ENNReal.ofReal ‖x - y‖ := by
    rw [← MeasureTheory.ofReal_tvDist, InformationTheory.tvDist_eq_sum_abs, PiLp.norm_eq_of_L1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexPMF_toMeasure_real_singleton hx i,
      simplexPMF_toMeasure_real_singleton (simplexPosSet_subset_simplexSet d hy) i,
      PiLp.sub_apply, Real.norm_eq_abs]
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  rw [htv, hkl, ← ENNReal.ofReal_pow (norm_nonneg _),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpinsker
  have hD_nn : 0 ≤ bregmanDivergence negEntropy x y := by
    rw [bregmanDivergence_negEntropy_eq_kl hx hy]
    exact kl_sum_nonneg hx hy
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hD_nn)).mp hpinsker
  linarith

/-- `negEntropy` is `1`-strongly convex wrt `‖·‖₁` on the interior `simplexPosSet d`. -/
theorem isStronglyConvexWrt_negEntropy_simplexPosSet (d : ℕ) :
    TauCeti.IsStronglyConvexWrt (simplexPosSet d) norm 1 negEntropy := by
  rw [TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge (convex_simplexPosSet d)
    (fun c v ↦ norm_smul c v) (fun _ hx ↦ differentiableAt_negEntropy_of_mem hx)]
  intro x hx y hy
  exact half_norm_sq_le_bregmanDivergence_negEntropy (simplexPosSet_subset_simplexSet d hx) hy

/-- **Pinsker `1`-strong convexity on the closed simplex `Δ` (`sections/03_theory.tex:43`)**:
extends from `simplexPosSet d` to `simplexSet d` by continuity along `(1 - ε) • x + ε • u`. -/
theorem isStronglyConvexWrt_negEntropy_simplexSet (d : ℕ) :
    TauCeti.IsStronglyConvexWrt (simplexSet d) norm 1 negEntropy := by
  refine ⟨convex_simplexSet d, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsum := hx.2
    simp at hsum
  · let u : L1Space d := simplexUniform d
    have hu : u ∈ simplexPosSet d := simplexUniform_mem_simplexPosSet hd
    let xε : ℝ → L1Space d := fun ε ↦ (1 - ε) • x + ε • u
    let yε : ℝ → L1Space d := fun ε ↦ (1 - ε) • y + ε • u
    have hmem_x : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, xε ε ∈ simplexPosSet d := by
      intro ε hε
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 : 0 ≤ (1 - ε) * x i := mul_nonneg (sub_nonneg.mpr hε.2.le) (hx.1 i)
        have h2 : 0 < ε * u i := mul_pos hε.1 (hu.1 i)
        simp only [xε, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      · simp only [xε, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2, hu.2, mul_one]
        ring
    have hmem_y : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, yε ε ∈ simplexPosSet d := by
      intro ε hε
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 : 0 ≤ (1 - ε) * y i := mul_nonneg (sub_nonneg.mpr hε.2.le) (hy.1 i)
        have h2 : 0 < ε * u i := mul_pos hε.1 (hu.1 i)
        simp only [yε, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
      · simp only [yε, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy.2, hu.2, mul_one]
        ring
    have hineq : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        negEntropy (a • xε ε + b • yε ε) ≤
          a * negEntropy (xε ε) + b * negEntropy (yε ε) -
            a * b * (1 / 2 * ‖xε ε - yε ε‖ ^ 2) := by
      intro ε hε
      exact (isStronglyConvexWrt_negEntropy_simplexPosSet d).2
        (hmem_x ε hε) (hmem_y ε hε) ha hb hab
    have hx_cont : Continuous xε :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hy_cont : Continuous yε :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hx_tend : Tendsto xε (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h0 : xε 0 = x := by simp [xε]
      rw [← h0]
      exact (hx_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hy_tend : Tendsto yε (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      have h0 : yε 0 = y := by simp [yε]
      rw [← h0]
      exact (hy_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hlhs : Tendsto (fun ε ↦ negEntropy (a • xε ε + b • yε ε)) (𝓝[>] (0 : ℝ))
        (𝓝 (negEntropy (a • x + b • y))) :=
      (continuous_negEntropy.continuousAt.tendsto).comp
        ((hx_tend.const_smul a).add (hy_tend.const_smul b))
    have hrhs : Tendsto (fun ε ↦ a * negEntropy (xε ε) + b * negEntropy (yε ε) -
        a * b * (1 / 2 * ‖xε ε - yε ε‖ ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (a * negEntropy x + b * negEntropy y - a * b * (1 / 2 * ‖x - y‖ ^ 2))) := by
      have h1 := ((continuous_negEntropy.continuousAt.tendsto).comp hx_tend).const_mul a
      have h2 := ((continuous_negEntropy.continuousAt.tendsto).comp hy_tend).const_mul b
      have h3 := (((continuous_norm.continuousAt.tendsto).comp (hx_tend.sub hy_tend)).pow 2)
        |>.const_mul (1 / 2 : ℝ) |>.const_mul (a * b)
      exact (h1.add h2).sub h3
    exact le_of_tendsto_of_tendsto hlhs hrhs (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hineq)

/-- **Negative entropy is a domain-restricted `1`-DGF (`IsDGFOn`)** on `(Δ, Δ⁺)` wrt `‖·‖₁`
(`sections/03_theory.tex:43`). -/
theorem isDGFOn_negEntropy (d : ℕ) :
    IsDGFOn (simplexSet d) (simplexPosSet d) negEntropy := by
  rw [isDGFOn_iff]
  exact ⟨convex_simplexSet d, convex_simplexPosSet d, simplexPosSet_subset_simplexSet d,
    fun _ hx ↦ differentiableAt_negEntropy_of_mem hx, continuousOn_fderiv_negEntropy,
    isStronglyConvexWrt_negEntropy_simplexSet d⟩

/-- **KL divergence asymmetry (`sections/03_theory.tex:43`)**: for `2 ≤ d`, there exist interior
simplex points `x, y ∈ simplexPosSet d` with
`bregmanDivergence negEntropy x y ≠ bregmanDivergence negEntropy y x`. -/
theorem bregmanDivergence_negEntropy_asymm {d : ℕ} (hd : 2 ≤ d) :
    ∃ x ∈ simplexPosSet d, ∃ y ∈ simplexPosSet d,
      bregmanDivergence negEntropy x y ≠ bregmanDivergence negEntropy y x := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hd_pos : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let c : ℝ := (2 * (d : ℝ))⁻¹
  let M : ℝ := ((d : ℝ) + 2) / (2 * (d : ℝ))
  have hc_pos : 0 < c := by positivity
  have hM_pos : 0 < M := by positivity
  let x : L1Space d := (WithLp.equiv 1 (Fin d → ℝ)).symm fun i ↦
    if i = i₀ then M / 2 else if i = i₁ then M / 2 else c
  let y : L1Space d := (WithLp.equiv 1 (Fin d → ℝ)).symm fun i ↦
    if i = i₀ then M / 4 else if i = i₁ then 3 * M / 4 else c
  have hsum_tail : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, c =
      (((d : ℝ) - 2) / (2 * (d : ℝ))) := by
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
    rw [Finset.sum_const, Finset.card_erase_of_mem hi₁_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hd_sub : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      have : d - 1 - 1 = d - 2 := by omega
      rw [this, Nat.cast_sub hd]
      norm_num
    rw [hd_sub]
    simp only [c]
    ring
  have hx_mem : x ∈ simplexPosSet d := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [x, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      split_ifs <;> positivity
    · have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun i ↦ x i)
        (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ x i)
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)
      have hx0 : x i₀ = M / 2 := by simp [x]
      have hx1 : x i₁ = M / 2 := by simp [x, h01.symm]
      have hxtail : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, c := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [x, hi0, hi1]
      rw [← h1, ← h2, hx0, hx1, hxtail, hsum_tail]
      simp only [M]
      field_simp [hd_pos.ne']
      ring
  have hy_mem : y ∈ simplexPosSet d := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [y, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      split_ifs <;> positivity
    · have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) (fun i ↦ y i)
        (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ y i)
        (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)
      have hy0 : y i₀ = M / 4 := by simp [y]
      have hy1 : y i₁ = 3 * M / 4 := by simp [y, h01.symm]
      have hytail : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, y i =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, c := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [y, hi0, hi1]
      rw [← h1, ← h2, hy0, hy1, hytail, hsum_tail]
      simp only [M]
      field_simp [hd_pos.ne']
      ring
  refine ⟨x, hx_mem, y, hy_mem, ?_⟩
  rw [bregmanDivergence_negEntropy_eq_kl (simplexPosSet_subset_simplexSet d hx_mem) hy_mem,
    bregmanDivergence_negEntropy_eq_kl (simplexPosSet_subset_simplexSet d hy_mem) hx_mem]
  have hx0 : x i₀ = M / 2 := by simp [x]
  have hx1 : x i₁ = M / 2 := by simp [x, h01.symm]
  have hy0 : y i₀ = M / 4 := by simp [y]
  have hy1 : y i₁ = 3 * M / 4 := by simp [y, h01.symm]
  have hxy_tail : ∀ i ∈ (Finset.univ.erase i₀).erase i₁, x i = y i := by
    intro i hi
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [x, y, hi0, hi1]
  have hDxy : ∑ i : Fin d, x i * Real.log (x i / y i) =
      (M / 4) * Real.log (16 / 9) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun i ↦ x i * Real.log (x i / y i)) (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i₀)
      (fun i ↦ x i * Real.log (x i / y i)) (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)
    have htail0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x i * Real.log (x i / y i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hxy_tail i hi, div_self (hy_mem.1 i).ne', Real.log_one, mul_zero]
    rw [← h1, ← h2, htail0, add_zero, hx0, hx1, hy0, hy1]
    have hr0 : (M / 2) / (M / 4) = 2 := by field_simp [hM_pos.ne']; ring
    have hr1 : (M / 2) / (3 * M / 4) = 2 / 3 := by field_simp [hM_pos.ne']; ring
    rw [hr0, hr1]
    have hlog_eq : Real.log (16 / 9 : ℝ) = 2 * Real.log 2 + 2 * Real.log (2 / 3) := by
      have heq : (16 / 9 : ℝ) = (2 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 2 := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [hlog_eq]
    ring
  have hDyx : ∑ i : Fin d, y i * Real.log (y i / x i) =
      (M / 4) * Real.log (27 / 16) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
      (fun i ↦ y i * Real.log (y i / x i)) (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i₀)
      (fun i ↦ y i * Real.log (y i / x i)) (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)
    have htail0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, y i * Real.log (y i / x i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hxy_tail i hi, div_self (hy_mem.1 i).ne', Real.log_one, mul_zero]
    rw [← h1, ← h2, htail0, add_zero, hx0, hx1, hy0, hy1]
    have hr0 : (M / 4) / (M / 2) = 1 / 2 := by field_simp [hM_pos.ne']; ring
    have hr1 : (3 * M / 4) / (M / 2) = 3 / 2 := by field_simp [hM_pos.ne']; ring
    rw [hr0, hr1]
    have hlog_eq : Real.log (27 / 16 : ℝ) = Real.log (1 / 2) + 3 * Real.log (3 / 2) := by
      have heq : (27 / 16 : ℝ) = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 := by norm_num
      rw [heq, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [hlog_eq]
    ring
  rw [hDxy, hDyx]
  have hlt : (M / 4) * Real.log (27 / 16) < (M / 4) * Real.log (16 / 9) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by positivity)
  exact hlt.ne'

end NegativeEntropy

/-! ### KL projection / closed-form softmax proximal step (`sections/04_experiment.tex:79-83`) -/

section SoftmaxProx

/-- Closed-form entropic mirror / KL-projection proximal step on the probability simplex
(`sections/04_experiment.tex:79-83`, `sections/03_theory.tex:43`):
`i ↦ (x_i * exp (-η * ⟨g, e_i⟩)) / ∑ j, x_j * exp (-η * ⟨g, e_j⟩)`. -/
def softmaxProx {d : ℕ} (g : StrongDual ℝ (L1Space d)) (η : ℝ) (x : L1Space d) : L1Space d :=
  (WithLp.equiv 1 (Fin d → ℝ)).symm fun i ↦
    (x i * Real.exp (-η * g (basisVec i))) / ∑ j : Fin d, x j * Real.exp (-η * g (basisVec j))

/-- Definitional unfolding of `softmaxProx`. -/
theorem softmaxProx_def {d : ℕ} (g : StrongDual ℝ (L1Space d)) (η : ℝ) (x : L1Space d) :
    softmaxProx g η x =
      (WithLp.equiv 1 (Fin d → ℝ)).symm fun i ↦
        (x i * Real.exp (-η * g (basisVec i))) /
          ∑ j : Fin d, x j * Real.exp (-η * g (basisVec j)) :=
  (rfl)

@[simp]
theorem softmaxProx_apply {d : ℕ} (g : StrongDual ℝ (L1Space d)) (η : ℝ) (x : L1Space d)
    (i : Fin d) :
    softmaxProx g η x i =
      (x i * Real.exp (-η * g (basisVec i))) / ∑ j : Fin d, x j * Real.exp (-η * g (basisVec j)) :=
  (rfl)

/-- For `x ∈ simplexPosSet d`, the softmax proximal update `softmaxProx g η x` remains in the
positive simplex interior `simplexPosSet d`. -/
theorem softmaxProx_mem_simplexPosSet {d : ℕ} (g : StrongDual ℝ (L1Space d)) (η : ℝ)
    {x : L1Space d} (hx : x ∈ simplexPosSet d) :
    softmaxProx g η x ∈ simplexPosSet d := by
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsum := hx.2
    simp at hsum
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  let Z : ℝ := ∑ j : Fin d, x j * Real.exp (-η * g (basisVec j))
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hx.1 j) (Real.exp_pos _)) hne
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [softmaxProx_apply]
    exact div_pos (mul_pos (hx.1 i) (Real.exp_pos _)) hZ_pos
  · simp_rw [softmaxProx_apply, ← Finset.sum_div]
    exact div_self hZ_pos.ne'

/-- **Exact closed-form KL projection optimality** (`sections/04_experiment.tex:79-83`): for
`x ∈ simplexPosSet d` and `0 < η`, `softmaxProx g η x` satisfies
`IsBregmanProxMin negEntropy (simplexIndicator d) g η x (softmaxProx g η x)`. -/
theorem isBregmanProxMin_softmaxProx {d : ℕ} (g : StrongDual ℝ (L1Space d)) {η : ℝ} (hη : 0 < η)
    {x : L1Space d} (hx : x ∈ simplexPosSet d) :
    IsBregmanProxMin negEntropy (simplexIndicator d) g η x (softmaxProx g η x) := by
  rw [isBregmanProxMin_iff]
  let xPlus : L1Space d := softmaxProx g η x
  have hxPlus_pos : xPlus ∈ simplexPosSet d := softmaxProx_mem_simplexPosSet g η hx
  have hxPlus_mem : xPlus ∈ simplexSet d := simplexPosSet_subset_simplexSet d hxPlus_pos
  let Z : ℝ := ∑ j : Fin d, x j * Real.exp (-η * g (basisVec j))
  have hd : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsum := hx.2
    simp at hsum
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hx.1 j) (Real.exp_pos _)) hne
  intro u
  by_cases hu : u ∈ simplexSet d
  · rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
      simplexIndicator_of_mem hxPlus_mem, simplexIndicator_of_mem hu, zero_add, zero_add,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hthree := bregmanDivergence_three_point negEntropy u xPlus x
    have hdiff_grad : g (u - xPlus) +
        η⁻¹ * (fderiv ℝ negEntropy xPlus - fderiv ℝ negEntropy x) (u - xPlus) = 0 := by
      rw [strongDual_l1_apply_eq_sum, sub_apply,
        fderiv_negEntropy_apply (fun i ↦ (hxPlus_pos.1 i).ne'),
        fderiv_negEntropy_apply (fun i ↦ (hx.1 i).ne'), ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      have hcoord : ∀ i : Fin d, (u - xPlus) i * g (basisVec i) +
          η⁻¹ * ((Real.log (xPlus i) + 1) * (u - xPlus) i -
            (Real.log (x i) + 1) * (u - xPlus) i) =
          -(η⁻¹ * Real.log Z) * (u - xPlus) i := by
        intro i
        have hxPlus_i : xPlus i = x i * Real.exp (-η * g (basisVec i)) / Z := rfl
        have hlog_i : Real.log (xPlus i) = Real.log (x i) - η * g (basisVec i) - Real.log Z := by
          rw [hxPlus_i, Real.log_div (mul_pos (hx.1 i) (Real.exp_pos _)).ne' hZ_pos.ne',
            Real.log_mul (hx.1 i).ne' (Real.exp_pos _).ne', Real.log_exp]
          ring
        rw [hlog_i]
        field_simp [hη.ne']
        ring
      simp_rw [hcoord, ← Finset.mul_sum, PiLp.sub_apply, Finset.sum_sub_distrib, hu.2,
        hxPlus_mem.2, sub_self, mul_zero]
    have hKL_nn : 0 ≤ bregmanDivergence negEntropy u xPlus :=
      (isDGFOn_negEntropy d).bregmanDivergence_nonneg hu hxPlus_pos
    have hsplit : (g u + η⁻¹ * bregmanDivergence negEntropy u x) -
        (g xPlus + η⁻¹ * bregmanDivergence negEntropy xPlus x) =
        η⁻¹ * bregmanDivergence negEntropy u xPlus := by
      have hmap : g u - g xPlus = g (u - xPlus) := (map_sub g u xPlus).symm
      rw [hthree] at *
      linarith
    have hnonneg : 0 ≤ η⁻¹ * bregmanDivergence negEntropy u xPlus :=
      mul_nonneg (inv_nonneg.mpr hη.le) hKL_nn
    linarith
  · rw [compositeBregmanProxObj_def, compositeBregmanProxObj_def,
      simplexIndicator_of_notMem hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- **Exact closed-form identity for `bregmanProx`** (`sections/04_experiment.tex:79-83`): for
`x ∈ simplexPosSet d` and `0 < η`,
`bregmanProx negEntropy (simplexIndicator d) g η x = softmaxProx g η x`. -/
theorem bregmanProx_negEntropy_eq_softmaxProx {d : ℕ} (g : StrongDual ℝ (L1Space d)) {η : ℝ}
    (hη : 0 < η) {x : L1Space d} (hx : x ∈ simplexPosSet d) :
    bregmanProx negEntropy (simplexIndicator d) g η x = softmaxProx g η x :=
  bregmanProx_eq_of_isBregmanProxMin (isStronglyConvexWrt_negEntropy_simplexSet d)
    (isProper_simplexIndicator (by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsum := hx.2
      simp at hsum))
    (convex_epigraph_simplexIndicator d)
    (by simp) hη (isBregmanProxMin_softmaxProx g hη hx)

end SoftmaxProx

/-! ### Strict `σ_b > 1` counterexample in `ℓ₁ / ℓ_∞` (`sections/03_theory.tex:43`) -/

section StrictSigmaB

private def mkBatch42 (a b : Fin 4) (hab : a ≠ b) : BatchIdx 4 2 where
  val := {a, b}
  card_eq := Finset.card_pair hab

private lemma dual_l1_fin2_norm (g : StrongDual ℝ (L1Space 2)) :
    ‖g‖ = max |g (basisVec 0)| |g (basisVec 1)| := by
  rw [strongDual_l1_norm_eq (by norm_num)]
  simp_rw [← basisVec_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact Finset.le_sup' (f := fun i : Fin 2 ↦ |g (basisVec i)|) (Finset.mem_univ 0)
    · exact Finset.le_sup' (f := fun i : Fin 2 ↦ |g (basisVec i)|) (Finset.mem_univ 1)

/-- Sharp lower bound `4 / 3 ≤ σ_b` for `SamplingSecondMoment (L1Space 2) 4 2 σ_b`. -/
theorem four_thirds_le_of_samplingSecondMoment_l1Space {σb : ℝ}
    (hs : SamplingSecondMoment (L1Space 2) 4 2 σb) :
    4 / 3 ≤ σb := by
  rw [samplingSecondMoment_def] at hs
  let π₀ : StrongDual ℝ (L1Space 2) := PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : StrongDual ℝ (L1Space 2) := PiLp.proj 1 (fun _ : Fin 2 ↦ ℝ) 1
  let v : Fin 4 → StrongDual ℝ (L1Space 2) := fun i ↦
    if i = 0 then π₀ + π₁
    else if i = 1 then π₀ - π₁
    else if i = 2 then -π₀ + π₁
    else -π₀ - π₁
  have hv0 : v 0 = π₀ + π₁ := by simp [v]
  have hv1 : v 1 = π₀ - π₁ := by simp [v]
  have hv2 : v 2 = -π₀ + π₁ := by simp [v]
  have hv3 : v 3 = -π₀ - π₁ := by simp [v]
  have hπ00 : π₀ (basisVec 0) = 1 := by simp [π₀, PiLp.proj_apply]
  have hπ01 : π₀ (basisVec 1) = 0 := by simp [π₀, PiLp.proj_apply]
  have hπ10 : π₁ (basisVec 0) = 0 := by simp [π₁, PiLp.proj_apply]
  have hπ11 : π₁ (basisVec 1) = 1 := by simp [π₁, PiLp.proj_apply]
  have hv_sum0 : ∑ i : Fin 4, v i = 0 := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ext x
    simp only [add_apply, sub_apply, neg_apply, zero_apply]
    ring
  have hvBar0 : ((4 : ℝ)⁻¹ • ∑ i : Fin 4, v i) = 0 := by
    rw [hv_sum0, smul_zero]
  have hv_norm : ∀ i : Fin 4, ‖v i‖ = 1 := by
    intro i
    fin_cases i
    · change ‖v 0‖ = 1
      rw [hv0, dual_l1_fin2_norm]
      simp [hπ00, hπ01, hπ10, hπ11]
    · change ‖v 1‖ = 1
      rw [hv1, dual_l1_fin2_norm]
      simp [hπ00, hπ01, hπ10, hπ11]
    · change ‖v 2‖ = 1
      rw [hv2, dual_l1_fin2_norm]
      simp [hπ00, hπ01, hπ10, hπ11]
    · change ‖v 3‖ = 1
      rw [hv3, dual_l1_fin2_norm]
      simp [hπ00, hπ01, hπ10, hπ11]
  let B01 : BatchIdx 4 2 := mkBatch42 0 1 (by decide)
  let B23 : BatchIdx 4 2 := mkBatch42 2 3 (by decide)
  let B02 : BatchIdx 4 2 := mkBatch42 0 2 (by decide)
  let B13 : BatchIdx 4 2 := mkBatch42 1 3 (by decide)
  have hB01_norm : ‖(2 : ℝ)⁻¹ • ∑ i ∈ B01.val, (v i - 0)‖ = 1 := by
    have hsum : ∑ i ∈ B01.val, (v i - 0) = (2 : ℝ) • π₀ := by
      simp only [B01, mkBatch42, sub_zero, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      rw [hv0, hv1]
      ext x
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, dual_l1_fin2_norm,
      hπ00, hπ01]
    norm_num
  have hB23_norm : ‖(2 : ℝ)⁻¹ • ∑ i ∈ B23.val, (v i - 0)‖ = 1 := by
    have hsum : ∑ i ∈ B23.val, (v i - 0) = (-2 : ℝ) • π₀ := by
      simp only [B23, mkBatch42, sub_zero, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      rw [hv2, hv3]
      ext x
      simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul, norm_smul, Real.norm_eq_abs, dual_l1_fin2_norm, hπ00, hπ01]
    norm_num
  have hB02_norm : ‖(2 : ℝ)⁻¹ • ∑ i ∈ B02.val, (v i - 0)‖ = 1 := by
    have hsum : ∑ i ∈ B02.val, (v i - 0) = (2 : ℝ) • π₁ := by
      simp only [B02, mkBatch42, sub_zero, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]
      rw [hv0, hv2]
      ext x
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, dual_l1_fin2_norm,
      hπ10, hπ11]
    norm_num
  have hB13_norm : ‖(2 : ℝ)⁻¹ • ∑ i ∈ B13.val, (v i - 0)‖ = 1 := by
    have hsum : ∑ i ∈ B13.val, (v i - 0) = (-2 : ℝ) • π₁ := by
      simp only [B13, mkBatch42, sub_zero, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
      rw [hv1, hv3]
      ext x
      simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsum, smul_smul, norm_smul, Real.norm_eq_abs, dual_l1_fin2_norm, hπ10, hπ11]
    norm_num
  let S : Finset (BatchIdx 4 2) := {B01, B23, B02, B13}
  have hS_sum : ∑ B ∈ S, ‖(2 : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - 0)‖ ^ 2 = 4 := by
    have h01_23 : B01 ≠ B23 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    have h01_02 : B01 ≠ B02 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    have h01_13 : B01 ≠ B13 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    have h23_02 : B23 ≠ B02 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    have h23_13 : B23 ≠ B13 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    have h02_13 : B02 ≠ B13 := fun h ↦ by
      have hval := congrArg BatchIdx.val h; revert hval; decide
    simp only [S]
    rw [Finset.sum_insert (by simp [h01_23, h01_02, h01_13]),
      Finset.sum_insert (by simp [h23_02, h23_13]),
      Finset.sum_insert (by simp [h02_13]),
      Finset.sum_singleton, hB01_norm, hB23_norm, hB02_norm, hB13_norm]
    norm_num
  have hsum_ge : 4 ≤ ∑ B : BatchIdx 4 2, ‖(2 : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - 0)‖ ^ 2 := by
    rw [← hS_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hineq := hs.2 v
  dsimp only at hineq
  simp only [Nat.cast_ofNat] at hineq
  rw [hvBar0] at hineq
  have hrhs : ∑ i : Fin 4, ‖v i - 0‖ ^ 2 = 4 := by
    simp_rw [sub_zero, hv_norm]
    norm_num
  have hcard : Fintype.card (BatchIdx 4 2) = 6 := by
    rw [fintype_card_batchIdx]
    decide
  rw [hrhs, hcard] at hineq
  simp only [Nat.cast_ofNat] at hineq
  have hlhs : (4 : ℝ) / 6 ≤ ((6 : ℝ))⁻¹ *
      ∑ B : BatchIdx 4 2, ‖(2 : ℝ)⁻¹ • ∑ i ∈ B.val, (v i - 0)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by norm_num : (0 : ℝ) ≤ (6 : ℝ)⁻¹)
    linarith
  linarith

/-- **Strict `σ_b > 1` necessity in `ℓ₁ / ℓ_∞` (`sections/03_theory.tex:43`)**:
for `d = 2`, `n = 4`, and `b = 2`, the Hilbert constant `σ_b = 1` fails (`2/3 > 1/2`). -/
theorem not_samplingSecondMoment_l1Space_one :
    ¬ SamplingSecondMoment (L1Space 2) 4 2 1 := by
  intro hs
  have h := four_thirds_le_of_samplingSecondMoment_l1Space hs
  norm_num at h

end StrictSigmaB

end Papers.arxiv_2608_12009
