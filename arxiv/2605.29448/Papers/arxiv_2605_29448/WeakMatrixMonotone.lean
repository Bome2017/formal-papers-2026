module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeff A. Bilmes, Gantavya Bhatt, Arnav M.
   Das, "How Much Is a Dataset Worth? Scaling Laws, the Vendi Score, and Matrix Spectral
   Functions", arXiv:2605.29448 (v2), https://arxiv.org/abs/2605.29448v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.WeakSubmodularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2605_29448.Defs

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Weak DR Submodularity, Greedy Guarantees, and Weakly Matrix Monotone Spectral Functions

Formalization of Section 3.2 (`\label{sec:weakly-matrix-monotone}`, L1012–1096), Appendix B
(`\label{alg:greedy-max}`, L1650–1809), and the main weak-submodularity
theorems of Appendix F (L1056–1089, L2600–2697) of *How Much Is a Dataset Worth? Scaling Laws,
the Vendi Score, and Matrix Spectral Functions* (`arXiv:2605.29448v2`), proved unconditionally
under standard Lean axioms.

## Main declarations

- Weak DR submodularity, submodularity ratio, greedy approximation, and `PaperLib` bridges:
  `weaklyDR_implies_contractSetFn_le`, `isWeaklyDRSubmodularOn_univ_iff`,
  `weaklyDR_implies_submodularity_ratio`, `weaklyDR_implies_submodularity_ratio_global`,
  `greedy_approx_of_weaklyDRSubmodular`, `greedy_approx_insertScore_of_weaklyDRSubmodular`,
  `isWeaklySubmodular_of_weaklyDR`, `weakSubmodularityConstant_le_inv_of_weaklyDROn`,
  `le_inv_weakSubmodularityConstant_of_weaklyDROn`,
  `isWeaklyDRSubmodularOn_inv_weakSubmodularityConstant`.
- `C¹` piecewise-linear extension and weakly matrix monotone spectral functions:
  `contDiff_piecewiseLinearExt_of_hasDerivWithinAt`,
  `IsWeaklyMatrixAntitoneOn.smul_cfc_le_cfc`,
  `weaklyDRSubmodularOn_outerMatrixSpectralFun_of_Icc`,
  `weaklyDRSubmodular_outerMatrixSpectralFun`,
  `weaklyDRSubmodular_outerMatrixSpectralFun_of_contDiffOn`,
  `weaklyDRSubmodular_matrixSpectralFun`,
  `weaklyDRSubmodular_matrixSpectralFun_of_contDiffOn`,
  `weaklyDRSubmodular_matrixSpectralFun_nonvacuous`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Real
open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2605_29448

/-! ### Part 1: Weak DR Submodularity, Submodularity Ratio, and Greedy Guarantees -/

section WeakDRAndGreedy

/-- Multiplicative contraction inequality from `ζ`-weak DR submodularity on `U`
(`\label{thm:weakly-DR-implies-submodularity}`, L1792–1800): for disjoint `L, S` with `L ∪ S ⊆ U`,
`ζ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L`. -/
theorem weaklyDR_implies_contractSetFn_le {E : Type*} [DecidableEq E] {ζ : ℝ}
    {f : Finset E → ℝ} {U : Finset E} (hf : IsWeaklyDRSubmodularOn ζ f U)
    {L S : Finset E} (hLS : Disjoint L S) (hLU : L ∪ S ⊆ U) :
    ζ * contractSetFn f L S ≤ ∑ x ∈ S, marginalReturn f x L := by
  rw [isWeaklyDRSubmodularOn_def] at hf
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' hxS ih =>
    rw [Finset.disjoint_insert_right] at hLS
    have hLUS' : L ∪ S' ⊆ U :=
      (Finset.union_subset_union_right (Finset.subset_insert x S')).trans hLU
    have hxU : x ∈ U := hLU (Finset.mem_union_right L (Finset.mem_insert_self x S'))
    have hxY : x ∉ L ∪ S' := by simp [hLS.1, hxS]
    have hstep := hf.2 L (L ∪ S') Finset.subset_union_left hLUS' x
      (Finset.mem_sdiff.mpr ⟨hxU, hxY⟩)
    have hih := ih hLS.2 hLUS'
    have hcon : contractSetFn f L (insert x S') =
        marginalReturn f x (L ∪ S') + contractSetFn f L S' := by
      have hunion : insert x S' ∪ L = insert x (L ∪ S') := by
        rw [Finset.insert_union, Finset.union_comm S' L]
      rw [contractSetFn_def, contractSetFn_def, hunion, Finset.union_comm S' L, marginalReturn_def]
      ring
    rw [hcon, Finset.sum_insert hxS]
    linarith

/-- On a finite type, `IsWeaklyDRSubmodularOn ζ f Finset.univ` is equivalent to global
`IsWeaklyDRSubmodular ζ f`. -/
theorem isWeaklyDRSubmodularOn_univ_iff {E : Type*} [Fintype E] [DecidableEq E]
    {ζ : ℝ} {f : Finset E → ℝ} :
    IsWeaklyDRSubmodularOn ζ f Finset.univ ↔ IsWeaklyDRSubmodular ζ f := by
  rw [isWeaklyDRSubmodularOn_def, isWeaklyDRSubmodular_def]
  constructor
  · rintro ⟨hζ, h⟩
    exact ⟨hζ, fun X Y hXY s hs ↦ h X Y hXY (Finset.subset_univ Y) s
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩)⟩
  · rintro ⟨hζ, h⟩
    exact ⟨hζ, fun X Y hXY _ s hs ↦ h X Y hXY s (Finset.mem_sdiff.mp hs).2⟩

/-- **`thm:weakly-DR-implies-submodularity` (L1779–1804)**: if `f` is monotone and `ζ`-weakly DR
submodular on `Finset.univ`, then `ζ ≤ submodularityRatio f U k` for every `U : Finset E` and
`k : ℕ`. -/
theorem weaklyDR_implies_submodularity_ratio {E : Type*} [Fintype E] [DecidableEq E]
    {ζ : ℝ} {f : Finset E → ℝ} (hf_mono : Monotone f)
    (hf_dr : IsWeaklyDRSubmodularOn ζ f Finset.univ) (U : Finset E) (k : ℕ) :
    ζ ≤ submodularityRatio f U k := by
  have hζ1 : ζ ≤ 1 := ((isWeaklyDRSubmodularOn_def ζ f Finset.univ).mp hf_dr).1.2
  refine le_submodularityRatio_of_le_one hζ1 fun L S _ _ hLS hne0 ↦ ?_
  have hcon_pos : 0 < contractSetFn f L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hf_mono Finset.subset_union_right)
  exact (le_div_iff₀ hcon_pos).mpr
    (weaklyDR_implies_contractSetFn_le hf_dr hLS (Finset.subset_univ _))

/-- Global version of `weaklyDR_implies_submodularity_ratio` under `IsWeaklyDRSubmodular ζ f`. -/
theorem weaklyDR_implies_submodularity_ratio_global {E : Type*} [Fintype E] [DecidableEq E]
    {ζ : ℝ} {f : Finset E → ℝ} (hf_mono : Monotone f) (hf_dr : IsWeaklyDRSubmodular ζ f)
    (U : Finset E) (k : ℕ) : ζ ≤ submodularityRatio f U k :=
  weaklyDR_implies_submodularity_ratio hf_mono (hf_dr.on Finset.univ) U k

/-- **Greedy maximization guarantee (`alg:greedy-max`, L1028–1032, L1774–1778)**: for any monotone
normalized (`f ∅ = 0`) set function that is `ζ`-weakly DR submodular on `D`, `k ≥ 1` steps of
marginal-return greedy maximization over `D` achieve both `(1 - (1 - ζ / k)^k) * f T` and
`(1 - exp (-ζ)) * f T` for every `T ⊆ D` with `T.card ≤ k`. -/
theorem greedy_approx_of_weaklyDRSubmodular {E : Type*} [DecidableEq E]
    {ζ : ℝ} {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf_mono : Monotone f)
    {D : Finset E} (hf_dr : IsWeaklyDRSubmodularOn ζ f D)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset E} (hTD : T ⊆ D) (hTk : T.card ≤ k) :
    (1 - (1 - ζ / k) ^ k) * f T ≤
        f (greedyPoolSet (fun x S ↦ marginalReturn f x S) D k) ∧
      (1 - Real.exp (-ζ)) * f T ≤
        f (greedyPoolSet (fun x S ↦ marginalReturn f x S) D k) := by
  let score : E → Finset E → ℝ := fun x S ↦ marginalReturn f x S
  let seq := greedyPoolSeq score D
  let A : ℕ → ℝ := fun i ↦ f (seq (i + 1)) - f (seq i)
  have hP : 0 ≤ f T := h0 ▸ hf_mono (Finset.empty_subset T)
  have hζ_mem : ζ ∈ Set.Icc (0 : ℝ) 1 := ((isWeaklyDRSubmodularOn_def ζ f D).mp hf_dr).1
  have hζ0 : 0 ≤ ζ := hζ_mem.1
  have hζk : ζ ≤ k := hζ_mem.2.trans (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hstep : ∀ i < k, ζ / k * (f T - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i _
    rw [sum_step_gains_greedyPoolSeq f h0 score D i, greedyPoolSet_def]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hf_mono (subset_greedyPoolStep score D (seq i)))
    by_cases hrem : f T - f (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hζ0 hk_pos.le) hrem).trans hAi_nonneg
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hRi0
        linarith [hf_mono (Finset.sdiff_eq_empty_iff_subset.mp hRi0)]
      have hD_ne : D.Nonempty := hRi_ne.mono (Finset.sdiff_subset.trans hTD)
      obtain ⟨m, _, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hD_ne
      have hseq_sub : seq i ⊆ D := greedyPoolSeq_subset score D i
      have hRi_sub : Ri ⊆ D := Finset.sdiff_subset.trans hTD
      have hRi_card : Ri.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hTk
      have hmul := weaklyDR_implies_contractSetFn_le hf_dr Finset.disjoint_sdiff
        (Finset.union_subset hseq_sub hRi_sub)
      have hT_le : f T - f (seq i) ≤ contractSetFn f (seq i) Ri := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ Ri ∪ seq i := by
          intro x hx
          by_cases hx_s : x ∈ seq i
          · exact Finset.mem_union_right _ hx_s
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_s⟩)
        linarith [hf_mono hsubT]
      have hsum_le : ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ (Ri.card : ℝ) * A i := by
        have hterm : ∀ x ∈ Ri, marginalReturn f x (seq i) ≤ A i := fun x hx ↦ by
          have hsc : marginalReturn f x (seq i) ≤ marginalReturn f m (seq i) :=
            hm_max x (hRi_sub hx)
          have hAi_eq : A i = marginalReturn f m (seq i) := by
            dsimp [A, seq]
            rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
          rwa [hAi_eq]
        calc
          ∑ x ∈ Ri, marginalReturn f x (seq i) ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (Ri.card : ℝ) * A i ≤ (k : ℝ) * A i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
      have hmain : ζ * (f T - f (seq i)) ≤ (k : ℝ) * A i :=
        (mul_le_mul_of_nonneg_left hT_le hζ0).trans (hmul.trans (hsum_le.trans hcard_le))
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
  have htot := sum_step_gains_greedyPoolSeq f h0 score D k
  have hgain := greedy_approx_of_step_gain hk hP hζk hstep
  rw [htot] at hgain
  exact hgain

/-- Variant of the greedy guarantee for `greedyPoolSet (fun x S ↦ f (insert x S)) D k` proved
directly via `greedy_approx_of_submodularityRatio` and `weaklyDR_implies_submodularity_ratio`. -/
theorem greedy_approx_insertScore_of_weaklyDRSubmodular {E : Type*} [Fintype E] [DecidableEq E]
    {ζ : ℝ} {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf_mono : Monotone f)
    (hf_dr : IsWeaklyDRSubmodularOn ζ f Finset.univ) (D : Finset E)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset E} (hTD : T ⊆ D) (hTk : T.card ≤ k) :
    (1 - Real.exp (-ζ)) * f T ≤ f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) := by
  have hbase := (greedy_approx_of_submodularityRatio h0 hf_mono D hk hTD hTk).2
  have hγ : ζ ≤ submodularityRatio f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) k :=
    weaklyDR_implies_submodularity_ratio hf_mono hf_dr _ k
  have hP : 0 ≤ f T := h0 ▸ hf_mono (Finset.empty_subset T)
  have hexp : 1 - Real.exp (-ζ) ≤
      1 - Real.exp (-submodularityRatio f (greedyPoolSet (fun x S ↦ f (insert x S)) D k) k) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hγ)]
  exact (mul_le_mul_of_nonneg_right hexp hP).trans hbase

/-- Bridge to `PaperLib`'s `Optimization.IsWeaklySubmodular`: every monotone `ζ`-weakly DR
submodular function with `0 < ζ` is weakly submodular with constant `1 / ζ`. -/
theorem isWeaklySubmodular_of_weaklyDR {E : Type*} [DecidableEq E] {ζ : ℝ}
    {f : Finset E → ℝ} (hζ : 0 < ζ) (hf_mono : Monotone f) (hf_dr : IsWeaklyDRSubmodular ζ f) :
    Optimization.IsWeaklySubmodular f := by
  rw [isWeaklyDRSubmodular_def] at hf_dr
  refine ⟨hf_mono, 1 / ζ, one_div_pos.mpr hζ, fun X Y i hXY hi ↦ ?_⟩
  have h := hf_dr.2 X Y hXY i hi
  rw [one_div_mul_eq_div, le_div_iff₀ hζ]
  linarith

/-- Bridge to `Optimization.weakSubmodularityConstant`: if `f` is `ζ`-weakly DR submodular on `U`
with `0 < ζ` and strictly positive marginal returns on proper subsets of `U`, then
`Optimization.weakSubmodularityConstant f U ≤ 1 / ζ`. -/
theorem weakSubmodularityConstant_le_inv_of_weaklyDROn {E : Type*} [DecidableEq E] {ζ : ℝ}
    {f : Finset E → ℝ} {U : Finset E} (hζ : 0 < ζ) (hf_dr : IsWeaklyDRSubmodularOn ζ f U)
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X) :
    Optimization.weakSubmodularityConstant f U ≤ 1 / ζ := by
  rw [isWeaklyDRSubmodularOn_def] at hf_dr
  by_cases hne : (Optimization.weakSubmodularTriples U).Nonempty
  · simp only [Optimization.weakSubmodularityConstant_def, hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro t ht
    rcases Optimization.mem_weakSubmodularTriples_iff.mp ht with ⟨h12, h2U, hiU⟩
    have h1U : t.1 ⊂ U := h12.trans_ssubset h2U
    have hi1 : t.2.2 ∈ U \ t.1 := by
      rw [Finset.mem_sdiff] at hiU ⊢
      exact ⟨hiU.1, fun hm ↦ hiU.2 (h12 hm)⟩
    have hmr_pos : 0 < marginalReturn f t.2.2 t.1 := hpos t.1 h1U t.2.2 hi1
    have hle := hf_dr.2 t.1 t.2.1 h12 h2U.subset t.2.2 hiU
    rw [div_le_div_iff₀ hmr_pos hζ, one_mul]
    linarith
  · simp only [Optimization.weakSubmodularityConstant_def, hne, ↓reduceDIte]
    exact (one_le_div hζ).mpr hf_dr.1.2

/-- Reciprocal bridge: if `f` is `ζ`-weakly DR submodular on `U` with strictly positive marginal
returns on proper subsets of `U`, then `ζ ≤ 1 / Optimization.weakSubmodularityConstant f U`. -/
theorem le_inv_weakSubmodularityConstant_of_weaklyDROn {E : Type*} [DecidableEq E] {ζ : ℝ}
    {f : Finset E → ℝ} {U : Finset E} (hf_dr : IsWeaklyDRSubmodularOn ζ f U)
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X) :
    ζ ≤ 1 / Optimization.weakSubmodularityConstant f U := by
  have hc_pos : 0 < Optimization.weakSubmodularityConstant f U :=
    Optimization.weakSubmodularityConstant_pos f hpos
  have hζ0 : 0 ≤ ζ := ((isWeaklyDRSubmodularOn_def ζ f U).mp hf_dr).1.1
  rcases eq_or_lt_of_le hζ0 with rfl | hζ
  · exact div_nonneg zero_le_one hc_pos.le
  · have hle := weakSubmodularityConstant_le_inv_of_weaklyDROn hζ hf_dr hpos
    rw [le_div_iff₀ hc_pos]
    have := (le_div_iff₀ hζ).mp hle
    linarith

/-- Converse bridge: any set function with strictly positive marginal returns on proper subsets of
`U` is `(1 / Optimization.weakSubmodularityConstant f U)`-weakly DR submodular on `U`. -/
theorem isWeaklyDRSubmodularOn_inv_weakSubmodularityConstant {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E}
    (hpos : ∀ X ⊂ U, ∀ i ∈ U \ X, 0 < marginalReturn f i X) :
    IsWeaklyDRSubmodularOn (1 / Optimization.weakSubmodularityConstant f U) f U := by
  have hc_one : 1 ≤ Optimization.weakSubmodularityConstant f U :=
    Optimization.one_le_weakSubmodularityConstant f hpos
  have hc_pos : 0 < Optimization.weakSubmodularityConstant f U :=
    Optimization.weakSubmodularityConstant_pos f hpos
  rw [isWeaklyDRSubmodularOn_def]
  refine ⟨⟨div_nonneg zero_le_one hc_pos.le, div_le_one_of_le₀ hc_one hc_pos.le⟩,
    fun X Y hXY hYU s hs ↦ ?_⟩
  have hY_ssub : Y ⊂ U := Finset.ssubset_iff_subset_ne.mpr
    ⟨hYU, fun h ↦ (Finset.mem_sdiff.mp hs).2 (h ▸ (Finset.mem_sdiff.mp hs).1)⟩
  have hX_ssub : X ⊂ U := hXY.trans_ssubset hY_ssub
  have hsX : s ∈ U \ X := by
    rw [Finset.mem_sdiff] at hs ⊢
    exact ⟨hs.1, fun hm ↦ hs.2 (hXY hm)⟩
  have hmul := Optimization.marginalReturn_le_weakSubmodularityConstant_mul f hXY hY_ssub hs
    (hpos X hX_ssub s hsX)
  rw [one_div_mul_eq_div, div_le_iff₀ hc_pos]
  linarith

end WeakDRAndGreedy

/-! ### Part 2: `C¹` Extension and Weakly Matrix Monotone Spectral Functions -/

section WeaklyMatrixMonotoneSpectral

/-- Global `C¹` extension of a function on `[0, ∞)` that is `C¹` on `(0, ∞)` with a finite right
derivative `L` at `0` matching `lim_{x → 0⁺} deriv ϕ x`: extending linearly for `x < 0` yields a
globally `ContDiff ℝ 1` function agreeing with `ϕ` on `[0, ∞)` and with `deriv ϕ` on `(0, ∞)`. -/
theorem contDiff_piecewiseLinearExt_of_hasDerivWithinAt {ϕ : ℝ → ℝ} {L : ℝ}
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hd0 : HasDerivWithinAt ϕ L (Set.Ici 0) 0)
    (htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    let ϕtilde : ℝ → ℝ := fun x ↦ if 0 ≤ x then ϕ x else ϕ 0 + L * x
    ContDiff ℝ 1 ϕtilde ∧
      (∀ x ≥ 0, ϕtilde x = ϕ x) ∧
      (∀ x > 0, deriv ϕtilde x = deriv ϕ x) ∧
      deriv ϕtilde 0 = L := by
  intro ϕtilde
  have hagree_ge : ∀ x ≥ 0, ϕtilde x = ϕ x := fun x hx ↦ by simp [ϕtilde, hx]
  have hderiv_pos : ∀ x > 0, HasDerivAt ϕtilde (deriv ϕ x) x := fun x hx ↦ by
    have hd : HasDerivAt ϕ (deriv ϕ x) x :=
      ((hc1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simp [ϕtilde, (Set.mem_Ioi.mp hy).le]
  have hderiv_neg : ∀ x < 0, HasDerivAt ϕtilde L x := fun x hx ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ ϕ 0 + L * y) L x := by
      simpa using ((hasDerivAt_id x).const_mul L).const_add (ϕ 0)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    simp [ϕtilde, not_le.mpr (Set.mem_Iio.mp hy)]
  have hderiv_zero : HasDerivAt ϕtilde L 0 := by
    have hr : HasDerivWithinAt ϕtilde L (Set.Ici 0) 0 :=
      hd0.congr (fun y hy ↦ by simp [ϕtilde, Set.mem_Ici.mp hy]) (by simp [ϕtilde])
    have hl : HasDerivWithinAt ϕtilde L (Set.Iic 0) 0 := by
      have hlin : HasDerivWithinAt (fun y : ℝ ↦ ϕ 0 + L * y) L (Set.Iic 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul L).const_add (ϕ 0)).hasDerivWithinAt
      refine hlin.congr (fun y hy ↦ ?_) (by simp [ϕtilde])
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hy) with rfl | hlt
      · simp [ϕtilde]
      · simp [ϕtilde, not_le.mpr hlt]
    rw [hasDerivAt_iff_tendsto_slope]
    have hnhds : 𝓝[≠] (0 : ℝ) = 𝓝[<] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) := by
      rw [← nhdsWithin_union, Set.Iio_union_Ioi]
    rw [hnhds]
    refine tendsto_sup.mpr ⟨?_, ?_⟩
    · exact (hasDerivWithinAt_iff_tendsto_slope.mp hl).mono_left
        (nhdsWithin_mono 0 fun y hy ↦ ⟨le_of_lt hy, ne_of_lt hy⟩)
    · exact (hasDerivWithinAt_iff_tendsto_slope.mp hr).mono_left
        (nhdsWithin_mono 0 fun y hy ↦ ⟨le_of_lt hy, ne_of_gt hy⟩)
  have hdiff : Differentiable ℝ ϕtilde := fun x ↦ by
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact (hderiv_neg x hlt).differentiableAt
    · exact hderiv_zero.differentiableAt
    · exact (hderiv_pos x hgt).differentiableAt
  have hderiv_eq_pos : ∀ x > 0, deriv ϕtilde x = deriv ϕ x := fun x hx ↦ (hderiv_pos x hx).deriv
  have hderiv_eq_neg : ∀ x < 0, deriv ϕtilde x = L := fun x hx ↦ (hderiv_neg x hx).deriv
  have hderiv_eq_zero : deriv ϕtilde 0 = L := hderiv_zero.deriv
  have hcont_deriv : Continuous (deriv ϕtilde) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hev : deriv ϕtilde =ᶠ[𝓝 x] fun _ ↦ L := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        exact hderiv_eq_neg y hy
      exact (continuousAt_const (y := L)).congr hev.symm
    · rw [ContinuousAt, hderiv_eq_zero,
        show 𝓝 (0 : ℝ) = 𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ) from (nhdsLE_sup_nhdsGT 0).symm]
      refine tendsto_sup.mpr ⟨?_, ?_⟩
      · have hev : deriv ϕtilde =ᶠ[𝓝[≤] (0 : ℝ)] fun _ ↦ L := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rcases eq_or_lt_of_le hy with rfl | hlt
          · exact hderiv_eq_zero
          · exact hderiv_eq_neg y hlt
        exact tendsto_const_nhds.congr' hev.symm
      · have hev : deriv ϕtilde =ᶠ[𝓝[>] (0 : ℝ)] deriv ϕ := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hderiv_eq_pos y hy
        exact htend.congr' hev.symm
    · have hcont_pos : ContinuousAt (deriv ϕ) x :=
        ((hc1.deriv_of_isOpen isOpen_Ioi (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
          x hgt).continuousAt (isOpen_Ioi.mem_nhds hgt)
      have hev : deriv ϕtilde =ᶠ[𝓝 x] deriv ϕ := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        exact hderiv_eq_pos y hy
      exact hcont_pos.congr hev.symm
  exact ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩, hagree_ge, hderiv_eq_pos,
    hderiv_eq_zero⟩

/-- Transfer `ζ`-weak matrix antitonicity from `Fin m` to any finite index type `ι`. -/
theorem IsWeaklyMatrixAntitoneOn.smul_cfc_le_cfc {ζ : ℝ} {ψ : ℝ → ℝ} {s : Set ℝ}
    (hψ : IsWeaklyMatrixAntitoneOn ζ ψ s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hsA : spectrum ℝ A ⊆ s) (hsB : spectrum ℝ B ⊆ s) (hAB : A ≤ B) :
    ζ • cfc ψ B ≤ cfc ψ A := by
  rw [isWeaklyMatrixAntitoneOn_def] at hψ
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let U : Matrix (Fin (Fintype.card ι)) ι ℝ := Matrix.of fun i j ↦ if e j = i then 1 else 0
  have hU_tmul : Uᵀ * U = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, mul_ite, mul_one,
      mul_zero]
    by_cases h : j₁ = j₂ <;> simp [Matrix.one_apply, h]
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := U * A * Uᵀ
  let B' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := U * B * Uᵀ
  have hA' : A'.IsSymm := by
    change A'.IsHermitian
    simpa [A'] using Matrix.isHermitian_conjTranspose_mul_mul Uᵀ hA
  have hB' : B'.IsSymm := by
    change B'.IsHermitian
    simpa [B'] using Matrix.isHermitian_conjTranspose_mul_mul Uᵀ hB
  have hA_eq : A' = Matrix.reindexAlgEquiv ℝ ℝ e A := by
    ext i₁ i₂
    simp only [A', U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp_rw [← e.eq_symm_apply]
    simp
  have hB_eq : B' = Matrix.reindexAlgEquiv ℝ ℝ e B := by
    ext i₁ i₂
    simp only [B', U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp_rw [← e.eq_symm_apply]
    simp
  have hspecA' : spectrum ℝ A' ⊆ s := by rw [hA_eq, AlgEquiv.spectrum_eq]; exact hsA
  have hspecB' : spectrum ℝ B' ⊆ s := by rw [hB_eq, AlgEquiv.spectrum_eq]; exact hsB
  have hAB' : A' ≤ B' := by
    rw [Matrix.le_iff] at hAB ⊢
    have hdiff : B' - A' = U * (B - A) * Uᵀ := by
      simp [A', B', Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    simpa using Matrix.PosSemidef.mul_mul_conjTranspose_same hAB U
  have hcfc' := hψ.2 (Fintype.card ι) A' B' hA' hB' hspecA' hspecB' hAB'
  have hcfc_conj : ∀ {M M' : Matrix _ _ ℝ}, M.IsHermitian → M'.IsHermitian →
      M' = U * M * Uᵀ → cfc ψ M = Uᵀ * cfc ψ M' * U := fun {M M'} hM hM' hMM' ↦ by
    have hmul : M' * U = U * M := by simp [hMM', Matrix.mul_assoc, hU_tmul]
    have hc := Matrix.IsHermitian.cfc_mul_eq_mul_cfc hM' hM hmul ψ
    calc
      cfc ψ M = (Uᵀ * U) * cfc ψ M := by rw [hU_tmul, Matrix.one_mul]
      _ = Uᵀ * (U * cfc ψ M) := by rw [Matrix.mul_assoc]
      _ = Uᵀ * (cfc ψ M' * U) := by rw [hc]
      _ = Uᵀ * cfc ψ M' * U := by rw [Matrix.mul_assoc]
  have hcfcA : cfc ψ A = Uᵀ * cfc ψ A' * U := hcfc_conj hA hA' rfl
  have hcfcB : cfc ψ B = Uᵀ * cfc ψ B' * U := hcfc_conj hB hB' rfl
  rw [hcfcA, hcfcB, Matrix.le_iff]
  rw [Matrix.le_iff] at hcfc'
  have hdiff : Uᵀ * cfc ψ A' * U - ζ • (Uᵀ * cfc ψ B' * U) =
      Uᵀ * (cfc ψ A' - ζ • cfc ψ B') * U := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hdiff]
  simpa using Matrix.PosSemidef.conjTranspose_mul_mul_same hcfc' U

/-- Cyclic trace identity `tr(M * (r rᵀ)) = r ⬝ᵥ (M *ᵥ r)` for real symmetric `M`. -/
theorem trace_mul_vecMulVec_real {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (r : ι → ℝ) : (M * Matrix.vecMulVec r r).trace = r ⬝ᵥ (M *ᵥ r) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j by simpa only [star_trivial] using (hM.apply j i).symm]
  ring

private lemma isHermitian_add_smul {ι : Type*} {A P : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hP : P.IsHermitian) (u : ℝ) : (A + u • P).IsHermitian :=
  hA.add (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hP.eq])

/-- Real positive semidefinite square-root factorization `cfc √B * (cfc √B)ᵀ = B`. -/
theorem cfc_sqrt_mul_transpose_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : cfc Real.sqrt B * (cfc Real.sqrt B)ᵀ = B := by
  have hS : (cfc Real.sqrt B).IsSymm :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt B)
  rw [hS.eq, ← cfc_mul Real.sqrt Real.sqrt B (B.finite_real_spectrum.continuousOn _)
      (B.finite_real_spectrum.continuousOn _), cfc_congr (g := fun x : ℝ ↦ x) fun x hx ↦
      Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hB.nonneg hx),
    cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma spectrum_subset_Icc_of_le_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {ϱ : ℝ} (hMϱ : M ≤ ϱ • (1 : Matrix ι ι ℝ)) :
    spectrum ℝ M ⊆ Set.Icc 0 ϱ := by
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  refine ⟨hM.eigenvalues_nonneg i, ?_⟩
  have hpsd : (ϱ • (1 : Matrix ι ι ℝ) - M).PosSemidef := Matrix.le_iff.mp hMϱ
  let v : ι → ℝ := hM.isHermitian.eigenvectorBasis i
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hM.isHermitian.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : ∑ j : ι, ‖v j‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) h1
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using this
    simpa [dotProduct, sq] using hsq
  have hv_eig : M *ᵥ v = hM.isHermitian.eigenvalues i • v :=
    hM.isHermitian.mulVec_eigenvectorBasis i
  have hdot := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, sub_nonneg] at hdot
  exact hdot

/-- Upper eigenvalue bound `∀ i, λ_i(M) ≤ ϱ` implies the Loewner bound `M ≤ ϱ • 1`. -/
theorem le_smul_one_of_eigenvalues_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {ϱ : ℝ} (hspec : ∀ i, hM.eigenvalues i ≤ ϱ) :
    M ≤ ϱ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff, ← Matrix.nonneg_iff_posSemidef]
  have heq : ϱ • (1 : Matrix ι ι ℝ) - M = cfc (fun x : ℝ ↦ ϱ - x) M := by
    rw [cfc_sub (fun _ : ℝ ↦ ϱ) (fun x : ℝ ↦ x) M (M.finite_real_spectrum.continuousOn _)
        (M.finite_real_spectrum.continuousOn _),
      cfc_const ϱ M hM.isSelfAdjoint, cfc_id' ℝ M hM.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [heq]
  refine cfc_nonneg fun x hx ↦ ?_
  rw [hM.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  linarith [hspec i]

private lemma marginalReturn_outerMatrixSpectralFun_eq_integral_of_contDiff
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} (hc1 : ContDiff ℝ 1 ϕ) (D : Matrix E ι ℝ) {S : Finset E} {s : E} (hs : s ∉ S) :
    marginalReturn (outerMatrixSpectralFun ϕ D) s S =
      ∫ u in (0 : ℝ)..1,
        D s ⬝ᵥ (cfc (deriv ϕ) (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) *ᵥ D s) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  rw [marginalReturn_def, outerMatrixSpectralFun_def, outerMatrixSpectralFun_def,
    outerGram_insert D hs]
  let A₀ := outerGram D S
  let P₀ := Matrix.vecMulVec (D s) (D s)
  have hA₀ := outerGram_posSemidef D S
  have hP₀ : P₀.PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
  let Asa : selfAdjoint (Matrix ι ι ℝ) := ⟨A₀, hA₀.isHermitian.isSelfAdjoint⟩
  let Psa : selfAdjoint (Matrix ι ι ℝ) := ⟨P₀, hP₀.isHermitian.isSelfAdjoint⟩
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (cfc ϕ (A₀ + t • P₀)).trace)
        (D s ⬝ᵥ (cfc (deriv ϕ) (A₀ + u • P₀) *ᵥ D s)) u := fun u _ ↦ by
    have hc := (Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_univ convex_univ
      hc1.contDiffOn (Set.subset_univ _)).comp_hasDerivAt u
      (((hasDerivAt_id u).smul_const Psa).const_add Asa)
    change HasDerivAt (fun t : ℝ ↦ Matrix.traceSpectralFun ϕ (Asa + t • Psa)) _ u at hc
    rw [show (fun t : ℝ ↦ Matrix.traceSpectralFun ϕ (Asa + t • Psa)) =
        fun t : ℝ ↦ (cfc ϕ (A₀ + t • P₀)).trace from
      funext fun t ↦ by rw [Matrix.traceSpectralFun_def]; rfl] at hc
    rw [Matrix.traceSpectralGradCLM_apply] at hc
    have htr := trace_mul_vecMulVec_real
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate (deriv ϕ) (A₀ + u • P₀))) (D s)
    simpa [Asa, Psa, P₀, htr] using hc
  have hcont_deriv : Continuous (deriv ϕ) := hc1.continuous_deriv le_rfl
  have hM : ContinuousOn (fun u : ℝ ↦ cfc (deriv ϕ) (A₀ + u • P₀)) (Set.Icc 0 1) :=
    (TauCeti.continuousOn_matrix_cfc hcont_deriv).comp (by fun_prop)
      fun u _ ↦ isHermitian_add_smul hA₀.isHermitian hP₀.isHermitian u
  have hcont : ContinuousOn (fun u : ℝ ↦ D s ⬝ᵥ (cfc (deriv ϕ) (A₀ + u • P₀) *ᵥ D s))
      (Set.Icc 0 1) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
      (continuousOn_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hM)).mul continuousOn_const)
  simpa [A₀, P₀] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc zero_le_one)).symm

/-- **Domain-restricted weak DR submodularity for outer-product matrix spectral functions**:
if `ϕ` is `C¹` on `(0, ∞)` with right derivative `L` at `0` matching `lim_{x → 0⁺} deriv ϕ x`,
`g x := if x = 0 then L else deriv ϕ x` has `-g` being `ζ`-weakly matrix monotone on `[0, ϱ]`, and
`outerGram D U ≤ ϱ • 1`, then `outerMatrixSpectralFun ϕ D` is monotone on subsets of `U` and
`ζ`-weakly DR submodular on `U`. -/
theorem weaklyDRSubmodularOn_outerMatrixSpectralFun_of_Icc
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {L ζ ϱ : ℝ}
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hd0 : HasDerivWithinAt ϕ L (Set.Ici 0) 0)
    (htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hmono : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -(if x = 0 then L else deriv ϕ x))
      (Set.Icc 0 ϱ))
    (D : Matrix E ι ℝ) {U : Finset E} (hUϱ : outerGram D U ≤ ϱ • (1 : Matrix ι ι ℝ)) :
    (∀ X Y : Finset E, X ⊆ Y → Y ⊆ U →
      outerMatrixSpectralFun ϕ D X ≤ outerMatrixSpectralFun ϕ D Y) ∧
      IsWeaklyDRSubmodularOn ζ (outerMatrixSpectralFun ϕ D) U := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then L else deriv ϕ x
  obtain ⟨hg_nonneg, hg_anti⟩ := isNegWeaklyMatrixMonotoneOn_iff_antitone.mp hmono
  have hζ_mem : ζ ∈ Set.Icc (0 : ℝ) 1 :=
    ((isWeaklyMatrixAntitoneOn_def ζ g (Set.Icc 0 ϱ)).mp hg_anti).1
  let ϕtilde : ℝ → ℝ := fun x ↦ if 0 ≤ x then ϕ x else ϕ 0 + L * x
  obtain ⟨hctilde, hagree, hd_pos, hd_zero⟩ :=
    contDiff_piecewiseLinearExt_of_hasDerivWithinAt hc1 hd0 htend
  have hfun_eq : ∀ X : Finset E,
      outerMatrixSpectralFun ϕ D X = outerMatrixSpectralFun ϕtilde D X := fun X ↦ by
    rw [outerMatrixSpectralFun_def, outerMatrixSpectralFun_def]
    congr 1
    exact cfc_congr fun x hx ↦
      (hagree x (spectrum_nonneg_of_nonneg (outerGram_posSemidef D X).nonneg hx)).symm
  have hd_eq : ∀ x ≥ 0, deriv ϕtilde x = g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp only [g, ↓reduceIte]; exact hd_zero
    · simp only [g, hlt.ne', ↓reduceIte]; exact hd_pos x hlt
  have hmr_eq : ∀ {S : Finset E} {s : E}, s ∉ S →
      marginalReturn (outerMatrixSpectralFun ϕ D) s S =
        ∫ u in (0 : ℝ)..1,
          D s ⬝ᵥ (cfc (deriv ϕtilde) (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) *ᵥ D s) :=
    fun {S s} hs ↦ by
      rw [marginalReturn_def, hfun_eq, hfun_eq, ← marginalReturn_def]
      exact marginalReturn_outerMatrixSpectralFun_eq_integral_of_contDiff hctilde D hs
  have hcont_int : ∀ (S : Finset E) (s : E),
      IntervalIntegrable
        (fun u : ℝ ↦ D s ⬝ᵥ (cfc (deriv ϕtilde)
          (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) *ᵥ D s))
        volume 0 1 := fun S s ↦ by
    let P₀ := Matrix.vecMulVec (D s) (D s)
    have hP₀ : P₀.PosSemidef := by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
    have hM : ContinuousOn (fun u : ℝ ↦ cfc (deriv ϕtilde) (outerGram D S + u • P₀))
        (Set.Icc 0 1) :=
      (TauCeti.continuousOn_matrix_cfc (hctilde.continuous_deriv le_rfl)).comp (by fun_prop)
        fun u _ ↦ isHermitian_add_smul (outerGram_posSemidef D S).isHermitian hP₀.isHermitian u
    have hcont : ContinuousOn (fun u : ℝ ↦ D s ⬝ᵥ (cfc (deriv ϕtilde) (outerGram D S + u • P₀) *ᵥ
        D s)) (Set.Icc 0 1) := by
      simp only [dotProduct, Matrix.mulVec]
      exact continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
        (continuousOn_finsetSum Finset.univ fun j _ ↦ ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hM)).mul continuousOn_const)
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hspec_seg : ∀ {S : Finset E} {s : E} {u : ℝ}, S ⊆ U → s ∈ U \ S → u ∈ Set.Icc (0 : ℝ) 1 →
      spectrum ℝ (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) ⊆ Set.Icc 0 ϱ :=
    fun {S s u} hSU hs hu ↦ by
      have hsU : s ∈ U := (Finset.mem_sdiff.mp hs).1
      have hsS : s ∉ S := (Finset.mem_sdiff.mp hs).2
      have hP₀ : (Matrix.vecMulVec (D s) (D s)).PosSemidef := by
        simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
      have hpsd := (outerGram_posSemidef D S).add (hP₀.smul hu.1)
      have hle_ins : outerGram D S + u • Matrix.vecMulVec (D s) (D s) ≤
          outerGram D (insert s S) := by
        rw [outerGram_insert D hsS, Matrix.le_iff]
        have hsub : outerGram D S + Matrix.vecMulVec (D s) (D s) -
            (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) =
            (1 - u) • Matrix.vecMulVec (D s) (D s) := by
          rw [sub_smul, one_smul]; abel
        rw [hsub]
        exact hP₀.smul (sub_nonneg.mpr hu.2)
      exact spectrum_subset_Icc_of_le_smul_one hpsd
        (hle_ins.trans ((outerGram_mono D (Finset.insert_subset hsU hSU)).trans hUϱ))
  have hmr_nonneg : ∀ {S : Finset E} {s : E}, S ⊆ U → s ∈ U \ S →
      0 ≤ marginalReturn (outerMatrixSpectralFun ϕ D) s S := fun {S s} hSU hs ↦ by
    rw [hmr_eq (Finset.mem_sdiff.mp hs).2]
    refine intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ ?_
    have hspec := hspec_seg hSU hs hu
    have hcfc_nn : 0 ≤ cfc (deriv ϕtilde) (outerGram D S + u • Matrix.vecMulVec (D s) (D s)) :=
      cfc_nonneg fun x hx ↦ by
        rw [hd_eq x (hspec hx).1]
        exact hg_nonneg x (hspec hx)
    simpa [star_trivial] using (Matrix.nonneg_iff_posSemidef.mp hcfc_nn).dotProduct_mulVec_nonneg
      (D s)
  rw [isWeaklyDRSubmodularOn_def]
  refine ⟨fun X Y hXY hYU ↦ ?_, ⟨hζ_mem, fun X Y hXY hYU s hs ↦ ?_⟩⟩
  · have hsub : Y = X ∪ (Y \ X) := (Finset.union_sdiff_of_subset hXY).symm
    have hstep : ∀ Z : Finset E, X ∪ Z ⊆ U → Disjoint X Z →
        outerMatrixSpectralFun ϕ D X ≤ outerMatrixSpectralFun ϕ D (X ∪ Z) := fun Z ↦ by
      induction Z using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a Z' haZ ih =>
        intro hXZU hdisj
        rw [Finset.disjoint_insert_right] at hdisj
        have hXZ'U : X ∪ Z' ⊆ U :=
          (Finset.union_subset_union_right (Finset.subset_insert a Z')).trans hXZU
        have haU : a ∈ U := hXZU (Finset.mem_union_right X (Finset.mem_insert_self a Z'))
        have haXZ' : a ∉ X ∪ Z' := by simp [hdisj.1, haZ]
        have hmr := hmr_nonneg hXZ'U (Finset.mem_sdiff.mpr ⟨haU, haXZ'⟩)
        rw [marginalReturn_def, sub_nonneg, ← Finset.union_insert] at hmr
        exact (ih hXZ'U hdisj.2).trans hmr
    rw [hsub]
    exact hstep (Y \ X) (by rwa [← hsub]) Finset.disjoint_sdiff
  · have hsY : s ∉ Y := (Finset.mem_sdiff.mp hs).2
    have hsX : s ∈ U \ X := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs).1, fun hm ↦ hsY (hXY hm)⟩
    rw [hmr_eq hsY, hmr_eq (Finset.mem_sdiff.mp hsX).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont_int Y s).const_mul ζ) (hcont_int X s) fun u hu ↦ ?_
    let P₀ := Matrix.vecMulVec (D s) (D s)
    have hP₀ : P₀.PosSemidef := by
      simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (D s)
    have hAX := (outerGram_posSemidef D X).add (hP₀.smul hu.1)
    have hAY := (outerGram_posSemidef D Y).add (hP₀.smul hu.1)
    have hAXs : (outerGram D X + u • P₀).IsSymm := hAX.isHermitian
    have hAYs : (outerGram D Y + u • P₀).IsSymm := hAY.isHermitian
    have hspecX := hspec_seg (hXY.trans hYU) hsX hu
    have hspecY := hspec_seg hYU hs hu
    have hcfc_le := hg_anti.smul_cfc_le_cfc hAXs hAYs hspecX hspecY
      (add_le_add_left (outerGram_mono D hXY) (u • P₀))
    have hcongrX : cfc (deriv ϕtilde) (outerGram D X + u • P₀) =
        cfc g (outerGram D X + u • P₀) :=
      cfc_congr fun x hx ↦ hd_eq x (hspecX hx).1
    have hcongrY : cfc (deriv ϕtilde) (outerGram D Y + u • P₀) =
        cfc g (outerGram D Y + u • P₀) :=
      cfc_congr fun x hx ↦ hd_eq x (hspecY hx).1
    rw [hcongrX, hcongrY]
    have hdot := (Matrix.le_iff.mp hcfc_le).dotProduct_mulVec_nonneg (D s)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, sub_nonneg] at hdot
    exact hdot

/-- **Weakly matrix monotone negative gradients yield weakly DR submodular outer-product matrix
spectral functions (L1056–1073, L2600–2657)**: if `ϕ` is `C¹` on `(0, ∞)` with right derivative `L`
at `0` matching `lim_{x → 0⁺} deriv ϕ x` and `-g` (where `g 0 = L`, `g x = deriv ϕ x` for `x > 0`)
is `ζ`-weakly matrix monotone on `[0, ∞)`, then `outerMatrixSpectralFun ϕ D` is monotone
non-decreasing and `ζ`-weakly DR submodular. -/
theorem weaklyDRSubmodular_outerMatrixSpectralFun
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {L ζ : ℝ}
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hd0 : HasDerivWithinAt ϕ L (Set.Ici 0) 0)
    (htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hmono : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -(if x = 0 then L else deriv ϕ x))
      (Set.Ici 0))
    (D : Matrix E ι ℝ) :
    Monotone (outerMatrixSpectralFun ϕ D) ∧
      IsWeaklyDRSubmodular ζ (outerMatrixSpectralFun ϕ D) := by
  have hmono' := (isNegWeaklyMatrixMonotoneOn_def _ _ _).mp hmono
  have hsub_Icc : ∀ ϱ : ℝ, IsNegWeaklyMatrixMonotoneOn ζ
      (fun x ↦ -(if x = 0 then L else deriv ϕ x)) (Set.Icc 0 ϱ) := fun ϱ ↦
    (isNegWeaklyMatrixMonotoneOn_def _ _ _).mpr
      ⟨hmono'.1, fun x hx ↦ hmono'.2.1 x hx.1,
        fun m A B hA hB hsA hsB hAB ↦
          hmono'.2.2 m A B hA hB (hsA.trans Set.Icc_subset_Ici_self)
            (hsB.trans Set.Icc_subset_Ici_self) hAB⟩
  have hbound : ∀ U : Finset E, ∃ ϱ : ℝ, outerGram D U ≤ ϱ • (1 : Matrix ι ι ℝ) := fun U ↦ by
    have hU := (outerGram_posSemidef D U).isHermitian
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · refine ⟨Finset.univ.sup' hne hU.eigenvalues, le_smul_one_of_eigenvalues_le hU fun i ↦ ?_⟩
      exact Finset.le_sup' hU.eigenvalues (Finset.mem_univ i)
    · refine ⟨0, le_smul_one_of_eigenvalues_le hU fun i ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩
  rw [isWeaklyDRSubmodular_def]
  refine ⟨fun X Y hXY ↦ ?_, ⟨hmono'.1, fun X Y hXY s hs ↦ ?_⟩⟩
  · obtain ⟨ϱ, hϱ⟩ := hbound Y
    exact (weaklyDRSubmodularOn_outerMatrixSpectralFun_of_Icc hc1 hd0 htend (hsub_Icc ϱ) D hϱ).1
      X Y hXY subset_rfl
  · let U := insert s Y
    obtain ⟨ϱ, hϱ⟩ := hbound U
    have hdr := (isWeaklyDRSubmodularOn_def _ _ _).mp
      (weaklyDRSubmodularOn_outerMatrixSpectralFun_of_Icc hc1 hd0 htend (hsub_Icc ϱ) D hϱ).2
    exact hdr.2 X Y hXY (Finset.subset_insert s Y) s
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self s Y, hs⟩)

/-- Open-domain `ContDiffOn ℝ 1 ϕ s` (`Set.Ici 0 ⊆ s`) form of
`weaklyDRSubmodular_outerMatrixSpectralFun`. -/
theorem weaklyDRSubmodular_outerMatrixSpectralFun_of_contDiffOn
    {E ι : Type*} [DecidableEq E] [Fintype ι] [DecidableEq ι]
    {ϕ : ℝ → ℝ} {s : Set ℝ} {ζ : ℝ} (hs_open : IsOpen s) (hs_sub : Set.Ici (0 : ℝ) ⊆ s)
    (hc1 : ContDiffOn ℝ 1 ϕ s)
    (hmono : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -deriv ϕ x) (Set.Ici 0))
    (D : Matrix E ι ℝ) :
    Monotone (outerMatrixSpectralFun ϕ D) ∧
      IsWeaklyDRSubmodular ζ (outerMatrixSpectralFun ϕ D) := by
  have h0s : (0 : ℝ) ∈ s := hs_sub (Set.mem_Ici.mpr le_rfl)
  have hd0 : HasDerivWithinAt ϕ (deriv ϕ 0) (Set.Ici 0) 0 :=
    ((hc1.differentiableOn (by simp)).differentiableAt (hs_open.mem_nhds h0s)).hasDerivAt
      |>.hasDerivWithinAt
  have htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 (deriv ϕ 0)) :=
    (((hc1.deriv_of_isOpen hs_open (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn 0 h0s
      |>.continuousAt (hs_open.mem_nhds h0s)).tendsto).mono_left nhdsWithin_le_nhds
  have hfn : (fun x : ℝ ↦ -(if x = 0 then deriv ϕ 0 else deriv ϕ x)) = fun x ↦ -deriv ϕ x := by
    ext x; split_ifs with hx <;> simp [hx]
  exact weaklyDRSubmodular_outerMatrixSpectralFun
    (hc1.mono (Set.Ioi_subset_Ici_self.trans hs_sub)) hd0 htend (hfn ▸ hmono) D

/-- **Weakly matrix monotone negative gradients yield weakly DR submodular matrix spectral
functions (L1079–1089, L2659–2689)**: for any positive semidefinite `B : Matrix E E ℝ` on a finite
index type `E`, if `ϕ 0 = 0`, `ϕ` is `C¹` on `(0, ∞)` with right derivative `L` at `0` matching
`lim_{x → 0⁺} deriv ϕ x`, and `-g` is `ζ`-weakly matrix monotone on `[0, ∞)`, then
`matrixSpectralFun ϕ B` is monotone non-decreasing and `ζ`-weakly DR submodular. -/
theorem weaklyDRSubmodular_matrixSpectralFun
    {E : Type*} [Finite E] [DecidableEq E]
    {ϕ : ℝ → ℝ} {L ζ : ℝ} (hϕ0 : ϕ 0 = 0)
    (hc1 : ContDiffOn ℝ 1 ϕ (Set.Ioi 0))
    (hd0 : HasDerivWithinAt ϕ L (Set.Ici 0) 0)
    (htend : Tendsto (deriv ϕ) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hmono : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -(if x = 0 then L else deriv ϕ x))
      (Set.Ici 0))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    Monotone (matrixSpectralFun ϕ B) ∧ IsWeaklyDRSubmodular ζ (matrixSpectralFun ϕ B) := by
  have := Fintype.ofFinite E
  let D : Matrix E E ℝ := cfc Real.sqrt B
  have hfun : matrixSpectralFun ϕ B = outerMatrixSpectralFun ϕ D := by
    ext X
    rw [outerMatrixSpectralFun_eq_matrixSpectralFun hϕ0 D X, cfc_sqrt_mul_transpose_eq hB]
  rw [hfun]
  exact weaklyDRSubmodular_outerMatrixSpectralFun hc1 hd0 htend hmono D

/-- Open-domain `ContDiffOn ℝ 1 ϕ s` (`Set.Ici 0 ⊆ s`) form of
`weaklyDRSubmodular_matrixSpectralFun`. -/
theorem weaklyDRSubmodular_matrixSpectralFun_of_contDiffOn
    {E : Type*} [Finite E] [DecidableEq E]
    {ϕ : ℝ → ℝ} {s : Set ℝ} {ζ : ℝ} (hϕ0 : ϕ 0 = 0) (hs_open : IsOpen s)
    (hs_sub : Set.Ici (0 : ℝ) ⊆ s) (hc1 : ContDiffOn ℝ 1 ϕ s)
    (hmono : IsNegWeaklyMatrixMonotoneOn ζ (fun x ↦ -deriv ϕ x) (Set.Ici 0))
    {B : Matrix E E ℝ} (hB : B.PosSemidef) :
    Monotone (matrixSpectralFun ϕ B) ∧ IsWeaklyDRSubmodular ζ (matrixSpectralFun ϕ B) := by
  have := Fintype.ofFinite E
  let D : Matrix E E ℝ := cfc Real.sqrt B
  have hfun : matrixSpectralFun ϕ B = outerMatrixSpectralFun ϕ D := by
    ext X
    rw [outerMatrixSpectralFun_eq_matrixSpectralFun hϕ0 D X, cfc_sqrt_mul_transpose_eq hB]
  rw [hfun]
  exact weaklyDRSubmodular_outerMatrixSpectralFun_of_contDiffOn hs_open hs_sub hc1 hmono D

/-- Non-vacuity witness for `weaklyDRSubmodular_matrixSpectralFun` on `E = Fin 2`, `ϕ = id`,
`L = 1`, `ζ = 1`, and `B = (1 : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem weaklyDRSubmodular_matrixSpectralFun_nonvacuous :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    Monotone (matrixSpectralFun id B) ∧
      IsWeaklyDRSubmodular 1 (matrixSpectralFun id B) ∧
      matrixSpectralFun id B Finset.univ = 2 := by
  intro B
  have hmono :
      IsNegWeaklyMatrixMonotoneOn (1 : ℝ)
        (fun x ↦ -(if x = 0 then (1 : ℝ) else deriv (id : ℝ → ℝ) x)) (Set.Ici 0) := by
    have hfun :
        (fun x : ℝ ↦ -(if x = 0 then (1 : ℝ) else deriv (id : ℝ → ℝ) x)) = fun _ ↦ (-1 : ℝ) := by
      ext x
      simp
    rw [hfun, isNegWeaklyMatrixMonotoneOn_def]
    refine ⟨⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by norm_num, fun m A C hA hC _ _ _ ↦ ?_⟩
    rw [cfc_const (-1 : ℝ) A (Matrix.IsHermitian.isSelfAdjoint hA),
      cfc_const (-1 : ℝ) C (Matrix.IsHermitian.isSelfAdjoint hC), one_smul]
  have hmain := weaklyDRSubmodular_matrixSpectralFun (E := Fin 2) (ϕ := id) (L := 1) (ζ := 1) rfl
    contDiff_id.contDiffOn (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    (by simp) hmono Matrix.PosSemidef.one
  refine ⟨hmain.1, hmain.2, ?_⟩
  rw [matrixSpectralFun_def]
  have hsub : principalSubmatrix B Finset.univ = 1 := by
    ext i j
    simp [B, Matrix.one_apply]
  rw [hsub, cfc_id ℝ (1 : Matrix _ _ ℝ) Matrix.isHermitian_one.isSelfAdjoint, Matrix.trace_one]
  norm_num

end WeaklyMatrixMonotoneSpectral

end Papers.arxiv_2605_29448
