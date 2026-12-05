module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import PaperLib.Analysis.Noncompactness.Equinormed
public import Papers.arxiv_2610_09810.CombinatorialSpaces

/-!
# Extreme Combinatorial Spaces and the Representation Space `K_ℱ`

This module formalizes the extreme-cover isometric identifications and classical
relative-compactness specializations of Section 1 and the dyadic representation space `K_ℱ`
(`reprSpace ℱ`) of the first half of Section 3 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`).

## Main declarations

* **Extreme covering-family identifications & classical compactness (§1)**:
  `combFinStrictSingletonLIE`, `combFinAtMostOneLIE`, `combExhStrictSingletonLIE`,
  `combExhAtMostOneLIE`, `combFinFiniteSetLIE`, `combExhFiniteSetLIE`,
  `isCompact_closure_combFinFiniteSet_iff_uniform_tail`,
  `isCompact_closure_combExhStrictSingleton_iff_uniform_tail`,
  `isCompact_closure_combFinStrictSingleton_iff_finite_cover_osc`,
  `exists_compact_c0_not_forall_coord_lt`, and `exists_compact_lInfty_not_forall_pair_sup_lt`.
* **Dyadic product space `tildeK` and representation space `reprSpace ℱ` (§3)**:
  `dyadicGrid`, `tildeK`, `isCompact_tildeK`, `reprSpace`, `support_charSeq`,
  `charSeq_mem_tildeK`, `charSeq_mem_reprSpace`,
  `exists_coveringFamilies_hereditaryClosure_eq_reprSpace_ne`,
  `isCompactFamily_of_isCompact_reprSpace`, and `isCompact_reprSpace_iff_isCompactFamily`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`):
  - Section 1 (lines 95–130): extreme spaces `ℱ_s`, `ℱ_{≤ 1}`, `ℱ_{< ∞}` and Theorems 1–3
    (`th:l1`, `th:c0`, `th:old:linf`).
  - Section 3 (lines 289–326): `tildeK`, `reprSpace`, Remark 3, and Lemma 2.

## Formalization Notes

* Theorem 2 (`th:c0`, line 120) omits the tail bound `n ≥ N + 1` in `|x_n| < ε`
  (`exists_compact_c0_not_forall_coord_lt`).
* Theorem 3 (`th:old:linf`, line 126) quantifies over pairs `x, y ∈ A` with `|x_n - y_n| < ε` on
  `U_i` rather than comparing coordinates `|x_m - x_n| < ε` of a single `x ∈ A` on `U_i`
  (`exists_compact_lInfty_not_forall_pair_sup_lt`).
-/

public section

open Filter Topology Set Bornology Function
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2610_09810

/-! ### Extreme covering-family identifications and classical counterexamples -/

section ExtremeSpaces

private theorem combExtNorm_strictSingleton (x : ℕ → ℝ) :
    combExtNorm strictSingletonCover x = ⨆ n : ℕ, ‖x n‖ₑ := by
  refine le_antisymm (combExtNorm_le_iff.2 fun F ↦ ?_)
    (iSup_le (enorm_apply_le_combExtNorm strictSingletonCover x))
  obtain ⟨n, hn⟩ := mem_strictSingletonCover_iff.1 F.2
  rw [show (strictSingletonCover.finite_of_mem F.2).toFinset = {n} from by ext k; simp [hn],
    Finset.sum_singleton]
  exact le_iSup (fun k : ℕ ↦ ‖x k‖ₑ) n

private theorem combExtNorm_strictSingleton_le_of_iSup {x : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, ‖x n‖ ≤ C) : combExtNorm strictSingletonCover x ≤ ENNReal.ofReal C :=
  (combExtNorm_strictSingleton x).symm ▸
    iSup_le fun n ↦ (ofReal_norm (x n)).symm ▸ ENNReal.ofReal_le_ofReal (h n)

private theorem combNorm_le_of_ext_le {ℱ : CoveringFamily} {x : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : combExtNorm ℱ x ≤ ENNReal.ofReal C) : combNorm ℱ x ≤ C :=
  (combNorm_def ℱ x).symm ▸ (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hC)

private noncomputable def combFinLInftyLIEOfNormLe (ℱ : CoveringFamily)
    (hfin : ∀ y : lp (fun _ : ℕ ↦ ℝ) ∞, combExtNorm ℱ y ≤ ENNReal.ofReal ‖y‖) :
    CombFin ℱ ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ where
  toFun x := combFinToLInftyCLM ℱ x
  invFun y := ⟨y, (memCombFin_def _ _).2 ((hfin y).trans_lt ENNReal.ofReal_lt_top)⟩
  left_inv x := CombFin.ext fun n ↦ combFinToLInftyCLM_apply ℱ x n
  right_inv y := Subtype.ext (funext fun n ↦ combFinToLInftyCLM_apply ℱ _ n)
  map_add' := map_add (combFinToLInftyCLM ℱ); map_smul' := map_smul (combFinToLInftyCLM ℱ)
  norm_map' x := le_antisymm (lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
    (combFinToLInftyCLM_apply ℱ x n).symm ▸ CombFin.coord_norm_le_norm x n) (by
    have h := hfin (combFinToLInftyCLM ℱ x)
    rw [show ⇑(combFinToLInftyCLM ℱ x) = ⇑x from funext (combFinToLInftyCLM_apply ℱ x)] at h
    exact (CombFin.norm_def x).symm ▸ combNorm_le_of_ext_le (norm_nonneg _) h)

/-- Linear isometric equivalence identifying `CombFin strictSingletonCover` with `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def combFinStrictSingletonLIE :
    CombFin strictSingletonCover ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  combFinLInftyLIEOfNormLe strictSingletonCover fun y ↦
    combExtNorm_strictSingleton_le_of_iSup (lp.norm_apply_le_norm ENNReal.top_ne_zero y)

@[simp] theorem combFinStrictSingletonLIE_apply (x : CombFin strictSingletonCover) (n : ℕ) :
    combFinStrictSingletonLIE x n = x n := combFinToLInftyCLM_apply strictSingletonCover x n

@[simp] theorem combFinStrictSingletonLIE_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    combFinStrictSingletonLIE.symm y n = y n := by rfl

/-- Linear isometric equivalence identifying `CombFin atMostOneCover` with `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def combFinAtMostOneLIE : CombFin atMostOneCover ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  combFinLInftyLIEOfNormLe atMostOneCover fun y ↦ by
    rw [← hereditaryClosure_strictSingletonCover, combExtNorm_hereditaryClosure]
    exact combExtNorm_strictSingleton_le_of_iSup (lp.norm_apply_le_norm ENNReal.top_ne_zero y)

@[simp] theorem combFinAtMostOneLIE_apply (x : CombFin atMostOneCover) (n : ℕ) :
    combFinAtMostOneLIE x n = x n := combFinToLInftyCLM_apply atMostOneCover x n

@[simp] theorem combFinAtMostOneLIE_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    combFinAtMostOneLIE.symm y n = y n := by rfl

private theorem combExtNorm_strictSingleton_le_of_c0 (y : C₀(ℕ, ℝ)) :
    combExtNorm strictSingletonCover y ≤ ENNReal.ofReal ‖y‖ :=
  combExtNorm_strictSingleton_le_of_iSup (ZeroAtInftyContinuousMap.norm_coe_le_norm y)

private theorem memCombExh_strictSingleton_of_c0 (y : C₀(ℕ, ℝ)) :
    MemCombExh strictSingletonCover y := by
  rw [memCombExh_iff_tendsto_combNorm]
  refine ⟨(memCombFin_def _ _).2
    ((combExtNorm_strictSingleton_le_of_c0 y).trans_lt ENNReal.ofReal_lt_top),
    Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (Nat.cofinite_eq_atTop ▸ y.tendsto_cofinite : Tendsto (y : ℕ → ℝ) atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (combNorm_def _ _ ▸ ENNReal.toReal_nonneg)]
  refine (combNorm_le_of_ext_le (by positivity) <|
    combExtNorm_strictSingleton_le_of_iSup fun k ↦ ?_).trans_lt (half_lt_self hε)
  classical
  by_cases hk : n + 1 ≤ k
  · rw [Set.indicator_of_mem hk]; exact (by simpa [dist_zero_right] using (hN k (by omega)).le)
  · rw [Set.indicator_of_notMem hk, norm_zero]; positivity

private noncomputable def combExhC0LIEOfNormLe (ℱ : CoveringFamily)
    (hnorm : ∀ y : C₀(ℕ, ℝ), combExtNorm ℱ y ≤ ENNReal.ofReal ‖y‖)
    (hexh : ∀ y : C₀(ℕ, ℝ), MemCombExh ℱ y) : CombExh ℱ ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) where
  toFun x := combExhToC0CLM ℱ x; invFun y := ⟨y, hexh y⟩
  left_inv x := CombExh.ext fun n ↦ combExhToC0CLM_apply ℱ x n
  right_inv y := DFunLike.ext _ _ fun n ↦ combExhToC0CLM_apply ℱ _ n
  map_add' := map_add (combExhToC0CLM ℱ); map_smul' := map_smul (combExhToC0CLM ℱ)
  norm_map' x := le_antisymm ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun n ↦
    (combExhToC0CLM_apply ℱ x n).symm ▸ CombExh.coord_norm_le_norm x n) (by
    have hle := hnorm (combExhToC0CLM ℱ x)
    rw [show ⇑(combExhToC0CLM ℱ x) = ⇑x from funext (combExhToC0CLM_apply ℱ x)] at hle
    exact (CombExh.norm_def x).symm ▸ combNorm_le_of_ext_le (norm_nonneg _) hle)

/-- Linear isometric equivalence identifying `CombExh strictSingletonCover` with `C₀(ℕ, ℝ)`. -/
noncomputable def combExhStrictSingletonLIE : CombExh strictSingletonCover ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) :=
  combExhC0LIEOfNormLe strictSingletonCover combExtNorm_strictSingleton_le_of_c0
    memCombExh_strictSingleton_of_c0

@[simp] theorem combExhStrictSingletonLIE_apply (x : CombExh strictSingletonCover) (n : ℕ) :
    combExhStrictSingletonLIE x n = x n := combExhToC0CLM_apply strictSingletonCover x n

@[simp] theorem combExhStrictSingletonLIE_symm_apply (y : C₀(ℕ, ℝ)) (n : ℕ) :
    combExhStrictSingletonLIE.symm y n = y n := by rfl

/-- Linear isometric equivalence identifying `CombExh atMostOneCover` with `C₀(ℕ, ℝ)`. -/
noncomputable def combExhAtMostOneLIE : CombExh atMostOneCover ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) :=
  combExhC0LIEOfNormLe atMostOneCover (fun y ↦ by
    rw [← hereditaryClosure_strictSingletonCover, combExtNorm_hereditaryClosure]
    exact combExtNorm_strictSingleton_le_of_c0 y) fun y ↦ by
    have h : hereditaryClosure strictSingletonCover = hereditaryClosure atMostOneCover := by
      rw [hereditaryClosure_strictSingletonCover,
        hereditaryClosure_eq_self_of_isHereditary isHereditary_atMostOneCover]
    exact (memCombExh_congr_hereditaryClosure h y) ▸ memCombExh_strictSingleton_of_c0 y

@[simp] theorem combExhAtMostOneLIE_apply (x : CombExh atMostOneCover) (n : ℕ) :
    combExhAtMostOneLIE x n = x n := combExhToC0CLM_apply atMostOneCover x n

@[simp] theorem combExhAtMostOneLIE_symm_apply (y : C₀(ℕ, ℝ)) (n : ℕ) :
    combExhAtMostOneLIE.symm y n = y n := by rfl

private theorem combExtNorm_finiteSetCover_eq (x : ℕ → ℝ) :
    combExtNorm finiteSetCover x = ∑' n : ℕ, ‖x n‖ₑ :=
  le_antisymm (combExtNorm_le_tsum finiteSetCover x) <| ENNReal.tsum_eq_iSup_nat ▸
    iSup_le fun N ↦ finset_sum_le_combExtNorm finiteSetCover
      (mem_finiteSetCover_iff.2 (Finset.range N).finite_toSet) x

private theorem memℓp_one_of_memCombFin_finiteSetCover {x : ℕ → ℝ}
    (hx : MemCombFin finiteSetCover x) : Memℓp x 1 := by
  rw [memCombFin_def, combExtNorm_finiteSetCover_eq] at hx
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ := NNReal.summable_coe.2
    (ENNReal.tsum_coe_ne_top_iff_summable.1 (show (∑' n : ℕ, (‖x n‖₊ : ℝ≥0∞)) ≠ ⊤ from hx.ne))
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum

private theorem norm_lp_one_eq_combNorm_finiteSetCover {x : ℕ → ℝ}
    (hx : MemCombFin finiteSetCover x) :
    ‖(⟨x, memℓp_one_of_memCombFin_finiteSetCover hx⟩ : lp (fun _ : ℕ ↦ ℝ) 1)‖ =
      combNorm finiteSetCover x := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal), combNorm_def,
    combExtNorm_finiteSetCover_eq, ENNReal.tsum_toReal_eq fun _ ↦ eNorm_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, toReal_eNorm]

/-- Linear isometric equivalence identifying `CombFin finiteSetCover` with `ℓ¹(ℕ, ℝ)`. -/
noncomputable def combFinFiniteSetLIE : CombFin finiteSetCover ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun x := ⟨(x : ℕ → ℝ), memℓp_one_of_memCombFin_finiteSetCover x.memCombFin'⟩
  invFun y := l1ToCombFinCLM finiteSetCover y
  left_inv _ := CombFin.ext fun n ↦ l1ToCombFinCLM_apply finiteSetCover _ n
  right_inv y := Subtype.ext (funext fun n ↦ l1ToCombFinCLM_apply finiteSetCover y n)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x :=
    (norm_lp_one_eq_combNorm_finiteSetCover x.memCombFin').trans (CombFin.norm_def x).symm

@[simp] theorem combFinFiniteSetLIE_apply (x : CombFin finiteSetCover) (n : ℕ) :
    combFinFiniteSetLIE x n = x n := by rfl

@[simp] theorem combFinFiniteSetLIE_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    combFinFiniteSetLIE.symm y n = y n := l1ToCombFinCLM_apply finiteSetCover y n

/-- Linear isometric equivalence identifying `CombExh finiteSetCover` with `ℓ¹(ℕ, ℝ)`. -/
noncomputable def combExhFiniteSetLIE : CombExh finiteSetCover ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 where
  toFun x := ⟨(x : ℕ → ℝ), memℓp_one_of_memCombFin_finiteSetCover x.memCombExh'.memCombFin⟩
  invFun y := l1ToCombExhCLM finiteSetCover y
  left_inv _ := CombExh.ext fun n ↦ l1ToCombExhCLM_apply finiteSetCover _ n
  right_inv y := Subtype.ext (funext fun n ↦ l1ToCombExhCLM_apply finiteSetCover y n)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := (norm_lp_one_eq_combNorm_finiteSetCover x.memCombExh'.memCombFin).trans
    (CombExh.norm_def x).symm

@[simp] theorem combExhFiniteSetLIE_apply (x : CombExh finiteSetCover) (n : ℕ) :
    combExhFiniteSetLIE x n = x n := by rfl

@[simp] theorem combExhFiniteSetLIE_symm_apply (y : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    combExhFiniteSetLIE.symm y n = y n := l1ToCombExhCLM_apply finiteSetCover y n


/-- Relative compactness in `CombFin finiteSetCover` (`FIN(ℱ_{< ∞}) ≃ₗᵢ ℓ¹(ℕ, ℝ)`) is equivalent
to uniform vanishing of coordinate tail sums. -/
theorem isCompact_closure_combFinFiniteSet_iff_uniform_tail
    {A : Set (CombFin finiteSetCover)} (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∑' k : ℕ, |x (N + 1 + k)| < ε := by
  have hemb := combFinFiniteSetLIE.isometry.isClosedEmbedding
  rw [hemb.isCompact_iff, ← hemb.closure_image_eq,
    lp.isCompact_closure_one_iff_uniform_tail
      (combFinFiniteSetLIE.lipschitzWith.isBounded_image hA)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    combFinFiniteSetLIE_apply]

/-- Relative compactness in `CombExh strictSingletonCover` (`EXH(ℱ_s) ≃ₗᵢ C₀(ℕ, ℝ)`) is equivalent
to uniform vanishing of tail coordinates `|x n| < ε` for `N + 1 ≤ n`. -/
theorem isCompact_closure_combExhStrictSingleton_iff_uniform_tail
    {A : Set (CombExh strictSingletonCover)} (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n : ℕ, N + 1 ≤ n → |x n| < ε := by
  have hemb := combExhStrictSingletonLIE.isometry.isClosedEmbedding
  rw [hemb.isCompact_iff, ← hemb.closure_image_eq,
    ZeroAtInftyContinuousMap.isCompact_closure_nat_iff_uniform_tail
      (combExhStrictSingletonLIE.lipschitzWith.isBounded_image hA)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    combExhStrictSingletonLIE_apply]

/-- Relative compactness in `CombFin strictSingletonCover` (`FIN(ℱ_s) ≃ₗᵢ ℓ^∞(ℕ, ℝ)`) is equivalent
to finite-cover coordinate oscillation bounds `|x m - x n| < ε` for each `x ∈ A`. -/
theorem isCompact_closure_combFinStrictSingleton_iff_finite_cover_osc
    {A : Set (CombFin strictSingletonCover)} (hA : Bornology.IsBounded A) :
    IsCompact (closure A) ↔
      ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set ℕ), (⋃ i, U i) = Set.univ ∧
        ∀ x ∈ A, ∀ i : Fin N, ∀ m ∈ U i, ∀ n ∈ U i, |x m - x n| < ε := by
  have hemb := combFinStrictSingletonLIE.isometry.isClosedEmbedding
  rw [hemb.isCompact_iff, ← hemb.closure_image_eq,
    lp.isCompact_closure_top_nat_iff (combFinStrictSingletonLIE.lipschitzWith.isBounded_image hA)]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    combFinStrictSingletonLIE_apply]

/-- Counterexample to the literal coordinatewise inequality without `n ≥ N + 1` in `C₀(ℕ, ℝ)`:
the singleton `{single 0 1}` is nonempty, bounded, closed, and compact, yet fails
`∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n : ℕ, |x n| < ε`. -/
theorem exists_compact_c0_not_forall_coord_lt :
    ∃ A : Set C₀(ℕ, ℝ),
      A.Nonempty ∧ Bornology.IsBounded A ∧ closure A = A ∧ IsCompact (closure A) ∧
        ¬ ∀ ε > 0, ∃ _ : ℕ, ∀ x ∈ A, ∀ n : ℕ, |x n| < ε := by
  let e₀ : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 (1 : ℝ)
  have hcl : closure ({e₀} : Set C₀(ℕ, ℝ)) = {e₀} := isClosed_singleton.closure_eq
  refine ⟨{e₀}, Set.singleton_nonempty e₀, isCompact_singleton.isBounded, hcl,
    hcl.symm ▸ isCompact_singleton, fun h ↦ ?_⟩
  obtain ⟨_, hN⟩ := h (1 / 2) (by norm_num)
  have hlt := hN e₀ (Set.mem_singleton e₀) 0
  rw [ZeroAtInftyContinuousMap.single_eq_same] at hlt; norm_num at hlt

/-- Counterexample to the literal pair-difference oscillation condition in `ℓ^∞(ℕ, ℝ)`: the
two-point set `{0, single ∞ 0 1}` is nonempty, bounded, closed, and compact, yet admits no finite
cover of `ℕ` on whose pieces `|x n - y n| < 1 / 2` for all pairs `x, y ∈ A`. -/
theorem exists_compact_lInfty_not_forall_pair_sup_lt :
    ∃ A : Set (lp (fun _ : ℕ ↦ ℝ) ∞),
      A.Nonempty ∧ Bornology.IsBounded A ∧ closure A = A ∧ IsCompact (closure A) ∧
        ¬ ∀ ε > 0, ∃ (N : ℕ) (U : Fin N → Set ℕ), (⋃ i, U i) = Set.univ ∧
          ∀ x ∈ A, ∀ y ∈ A, ∀ i : Fin N, ∀ n ∈ U i, |x n - y n| < ε := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ 0 (1 : ℝ)
  have hfin : ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) ∞)).Finite := (Set.finite_singleton e₀).insert 0
  refine ⟨{0, e₀}, ⟨0, Set.mem_insert 0 _⟩, hfin.isBounded, hfin.isClosed.closure_eq,
    hfin.isClosed.closure_eq.symm ▸ hfin.isCompact, fun h ↦ ?_⟩
  obtain ⟨N, U, hU, hosc⟩ := h (1 / 2) (by norm_num)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.symm ▸ Set.mem_univ 0)
  have hlt := hosc e₀ (Set.mem_insert_of_mem 0 (Set.mem_singleton e₀)) 0 (Set.mem_insert 0 _) i 0 hi
  simp only [e₀, lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply, sub_zero] at hlt
  norm_num at hlt

end ExtremeSpaces

/-! ### Dyadic product `tildeK` and representation space `reprSpace ℱ` -/

section RepresentationSpace

/-- The `n`-th dyadic grid `D_n = {k / 4^(n + 1) | |k| ≤ 4^(n + 1)} ⊆ [-1, 1]` (indexed over
`ℕ = {0, 1, …}`). -/
@[expose] def dyadicGrid (n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, |k| ≤ (4 : ℤ) ^ (n + 1) ∧ x = (k : ℝ) / (4 : ℝ) ^ (n + 1)}

theorem dyadicGrid_def (n : ℕ) : dyadicGrid n =
    {x : ℝ | ∃ k : ℤ, |k| ≤ (4 : ℤ) ^ (n + 1) ∧ x = (k : ℝ) / (4 : ℝ) ^ (n + 1)} := rfl

@[grind =] theorem mem_dyadicGrid_iff {n : ℕ} {x : ℝ} : x ∈ dyadicGrid n ↔
    ∃ k : ℤ, |k| ≤ (4 : ℤ) ^ (n + 1) ∧ x = (k : ℝ) / (4 : ℝ) ^ (n + 1) := Iff.rfl

/-- Every dyadic grid `dyadicGrid n` is finite. -/
theorem finite_dyadicGrid (n : ℕ) : (dyadicGrid n).Finite :=
  ((Set.finite_Icc (-((4 : ℤ) ^ (n + 1))) ((4 : ℤ) ^ (n + 1))).image
    fun k : ℤ ↦ (k : ℝ) / (4 : ℝ) ^ (n + 1)).subset fun _ ⟨k, hk, h⟩ ↦ ⟨k, abs_le.1 hk, h.symm⟩

/-- `0` belongs to `dyadicGrid n` for every `n : ℕ`. -/
@[simp] theorem zero_mem_dyadicGrid (n : ℕ) : (0 : ℝ) ∈ dyadicGrid n :=
  ⟨0, by rw [abs_zero]; positivity, by simp⟩

/-- `1` belongs to `dyadicGrid n` for every `n : ℕ`. -/
@[simp] theorem one_mem_dyadicGrid (n : ℕ) : (1 : ℝ) ∈ dyadicGrid n :=
  ⟨(4 : ℤ) ^ (n + 1), by rw [abs_of_nonneg (by positivity)], by
    have h : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    push_cast; exact (div_self h).symm⟩

/-- `-1` belongs to `dyadicGrid n` for every `n : ℕ`. -/
@[simp] theorem neg_one_mem_dyadicGrid (n : ℕ) : (-1 : ℝ) ∈ dyadicGrid n :=
  ⟨-((4 : ℤ) ^ (n + 1)), by rw [abs_neg, abs_of_nonneg (by positivity)], by
    have h : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    push_cast; rw [neg_div, div_self h]⟩

/-- Every element of `dyadicGrid n` lies in `[-1, 1]`. -/
theorem abs_le_one_of_mem_dyadicGrid {n : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid n) : |x| ≤ 1 := by
  obtain ⟨k, hk, rfl⟩ := hx; have hpos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact_mod_cast hk

/-- Distinct points of `dyadicGrid n` are separated by at least `(1 / 4) ^ (n + 1)`. -/
theorem inv_four_pow_le_dist_of_mem_dyadicGrid {n : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicGrid n) (hy : y ∈ dyadicGrid n) (hxy : x ≠ y) :
    (1 / 4 : ℝ) ^ (n + 1) ≤ |x - y| := by
  obtain ⟨kx, _, rfl⟩ := hx; obtain ⟨ky, _, rfl⟩ := hy
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
  have hsub : (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 fun h ↦ hxy (by rw [h]))
  rw [one_div_pow, ← sub_div, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hsub hpos.le

/-- The ambient compact product space `K̃ = ∏_{n ∈ ℕ} D_n ⊆ ℕ → ℝ` with the pointwise topology. -/
@[expose] def tildeK : Set (ℕ → ℝ) := Set.univ.pi dyadicGrid

theorem tildeK_def : tildeK = Set.univ.pi dyadicGrid := rfl

@[simp, grind =] theorem mem_tildeK_iff {ξ : ℕ → ℝ} :
    ξ ∈ tildeK ↔ ∀ n : ℕ, ξ n ∈ dyadicGrid n := by simp [tildeK]

/-- `tildeK` is closed in `ℕ → ℝ`. -/
theorem isClosed_tildeK : IsClosed tildeK :=
  isClosed_set_pi fun n _ ↦ (finite_dyadicGrid n).isClosed

/-- `tildeK` is compact in the product topology on `ℕ → ℝ` by Tychonoff's theorem. -/
theorem isCompact_tildeK : IsCompact tildeK :=
  isCompact_univ_pi fun n ↦ (finite_dyadicGrid n).isCompact

/-- The representation space `K_ℱ = {ξ ∈ K̃ | supp(ξ) ∈ ℱ}` associated to a covering family `ℱ`
(automatic membership in `c_{00}` holds because every set in `ℱ` is finite). -/
@[expose] def reprSpace (ℱ : CoveringFamily) : Set (ℕ → ℝ) :=
  {ξ ∈ tildeK | Function.support ξ ∈ ℱ}

theorem reprSpace_def (ℱ : CoveringFamily) :
    reprSpace ℱ = {ξ ∈ tildeK | Function.support ξ ∈ ℱ} := rfl

@[simp, grind =] theorem mem_reprSpace_iff {ℱ : CoveringFamily} {ξ : ℕ → ℝ} :
    ξ ∈ reprSpace ℱ ↔ ξ ∈ tildeK ∧ Function.support ξ ∈ ℱ := Iff.rfl

/-- Every element of `reprSpace ℱ` has finite support. -/
theorem finite_support_of_mem_reprSpace {ℱ : CoveringFamily} {ξ : ℕ → ℝ}
    (hξ : ξ ∈ reprSpace ℱ) : (Function.support ξ).Finite :=
  ℱ.finite_of_mem hξ.2

/-- Every coordinate of `ξ ∈ reprSpace ℱ` has absolute value at most `1`. -/
theorem abs_apply_le_one_of_mem_reprSpace {ℱ : CoveringFamily} {ξ : ℕ → ℝ}
    (hξ : ξ ∈ reprSpace ℱ) (n : ℕ) : |ξ n| ≤ 1 :=
  abs_le_one_of_mem_dyadicGrid (mem_tildeK_iff.1 hξ.1 n)

/-- Every element of `reprSpace ℱ` belongs to `ℓ^∞(ℕ, ℝ)` with supremum norm at most `1`. -/
theorem memℓp_infty_of_mem_reprSpace {ℱ : CoveringFamily} {ξ : ℕ → ℝ} (hξ : ξ ∈ reprSpace ℱ) :
    Memℓp ξ ∞ ∧ ∃ h : Memℓp ξ ∞, ‖(⟨ξ, h⟩ : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1 := by
  have hmem : Memℓp ξ ∞ := memℓp_infty ⟨1, Set.forall_mem_range.2 fun n ↦
    (Real.norm_eq_abs (ξ n)).symm ▸ abs_apply_le_one_of_mem_reprSpace hξ n⟩
  exact ⟨hmem, hmem, lp.norm_le_of_forall_le zero_le_one fun n ↦
    (Real.norm_eq_abs (ξ n)).symm ▸ abs_apply_le_one_of_mem_reprSpace hξ n⟩

/-- The support of `charSeq F` equals `F`. -/
@[simp] theorem support_charSeq (F : Set ℕ) : Function.support (charSeq F) = F := by
  ext n; by_cases hn : n ∈ F <;> simp [hn]

/-- Every characteristic sequence `charSeq F` belongs to `tildeK`. -/
theorem charSeq_mem_tildeK (F : Set ℕ) : charSeq F ∈ tildeK :=
  mem_tildeK_iff.2 fun n ↦ by
    by_cases hn : n ∈ F
    · rw [charSeq_apply_mem hn]; exact one_mem_dyadicGrid n
    · rw [charSeq_apply_notMem hn]; exact zero_mem_dyadicGrid n

/-- For every `F ∈ ℱ`, its characteristic sequence `charSeq F` belongs to `reprSpace ℱ`. -/
theorem charSeq_mem_reprSpace {ℱ : CoveringFamily} {F : Set ℕ} (hF : F ∈ ℱ) :
    charSeq F ∈ reprSpace ℱ :=
  ⟨charSeq_mem_tildeK F, (support_charSeq F).symm ▸ hF⟩

/-- Every covering family has a nonempty representation space `reprSpace ℱ`. -/
instance instNonemptyReprSpace (ℱ : CoveringFamily) : Nonempty (reprSpace ℱ) :=
  let ⟨F, hF⟩ := ℱ.nonempty_coe; ⟨⟨charSeq F, charSeq_mem_reprSpace hF⟩⟩

/-- Two covering families consisting solely of nonempty finite sets can share the same hereditary
closure while having distinct representation spaces `reprSpace ℱ ≠ reprSpace 𝒢`. -/
theorem exists_coveringFamilies_hereditaryClosure_eq_reprSpace_ne :
    ∃ ℱ 𝒢 : CoveringFamily,
      (∀ F ∈ ℱ, F.Nonempty) ∧ (∀ F ∈ 𝒢, F.Nonempty) ∧
        hereditaryClosure ℱ = hereditaryClosure 𝒢 ∧ reprSpace ℱ ≠ reprSpace 𝒢 := by
  let ℱ : CoveringFamily :=
    { carrier := {F : Set ℕ | F = ({0, 1} : Set ℕ) ∨ ∃ n ≥ 2, F = ({n} : Set ℕ)}
      finite_mem' := by rintro _ (rfl | ⟨n, _, rfl⟩) <;> simp
      sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ by
        rcases k with _ | _ | k
        · exact ⟨{0, 1}, Or.inl rfl, Set.mem_insert 0 _⟩
        · exact ⟨{0, 1}, Or.inl rfl, Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩
        · exact ⟨{k + 2}, Or.inr ⟨k + 2, by omega, rfl⟩, Set.mem_singleton _⟩ }
  let 𝒢 : CoveringFamily :=
    { carrier := {F : Set ℕ | F = ({0, 1} : Set ℕ) ∨ ∃ n : ℕ, F = ({n} : Set ℕ)}
      finite_mem' := by rintro _ (rfl | ⟨n, rfl⟩) <;> simp
      sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ ⟨{k}, Or.inr ⟨k, rfl⟩, Set.mem_singleton k⟩ }
  refine ⟨ℱ, 𝒢, ?_, ?_, SetLike.ext fun G ↦ ?_, fun heq ↦ ?_⟩
  · rintro F (rfl | ⟨n, _, rfl⟩) <;> [exact ⟨0, Set.mem_insert 0 _⟩; exact ⟨n, Set.mem_singleton n⟩]
  · rintro F (rfl | ⟨n, rfl⟩) <;> [exact ⟨0, Set.mem_insert 0 _⟩; exact ⟨n, Set.mem_singleton n⟩]
  · simp only [mem_hereditaryClosure_iff]; constructor
    · rintro ⟨F, hF | ⟨n, _, rfl⟩, hGF⟩ <;>
        [exact ⟨F, Or.inl hF, hGF⟩; exact ⟨{n}, Or.inr ⟨n, rfl⟩, hGF⟩]
    · rintro ⟨F, hF | ⟨n, rfl⟩, hGF⟩
      · exact ⟨F, Or.inl hF, hGF⟩
      · rcases n with _ | _ | m
        · exact ⟨{0, 1}, Or.inl rfl, hGF.trans (Set.singleton_subset_iff.2 (Set.mem_insert 0 _))⟩
        · exact ⟨{0, 1}, Or.inl rfl,
            hGF.trans (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))⟩
        · exact ⟨{m + 2}, Or.inr ⟨m + 2, by omega, rfl⟩, hGF⟩
  · have h0ℱ : charSeq {0} ∈ reprSpace ℱ :=
      heq.symm ▸ charSeq_mem_reprSpace (show ({0} : Set ℕ) ∈ 𝒢 from Or.inr ⟨0, rfl⟩)
    rcases (mem_reprSpace_iff.1 h0ℱ).2 with hpair | ⟨n, hn2, hsing⟩
    · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) :=
        support_charSeq {0} ▸ hpair ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
      simp at h1
    · have h0 : (0 : ℕ) ∈ ({n} : Set ℕ) := by
        rw [← hsing, support_charSeq {0}]; exact Set.mem_singleton 0
      rw [Set.mem_singleton_iff] at h0; omega

/-- Unconditional forward direction: if `reprSpace ℱ` is compact, then `ℱ` is a compact covering
family (`charSeq '' ℱ = reprSpace ℱ ∩ ∏_n {0, 1}`). -/
theorem isCompactFamily_of_isCompact_reprSpace {ℱ : CoveringFamily}
    (hK : IsCompact (reprSpace ℱ)) : IsCompactFamily ℱ := by
  rw [isCompactFamily_iff_charSeq]
  let Z : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ)
  have heq : charSeq '' (ℱ : Set (Set ℕ)) = reprSpace ℱ ∩ Z := by
    ext ξ; refine ⟨?_, fun ⟨hξK, hξZ⟩ ↦ ⟨Function.support ξ, hξK.2, funext fun n ↦ ?_⟩⟩
    · rintro ⟨F, hF, rfl⟩; refine ⟨charSeq_mem_reprSpace hF, fun n _ ↦ ?_⟩
      by_cases hn : n ∈ F <;> simp [charSeq_apply_mem, charSeq_apply_notMem, hn]
    · rcases hξZ n trivial with h0 | h1
      · rw [charSeq_apply_notMem (by simp [h0]), h0]
      · rw [Set.mem_singleton_iff] at h1; rw [charSeq_apply_mem (by simp [h1]), h1]
  exact heq ▸ hK.inter_right
    (isClosed_set_pi fun _ _ ↦ (Set.finite_singleton (1 : ℝ) |>.insert 0).isClosed)

/-- For a hereditary covering family `ℱ`, the representation space `reprSpace ℱ` is compact in the
product topology if and only if `ℱ` is a compact covering family. -/
theorem isCompact_reprSpace_iff_isCompactFamily {ℱ : CoveringFamily} (hH : IsHereditary ℱ) :
    IsCompact (reprSpace ℱ) ↔ IsCompactFamily ℱ := by
  refine ⟨isCompactFamily_of_isCompact_reprSpace, fun hF ↦ ?_⟩
  have hH' := (isHereditary_def ℱ).1 hH
  have hsub : closure (reprSpace ℱ) ⊆ reprSpace ℱ := fun ξ hξcl ↦ by
    have hξtilde : ξ ∈ tildeK :=
      (isClosed_tildeK.closure_subset_iff.2 fun _ h ↦ (mem_reprSpace_iff.1 h).1) hξcl
    have hpref_mem (k : ℕ) : Function.support ξ ∩ Set.Iic k ∈ ℱ := by
      let δ : ℝ := (1 / 4 : ℝ) ^ (k + 2)
      obtain ⟨η, hηU, hηK⟩ := mem_closure_iff.1 hξcl
        ((Finset.range (k + 1) : Set ℕ).pi fun j ↦ Metric.ball (ξ j) δ)
        (isOpen_set_pi (Finset.range (k + 1)).finite_toSet fun _ _ ↦ Metric.isOpen_ball)
        (fun j _ ↦ Metric.mem_ball_self (by positivity))
      have hηK' := mem_reprSpace_iff.1 hηK
      have hsupp : Function.support ξ ∩ Set.Iic k = Function.support η ∩ Set.Iic k := by
        ext j; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Iic]
        have hc (hjk : j ≤ k) : |η j - ξ j| < δ := by
          simpa only [Metric.mem_ball, Real.dist_eq] using
            hηU j (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hjk)))
        have hp (hjk : j ≤ k) : δ < (1 / 4 : ℝ) ^ (j + 1) :=
          pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
        refine ⟨fun ⟨hξj, hjk⟩ ↦ ⟨?_, hjk⟩, fun ⟨hηj, hjk⟩ ↦ ⟨?_, hjk⟩⟩ <;> intro hz
        · have hsep := inv_four_pow_le_dist_of_mem_dyadicGrid
            (mem_tildeK_iff.1 hξtilde j) (mem_tildeK_iff.1 hηK'.1 j) (hz ▸ hξj)
          rw [abs_sub_comm] at hsep; linarith [hc hjk, hp hjk]
        · have hsep := inv_four_pow_le_dist_of_mem_dyadicGrid
            (mem_tildeK_iff.1 hηK'.1 j) (mem_tildeK_iff.1 hξtilde j) (hz ▸ hηj)
          linarith [hc hjk, hp hjk]
      exact hsupp ▸ hH' hηK'.2 Set.inter_subset_left
    have htend : Tendsto (fun k : ℕ ↦ charSeq (Function.support ξ ∩ Set.Iic k)) atTop
        (𝓝 (charSeq (Function.support ξ))) :=
      tendsto_pi_nhds.2 fun j ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop j] with k hjk
        by_cases hj : j ∈ Function.support ξ
        · rw [charSeq_apply_mem hj, charSeq_apply_mem (Set.mem_inter hj hjk)]
        · rw [charSeq_apply_notMem hj,
            charSeq_apply_notMem fun h ↦ hj (Set.mem_of_mem_inter_left h)]
    have hcl : charSeq (Function.support ξ) ∈ closure (charSeq '' (ℱ : Set (Set ℕ))) :=
      mem_closure_of_tendsto htend <| Eventually.of_forall fun k ↦
        ⟨Function.support ξ ∩ Set.Iic k, hpref_mem k, rfl⟩
    rw [(isCompactFamily_iff_charSeq ℱ).1 hF |>.isClosed.closure_eq] at hcl
    obtain ⟨F, hF_mem, hFeq⟩ := hcl
    exact mem_reprSpace_iff.2 ⟨hξtilde, (charSeq_injective hFeq.symm) ▸ hF_mem⟩
  exact isCompact_tildeK.of_isClosed_subset
    (Set.Subset.antisymm subset_closure hsub ▸ isClosed_closure) fun _ h ↦ (mem_reprSpace_iff.1 h).1

end RepresentationSpace


end Papers.arxiv_2610_09810
