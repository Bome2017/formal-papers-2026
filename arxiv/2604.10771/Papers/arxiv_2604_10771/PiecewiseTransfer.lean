module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Grzegorz Lewicki,
   "Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal
   projections", arXiv:2604.10771, https://arxiv.org/abs/2604.10771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania and Grzegorz Lewicki,
"Finite-codimensional subspaces of Daugavet spaces: projection constants and minimal projections",
arXiv:2604.10771 (v1), https://arxiv.org/abs/2604.10771. Original paper copyright (c) 2026
Tomasz Kania and Grzegorz Lewicki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2604_10771/README.md.
-/

public import Papers.arxiv_2604_10771.PiecewiseCopy

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Transfer Principle in $L^1([0, 1])$ and $M([0, 1])$

Formalizes Theorem 4.4 (`\label{thm:piecewise-main}`, lines 607–736 of
`main.tex`) of Kania and Lewicki (`arXiv:2604.10771`), transferring
projection constants, uniqueness of minimal projections in $L^1([0, 1])$, and non-existence of
weak*-continuous minimal projections in $M([0, 1]) = C([0, 1], \mathbb{K})^*$ from
duplication-stable subspaces $V \subseteq \ell_1^N(\mathbb{K})$ to their piecewise-constant copies
$\mathscr{V}$, together with the combined Corollary 3.5 + Theorem 4.4 transfer to pre-annihilators
in $C([0, 1], \mathbb{K})$.

## Main declarations

- `Papers.arxiv_2604_10771.relativeProjectionConstant_piecewiseCopyLp`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_piecewiseCopyMeas`,
  `Papers.arxiv_2604_10771.relativeProjectionConstant_piecewiseCopyDual`,
  `Papers.arxiv_2604_10771.existsUnique_isMinimalProjection_piecewiseCopyLp`,
  `Papers.arxiv_2604_10771.not_exists_isWeakStarMinimalProjection_piecewiseCopyDual`: Theorem 4.4.
- `Papers.arxiv_2604_10771.relativeProjectionConstant_preAnnihilator_piecewiseCopyDual`,
  `Papers.arxiv_2604_10771.not_exists_isMinimalProjection_preAnnihilator_piecewiseCopyDual`:
  combined transfer to finite-codimensional annihilators in $C([0, 1], \\mathbb{K})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_10771

open Filter Function MeasureTheory Module NormedSpace PaperLib Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Theorem 4.4: Transfer of projection constants, uniqueness in `L^1`, and weak* failure -/

section MainTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma relativeProjectionConstant_eq_of_isometry_retract
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 E) (W : Submodule 𝕜 X) (e : V ≃ₗᵢ[𝕜] W) (J : E →ₗᵢ[𝕜] X)
    (hJe : ∀ v : V, J v = e v)
    (Φ : (E →L[𝕜] V) → (X →L[𝕜] W))
    (hΦ_norm : ∀ P : E →L[𝕜] V, ‖Φ P‖ = ‖P‖)
    (hΦ_retract : ∀ P : E →L[𝕜] V, (∀ v : V, P v = v) → ∀ w : W, Φ P w = w) :
    W.relativeProjectionConstant = V.relativeProjectionConstant := by
  refine le_antisymm ?_ ?_
  · rw [V.le_relativeProjectionConstant_iff]
    intro P_V hP_V
    refine (W.relativeProjectionConstant_le_of_retraction (Φ P_V) (hΦ_retract P_V hP_V)).trans_eq ?_
    rw [← ofReal_norm, ← ofReal_norm, hΦ_norm]
  · rw [W.le_relativeProjectionConstant_iff]
    intro Q hQ
    let P_V : E →L[𝕜] V :=
      e.symm.toLinearIsometry.toContinuousLinearMap.comp (Q.comp J.toContinuousLinearMap)
    have hP_V : ∀ v : V, P_V v = v := fun v ↦ by
      change e.symm (Q (J v)) = v
      rw [hJe, hQ (e v), LinearIsometryEquiv.symm_apply_apply]
    refine (V.relativeProjectionConstant_le_of_retraction P_V hP_V).trans ?_
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (P_V.opNorm_le_bound (norm_nonneg Q) fun x ↦ ?_)
    calc ‖P_V x‖ = ‖e.symm (Q (J x))‖ := rfl
      _ = ‖Q (J x)‖ := e.symm.norm_map _
      _ ≤ ‖Q‖ * ‖J x‖ := Q.le_opNorm _
      _ = ‖Q‖ * ‖x‖ := by rw [J.norm_map]

/-- **Theorem 4.4(i), `L^1` projection constant:**
`λ(\mathscr{V}, L^1([0, 1])) = λ(V, \ell_1^N)`. -/
theorem relativeProjectionConstant_piecewiseCopyLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    (piecewiseCopyLp hN V).relativeProjectionConstant = V.relativeProjectionConstant :=
  relativeProjectionConstant_eq_of_isometry_retract V (piecewiseCopyLp hN V)
    (piecewiseCopyLpEquiv hN V) (piecewiseEmbedLp 𝕜 N hN)
    (fun v ↦ (coe_piecewiseCopyLpEquiv_apply hN V v).symm)
    (piecewiseCopyProjLp hN V) (norm_piecewiseCopyProjLp hN V)
    (fun _ hP ↦ piecewiseCopyProjLp_apply_self hN V hP)

/-- **Theorem 4.4(i), `M([0, 1])` projection constant:**
`λ(\mathscr{V}, M([0, 1])) = λ(V, \ell_1^N)`. -/
theorem relativeProjectionConstant_piecewiseCopyMeas {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    (piecewiseCopyMeas hN V).relativeProjectionConstant = V.relativeProjectionConstant :=
  relativeProjectionConstant_eq_of_isometry_retract V (piecewiseCopyMeas hN V)
    (piecewiseCopyMeasEquiv hN V)
    ((MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)).comp
      (piecewiseEmbedLp 𝕜 N hN))
    (fun v ↦ (coe_piecewiseCopyMeasEquiv_apply hN V v).symm)
    (piecewiseCopyProjMeas hN V) (norm_piecewiseCopyProjMeas hN V)
    (fun _ hP ↦ piecewiseCopyProjMeas_apply_self hN V hP)

/-- **Theorem 4.4(i), `C([0, 1])^*` projection constant:**
`λ(\mathscr{V}, C([0, 1])^*) = λ(V, \ell_1^N)`. -/
theorem relativeProjectionConstant_piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    (piecewiseCopyDual hN V).relativeProjectionConstant = V.relativeProjectionConstant := by
  rw [piecewiseCopyDual_def,
    Submodule.relativeProjectionConstant_map_linearIsometryEquiv (piecewiseCopyMeas hN V)
      (MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜),
    relativeProjectionConstant_piecewiseCopyMeas]

/-- If `P_V` is a minimal projection onto `V`, then `piecewiseCopyProjLp hN V P_V` is a minimal
projection onto `piecewiseCopyLp hN V`. -/
theorem isMinimalProjection_piecewiseCopyProjLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜)))
    {P_V : PiLp 1 (fun _ : Fin N ↦ 𝕜) →L[𝕜] V} (hP_V : isMinimalProjection V P_V) :
    isMinimalProjection (piecewiseCopyLp hN V) (piecewiseCopyProjLp hN V P_V) := by
  rw [isMinimalProjection_iff]
  refine ⟨piecewiseCopyProjLp_apply_self hN V (isMinimalProjection_apply_eq hP_V), ?_⟩
  rw [relativeProjectionConstant_piecewiseCopyLp, ← isMinimalProjection_enorm_eq hP_V,
    ← ofReal_norm, ← ofReal_norm, norm_piecewiseCopyProjLp]

/-- **Theorem 4.4(ii), unique minimal projection in `L^1([0, 1])`:**
if `V ⊆ \ell_1^N(\mathbb{K})` is duplication-stable, then `\mathscr{V}` admits a unique minimal
projection from `L^1([0, 1])` onto `\mathscr{V}`. -/
theorem existsUnique_isMinimalProjection_piecewiseCopyLp {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (hV : isDuplicationStable V) :
    ∃! P : Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜] piecewiseCopyLp hN V,
      isMinimalProjection (piecewiseCopyLp hN V) P := by
  obtain ⟨P_V, hP_V, _⟩ := isDuplicationStable_existsUnique_isMinimalProjection hV
  let P₀ := piecewiseCopyProjLp hN V P_V
  refine ⟨P₀, isMinimalProjection_piecewiseCopyProjLp hN V hP_V, fun P hP ↦ ?_⟩
  have hagree_dense : Set.EqOn P P₀
      (⋃ (m : ℕ) (hm : 0 < m),
        (piecewiseSubspaceLp 𝕜 (N * m) (mul_pos hN hm) :
          Set (Lp 𝕜 1 (volume : Measure unitInterval)))) := by
    intro f hf
    rw [Set.mem_iUnion] at hf
    obtain ⟨m, hf⟩ := hf
    rw [Set.mem_iUnion] at hf
    obtain ⟨hm, hf⟩ := hf
    obtain ⟨z, rfl⟩ := (mem_piecewiseSubspaceLp_iff 𝕜 (N * m) (mul_pos hN hm) f).mp hf
    let hM : 0 < N * m := mul_pos hN hm
    let eM : duplicatedSubspace V m hm ≃ₗᵢ[𝕜] piecewiseCopyLp hN V :=
      (piecewiseCopyLpEquiv hM (duplicatedSubspace V m hm)).trans
        (LinearIsometryEquiv.ofEq _ _ (piecewiseCopyLp_duplicatedSubspace 𝕜 hN hm V))
    let Qm : PiLp 1 (fun _ : Fin (N * m) ↦ 𝕜) →L[𝕜] duplicatedSubspace V m hm :=
      eM.symm.toLinearIsometry.toContinuousLinearMap.comp
        (P.comp (piecewiseEmbedLp 𝕜 (N * m) hM).toContinuousLinearMap)
    have heM_coe : ∀ w : duplicatedSubspace V m hm,
        (eM w : Lp 𝕜 1 (volume : Measure unitInterval)) =
          piecewiseEmbedLp 𝕜 (N * m) hM w := fun w ↦
      coe_piecewiseCopyLpEquiv_apply hM (duplicatedSubspace V m hm) w
    have hQm_retract : ∀ w : duplicatedSubspace V m hm, Qm w = w := fun w ↦ by
      change eM.symm (P (piecewiseEmbedLp 𝕜 (N * m) hM w)) = w
      rw [← heM_coe w, isMinimalProjection_apply_eq hP (eM w), LinearIsometryEquiv.symm_apply_apply]
    have hQm_min : isMinimalProjection (duplicatedSubspace V m hm) Qm := by
      rw [isMinimalProjection_iff_forall_norm_le]
      refine ⟨hQm_retract, fun R hR ↦ ?_⟩
      have hR_le := (duplicatedSubspace V m hm).relativeProjectionConstant_le_of_retraction R hR
      rw [relativeProjectionConstant_duplicatedSubspace,
        ← relativeProjectionConstant_piecewiseCopyLp hN V,
        ← isMinimalProjection_enorm_eq hP, ← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (norm_nonneg R)] at hR_le
      refine le_trans ?_ hR_le
      refine Qm.opNorm_le_bound (norm_nonneg P) fun u ↦ ?_
      calc ‖Qm u‖ = ‖eM.symm (P (piecewiseEmbedLp 𝕜 (N * m) hM u))‖ := rfl
        _ = ‖P (piecewiseEmbedLp 𝕜 (N * m) hM u)‖ := eM.symm.norm_map _
        _ ≤ ‖P‖ * ‖piecewiseEmbedLp 𝕜 (N * m) hM u‖ := P.le_opNorm _
        _ = ‖P‖ * ‖u‖ := by rw [LinearIsometry.norm_map]
    have hQm_eq : Qm = duplicatedProjection V m hm P_V :=
      isDuplicationStable_eq_duplicatedProjection hV hP_V hm hQm_min
    have hPz : (P (piecewiseEmbedLp 𝕜 (N * m) hM z) : Lp 𝕜 1 volume) =
        piecewiseEmbedLp 𝕜 (N * m) hM (duplicatedProjection V m hm P_V z) := by
      have h2 := congrArg Subtype.val (eM.apply_symm_apply (P (piecewiseEmbedLp 𝕜 (N * m) hM z)))
      have h3 : (eM (Qm z) : Lp 𝕜 1 volume) =
          piecewiseEmbedLp 𝕜 (N * m) hM (duplicatedProjection V m hm P_V z) := by
        rw [hQm_eq]; exact heM_coe _
      exact h2.symm.trans h3
    apply Subtype.ext
    dsimp only [P₀]
    rw [hPz, ← coe_piecewiseCopyProjLp_piecewiseEmbedLp 𝕜 hN hm V P_V z]
  exact ContinuousLinearMap.ext fun f ↦
    (isClosed_eq P.continuous P₀.continuous).closure_subset_iff.mpr hagree_dense
      (dense_iUnion_piecewiseSubspaceLp 𝕜 hN f)

private lemma exists_disjoint_subintervals_Ico {N : ℕ} (hN : 0 < N) (j : Fin N)
    {s₀ t₀ : unitInterval} (hs₀ : s₀ ∈ partitionInterval N j) (ht₀ : t₀ ∈ partitionInterval N j)
    (hst : s₀ ≠ t₀) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ (p₁ q₁ p₂ q₂ : ℝ),
      0 ≤ p₁ ∧ p₁ < q₁ ∧ q₁ ≤ 1 ∧ 0 ≤ p₂ ∧ p₂ < q₂ ∧ q₂ ≤ 1 ∧ q₁ - p₁ = q₂ - p₂ ∧
      Subtype.val ⁻¹' Set.Icc p₁ q₁ ⊆ partitionInterval N j ∧
      Subtype.val ⁻¹' Set.Icc p₂ q₂ ⊆ partitionInterval N j ∧
      Disjoint (Subtype.val ⁻¹' Set.Icc p₁ q₁ : Set unitInterval)
        (Subtype.val ⁻¹' Set.Icc p₂ q₂) ∧
      (∀ u : unitInterval, u ∈ Subtype.val ⁻¹' Set.Icc p₁ q₁ → dist u s₀ < δ₁) ∧
      (∀ v : unitInterval, v ∈ Subtype.val ⁻¹' Set.Icc p₂ q₂ → dist v t₀ < δ₂) := by
  let a : ℝ := (j.1 : ℝ) / N
  let b : ℝ := ((j.1 : ℝ) + 1) / N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN_pos.le
  have hb1 : b ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : j.1 + 1 ≤ N)) hN_pos.le
  have hba_pos : 0 < b - a := by have : b - a = 1 / (N : ℝ) := by dsimp [a, b]; ring
                                 rw [this]; positivity
  have hst_pos : 0 < |(s₀ : ℝ) - (t₀ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hst))
  let η : ℝ := min (min (δ₁ / 3) (δ₂ / 3)) (min (|(s₀ : ℝ) - (t₀ : ℝ)| / 5) ((b - a) / 3))
  have hη_pos : 0 < η := by positivity
  have hη1 : 2 * η < δ₁ := by
    have : η ≤ δ₁ / 3 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hη2 : 2 * η < δ₂ := by
    have : η ≤ δ₂ / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hηst : 4 * η < |(s₀ : ℝ) - (t₀ : ℝ)| := by
    have : η ≤ |(s₀ : ℝ) - (t₀ : ℝ)| / 5 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hηba : 2 * η < b - a := by
    have : η ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have hplace : ∀ {x : unitInterval}, x ∈ partitionInterval N j →
      ∃ p q : ℝ, 0 ≤ p ∧ p < q ∧ q ≤ 1 ∧ q - p = η ∧
        Subtype.val ⁻¹' Set.Icc p q ⊆ partitionInterval N j ∧
        ∀ u : unitInterval, u ∈ Subtype.val ⁻¹' Set.Icc p q → |(u : ℝ) - (x : ℝ)| ≤ 2 * η := by
    intro x hx
    have hax : a ≤ (x : ℝ) := partitionInterval_lower_le hx
    have hxb : (x : ℝ) ≤ b := partitionInterval_upper_le hN hx
    by_cases hxr : (x : ℝ) + η < b
    · exact ⟨(x : ℝ), (x : ℝ) + η, x.2.1, by linarith, by linarith, by ring,
        (Set.preimage_mono (Set.Icc_subset_Ico hax hxr)).trans (Ico_subset_partitionInterval hN j),
        fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    · have h1 : a ≤ b - 2 * η := by linarith
      have h2 : b - η < b := by linarith
      exact ⟨b - 2 * η, b - η, by linarith, by linarith, by linarith, by ring,
        (Set.preimage_mono (Set.Icc_subset_Ico h1 h2)).trans (Ico_subset_partitionInterval hN j),
        fun u hu ↦ abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  obtain ⟨p₁, q₁, hp1_0, hpq₁, hq1_1, hlen₁, hsub₁, hnear₁⟩ := hplace hs₀
  obtain ⟨p₂, q₂, hp2_0, hpq₂, hq2_1, hlen₂, hsub₂, hnear₂⟩ := hplace ht₀
  refine ⟨p₁, q₁, p₂, q₂, hp1_0, hpq₁, hq1_1, hp2_0, hpq₂, hq2_1, hlen₁.trans hlen₂.symm,
    hsub₁, hsub₂, Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_,
    fun u hu ↦ (Subtype.dist_eq u s₀ ▸ Real.dist_eq _ _ ▸ (hnear₁ u hu).trans_lt hη1),
    fun v hv ↦ (Subtype.dist_eq v t₀ ▸ Real.dist_eq _ _ ▸ (hnear₂ v hv).trans_lt hη2)⟩
  have h1 := hnear₁ u hu₁; have h2 := hnear₂ u hu₂
  have htri : |(s₀ : ℝ) - (t₀ : ℝ)| ≤ |(u : ℝ) - (s₀ : ℝ)| + |(u : ℝ) - (t₀ : ℝ)| := by
    rw [abs_sub_comm (s₀ : ℝ) (t₀ : ℝ), abs_sub_comm (u : ℝ) (t₀ : ℝ), add_comm]
    exact abs_sub_le (t₀ : ℝ) (u : ℝ) (s₀ : ℝ)
  linarith [h1, h2, htri, hηst]

private lemma continuousMap_const_of_const_on_partitionInterval {N : ℕ} (hN : 0 < N)
    (g : C(unitInterval, 𝕜))
    (hconst : ∀ (j : Fin N), ∀ s ∈ partitionInterval N j, ∀ t ∈ partitionInterval N j, g s = g t) :
    ∀ s t : unitInterval, g s = g t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hzero : ∀ (m : ℕ) (hm : m < N), ∀ t ∈ partitionInterval N ⟨m, hm⟩, g t = g 0 := by
    intro m; induction m with
    | zero =>
      intro hm t ht
      exact hconst ⟨0, hm⟩ t ht 0
        (Ico_subset_partitionInterval hN ⟨0, hm⟩ ⟨by simp, by simp [hN_pos]⟩)
    | succ m ih =>
      intro hm1 t ht; have hm : m < N := by omega
      let xmid : unitInterval := ⟨((m + 1 : ℕ) : ℝ) / N, ⟨by positivity,
        div_le_one_of_le₀ (by exact_mod_cast (by omega : m + 1 ≤ N)) hN_pos.le⟩⟩
      have hxmid_mem : xmid ∈ partitionInterval N ⟨m + 1, hm1⟩ := by
        rw [partitionInterval_def]; split_ifs with hlt
        · exact ⟨le_rfl,
            div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self (m + 1)) hN_pos⟩
        · exact ⟨le_rfl, xmid.2.2⟩
      let seq : ℕ → unitInterval := fun r ↦
        ⟨max 0 (((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N)), ⟨le_max_left _ _, by
          refine max_le zero_le_one ?_
          have hle1 : ((m + 1 : ℕ) : ℝ) / N ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : m + 1 ≤ N)) hN_pos.le
          have hpos2 : 0 ≤ 1 / (((r + 2 : ℕ) : ℝ) * N) := by positivity
          linarith⟩⟩
      have hseq_tendsto : Tendsto seq atTop (𝓝 xmid) := by
        rw [tendsto_subtype_rng]
        have h0a : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun r : ℕ ↦ ((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N))
            atTop (𝓝 (xmid : ℝ)) := by
          have hrew : (fun r : ℕ ↦ ((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N)) =
              fun r : ℕ ↦ (xmid : ℝ) - (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) * (1 / (N : ℝ)) := by
            ext r; dsimp [xmid]; push_cast; field_simp [hN_pos.ne']; ring
          rw [hrew]; simpa using tendsto_const_nhds.sub (h0a.mul tendsto_const_nhds)
        have hmax : (fun r : ℕ ↦ (seq r : ℝ)) =
            fun r : ℕ ↦ max 0 (((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N)) := rfl
        rw [hmax]
        simpa [max_eq_right xmid.2.1] using (tendsto_const_nhds (x := (0 : ℝ))).max h1
      have hseq_mem : ∀ r : ℕ, seq r ∈ partitionInterval N ⟨m, hm⟩ := by
        intro r
        have hstep_gt : (1 : ℝ) / (((r + 2 : ℕ) : ℝ) * N) < 1 / (N : ℝ) := by
          refine one_div_lt_one_div_of_lt hN_pos ?_
          have hr2 : (1 : ℝ) < ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 2)
          nlinarith
        have hlow : (m : ℝ) / N < ((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N) := by
          have hdiff : ((m + 1 : ℕ) : ℝ) / N - (m : ℝ) / N = 1 / (N : ℝ) := by push_cast; ring
          linarith
        have hval : (seq r : ℝ) = ((m + 1 : ℕ) : ℝ) / N - 1 / (((r + 2 : ℕ) : ℝ) * N) :=
          max_eq_right ((div_nonneg (Nat.cast_nonneg m) hN_pos.le).trans hlow.le)
        refine Ico_subset_partitionInterval hN ⟨m, hm⟩ ⟨hval ▸ hlow.le, ?_⟩
        rw [hval]; have hpos : 0 < 1 / (((r + 2 : ℕ) : ℝ) * N) := by positivity
        change ((m + 1 : ℕ) : ℝ) / (N : ℝ) - 1 / (((r + 2 : ℕ) : ℝ) * N) <
          (((m : ℕ) : ℝ) + 1) / (N : ℝ)
        push_cast at hpos ⊢; linarith
      have hgxmid : g xmid = g 0 := by
        have h1 : Tendsto (fun r : ℕ ↦ g (seq r)) atTop (𝓝 (g xmid)) :=
          (g.continuous.tendsto xmid).comp hseq_tendsto
        rw [show (fun r : ℕ ↦ g (seq r)) = fun _ : ℕ ↦ g 0 from
          funext fun r ↦ ih hm (seq r) (hseq_mem r)] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      exact (hconst ⟨m + 1, hm1⟩ t ht xmid hxmid_mem).trans hgxmid
  intro s t
  obtain ⟨js, hjs⟩ := exists_mem_partitionInterval hN s
  obtain ⟨jt, hjt⟩ := exists_mem_partitionInterval hN t
  exact (hzero js.1 js.2 s hjs).trans (hzero jt.1 jt.2 t hjt).symm

private lemma setIntegral_indicatorConstLp_one_inter {S J : Set unitInterval}
    (hJ : MeasurableSet J) :
    ∫ t in S,
      ((indicatorConstLp 1 hJ (measure_ne_top volume _) (1 : 𝕜) :
        Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) t ∂volume =
      ((volume.real (S ∩ J) : ℝ) : 𝕜) := by
  rw [integral_congr_ae (ae_restrict_of_ae indicatorConstLp_coeFn),
    integral_indicator hJ, Measure.restrict_restrict hJ, setIntegral_const,
    RCLike.real_smul_eq_coe_mul, mul_one, Set.inter_comm J S]

private lemma integral_mul_indicatorConstLp_one (f : C(unitInterval, 𝕜))
    {J : Set unitInterval} (hJ : MeasurableSet J) :
    ∫ u : unitInterval, f u *
      ((indicatorConstLp 1 hJ (measure_ne_top volume _) (1 : 𝕜) :
        Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) u ∂volume =
      ∫ u in J, f u ∂volume := by
  have hae : (fun u : unitInterval ↦ f u *
      ((indicatorConstLp 1 hJ (measure_ne_top volume _) (1 : 𝕜) :
        Lp 𝕜 1 (volume : Measure unitInterval)) : unitInterval → 𝕜) u) =ᵐ[volume]
      J.indicator (fun u ↦ f u) := by
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hJ)
      (hμs := measure_ne_top volume _) (c := (1 : 𝕜))] with u hu
    rw [hu]; by_cases huJ : u ∈ J <;> simp [huJ]
  rw [integral_congr_ae hae, integral_indicator hJ]

private lemma setIntegral_lt_mul_of_lt {φ : unitInterval → ℝ} (hφ : Continuous φ)
    {J : Set unitInterval} (hJ : MeasurableSet J) (hvol_pos : 0 < volume J)
    {m₀ : ℝ} (hlt : ∀ u ∈ J, φ u < m₀) :
    ∫ u in J, φ u ∂volume < m₀ * volume.real J := by
  have hφ_int : Integrable φ volume :=
    integrableOn_univ.mp (hφ.continuousOn.integrableOn_compact isCompact_univ)
  have hpos : 0 < ∫ u in J, (m₀ - φ u) ∂volume := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun u : unitInterval ↦ m₀ - φ u) ∩ J = J := by
        ext u; simp only [Function.mem_support, ne_eq, Set.mem_inter_iff, and_iff_right_iff_imp]
        intro huJ; have := hlt u huJ; linarith
      change 0 < (volume.restrict J) (Function.support fun u ↦ m₀ - φ u)
      rwa [Measure.restrict_apply' hJ, hsupp]
    · filter_upwards [ae_restrict_mem hJ] with u huJ
      simp only [Pi.zero_apply]; linarith [hlt u huJ]
    · exact (integrableOn_const (hs := measure_ne_top volume _)).sub hφ_int.integrableOn
  rw [integral_sub (integrableOn_const (hs := measure_ne_top volume _)) hφ_int.integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm] at hpos
  linarith

private lemma mul_lt_setIntegral_of_gt {φ : unitInterval → ℝ} (hφ : Continuous φ)
    {J : Set unitInterval} (hJ : MeasurableSet J) (hvol_pos : 0 < volume J)
    {m₀ : ℝ} (hgt : ∀ v ∈ J, m₀ < φ v) :
    m₀ * volume.real J < ∫ v in J, φ v ∂volume := by
  have h := setIntegral_lt_mul_of_lt hφ.neg hJ hvol_pos (m₀ := -m₀) fun v hv ↦ neg_lt_neg (hgt v hv)
  have hneg : ∫ u in J, (-φ) u ∂volume = - ∫ u in J, φ u ∂volume := by
    simp only [Pi.neg_apply, integral_neg]
  rw [hneg] at h; linarith

/-- **Theorem 4.4(iii), failure of weak*-continuous minimal projections in `M([0, 1])`:**
if `V ⊆ \ell_1^N(\mathbb{K})` is duplication-stable and `2 ≤ Module.finrank 𝕜 V`, then there is no
weak*-continuous minimal projection from `C([0, 1], \mathbb{K})^*` onto `\mathscr{V}`. -/
theorem not_exists_isWeakStarMinimalProjection_piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (hV : isDuplicationStable V)
    (hdim : 2 ≤ Module.finrank 𝕜 V) :
    ¬ ∃ Q : StrongDual 𝕜 C(unitInterval, 𝕜) →L[𝕜] piecewiseCopyDual hN V,
      isWeakStarMinimalProjection (piecewiseCopyDual hN V) Q := by
  rintro ⟨Q, hQ⟩
  set R := MeasureTheory.VectorMeasure.regularSubmodule.rieszIsometryEquiv unitInterval 𝕜
  let Q' : StrongDual 𝕜 C(unitInterval, 𝕜) →L[𝕜]
      (piecewiseCopyMeas hN V).map R.toLinearEquiv.toLinearMap := Q
  have hQ' : isWeakStarMinimalProjection
      ((piecewiseCopyMeas hN V).map R.toLinearEquiv.toLinearMap) Q' := hQ
  let PM : MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜 →L[𝕜]
      piecewiseCopyMeas hN V :=
    (conjProjection R (piecewiseCopyMeas hN V)).symm Q'
  have hPM_min : isMinimalProjection (piecewiseCopyMeas hN V) PM :=
    (isMinimalProjection_map_iff R (piecewiseCopyMeas hN V) Q').mp
      (isWeakStarMinimalProjection_iff.mp hQ').1
  have hPM_wstar : isWeakStarContinuous
      (R.toLinearIsometry.toContinuousLinearMap.comp
        (((piecewiseCopyMeas hN V).subtypeL.comp PM).comp
          R.symm.toLinearIsometry.toContinuousLinearMap)) := by
    have hcomp : R.toLinearIsometry.toContinuousLinearMap.comp
        (((piecewiseCopyMeas hN V).subtypeL.comp PM).comp
          R.symm.toLinearIsometry.toContinuousLinearMap) =
        ((piecewiseCopyMeas hN V).map R.toLinearEquiv.toLinearMap).subtypeL.comp Q' := by
      ext Λ f
      change R (((conjProjection R (piecewiseCopyMeas hN V)).symm Q') (R.symm Λ)) f =
        ((Q' Λ : (piecewiseCopyMeas hN V).map R.toLinearEquiv.toLinearMap) :
          StrongDual 𝕜 C(unitInterval, 𝕜)) f
      rw [coe_conjProjection_symm_apply]
      dsimp only [R]
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hcomp]; exact (isWeakStarMinimalProjection_iff.mp hQ').2
  have hfd_meas : FiniteDimensional 𝕜 (piecewiseCopyMeas hN V) :=
    Module.Finite.equiv (piecewiseCopyMeasEquiv hN V).toLinearEquiv
  let n : ℕ := Module.finrank 𝕜 (piecewiseCopyMeas hN V)
  have hn : 2 ≤ n := by simpa [n, finrank_piecewiseCopyMeas] using hdim
  let μ : Module.Basis (Fin n) 𝕜 (piecewiseCopyMeas hN V) :=
    Module.finBasis 𝕜 (piecewiseCopyMeas hN V)
  obtain ⟨g, hg_repr⟩ := (isWeakStarContinuous_regularSubmodule_iff_basis μ PM).mp hPM_wstar
  let ιL1 := MeasureTheory.Lp.toRegularSubmodule 𝕜 (volume : Measure unitInterval)
  let eLM : piecewiseCopyLp hN V ≃ₗᵢ[𝕜] piecewiseCopyMeas hN V := piecewiseCopyMeasFromLpEquiv hN V
  let PL1 : Lp 𝕜 1 (volume : Measure unitInterval) →L[𝕜] piecewiseCopyLp hN V :=
    eLM.symm.toLinearIsometry.toContinuousLinearMap.comp (PM.comp ιL1.toContinuousLinearMap)
  have hPL1_retract : ∀ y : piecewiseCopyLp hN V, PL1 y = y := fun y ↦ by
    change eLM.symm (PM (ιL1 y)) = y
    have hy : (ιL1 y : MeasureTheory.VectorMeasure.regularSubmodule unitInterval 𝕜) =
        (eLM y : piecewiseCopyMeas hN V) :=
      (coe_piecewiseCopyMeasFromLpEquiv_apply hN V y).symm
    rw [hy, isMinimalProjection_apply_eq hPM_min (eLM y), LinearIsometryEquiv.symm_apply_apply]
  have hPL1_min : isMinimalProjection (piecewiseCopyLp hN V) PL1 := by
    rw [isMinimalProjection_iff]
    refine ⟨hPL1_retract, le_antisymm ?_
      ((piecewiseCopyLp hN V).relativeProjectionConstant_le_of_retraction PL1 hPL1_retract)⟩
    have hnorm : ‖PL1‖ ≤ ‖PM‖ := PL1.opNorm_le_bound (norm_nonneg PM) fun f ↦ by
      calc ‖PL1 f‖ = ‖eLM.symm (PM (ιL1 f))‖ := rfl
        _ = ‖PM (ιL1 f)‖ := eLM.symm.norm_map _
        _ ≤ ‖PM‖ * ‖ιL1 f‖ := PM.le_opNorm _
        _ = ‖PM‖ * ‖f‖ := by rw [LinearIsometry.norm_map]
    calc ‖PL1‖ₑ ≤ ‖PM‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm
      _ = (piecewiseCopyMeas hN V).relativeProjectionConstant :=
          isMinimalProjection_enorm_eq hPM_min
      _ = (piecewiseCopyLp hN V).relativeProjectionConstant := by
          rw [relativeProjectionConstant_piecewiseCopyMeas,
            relativeProjectionConstant_piecewiseCopyLp]
  obtain ⟨P_V, hP_V, _⟩ := isDuplicationStable_existsUnique_isMinimalProjection hV
  obtain ⟨_, _, huniq_Lp⟩ := existsUnique_isMinimalProjection_piecewiseCopyLp hN V hV
  have hPL1_eq_P0 : PL1 = piecewiseCopyProjLp hN V P_V :=
    (huniq_Lp PL1 hPL1_min).trans
      (huniq_Lp (piecewiseCopyProjLp hN V P_V)
        (isMinimalProjection_piecewiseCopyProjLp hN V hP_V)).symm
  let y : Module.Basis (Fin n) 𝕜 (piecewiseCopyLp hN V) := μ.map eLM.symm.toLinearEquiv
  have hPL1_formula : ∀ f : Lp 𝕜 1 (volume : Measure unitInterval),
      PL1 f = ∑ k : Fin n,
        (∫ t : unitInterval, g k t * (f : unitInterval → 𝕜) t ∂volume) • y k := by
    intro f; change eLM.symm (PM (ιL1 f)) = _
    rw [hg_repr (ιL1 f), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]; congr 1; dsimp [ιL1]
    rw [MeasureTheory.Lp.coe_toRegularSubmodule_apply]
    exact MeasureTheory.Lp.integral_mul_withDensityᵥ_lp f (g k)
  have hg_const_cell : ∀ (k : Fin n) (j : Fin N),
      ∀ s₀ ∈ partitionInterval N j, ∀ t₀ ∈ partitionInterval N j, g k s₀ = g k t₀ := by
    intro k j s₀ hs₀ t₀ ht₀; by_contra hne
    have hst : s₀ ≠ t₀ := fun h ↦ hne (congrArg (g k) h)
    let z : 𝕜 := g k t₀ - g k s₀
    have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    let ω : 𝕜 := star z / (‖z‖ : 𝕜)
    have hωz : ω * z = (‖z‖ : 𝕜) := by
      dsimp [ω]; rw [div_mul_eq_mul_div, RCLike.conj_mul, sq,
        mul_div_cancel_right₀ _ (RCLike.ofReal_ne_zero.mpr hznorm_pos.ne')]
    let φ : unitInterval → ℝ := fun u ↦ RCLike.re (ω * g k u)
    have hφ_cont : Continuous φ :=
      RCLike.continuous_re.comp (continuous_const.mul (g k).continuous)
    have hφ_lt : φ s₀ < φ t₀ := by
      have h1 : φ t₀ - φ s₀ = RCLike.re (ω * z) := by dsimp [φ, z]; rw [← map_sub, ← mul_sub]
      rw [hωz, RCLike.ofReal_re] at h1; linarith
    let m₀ : ℝ := (φ s₀ + φ t₀) / 2
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := s₀))
      (m₀ - φ s₀) (by dsimp [m₀]; linarith)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t₀))
      (φ t₀ - m₀) (by dsimp [m₀]; linarith)
    obtain ⟨p₁, q₁, p₂, q₂, hp1_0, hpq₁, hq1_1, hp2_0, hpq₂, hq2_1, hlen_eq,
      hsub₁, hsub₂, _, hnear₁, hnear₂⟩ :=
      exists_disjoint_subintervals_Ico hN j hs₀ ht₀ hst hδ₁_pos hδ₂_pos
    let J : Set unitInterval := Subtype.val ⁻¹' Set.Icc p₁ q₁
    let J' : Set unitInterval := Subtype.val ⁻¹' Set.Icc p₂ q₂
    have hJ_meas : MeasurableSet J := measurableSet_Icc.preimage continuous_subtype_val.measurable
    have hJ'_meas : MeasurableSet J' := measurableSet_Icc.preimage continuous_subtype_val.measurable
    let χJ : Lp 𝕜 1 (volume : Measure unitInterval) :=
      indicatorConstLp 1 hJ_meas (measure_ne_top volume _) (1 : 𝕜)
    let χJ' : Lp 𝕜 1 (volume : Measure unitInterval) :=
      indicatorConstLp 1 hJ'_meas (measure_ne_top volume _) (1 : 𝕜)
    have havg_eq : avgCoordsLp 𝕜 N hN χJ = avgCoordsLp 𝕜 N hN χJ' := by
      ext i
      rw [avgCoordsLp_apply_ofLp, avgCoordsLp_apply_ofLp,
        setIntegral_indicatorConstLp_one_inter hJ_meas,
        setIntegral_indicatorConstLp_one_inter hJ'_meas]
      by_cases hij : i = j
      · subst hij
        rw [Set.inter_eq_right.mpr hsub₁, Set.inter_eq_right.mpr hsub₂,
          measureReal_def, volume_preimage_Icc hp1_0 hq1_1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hpq₁.le),
          measureReal_def, volume_preimage_Icc hp2_0 hq2_1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hpq₂.le), hlen_eq]
      · rw [((pairwise_disjoint_partitionInterval N hij).mono_right hsub₁).inter_eq,
          ((pairwise_disjoint_partitionInterval N hij).mono_right hsub₂).inter_eq]
    have hPL1_χ : PL1 χJ = PL1 χJ' := by
      rw [hPL1_eq_P0]; apply Subtype.ext
      rw [coe_piecewiseCopyProjLp_apply, coe_piecewiseCopyProjLp_apply]
      have havg_proj : avgProjLp 𝕜 N hN χJ = avgProjLp 𝕜 N hN χJ' := Subtype.ext <| by
        rw [coe_avgProjLp_eq_piecewiseEmbedLp, coe_avgProjLp_eq_piecewiseEmbedLp, havg_eq]
      rw [havg_proj]
    have hint_g : ∫ u in J, g k u ∂volume = ∫ v in J', g k v ∂volume := by
      have hcoord := congrArg (fun w : piecewiseCopyLp hN V ↦ y.coord k w) hPL1_χ
      rw [hPL1_formula χJ, hPL1_formula χJ', map_sum, map_sum] at hcoord
      simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hcoord
      rwa [integral_mul_indicatorConstLp_one (g k) hJ_meas,
        integral_mul_indicatorConstLp_one (g k) hJ'_meas] at hcoord
    let T_re : 𝕜 →L[ℝ] ℝ :=
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp (ContinuousLinearMap.mul ℝ 𝕜 ω)
    have hint_φ : ∫ u in J, φ u ∂volume = ∫ v in J', φ v ∂volume := by
      have h1 : ∫ u in J, φ u ∂volume = T_re (∫ u in J, g k u ∂volume) :=
        T_re.integral_comp_comm ((g k).integrable _).integrableOn
      have h2 : ∫ v in J', φ v ∂volume = T_re (∫ v in J', g k v ∂volume) :=
        T_re.integral_comp_comm ((g k).integrable _).integrableOn
      rw [h1, h2, hint_g]
    have hlt_left : ∫ u in J, φ u ∂volume < m₀ * (q₁ - p₁) := by
      have hvol₁ : (volume : Measure unitInterval).real J = q₁ - p₁ := by
        rw [measureReal_def, volume_preimage_Icc hp1_0 hq1_1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hpq₁.le)]
      rw [← hvol₁]
      exact setIntegral_lt_mul_of_lt hφ_cont hJ_meas
        (volume_preimage_Icc hp1_0 hq1_1 ▸ ENNReal.ofReal_pos.mpr (by linarith))
        fun u huJ ↦ by have habs := abs_lt.mp (hδ₁ (hnear₁ u huJ)); linarith [habs.2]
    have hlt_right : m₀ * (q₂ - p₂) < ∫ v in J', φ v ∂volume := by
      have hvol₂ : (volume : Measure unitInterval).real J' = q₂ - p₂ := by
        rw [measureReal_def, volume_preimage_Icc hp2_0 hq2_1,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hpq₂.le)]
      rw [← hvol₂]
      exact mul_lt_setIntegral_of_gt hφ_cont hJ'_meas
        (volume_preimage_Icc hp2_0 hq2_1 ▸ ENNReal.ofReal_pos.mpr (by linarith))
        fun v hvJ ↦ by have habs := abs_lt.mp (hδ₂ (hnear₂ v hvJ)); linarith [habs.1]
    rw [← hlen_eq] at hlt_right; linarith
  have hg_global_const : ∀ (k : Fin n) (t : unitInterval), g k t = g k 0 := fun k t ↦
    continuousMap_const_of_const_on_partitionInterval hN (g k) (hg_const_cell k) t 0
  let c : Fin n → 𝕜 := fun k ↦ g k 0
  let α : Fin n → 𝕜 := fun l ↦
    ∫ t : unitInterval, ((y l : piecewiseCopyLp hN V) : unitInterval → 𝕜) t ∂volume
  have hmat : ∀ k l : Fin n, (if k = l then (1 : 𝕜) else 0) = c k * α l := by
    intro k l
    have hret := congrArg (fun w : piecewiseCopyLp hN V ↦ y.coord k w) (hPL1_retract (y l))
    rw [hPL1_formula (y l : Lp 𝕜 1 volume), map_sum] at hret
    simp only [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hret
    have hint_const :
        (∫ t : unitInterval,
          g k t * ((y l : piecewiseCopyLp hN V) : unitInterval → 𝕜) t ∂volume) =
        c k * α l := by
      rw [show (fun t : unitInterval ↦
          g k t * ((y l : piecewiseCopyLp hN V) : unitInterval → 𝕜) t) =
          fun t : unitInterval ↦ c k * ((y l : piecewiseCopyLp hN V) : unitInterval → 𝕜) t from
        funext fun t ↦ by rw [hg_global_const k t], integral_const_mul]
    rw [hint_const] at hret
    exact (by simp [eq_comm] : (if k = l then (1 : 𝕜) else 0) = if l = k then (1 : 𝕜) else 0).trans
      hret.symm
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun heq ↦ by
    have := congrArg Fin.val heq; dsimp [i₀, i₁] at this; omega
  have h00 : c i₀ * α i₀ = 1 := by simpa using (hmat i₀ i₀).symm
  have h11 : c i₁ * α i₁ = 1 := by simpa using (hmat i₁ i₁).symm
  have h01 : c i₀ * α i₁ = 0 := by simpa [hi_ne] using (hmat i₀ i₁).symm
  exact mul_ne_zero (left_ne_zero_of_mul (h00 ▸ one_ne_zero))
    (right_ne_zero_of_mul (h11 ▸ one_ne_zero)) h01

/-- Combined Corollary 3.5 and Theorem 4.4(i) for `preAnnihilator (piecewiseCopyDual hN V)` inside
`C(unitInterval, 𝕜)`: `λ(⊥\mathscr{V}, C([0, 1])) = 1 + λ(V, \ell_1^N)`. -/
theorem relativeProjectionConstant_preAnnihilator_piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) :
    (preAnnihilator (piecewiseCopyDual hN V)).relativeProjectionConstant =
      1 + V.relativeProjectionConstant := by
  have hfd : FiniteDimensional 𝕜 (piecewiseCopyMeas hN V) :=
    Module.Finite.equiv (piecewiseCopyMeasEquiv hN V).toLinearEquiv
  rw [piecewiseCopyDual_def,
    relativeProjectionConstant_preAnnihilator_map_rieszIsometryEquiv_unitInterval
      (piecewiseCopyMeas hN V),
    relativeProjectionConstant_piecewiseCopyMeas]

/-- Combined Corollary 3.5 and Theorem 4.4(iii): for a duplication-stable subspace
`V ⊆ \ell_1^N(\mathbb{K})` of dimension `n ≥ 2`, `preAnnihilator (piecewiseCopyDual hN V)` admits
no minimal projection in `C(unitInterval, 𝕜)`. -/
theorem not_exists_isMinimalProjection_preAnnihilator_piecewiseCopyDual {N : ℕ} (hN : 0 < N)
    (V : Submodule 𝕜 (PiLp 1 (fun _ : Fin N ↦ 𝕜))) (hV : isDuplicationStable V)
    (hdim : 2 ≤ Module.finrank 𝕜 V) :
    ¬ ∃ P : C(unitInterval, 𝕜) →L[𝕜] preAnnihilator (piecewiseCopyDual hN V),
      isMinimalProjection (preAnnihilator (piecewiseCopyDual hN V)) P := by
  have hfd : FiniteDimensional 𝕜 (piecewiseCopyDual hN V) :=
    Module.Finite.equiv (piecewiseCopyDualEquiv hN V).toLinearEquiv
  exact not_exists_isMinimalProjection_preAnnihilator_continuousMap_unitInterval
    (piecewiseCopyDual hN V)
    (not_exists_isWeakStarMinimalProjection_piecewiseCopyDual hN V hV hdim)

end MainTheorem

end Papers.arxiv_2604_10771
