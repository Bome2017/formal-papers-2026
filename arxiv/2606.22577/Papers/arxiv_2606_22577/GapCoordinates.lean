module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22577.GapDecomposition

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Compactness.Compact

/-!
# Gap $c_0$ Coordinates, Dalet's Predual, and the Harmonic Example

This module completes Section 5 of Luigi D'Onofrio's article, establishing $c_0$-admissibility of
the gap molecules $(\mu_{I_j})_{j \in \mathbb{N}}$, the canonical isometric identification of the
gap $c_0$-subspace $E_{\mathrm{gap}}(K)$ with Dalet's predual $S(K)$ for infinite countable closed
subsets $K \subset [0, \infty)$ containing $0$, and the concrete harmonic accumulation-point
example $K = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$:

1. **$c_0$-admissibility of gap coordinates (`gapC0Subspace`, `gapC0Subspace_eq_coordC0Subspace`,
   `isMetricQuotientCoordFamily_gapMolecule`, `isC0Admissible_gapMolecule`, `gapDualIso`,
   `gapBidualIso`, `gapBidualIso_spec`)**: truncation in $\ell^\infty(\mathcal{G}(K))$ proves
   $c_0$-admissibility of $(\mu_{e(j)})_{j \in \mathbb{N}}$ and yields canonical linear isometric
   isomorphisms $\mathcal{F}(K) \simeq_{\mathrm{li}} E_{\mathrm{gap}}(K)^*$ and
   $E_{\mathrm{gap}}(K)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(K)$.
2. **Coincidence with Dalet's predual (`gapC0Subspace_eq_daletPredual`, `daletGapDualIso`,
   `daletGapBidualIso`, `gap_dalet_predual_duality`)**: $E_{\mathrm{gap}}(K) = S(K)$, giving
   canonical isometric identifications $S(K)^* \simeq_{\mathrm{li}} \mathcal{F}(K)$ and
   $S(K)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(K)$.
3. **Harmonic accumulation-point example (`harmonicCompactSet`, `harmonicGapEquiv`,
   `mem_daletPredual_harmonicCompactSet_iff`)**: for
   $K = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$, $f \in S(K)$ if and only if the adjacent gap
   slopes $(f(1/(n+1)) - f(1/(n+2))) / (1/(n+1) - 1/(n+2))$ tend to $0$.

## Main declarations

- `Papers.arxiv_2606_22577.gapC0Subspace`,
  `Papers.arxiv_2606_22577.gapC0Subspace_eq_coordC0Subspace`,
  `Papers.arxiv_2606_22577.isMetricQuotientCoordFamily_gapMolecule`,
  `Papers.arxiv_2606_22577.isC0Admissible_gapMolecule`,
  `Papers.arxiv_2606_22577.gapDualIso`,
  `Papers.arxiv_2606_22577.gapBidualIso`,
  `Papers.arxiv_2606_22577.gapBidualIso_spec`.
- `Papers.arxiv_2606_22577.gapC0Subspace_eq_daletPredual`,
  `Papers.arxiv_2606_22577.daletGapDualIso`,
  `Papers.arxiv_2606_22577.daletGapBidualIso`,
  `Papers.arxiv_2606_22577.gap_dalet_predual_duality`.
- `Papers.arxiv_2606_22577.harmonicCompactSet`,
  `Papers.arxiv_2606_22577.harmonicGapEquiv`,
  `Papers.arxiv_2606_22577.mem_daletPredual_harmonicCompactSet_iff`.

## Source correspondence

- `c0_gap_coordinate_article.tex`:
  - `\label{prop:gap-admissible}`: `gapC0Subspace`, `gapC0Subspace_eq_coordC0Subspace`,
    `isMetricQuotientCoordFamily_gapMolecule`, `isC0Admissible_gapMolecule`, `gapDualIso`,
    `gapBidualIso`, `gapBidualIso_spec`.
  - `\label{thm:gap-dalet}`: `gapC0Subspace_eq_daletPredual`, `daletGapDualIso`,
    `daletGapBidualIso`, `gap_dalet_predual_duality`.
  - Harmonic accumulation-point example following `\label{thm:gap-dalet}`: `harmonicCompactSet`,
    `harmonicGapEquiv`, `mem_daletPredual_harmonicCompactSet_iff`.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_22577

/-! ### 1. Gap $c_0$-subspace and $c_0$-admissibility (`prop:gap-admissible`) -/

section GapAdmissible

private theorem summable_norm_lpOne_idx {α : Type*} (c : lp (fun _ : α ↦ ℝ) 1) :
    Summable (fun i : α ↦ ‖c i‖) := by
  simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) c).summable

private theorem norm_lpOne_idx_eq_tsum {α : Type*} (c : lp (fun _ : α ↦ ℝ) 1) :
    ‖c‖ = ∑' i : α, ‖c i‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp

/-- The gap $c_0$-subspace
$E_{\mathrm{gap}}(K) = \{f \in \mathrm{Lip}_0(K) : (\Delta_I f)_{I \in \mathcal{G}(K)} \in c_0\}$
(`prop:gap-admissible`). -/
def gapC0Subspace (K : Set ℝ) (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) :
    Submodule ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ) where
  carrier := {f : LipZeroMap K ⟨0, hK_zero⟩ ℝ |
    Filter.Tendsto (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I f)
      Filter.cofinite (nhds 0)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 : (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I 0) = fun _ ↦ 0 := by
      ext I; exact gapSlope_zero hK_sub hK_closed hK_zero I
    rw [h0]
    exact tendsto_const_nhds
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq] at hf hg ⊢
    have h : (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I (f + g)) =
        fun I ↦ gapSlope hK_sub hK_closed hK_zero I f + gapSlope hK_sub hK_closed hK_zero I g := by
      ext I; exact gapSlope_add hK_sub hK_closed hK_zero I f g
    rw [h]
    simpa only [add_zero] using hf.add hg
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    have h : (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I (c • f)) =
        fun I ↦ c * gapSlope hK_sub hK_closed hK_zero I f := by
      ext I; exact gapSlope_smul hK_sub hK_closed hK_zero I c f
    rw [h]
    simpa only [mul_zero] using hf.const_mul c

/-- Definitional carrier of `gapC0Subspace`. -/
theorem gapC0Subspace_def (K : Set ℝ) (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) :
    (gapC0Subspace K hK_sub hK_closed hK_zero : Set (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) =
      {f : LipZeroMap K ⟨0, hK_zero⟩ ℝ |
        Filter.Tendsto (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I f)
          Filter.cofinite (nhds 0)} := by
  rfl

@[simp]
theorem mem_gapC0Subspace_iff {K : Set ℝ} {hK_sub : K ⊆ Set.Ici 0} {hK_closed : IsClosed K}
    {hK_zero : (0 : ℝ) ∈ K} {f : LipZeroMap K ⟨0, hK_zero⟩ ℝ} :
    f ∈ gapC0Subspace K hK_sub hK_closed hK_zero ↔
      Filter.Tendsto (fun I : gapComponents K ↦ gapSlope hK_sub hK_closed hK_zero I f)
        Filter.cofinite (nhds 0) := by
  rfl

/-- For every enumeration $e : \mathbb{N} \simeq \mathcal{G}(K)$, `gapC0Subspace` coincides with
the coordinate $c_0$-subspace `coordC0Subspace` along $(\mu_{e(j)})_{j \in \mathbb{N}}$. -/
theorem gapC0Subspace_eq_coordC0Subspace {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) (e : ℕ ≃ gapComponents K) :
    gapC0Subspace K hK_sub hK_closed hK_zero =
      coordC0Subspace K ⟨0, hK_zero⟩ (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)) := by
  ext f
  rw [mem_gapC0Subspace_iff, mem_coordC0Subspace_iff, ← Nat.cofinite_eq_atTop]
  simp only [coe_gapMolecule_apply]
  constructor
  · intro hf U hU
    rw [Filter.mem_map, Filter.mem_cofinite]
    have hfin : ((fun I ↦ gapSlope hK_sub hK_closed hK_zero I f) ⁻¹' U)ᶜ.Finite :=
      Filter.mem_cofinite.mp (hf hU)
    exact hfin.preimage e.injective.injOn
  · intro hf U hU
    rw [Filter.mem_map, Filter.mem_cofinite]
    have hfin : ((fun j ↦ gapSlope hK_sub hK_closed hK_zero (e j) f) ⁻¹' U)ᶜ.Finite :=
      Filter.mem_cofinite.mp (hf hU)
    refine (hfin.image e).subset fun I hI ↦ ?_
    exact ⟨e.symm I, fun hmem ↦ hI (by simpa [e.apply_symm_apply] using hmem), e.apply_symm_apply I⟩

private def lpOneEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℝ) 1 ≃ₗᵢ[ℝ] lp (fun _ : β ↦ ℝ) 1 where
  toFun c :=
    ⟨fun b ↦ c (e.symm b), memℓp_gen (by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact e.symm.summable_iff.mpr (summable_norm_lpOne_idx c))⟩
  invFun d :=
    ⟨fun a ↦ d (e a), memℓp_gen (by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact e.summable_iff.mpr (summable_norm_lpOne_idx d))⟩
  left_inv c := by ext a; simp
  right_inv d := by ext b; simp
  map_add' _ _ := by ext b; rfl
  map_smul' _ _ := by ext b; rfl
  norm_map' c := by
    rw [norm_lpOne_idx_eq_tsum, norm_lpOne_idx_eq_tsum]
    exact e.symm.tsum_eq fun a ↦ ‖c a‖

/-- For any enumeration $e : \mathbb{N} \simeq \mathcal{G}(K)$, the sequence of gap molecules
$(\mu_{e(j)})_{j \in \mathbb{N}}$ is a metric quotient coordinate family (`prop:gap-admissible`). -/
theorem isMetricQuotientCoordFamily_gapMolecule {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (e : ℕ ≃ gapComponents K) :
    IsMetricQuotientCoordFamily (⟨0, hK_zero⟩ : K)
      (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)) := by
  have hnorm : ∀ j : ℕ, ‖gapMolecule hK_sub hK_closed hK_zero (e j)‖ ≤ 1 := fun j ↦
    (norm_gapMolecule_eq_one hK_sub hK_closed hK_zero (e j)).le
  refine ⟨hnorm, ?_⟩
  let T := coordSumOperator (⟨0, hK_zero⟩ : K)
    (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)) hnorm
  let eTot : lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] LipschitzFree K ⟨0, hK_zero⟩ :=
    (lpOneEquivOfEquiv e).trans (gapSynthesisEquiv hK_sub hK_cnt hK_closed hK_zero)
  have hTeq : ∀ a : lp (fun _ : ℕ ↦ ℝ) 1, T a = eTot a := fun a ↦ by
    dsimp only [T, eTot]
    rw [coordSumOperator_apply, LinearIsometryEquiv.trans_apply, gapSynthesisEquiv_apply,
      gapSynthesisU_apply]
    calc (∑' j : ℕ, a j • gapMolecule hK_sub hK_closed hK_zero (e j))
        = ∑' j : ℕ, (lpOneEquivOfEquiv e a (e j)) •
            gapMolecule hK_sub hK_closed hK_zero (e j) := by
          refine tsum_congr fun j ↦ ?_
          change a j • gapMolecule hK_sub hK_closed hK_zero (e j) =
            (a (e.symm (e j))) • gapMolecule hK_sub hK_closed hK_zero (e j)
          rw [e.symm_apply_apply]
      _ = ∑' I : gapComponents K, (lpOneEquivOfEquiv e a I) •
            gapMolecule hK_sub hK_closed hK_zero I :=
          e.tsum_eq fun I ↦
            (lpOneEquivOfEquiv e a I) • gapMolecule hK_sub hK_closed hK_zero I
  rw [ContinuousLinearMap.isMetricQuotient_iff]
  refine ⟨norm_coordSumOperator_le_one _ _ hnorm, fun y {r} hr ↦ ?_⟩
  refine ⟨eTot.symm y, ?_, ?_⟩
  · rw [hTeq, eTot.apply_symm_apply]
  · rw [eTot.symm.norm_map]
    linarith

/-- **Gap coordinates are $c_0$-admissible** (`prop:gap-admissible`, part 1): for an infinite
countable closed subset $K \subset [0, \infty)$ containing $0$ and any enumeration
$e : \mathbb{N} \simeq \mathcal{G}(K)$, $(\mu_{e(j)})_{j \in \mathbb{N}}$ is $c_0$-admissible. -/
theorem isC0Admissible_gapMolecule {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (e : ℕ ≃ gapComponents K) :
    IsC0Admissible (⟨0, hK_zero⟩ : K)
      (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)) := by
  rw [isC0Admissible_def]
  intro f
  let Γ := gapCoordGamma hK_sub hK_inf hK_cnt hK_closed hK_zero
  let αTrunc : ℕ → lp (fun _ : gapComponents K ↦ ℝ) ⊤ := fun N ↦
    ⟨fun I ↦ if e.symm I ≤ N then gapSlope hK_sub hK_closed hK_zero I f else 0,
      memℓp_infty ⟨‖f‖, by
        rintro _ ⟨I, rfl⟩
        dsimp only
        split_ifs
        · rw [← gapCoordGamma_apply hK_sub hK_inf hK_cnt hK_closed hK_zero f I, ← Γ.norm_map f]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (Γ f) I
        · rw [norm_zero]; exact norm_nonneg f⟩⟩
  let fSeq : ℕ → LipZeroMap K ⟨0, hK_zero⟩ ℝ := fun N ↦ Γ.symm (αTrunc N)
  have hfSeq_slope : ∀ (N : ℕ) (I : gapComponents K),
      gapSlope hK_sub hK_closed hK_zero I (fSeq N) = αTrunc N I := fun N I ↦ by
    rw [← gapCoordGamma_apply hK_sub hK_inf hK_cnt hK_closed hK_zero (fSeq N) I]
    change (Γ (Γ.symm (αTrunc N))) I = αTrunc N I
    rw [Γ.apply_symm_apply]
  have hfSeq_mem : ∀ N : ℕ,
      fSeq N ∈ coordC0Subspace K ⟨0, hK_zero⟩
        (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)) := fun N ↦ by
    rw [mem_coordC0Subspace_iff]
    refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun j hj ↦ ?_
    rw [coe_gapMolecule_apply, hfSeq_slope N (e j)]
    change (if e.symm (e j) ≤ N then _ else 0) = 0
    have hnot : ¬ j ≤ N := by omega
    simp only [e.symm_apply_apply, hnot, ↓reduceIte]
  have hfSeq_norm : ∀ N : ℕ, ‖fSeq N‖ ≤ ‖f‖ := fun N ↦ by
    dsimp only [fSeq]
    rw [Γ.symm.norm_map]
    refine lp.norm_le_of_forall_le (norm_nonneg f) fun I ↦ ?_
    change ‖if e.symm I ≤ N then gapSlope hK_sub hK_closed hK_zero I f else 0‖ ≤ ‖f‖
    split_ifs
    · rw [← gapCoordGamma_apply hK_sub hK_inf hK_cnt hK_closed hK_zero f I, ← Γ.norm_map f]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (Γ f) I
    · rw [norm_zero]; exact norm_nonneg f
  refine ⟨fun N ↦ ⟨fSeq N, hfSeq_mem N⟩, hfSeq_norm, fun j ↦ ?_⟩
  refine tendsto_atTop_of_eventually_const (i₀ := j) fun N hNj ↦ ?_
  rw [coe_gapMolecule_apply, coe_gapMolecule_apply, hfSeq_slope N (e j)]
  change (if e.symm (e j) ≤ N then _ else 0) = _
  simp only [e.symm_apply_apply, hNj, ↓reduceIte]

private def submoduleEqLinearIso {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} (hS : S₁ = S₂) : S₁ ≃ₗᵢ[ℝ] S₂ where
  toFun x := ⟨x.1, hS ▸ x.2⟩
  invFun y := ⟨y.1, hS.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private def strongDualLinearIso {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (e : G₁ ≃ₗᵢ[ℝ] G₂) :
    StrongDual ℝ G₂ ≃ₗᵢ[ℝ] StrongDual ℝ G₁ where
  toFun ψ := ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  invFun φ := φ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  left_inv ψ := by ext x; simp
  right_inv φ := by ext y; simp
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ψ := by
    refine le_antisymm ?_ (ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun y ↦ ?_)
    · have he : ‖e.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul]; exact (e.norm_map x).le
      exact (ψ.opNorm_comp_le _).trans (by simpa using mul_le_of_le_one_right (norm_nonneg ψ) he)
    · have hy : ψ y = (ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y) := by
        simp
      rw [hy]
      calc ‖(ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap) (e.symm y)‖
          ≤ ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖e.symm y‖ :=
            (ψ.comp _).le_opNorm _
        _ = ‖ψ.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖y‖ := by
            rw [e.symm.norm_map]

@[simp]
private theorem coe_submoduleEqLinearIso_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ : Submodule ℝ E} (hS : S₁ = S₂) (x : S₁) :
    (submoduleEqLinearIso hS x : E) = (x : E) :=
  rfl

@[simp]
private theorem strongDualLinearIso_apply {G₁ G₂ : Type*} [NormedAddCommGroup G₁]
    [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (e : G₁ ≃ₗᵢ[ℝ] G₂) (ψ : StrongDual ℝ G₂) (x : G₁) :
    strongDualLinearIso e ψ x = ψ (e x) :=
  rfl

/-- Canonical linear isometric isomorphism
$\mathcal{F}(K) \simeq_{\mathrm{li}}[\mathbb{R}] E_{\mathrm{gap}}(K)^*$ (`prop:gap-admissible`). -/
def gapDualIso {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    LipschitzFree K ⟨0, hK_zero⟩ ≃ₗᵢ[ℝ]
      StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero) :=
  let e : ℕ ≃ gapComponents K :=
    Classical.choice (nonempty_equiv_gapComponents hK_sub hK_inf hK_cnt hK_closed hK_zero)
  (coordC0DualIso
    (isMetricQuotientCoordFamily_gapMolecule hK_sub hK_cnt hK_closed hK_zero e)
    (isC0Admissible_gapMolecule hK_sub hK_inf hK_cnt hK_closed hK_zero e)).trans
      (strongDualLinearIso
        (G₁ := gapC0Subspace K hK_sub hK_closed hK_zero)
        (G₂ := coordC0Subspace K ⟨0, hK_zero⟩
          (fun j ↦ gapMolecule hK_sub hK_closed hK_zero (e j)))
        (submoduleEqLinearIso (gapC0Subspace_eq_coordC0Subspace hK_sub hK_closed hK_zero e)))

@[simp]
theorem gapDualIso_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (η : LipschitzFree K ⟨0, hK_zero⟩)
    (g : gapC0Subspace K hK_sub hK_closed hK_zero) :
    gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero η g =
      ((η : LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ))
        (g : LipZeroMap K ⟨0, hK_zero⟩ ℝ) := by
  rw [gapDualIso, LinearIsometryEquiv.trans_apply, strongDualLinearIso_apply,
    coordC0DualIso_apply, coe_submoduleEqLinearIso_apply]

/-- Canonical linear isometric isomorphism
$E_{\mathrm{gap}}(K)^{**} \simeq_{\mathrm{li}}[\mathbb{R}] \mathrm{Lip}_0(K)$
(`prop:gap-admissible`). -/
def gapBidualIso {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    StrongDual ℝ (StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero)) ≃ₗᵢ[ℝ]
      LipZeroMap K ⟨0, hK_zero⟩ ℝ :=
  (strongDualLinearIso
    (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
    (G₂ := StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero))
    (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero)).trans
      (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩)

/-- Canonical pairing and inclusion compatibility for `gapBidualIso` (`prop:gap-admissible`). -/
theorem gapBidualIso_spec {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    (∀ (Φ : StrongDual ℝ (StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero)))
       (η : LipschitzFree K ⟨0, hK_zero⟩),
      ((η : LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ))
        (gapBidualIso hK_sub hK_inf hK_cnt hK_closed hK_zero Φ) =
          Φ (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero η)) ∧
    (∀ g : gapC0Subspace K hK_sub hK_closed hK_zero,
      gapBidualIso hK_sub hK_inf hK_cnt hK_closed hK_zero
        (NormedSpace.inclusionInDoubleDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero) g) =
        (g : LipZeroMap K ⟨0, hK_zero⟩ ℝ)) := by
  refine ⟨fun Φ η ↦ ?_, fun g ↦ ?_⟩
  · rw [← LipschitzFree.dualEquiv_symm_eq_eval]
    change (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm
      ((LipschitzFree.dualEquiv K ⟨0, hK_zero⟩)
        (strongDualLinearIso
          (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
          (G₂ := StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero))
          (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero) Φ)) η = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · ext x
    change LipschitzFree.dualEquiv K ⟨0, hK_zero⟩
      (strongDualLinearIso
        (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
        (G₂ := StrongDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero))
        (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero)
        (NormedSpace.inclusionInDoubleDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero) g)) x =
      g.1 x
    rw [LipschitzFree.dualEquiv_apply]
    change (NormedSpace.inclusionInDoubleDual ℝ (gapC0Subspace K hK_sub hK_closed hK_zero) g)
      (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero
        (LipschitzFree.dirac ⟨0, hK_zero⟩ x)) = g.1 x
    rw [NormedSpace.dual_def, gapDualIso_apply, LipschitzFree.coe_dirac_apply]

end GapAdmissible

/-! ### 2. Coincidence with Dalet's predual (`thm:gap-dalet`) and harmonic example -/

section GapDalet

private theorem sub_apply_eq_tsum_gapSlope_mul_gapLength {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) {x y : K} (hxy : x.1 ≤ y.1) :
    f y - f x =
      ∑' I : gapComponents K,
        (by classical exact if I.1 ⊆ Set.Ioo x.1 y.1 then gapLength I else 0) *
          gapSlope hK_sub hK_closed hK_zero I f := by
  have hexp := congrArg
    (fun μ : LipschitzFree K ⟨0, hK_zero⟩ ↦
      ((μ : LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f)
    (gapSynthesisU_gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy)
  rw [coe_gapSynthesisU_apply] at hexp
  have hrhs :
      (((LipschitzFree.dirac ⟨0, hK_zero⟩ y - LipschitzFree.dirac ⟨0, hK_zero⟩ x :
          LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f) =
        f y - f x := by
    rw [Submodule.coe_sub, sub_apply, LipschitzFree.coe_dirac_apply,
      LipschitzFree.coe_dirac_apply]
  rw [hrhs] at hexp
  simp_rw [gapIntervalCoeff_apply] at hexp
  exact hexp.symm

private theorem abs_sub_apply_le_tsum {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) {x y : K} (hxy : x.1 ≤ y.1) :
    |f y - f x| ≤
      ∑' I : gapComponents K,
        (by
          classical
          exact (if I.1 ⊆ Set.Ioo x.1 y.1 then
            gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0)) := by
  classical
  let c := gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy
  have hterm_le : ∀ I : gapComponents K,
      ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖ ≤ ‖c I‖ * ‖f‖ := fun I ↦ by
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (c I), ← coe_gapMolecule_apply]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
            StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f|
        ≤ ‖gapMolecule hK_sub hK_closed hK_zero I‖ * ‖f‖ := by
          simpa [Real.norm_eq_abs] using
            ((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
              StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)).le_opNorm f
      _ = ‖f‖ := by rw [norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, one_mul]
  have hsum_norm : Summable (fun I : gapComponents K ↦
      ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_norm_lpOne_idx c).mul_right ‖f‖)
  rw [sub_apply_eq_tsum_gapSlope_mul_gapLength hK_sub hK_cnt hK_closed hK_zero f hxy]
  have hlhs_c : (∑' I : gapComponents K,
      (if I.1 ⊆ Set.Ioo x.1 y.1 then gapLength I else 0) *
        gapSlope hK_sub hK_closed hK_zero I f) =
      ∑' I : gapComponents K, c I * gapSlope hK_sub hK_closed hK_zero I f := by
    refine tsum_congr fun I ↦ ?_
    dsimp only [c]
    rw [gapIntervalCoeff_apply]
  rw [hlhs_c]
  calc |∑' I : gapComponents K, c I * gapSlope hK_sub hK_closed hK_zero I f|
      ≤ ∑' I : gapComponents K, ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' I : gapComponents K,
          (if I.1 ⊆ Set.Ioo x.1 y.1 then
            gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) := by
        refine tsum_congr fun I ↦ ?_
        rw [gapIntervalCoeff_apply]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (gapLength_pos hK_sub hK_closed hK_zero I)]
        · simp

/-- **Identification of the gap $c_0$-space with Dalet's predual** (`thm:gap-dalet`, part 1): for
an infinite countable closed subset $K \subset [0, \infty)$ containing $0$,
$E_{\mathrm{gap}}(K) = S(K)$. -/
theorem gapC0Subspace_eq_daletPredual {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    gapC0Subspace K hK_sub hK_closed hK_zero = daletPredual K ⟨0, hK_zero⟩ := by
  classical
  ext f
  rw [mem_gapC0Subspace_iff, mem_daletPredual_iff_forall]
  constructor
  · intro hgap
    rw [Metric.tendsto_nhds] at hgap
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · have hfin_bad : {I : gapComponents K |
          ε / 2 ≤ |gapSlope hK_sub hK_closed hK_zero I f|}.Finite := by
        refine (Filter.mem_cofinite.mp (hgap (ε / 2) (half_pos hε))).subset fun I hI ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hI ⊢
        exact hI
      let F : Finset (gapComponents K) := hfin_bad.toFinset
      let δ : ℝ := if hF : F.Nonempty then F.inf' hF gapLength else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with hF
        · exact (Finset.lt_inf'_iff hF).mpr fun I _ ↦ gapLength_pos hK_sub hK_closed hK_zero I
        · exact zero_lt_one
      refine ⟨δ, hδ_pos, fun x y hpos hlt ↦ ?_⟩
      have hsymm : ∀ u v : K, u.1 < v.1 → v.1 - u.1 < δ →
          |f v - f u| / (v.1 - u.1) < ε := by
        intro u v huv huv_lt
        have hnoF : ∀ I : gapComponents K, I.1 ⊆ Set.Ioo u.1 v.1 → I ∉ F := by
          intro I hI_sub hIF
          have hFne : F.Nonempty := ⟨I, hIF⟩
          have hδ_le : δ ≤ gapLength I := by
            dsimp only [δ]
            simp only [hFne, ↓reduceDIte]
            exact Finset.inf'_le gapLength hIF
          obtain ⟨-, -, _, hI_eq⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I
          have hlen_le : gapLength I ≤ v.1 - u.1 := by
            have hvol := measure_mono (μ := (volume : Measure ℝ)) hI_sub
            rw [hI_eq, Real.volume_Ioo, Real.volume_Ioo] at hvol
            rw [gapLength_def]
            exact (ENNReal.ofReal_le_ofReal_iff (sub_pos.mpr huv).le).mp hvol
          linarith
        have hterm_le : ∀ I : gapComponents K,
            (if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) ≤
            (ε / 2) * (if I.1 ⊆ Set.Ioo u.1 v.1 then gapLength I else 0) := fun I ↦ by
          split_ifs with hI_sub
          · have hnot_bad : |gapSlope hK_sub hK_closed hK_zero I f| < ε / 2 := by
              by_contra hge
              exact hnoF I hI_sub
                ((Set.Finite.mem_toFinset hfin_bad).mpr (not_lt.mp hge))
            nlinarith [gapLength_pos hK_sub hK_closed hK_zero I]
          · simp
        have hsum_len := hasSum_gapLength_subset_Ioo hK_sub hK_cnt hK_closed hK_zero u.2 v.2 huv.le
        have hsum_rhs : HasSum (fun I : gapComponents K ↦
            (ε / 2) * (if I.1 ⊆ Set.Ioo u.1 v.1 then gapLength I else 0))
            ((ε / 2) * (v.1 - u.1)) := hsum_len.mul_left (ε / 2)
        have hsum_lhs : Summable (fun I : gapComponents K ↦
            if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) :=
          Summable.of_nonneg_of_le
            (fun I ↦ by
              split_ifs
              · exact mul_nonneg (gapLength_pos hK_sub hK_closed hK_zero I).le (abs_nonneg _)
              · exact le_rfl)
            hterm_le hsum_rhs.summable
        have hdiff_le : |f v - f u| ≤ (ε / 2) * (v.1 - u.1) :=
          (abs_sub_apply_le_tsum hK_sub hK_cnt hK_closed hK_zero f huv.le).trans
            ((hsum_lhs.tsum_le_tsum hterm_le hsum_rhs.summable).trans hsum_rhs.tsum_eq.le)
        rw [div_lt_iff₀ (sub_pos.mpr huv)]
        nlinarith [sub_pos.mpr huv]
      rw [Subtype.dist_eq, Real.dist_eq] at hpos hlt ⊢
      rcases lt_trichotomy x.1 y.1 with hxy | hxy | hyx
      · rw [abs_sub_comm x.1 y.1, abs_of_pos (sub_pos.mpr hxy)] at hlt ⊢
        rw [abs_sub_comm (f x) (f y)]
        exact hsymm x y hxy hlt
      · exfalso; rw [hxy, sub_self, abs_zero] at hpos; exact lt_irrefl 0 hpos
      · rw [abs_of_pos (sub_pos.mpr hyx)] at hlt ⊢
        exact hsymm y x hyx hlt
    · have hfin_bad : {I : gapComponents K |
          ε / 2 ≤ |gapSlope hK_sub hK_closed hK_zero I f|}.Finite := by
        refine (Filter.mem_cofinite.mp (hgap (ε / 2) (half_pos hε))).subset fun I hI ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hI ⊢
        exact hI
      let F : Finset (gapComponents K) := hfin_bad.toFinset
      let A : ℝ := 1 + ∑ I ∈ F, gapRight I
      let C : ℝ := ∑ I ∈ F, gapLength I * |gapSlope hK_sub hK_closed hK_zero I f|
      have hC_nonneg : 0 ≤ C :=
        Finset.sum_nonneg fun I _ ↦
          mul_nonneg (gapLength_pos hK_sub hK_closed hK_zero I).le (abs_nonneg _)
      let r : ℝ := A + 2 * (C + 1) / ε
      have hr_gt_A : A < r := by
        have hpos_term : 0 < 2 * (C + 1) / ε := by positivity
        dsimp only [r]
        linarith
      have hr_pos : 0 < r := by
        have hnonneg : 0 ≤ ∑ I ∈ F, gapRight I :=
          Finset.sum_nonneg fun I _ ↦ hK_sub (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.1
        have hA1 : 1 ≤ A := by dsimp only [A]; linarith
        linarith
      refine ⟨r, hr_pos, fun x y hne hout ↦ ?_⟩
      have hsymm : ∀ u v : K, u.1 < v.1 → r < v.1 → |f v - f u| / (v.1 - u.1) < ε := by
        intro u v huv hrv
        have hterm_le : ∀ I : gapComponents K,
            (if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) ≤
            (ε / 2) * (if I.1 ⊆ Set.Ioo u.1 v.1 then gapLength I else 0) +
              (if I ∈ F ∧ I.1 ⊆ Set.Ioo u.1 v.1 then
                gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) := fun I ↦ by
          by_cases hI_sub : I.1 ⊆ Set.Ioo u.1 v.1
          · by_cases hIF : I ∈ F
            · simp only [hI_sub, hIF, and_self, ↓reduceIte]
              nlinarith [gapLength_pos hK_sub hK_closed hK_zero I]
            · simp only [hI_sub, hIF, false_and, ↓reduceIte, add_zero]
              have hlt_half : |gapSlope hK_sub hK_closed hK_zero I f| < ε / 2 := by
                by_contra hge
                exact hIF ((Set.Finite.mem_toFinset hfin_bad).mpr (not_lt.mp hge))
              nlinarith [gapLength_pos hK_sub hK_closed hK_zero I]
          · simp [hI_sub]
        have hsum_len := hasSum_gapLength_subset_Ioo hK_sub hK_cnt hK_closed hK_zero u.2 v.2 huv.le
        have hsum1 : HasSum (fun I : gapComponents K ↦
            (ε / 2) * (if I.1 ⊆ Set.Ioo u.1 v.1 then gapLength I else 0))
            ((ε / 2) * (v.1 - u.1)) := hsum_len.mul_left (ε / 2)
        have hsum2 : HasSum (fun I : gapComponents K ↦
            if I ∈ F ∧ I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0)
            (∑ I ∈ F, if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) := by
          have hfin_sum : HasSum (fun I : gapComponents K ↦
              if I ∈ F ∧ I.1 ⊆ Set.Ioo u.1 v.1 then
                gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0)
              (∑ I ∈ F, if I ∈ F ∧ I.1 ⊆ Set.Ioo u.1 v.1 then
                gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) :=
            hasSum_sum_of_ne_finset_zero fun I hIF ↦ by simp [hIF]
          have hsum_eq : (∑ I ∈ F, if I ∈ F ∧ I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) =
              ∑ I ∈ F, if I.1 ⊆ Set.Ioo u.1 v.1 then
                gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0 :=
            Finset.sum_congr rfl fun I hIF ↦ by simp [hIF]
          rwa [hsum_eq] at hfin_sum
        have hsum_rhs := hsum1.add hsum2
        have hsum_lhs : Summable (fun I : gapComponents K ↦
            if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) :=
          Summable.of_nonneg_of_le
            (fun I ↦ by
              split_ifs
              · exact mul_nonneg (gapLength_pos hK_sub hK_closed hK_zero I).le (abs_nonneg _)
              · exact le_rfl)
            hterm_le hsum_rhs.summable
        have hdiff_bound : |f v - f u| ≤ (ε / 2) * (v.1 - u.1) +
            ∑ I ∈ F, if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0 :=
          (abs_sub_apply_le_tsum hK_sub hK_cnt hK_closed hK_zero f huv.le).trans
            ((hsum_lhs.tsum_le_tsum hterm_le hsum_rhs.summable).trans hsum_rhs.tsum_eq.le)
        by_cases huA : A ≤ u.1
        · have hF_zero : (∑ I ∈ F, if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) = 0 := by
            refine Finset.sum_eq_zero fun I hIF ↦ ?_
            have hnot_sub : ¬ I.1 ⊆ Set.Ioo u.1 v.1 := fun hI_sub ↦ by
              obtain ⟨-, -, hI_lt, hI_eq⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I
              let mid : ℝ := (gapLeft I + gapRight I) / 2
              have hmid_I : mid ∈ I.1 := by
                rw [hI_eq]
                dsimp only [mid]
                exact ⟨by linarith, by linarith⟩
              have hmid_gt : u.1 < mid := (hI_sub hmid_I).1
              have hmid_lt : mid < gapRight I := by dsimp only [mid]; linarith
              have hb_le : gapRight I ≤ ∑ J ∈ F, gapRight J :=
                Finset.single_le_sum (f := gapRight)
                  (fun J _ ↦ hK_sub (gapComponent_eq_Ioo hK_sub hK_closed hK_zero J).2.1) hIF
              dsimp only [A] at huA
              linarith
            simp only [hnot_sub, ↓reduceIte]
          rw [hF_zero, add_zero] at hdiff_bound
          rw [div_lt_iff₀ (sub_pos.mpr huv)]
          nlinarith [sub_pos.mpr huv]
        · have huA_lt : u.1 < A := not_le.mp huA
          have hF_le_C : (∑ I ∈ F, if I.1 ⊆ Set.Ioo u.1 v.1 then
              gapLength I * |gapSlope hK_sub hK_closed hK_zero I f| else 0) ≤ C := by
            refine Finset.sum_le_sum fun I _ ↦ ?_
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (gapLength_pos hK_sub hK_closed hK_zero I).le (abs_nonneg _)
          have hvu_gt : r - A < v.1 - u.1 := by linarith
          have hrA_eq : r - A = 2 * (C + 1) / ε := by dsimp only [r]; ring
          have hC_lt : C < (ε / 2) * (v.1 - u.1) := by
            have h1 : 2 * (C + 1) / ε < v.1 - u.1 := hrA_eq ▸ hvu_gt
            have h2 : 2 * (C + 1) < (v.1 - u.1) * ε := (div_lt_iff₀ hε).mp h1
            nlinarith
          rw [div_lt_iff₀ (sub_pos.mpr huv)]
          linarith
      have hout_val : r < x.1 ∨ r < y.1 := by
        refine hout.imp (fun hx ↦ not_le.mp fun hle ↦ hx ?_)
          (fun hy ↦ not_le.mp fun hle ↦ hy ?_)
        · rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (hK_sub x.2)]
          exact hle
        · rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero,
            abs_of_nonneg (hK_sub y.2)]
          exact hle
      rw [Subtype.dist_eq, Real.dist_eq]
      rcases lt_trichotomy x.1 y.1 with hxy | hxy | hyx
      · have hry : r < y.1 := by rcases hout_val with hrx | hry <;> linarith
        rw [abs_sub_comm x.1 y.1, abs_of_pos (sub_pos.mpr hxy), abs_sub_comm (f x) (f y)]
        exact hsymm x y hxy hry
      · exact False.elim (hne (Subtype.ext hxy))
      · have hrx : r < x.1 := by rcases hout_val with hrx | hry <;> linarith
        rw [abs_of_pos (sub_pos.mpr hyx)]
        exact hsymm y x hyx hrx
  · rintro ⟨hlittle, htail⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlittle ε hε
    obtain ⟨r, hr_pos, hr⟩ := htail ε hε
    let Sbad : Set (gapComponents K) :=
      {I : gapComponents K | ε ≤ |gapSlope hK_sub hK_closed hK_zero I f|}
    have hSbad_fin : Sbad.Finite := by
      by_contra hSbad_inf
      rw [Set.not_finite] at hSbad_inf
      let N : ℕ := ⌈r / δ⌉₊ + 1
      obtain ⟨F, hF_sub, hF_card⟩ := hSbad_inf.exists_subset_card_eq N
      have hF_props : ∀ I ∈ F, I.1 ⊆ Set.Ioo 0 r ∧ δ ≤ gapLength I := by
        intro I hIF
        have hI_bad : ε ≤ |gapSlope hK_sub hK_closed hK_zero I f| := hF_sub hIF
        obtain ⟨haK, hbK, hab, hI_eq⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I
        let aPt : K := gapLeftPt hK_sub hK_closed hK_zero I
        let bPt : K := gapRightPt hK_sub hK_closed hK_zero I
        have hab_ne : bPt ≠ aPt := fun h ↦ by
          have heq : gapRight I = gapLeft I := by
            simpa only [bPt, aPt, coe_gapRightPt, coe_gapLeftPt] using congrArg Subtype.val h
          linarith
        have hdist_ba : dist bPt aPt = gapLength I := by
          dsimp only [bPt, aPt]
          rw [Subtype.dist_eq, coe_gapRightPt, coe_gapLeftPt, Real.dist_eq,
            abs_of_pos (sub_pos.mpr hab), gapLength_def]
        have hquot_eq : |f bPt - f aPt| / dist bPt aPt =
            |gapSlope hK_sub hK_closed hK_zero I f| := by
          rw [hdist_ba, gapSlope_def, abs_div,
            abs_of_pos (gapLength_pos hK_sub hK_closed hK_zero I)]
        have hb_le_r : gapRight I ≤ r := by
          by_contra hbr
          have hnot_ball : bPt ∉ Metric.closedBall (⟨0, hK_zero⟩ : K) r := by
            dsimp only [bPt]
            rw [Metric.mem_closedBall, Subtype.dist_eq, coe_gapRightPt, Real.dist_eq, sub_zero,
              abs_of_nonneg (hK_sub hbK)]
            exact hbr
          have hlt := hr bPt aPt hab_ne (Or.inl hnot_ball)
          rw [hquot_eq] at hlt
          linarith
        have hδ_le : δ ≤ gapLength I := by
          by_contra hlen_lt
          have hlt := hδ bPt aPt
            (by rw [hdist_ba]; exact gapLength_pos hK_sub hK_closed hK_zero I)
            (by rw [hdist_ba]; exact not_le.mp hlen_lt)
          rw [hquot_eq] at hlt
          linarith
        refine ⟨?_, hδ_le⟩
        rw [hI_eq]
        exact fun z hz ↦ ⟨lt_of_le_of_lt (hK_sub haK) hz.1, hz.2.trans_le hb_le_r⟩
      have hvol_eq := volume_real_biUnion_gapComponents hK_sub hK_closed hK_zero F
        fun I hIF ↦ (hF_props I hIF).1
      have hsum_le_r : ∑ I ∈ F, gapLength I ≤ r := by
        rw [← hvol_eq]
        have hsub_0r : (⋃ I ∈ F, I.1) ⊆ Set.Ioo 0 r :=
          Set.iUnion₂_subset fun I hIF ↦ (hF_props I hIF).1
        calc volume.real (⋃ I ∈ F, I.1)
            ≤ volume.real (Set.Ioo 0 r) :=
              measureReal_mono hsub_0r (by simp [Real.volume_Ioo])
          _ = r := by rw [Real.volume_real_Ioo_of_le hr_pos.le, sub_zero]
      have hcard_mul_le : (F.card : ℝ) * δ ≤ ∑ I ∈ F, gapLength I := by
        calc (F.card : ℝ) * δ
            = ∑ _I ∈ F, δ := by simp
          _ ≤ ∑ I ∈ F, gapLength I := Finset.sum_le_sum fun I hIF ↦ (hF_props I hIF).2
      have hN_gt : r < (N : ℝ) * δ := by
        have hceil : r / δ ≤ (⌈r / δ⌉₊ : ℝ) := Nat.le_ceil _
        have hmul : r ≤ (⌈r / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hceil
        dsimp only [N]
        push_cast
        linarith
      rw [hF_card] at hcard_mul_le
      linarith
    refine Filter.mem_cofinite.mpr (hSbad_fin.subset fun I hI ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hI
    exact hI

/-- Canonical linear isometric isomorphism
$\mathcal{F}(K) \simeq_{\mathrm{li}}[\mathbb{R}] S(K)^*$ for an infinite countable closed subset
$K \subset [0, \infty)$ containing $0$ (`thm:gap-dalet`). -/
def daletGapDualIso {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    LipschitzFree K ⟨0, hK_zero⟩ ≃ₗᵢ[ℝ] StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩) :=
  (gapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero).trans
    (strongDualLinearIso
      (G₁ := daletPredual K ⟨0, hK_zero⟩)
      (G₂ := gapC0Subspace K hK_sub hK_closed hK_zero)
      (submoduleEqLinearIso (gapC0Subspace_eq_daletPredual hK_sub hK_cnt hK_closed hK_zero).symm))

@[simp]
theorem daletGapDualIso_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (η : LipschitzFree K ⟨0, hK_zero⟩) (g : daletPredual K ⟨0, hK_zero⟩) :
    daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero η g =
      ((η : LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ))
        (g : LipZeroMap K ⟨0, hK_zero⟩ ℝ) := by
  rw [daletGapDualIso, LinearIsometryEquiv.trans_apply, strongDualLinearIso_apply,
    gapDualIso_apply, coe_submoduleEqLinearIso_apply]

/-- Canonical linear isometric isomorphism
$S(K)^{**} \simeq_{\mathrm{li}}[\mathbb{R}] \mathrm{Lip}_0(K)$ for an infinite countable closed
subset $K \subset [0, \infty)$ containing $0$ (`thm:gap-dalet`). -/
def daletGapBidualIso {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    StrongDual ℝ (StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩)) ≃ₗᵢ[ℝ]
      LipZeroMap K ⟨0, hK_zero⟩ ℝ :=
  (strongDualLinearIso
    (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
    (G₂ := StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩))
    (daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero)).trans
      (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩)

/-- **Gap $c_0$ coordinates and Dalet's predual** (`thm:gap-dalet`): for every infinite countable
closed subset $K \subset [0, \infty)$ containing $0$, $E_{\mathrm{gap}}(K) = S(K)$,
$\mathcal{F}(K) \simeq_{\mathrm{li}} S(K)^*$, and $S(K)^{**} \simeq_{\mathrm{li}} \mathrm{Lip}_0(K)$
canonically and isometrically. -/
theorem gap_dalet_predual_duality {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    gapC0Subspace K hK_sub hK_closed hK_zero = daletPredual K ⟨0, hK_zero⟩ ∧
    (∀ (Φ : StrongDual ℝ (StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩)))
       (η : LipschitzFree K ⟨0, hK_zero⟩),
      ((η : LipschitzFree K ⟨0, hK_zero⟩) : StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ))
        (daletGapBidualIso hK_sub hK_inf hK_cnt hK_closed hK_zero Φ) =
          Φ (daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero η)) ∧
    (∀ g : daletPredual K ⟨0, hK_zero⟩,
      daletGapBidualIso hK_sub hK_inf hK_cnt hK_closed hK_zero
        (NormedSpace.inclusionInDoubleDual ℝ (daletPredual K ⟨0, hK_zero⟩) g) =
        (g : LipZeroMap K ⟨0, hK_zero⟩ ℝ)) := by
  refine ⟨gapC0Subspace_eq_daletPredual hK_sub hK_cnt hK_closed hK_zero,
    fun Φ η ↦ ?_, fun g ↦ ?_⟩
  · rw [← LipschitzFree.dualEquiv_symm_eq_eval]
    change (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm
      ((LipschitzFree.dualEquiv K ⟨0, hK_zero⟩)
        (strongDualLinearIso
          (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
          (G₂ := StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩))
          (daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero) Φ)) η = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · ext x
    change LipschitzFree.dualEquiv K ⟨0, hK_zero⟩
      (strongDualLinearIso
        (G₁ := LipschitzFree K ⟨0, hK_zero⟩)
        (G₂ := StrongDual ℝ (daletPredual K ⟨0, hK_zero⟩))
        (daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero)
        (NormedSpace.inclusionInDoubleDual ℝ (daletPredual K ⟨0, hK_zero⟩) g)) x = g.1 x
    rw [LipschitzFree.dualEquiv_apply]
    change (NormedSpace.inclusionInDoubleDual ℝ (daletPredual K ⟨0, hK_zero⟩) g)
      (daletGapDualIso hK_sub hK_inf hK_cnt hK_closed hK_zero
        (LipschitzFree.dirac ⟨0, hK_zero⟩ x)) = g.1 x
    rw [NormedSpace.dual_def, daletGapDualIso_apply,
      LipschitzFree.coe_dirac_apply]

/-! ### 3. Concrete harmonic accumulation-point example -/

/-- The compact countable space $K = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\} \subset [0, 1]$
having $0$ as a non-isolated accumulation point. -/
def harmonicCompactSet : Set ℝ :=
  insert 0 (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- `harmonicCompactSet` is contained in $[0, \infty)$. -/
theorem harmonicCompactSet_subset_Ici : harmonicCompactSet ⊆ Set.Ici 0 := by
  rintro x (rfl | ⟨n, rfl⟩)
  · exact le_rfl
  · rw [Set.mem_Ici]
    positivity

/-- $0$ belongs to `harmonicCompactSet`. -/
theorem zero_mem_harmonicCompactSet : (0 : ℝ) ∈ harmonicCompactSet :=
  Set.mem_insert 0 _

/-- $1 / (n + 1)$ belongs to `harmonicCompactSet` for every $n \in \mathbb{N}$. -/
theorem one_div_succ_mem_harmonicCompactSet (n : ℕ) :
    1 / ((n : ℝ) + 1) ∈ harmonicCompactSet :=
  Set.mem_insert_of_mem _ ⟨n, rfl⟩

/-- `harmonicCompactSet` is countable. -/
theorem countable_harmonicCompactSet : harmonicCompactSet.Countable :=
  (Set.countable_range _).insert 0

/-- `harmonicCompactSet` is infinite. -/
theorem infinite_harmonicCompactSet : harmonicCompactSet.Infinite := by
  refine (Set.infinite_range_of_injective fun a b hab ↦ ?_).mono (Set.subset_insert 0 _)
  have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := by
    have := congrArg Inv.inv hab
    simpa [one_div] using this
  exact Nat.cast_injective (add_right_cancel heq)

/-- `harmonicCompactSet` is closed in $\mathbb{R}$. -/
theorem isClosed_harmonicCompactSet : IsClosed harmonicCompactSet :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

private theorem harmonic_gap_mem (n : ℕ) :
    Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) ∈ gapComponents harmonicCompactSet := by
  have ha : 1 / ((n : ℝ) + 2) ∈ harmonicCompactSet := by
    have h := one_div_succ_mem_harmonicCompactSet (n + 1)
    push_cast at h
    ring_nf at h ⊢
    exact h
  have hb : 1 / ((n : ℝ) + 1) ∈ harmonicCompactSet := one_div_succ_mem_harmonicCompactSet n
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine mem_gapComponents_of_Ioo harmonicCompactSet_subset_Ici ha hb hlt ?_
  rw [Set.disjoint_left]
  rintro x ⟨hx1, hx2⟩ (rfl | ⟨m, rfl⟩)
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : (n : ℝ) + 1 < (m : ℝ) + 1 := (one_div_lt_one_div hm_pos hn1_pos).mp hx2
    have hlt2 : (m : ℝ) + 1 < (n : ℝ) + 2 := (one_div_lt_one_div hn2_pos hm_pos).mp hx1
    have hnat1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
    have hnat2 : m < n + 1 := by
      exact_mod_cast (by push_cast; linarith : (m : ℝ) < ((n + 1 : ℕ) : ℝ))
    omega

/-- Explicit bijection between $\mathbb{N}$ and $\mathcal{G}(K)$ for
$K = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}$, mapping $n \mapsto (1/(n+2), 1/(n+1))$. -/
def harmonicGapEquiv : ℕ ≃ gapComponents harmonicCompactSet := by
  refine Equiv.ofBijective (fun n ↦ ⟨Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)),
    harmonic_gap_mem n⟩) ⟨fun a b hab ↦ ?_, fun I ↦ ?_⟩
  · have hlt_a : 1 / ((a : ℝ) + 2) < 1 / ((a : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hlt_b : 1 / ((b : ℝ) + 2) < 1 / ((b : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    let Ia : gapComponents harmonicCompactSet :=
      ⟨Set.Ioo (1 / ((a : ℝ) + 2)) (1 / ((a : ℝ) + 1)), harmonic_gap_mem a⟩
    let Ib : gapComponents harmonicCompactSet :=
      ⟨Set.Ioo (1 / ((b : ℝ) + 2)) (1 / ((b : ℝ) + 1)), harmonic_gap_mem b⟩
    have hright_a : gapRight Ia = 1 / ((a : ℝ) + 1) :=
      (gapLeft_and_gapRight_of_eq_Ioo hlt_a rfl).2
    have hright_b : gapRight Ib = 1 / ((b : ℝ) + 1) :=
      (gapLeft_and_gapRight_of_eq_Ioo hlt_b rfl).2
    have hsup : 1 / ((a : ℝ) + 1) = 1 / ((b : ℝ) + 1) := by
      rw [← hright_a, ← hright_b]
      exact congrArg gapRight hab
    have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := by
      have := congrArg Inv.inv hsup
      simpa [one_div] using this
    exact Nat.cast_injective (add_right_cancel heq)
  · obtain ⟨haK, hbK, hab, hI_eq⟩ := gapComponent_eq_Ioo harmonicCompactSet_subset_Ici
      isClosed_harmonicCompactSet zero_mem_harmonicCompactSet I
    have ha_nonneg : 0 ≤ gapLeft I := harmonicCompactSet_subset_Ici haK
    have hb_pos : 0 < gapRight I := lt_of_le_of_lt ha_nonneg hab
    rcases hbK with hb0 | ⟨n, hbn⟩
    · exfalso; linarith
    · refine ⟨n, Subtype.ext ?_⟩
      change Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) = I.1
      have hb_eq : gapRight I = 1 / ((n : ℝ) + 1) := by dsimp only at hbn; exact hbn.symm
      have ha_eq : gapLeft I = 1 / ((n : ℝ) + 2) := by
        have hn2_mem : 1 / ((n : ℝ) + 2) ∈ harmonicCompactSet := by
          have h := one_div_succ_mem_harmonicCompactSet (n + 1)
          push_cast at h; ring_nf at h ⊢; exact h
        have hn2_lt_b : 1 / ((n : ℝ) + 2) < gapRight I := by
          rw [hb_eq]
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hle1 : 1 / ((n : ℝ) + 2) ≤ gapLeft I := by
          by_contra hlt_a
          have hmem_I : 1 / ((n : ℝ) + 2) ∈ I.1 := by
            rw [hI_eq]
            exact ⟨not_le.mp hlt_a, hn2_lt_b⟩
          let S : Set ℝ := I.1
          have hS_mem : S ∈ gapComponents harmonicCompactSet := I.2
          rw [gapComponents_def] at hS_mem
          obtain ⟨-, w, -, hSw⟩ := hS_mem
          have hmem_S : 1 / ((n : ℝ) + 2) ∈ S := hmem_I
          rw [hSw] at hmem_S
          exact (connectedComponentIn_subset _ _ hmem_S).2 hn2_mem
        have hle2 : gapLeft I ≤ 1 / ((n : ℝ) + 2) := by
          rcases haK with ha0 | ⟨m, ham⟩
          · rw [ha0]; positivity
          · dsimp only at ham
            have hm_lt : 1 / ((m : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
              rw [ham, ← hb_eq]; exact hab
            have hn_lt_m : (n : ℝ) + 1 < (m : ℝ) + 1 :=
              (one_div_lt_one_div (by positivity) (by positivity)).mp hm_lt
            have hnat : n + 1 ≤ m := by
              have : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
              omega
            have hreal : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
              have : ((n + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hnat
              push_cast at this
              linarith
            rw [← ham]
            exact one_div_le_one_div_of_le (by positivity) hreal
        exact le_antisymm hle2 hle1
      rw [hI_eq, ha_eq, hb_eq]

@[simp]
theorem coe_harmonicGapEquiv_apply (n : ℕ) :
    (harmonicGapEquiv n : Set ℝ) = Set.Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)) := by
  rfl

/-- **Adjacent-slope characterization of Dalet's predual on $K = \{0\} \cup \{1/(n+1)\}$**:
$f \in S(K)$ if and only if the adjacent gap slopes
$\frac{f(1/(n+1)) - f(1/(n+2))}{1/(n+1) - 1/(n+2)}$ tend to $0$ as $n \to \infty$. -/
theorem mem_daletPredual_harmonicCompactSet_iff
    (f : LipZeroMap harmonicCompactSet ⟨0, zero_mem_harmonicCompactSet⟩ ℝ) :
    f ∈ daletPredual harmonicCompactSet ⟨0, zero_mem_harmonicCompactSet⟩ ↔
      Filter.Tendsto
        (fun n : ℕ ↦
          (f ⟨1 / ((n : ℝ) + 1), one_div_succ_mem_harmonicCompactSet n⟩ -
            f ⟨1 / ((n : ℝ) + 2), by
              have h := one_div_succ_mem_harmonicCompactSet (n + 1)
              push_cast at h; ring_nf at h ⊢; exact h⟩) /
            (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)))
        Filter.atTop (nhds 0) := by
  rw [← gapC0Subspace_eq_daletPredual harmonicCompactSet_subset_Ici countable_harmonicCompactSet
      isClosed_harmonicCompactSet zero_mem_harmonicCompactSet,
    gapC0Subspace_eq_coordC0Subspace harmonicCompactSet_subset_Ici isClosed_harmonicCompactSet
      zero_mem_harmonicCompactSet harmonicGapEquiv,
    mem_coordC0Subspace_iff]
  refine Filter.tendsto_congr fun n ↦ ?_
  rw [coe_gapMolecule_apply, gapSlope_def, gapLength_def]
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hpair := gapLeft_and_gapRight_of_eq_Ioo (I := harmonicGapEquiv n) hlt
    (coe_harmonicGapEquiv_apply n)
  have ha : gapLeft (harmonicGapEquiv n) = 1 / ((n : ℝ) + 2) := hpair.1
  have hb : gapRight (harmonicGapEquiv n) = 1 / ((n : ℝ) + 1) := hpair.2
  have haPt : gapLeftPt harmonicCompactSet_subset_Ici isClosed_harmonicCompactSet
      zero_mem_harmonicCompactSet (harmonicGapEquiv n) =
      ⟨1 / ((n : ℝ) + 2), by
        have h := one_div_succ_mem_harmonicCompactSet (n + 1)
        push_cast at h; ring_nf at h ⊢; exact h⟩ :=
    Subtype.ext (by rw [coe_gapLeftPt, ha])
  have hbPt : gapRightPt harmonicCompactSet_subset_Ici isClosed_harmonicCompactSet
      zero_mem_harmonicCompactSet (harmonicGapEquiv n) =
      ⟨1 / ((n : ℝ) + 1), one_div_succ_mem_harmonicCompactSet n⟩ :=
    Subtype.ext (by rw [coe_gapRightPt, hb])
  rw [haPt, hbPt, ha, hb]

end GapDalet

end Papers.arxiv_2606_22577
