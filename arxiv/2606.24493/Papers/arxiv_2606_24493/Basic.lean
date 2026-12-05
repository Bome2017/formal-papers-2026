module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Klemenc, Alessandro Scagliotti,
   "Trade-off invariance for weighted scalarizations in multi-objective optimization",
   arXiv:2606.24493, https://arxiv.org/abs/2606.24493. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.SimplexRatioTransport

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Multi-Objective Setup, Simplex Parametrization, and Negligible Sets

Formalizes Section 2 of Jona Klemenc and Alessandro Scagliotti,
"Trade-off invariance for weighted scalarizations in multi-objective optimization"
(`arXiv:2606.24493v2`).

## Main declarations

- `Papers.arxiv_2606_24493.domain`, `Papers.arxiv_2606_24493.posOrthant`,
  `Papers.arxiv_2606_24493.openSimplex`, `Papers.arxiv_2606_24493.weightedSum`,
  `Papers.arxiv_2606_24493.valueFun`, `Papers.arxiv_2606_24493.minimizers`,
  `Papers.arxiv_2606_24493.IsMinimizingSeq`, `Papers.arxiv_2606_24493.simplexNormalize`,
  `Papers.arxiv_2606_24493.anchoredWeightedSum`.
- `Papers.arxiv_2606_24493.ray_invariance`.
- `Papers.arxiv_2606_24493.reduction_to_anchored`.
- `Papers.arxiv_2606_24493.negligible_normalization`.
-/

public section

namespace Papers.arxiv_2606_24493

open scoped Topology ENNReal MeasureTheory
open Set Filter MeasureTheory MeasureTheory.Measure Multiobjective

section Setup

variable {U : Type*} {N : ℕ}

/-- Effective feasibility domain `dom f = {u ∈ U | ∀ i, f_i(u) < +∞}`. -/
@[expose] def domain (f : Fin N → U → WithTop ℝ) : Set U :=
  {u | ∀ i, f i u ≠ ⊤}

theorem mem_domain_iff {f : Fin N → U → WithTop ℝ} {u : U} :
    u ∈ domain f ↔ ∀ i, f i u ≠ ⊤ := Iff.rfl

/-- Positive orthant `(0, +∞)^N` in `Fin N → ℝ`. -/
@[expose] def posOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  posOrthantSet (Fin N)

theorem mem_posOrthant_iff {lam : Fin N → ℝ} :
    lam ∈ posOrthant N ↔ ∀ i, 0 < lam i := Iff.rfl

/-- Open probability simplex `Δ_N^∘ = {λ ∈ (0, +∞)^N | ∑_{i=1}^N λ_i = 1}`. -/
@[expose] def openSimplex (N : ℕ) : Set (Fin N → ℝ) :=
  openSimplexSet (Fin N)

theorem openSimplex_def (N : ℕ) : openSimplex N = openSimplexSet (Fin N) := rfl

theorem mem_openSimplex_iff {lam : Fin N → ℝ} :
    lam ∈ openSimplex N ↔ (∀ i, 0 < lam i) ∧ ∑ i, lam i = 1 := Iff.rfl

theorem openSimplex_subset_posOrthant (N : ℕ) :
    openSimplex N ⊆ posOrthant N := fun _ h ↦ h.1

/-- Weighted-sum scalarization `H_λ(u) = ∑_{i=1}^N λ_i f_i(u)`. -/
@[expose] def weightedSum (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (u : U) : WithTop ℝ :=
  ∑ i, posSMulWithTop (lam i) (f i u)

theorem weightedSum_def (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (u : U) :
    weightedSum f lam u = ∑ i, posSMulWithTop (lam i) (f i u) := rfl

/-- Value function `V(λ) = inf_{u ∈ U} H_λ(u)` in `EReal`. -/
@[expose] noncomputable def valueFun (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) : EReal :=
  ⨅ u, withTopToEReal (weightedSum f lam u)

theorem valueFun_def (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) :
    valueFun f lam = ⨅ u, withTopToEReal (weightedSum f lam u) := rfl

/-- Set of minimizers `M_λ = argmin_{u ∈ U} H_λ(u)`. -/
@[expose] noncomputable def minimizers (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) : Set U :=
  {u | withTopToEReal (weightedSum f lam u) = valueFun f lam}

theorem mem_minimizers_iff {f : Fin N → U → WithTop ℝ} {lam : Fin N → ℝ} {u : U} :
    u ∈ minimizers f lam ↔ withTopToEReal (weightedSum f lam u) = valueFun f lam := Iff.rfl

/-- A sequence `(u_k)_{k ∈ ℕ}` in `U` is a minimizing sequence for `H_λ` if
`H_λ(u_k) → V(λ)` as `k → ∞`. -/
@[expose] def IsMinimizingSeq (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (u : ℕ → U) : Prop :=
  Tendsto (fun k ↦ withTopToEReal (weightedSum f lam (u k))) atTop (nhds (valueFun f lam))

theorem isMinimizingSeq_iff {f : Fin N → U → WithTop ℝ} {lam : Fin N → ℝ} {u : ℕ → U} :
    IsMinimizingSeq f lam u ↔
      Tendsto (fun k ↦ withTopToEReal (weightedSum f lam (u k))) atTop (nhds (valueFun f lam)) :=
  Iff.rfl

/-- Canonical normalization `λ̂ = λ / ∑_{i=1}^N λ_i` mapping `(0, +∞)^N` onto `Δ_N^∘`. -/
@[expose] noncomputable def simplexNormalize (lam : Fin N → ℝ) : Fin N → ℝ :=
  Multiobjective.simplexNormalize lam

theorem simplexNormalize_apply (lam : Fin N → ℝ) (i : Fin N) :
    simplexNormalize lam i = lam i / ∑ j, lam j := rfl

/-- Anchored functional `H̃_α^{(k)}(u) = f_k(u) + ∑_{i ≠ k} α_i f_i(u)` relative to reference
index `k : Fin N`. -/
@[expose] def anchoredWeightedSum (f : Fin N → U → WithTop ℝ) (k : Fin N)
    (alpha : {i : Fin N // i ≠ k} → ℝ) (u : U) : WithTop ℝ :=
  anchoredObj (f k) (fun i : {i : Fin N // i ≠ k} ↦ f i.1) alpha u

theorem anchoredWeightedSum_def (f : Fin N → U → WithTop ℝ) (k : Fin N)
    (alpha : {i : Fin N // i ≠ k} → ℝ) (u : U) :
    anchoredWeightedSum f k alpha u =
      anchoredObj (f k) (fun i : {i : Fin N // i ≠ k} ↦ f i.1) alpha u := rfl

theorem weightedSum_coe_of_mem_domain {f : Fin N → U → WithTop ℝ} {lam : Fin N → ℝ} {u : U}
    (hu : u ∈ domain f) :
    weightedSum f lam u = ((∑ i, lam i * (f i u).untopD 0 : ℝ) : WithTop ℝ) := by
  have hfi : ∀ i, ∃ ri : ℝ, f i u = (ri : WithTop ℝ) := fun i ↦ by
    cases h : f i u with
    | top => exact absurd h (hu i)
    | coe ri => exact ⟨ri, rfl⟩
  choose ri hri using hfi
  simp [weightedSum, hri, WithTop.coe_sum]

theorem valueFun_lt_top_of_domain_nonempty {f : Fin N → U → WithTop ℝ}
    (hdom : (domain f).Nonempty) (lam : Fin N → ℝ) :
    valueFun f lam < ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hdom
  calc
    valueFun f lam ≤ withTopToEReal (weightedSum f lam u₀) := iInf_le _ u₀
    _ < ⊤ := by
      rw [weightedSum_coe_of_mem_domain hu₀, withTopToEReal_coe]
      exact EReal.coe_lt_top _

end Setup

/-! ### Subsection 2.1: Equivalent parametrization by the positive orthant -/

section RescalingAndAnchored

variable {U : Type*} {N : ℕ}

theorem weightedSum_smul (f : Fin N → U → WithTop ℝ) (c : ℝ) (lam : Fin N → ℝ) (u : U) :
    weightedSum f (c • lam) u = posSMulWithTop c (weightedSum f lam u) := by
  simp [weightedSum, Pi.smul_apply, smul_eq_mul, posSMulWithTop_mul, posSMulWithTop_sum]

theorem valueFun_smul (f : Fin N → U → WithTop ℝ) {c : ℝ} (hc : 0 < c) (lam : Fin N → ℝ) :
    valueFun f (c • lam) = (c : EReal) * valueFun f lam := by
  unfold valueFun
  simp_rw [weightedSum_smul, withTopToEReal_posSMul hc, ← erealMulPosOrderIso_apply hc]
  exact ((erealMulPosOrderIso hc).map_iInf _).symm

/-- **Lemma 2.1 (Invariance under positive rescaling)**:
for `λ ∈ (0, +∞)^N` and `c > 0`, `H_λ` and `H_{cλ}` have the same minimizers and the same
minimizing sequences. -/
theorem ray_invariance (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) {c : ℝ} (hc : 0 < c) :
    minimizers f (c • lam) = minimizers f lam ∧
      ∀ u : ℕ → U, IsMinimizingSeq f (c • lam) u ↔ IsMinimizingSeq f lam u := by
  refine ⟨?_, ?_⟩
  · ext u
    simp only [mem_minimizers_iff, weightedSum_smul, withTopToEReal_posSMul hc, valueFun_smul f hc,
      ← erealMulPosOrderIso_apply hc]
    exact (erealMulPosOrderIso hc).injective.eq_iff
  · intro u
    rw [isMinimizingSeq_iff, isMinimizingSeq_iff]
    simp_rw [weightedSum_smul, withTopToEReal_posSMul hc]
    rw [valueFun_smul f hc]
    exact tendsto_ereal_mul_pos_iff hc

theorem simplexNormalize_mem_openSimplex {lam : Fin N → ℝ} (hlam : lam ∈ posOrthant N)
    [NeZero N] :
    simplexNormalize lam ∈ openSimplex N :=
  Multiobjective.simplexNormalize_mem_openSimplexSet hlam

theorem simplexNormalize_invariance (f : Fin N → U → WithTop ℝ) {lam : Fin N → ℝ}
    (hlam : lam ∈ posOrthant N) [NeZero N] :
    minimizers f (simplexNormalize lam) = minimizers f lam ∧
      ∀ u : ℕ → U, IsMinimizingSeq f (simplexNormalize lam) u ↔ IsMinimizingSeq f lam u := by
  have hsum : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty
  have hinv : 0 < (∑ i, lam i)⁻¹ := inv_pos.mpr hsum
  have heq : simplexNormalize lam = (∑ i, lam i)⁻¹ • lam := by
    ext i
    rw [simplexNormalize_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [heq]
  exact ray_invariance f lam hinv

theorem weightedSum_eq_posSMul_anchored (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ)
    (k : Fin N) (hk : lam k ≠ 0) (u : U) :
    weightedSum f lam u =
      posSMulWithTop (lam k)
        (anchoredWeightedSum f k (fun i : {i : Fin N // i ≠ k} ↦ lam i.1 / lam k) u) := by
  have hsplit := (Fintype.sum_subtype_add_sum_subtype (fun i : Fin N ↦ i ≠ k)
    (fun i ↦ posSMulWithTop (lam i) (f i u))).symm
  have h2 : ∑ i : {i : Fin N // ¬(i ≠ k)}, posSMulWithTop (lam i.1) (f i.1 u) =
      posSMulWithTop (lam k) (f k u) := by
    convert Finset.sum_eq_single (⟨k, not_not.mpr rfl⟩ : {i : Fin N // ¬(i ≠ k)})
      (fun ⟨i, hi⟩ _ hne ↦ False.elim (hne (Subtype.ext (not_not.mp hi))))
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
  have h1 :
      ∑ i : {i : Fin N // i ≠ k}, posSMulWithTop (lam i.1) (f i.1 u) =
        ∑ i : {i : Fin N // i ≠ k},
          posSMulWithTop (lam k) (posSMulWithTop (lam i.1 / lam k) (f i.1 u)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← posSMulWithTop_mul, mul_div_cancel₀ _ hk]
  rw [weightedSum, hsplit, h1, h2, add_comm, anchoredWeightedSum, anchoredObj_def,
    posSMulWithTop_add, posSMulWithTop_sum]

/-- **Lemma 2.2 (Reduction to the anchored form)**:
for `λ ∈ Δ_N^∘` and `k ∈ {1, ..., N}`, setting `α_i = λ_i / λ_k` for `i ≠ k`, the scalarized
functional `H_λ` has the same minimizers and the same minimizing sequences as
`H̃_α^{(k)} = f_k + ∑_{i ≠ k} α_i f_i`. -/
theorem reduction_to_anchored (f : Fin N → U → WithTop ℝ) {lam : Fin N → ℝ}
    (hlam : lam ∈ openSimplex N) (k : Fin N) :
    let alpha : {i : Fin N // i ≠ k} → ℝ := fun i ↦ lam i.1 / lam k
    minimizers f lam =
        anchoredMinimizers (f k) (fun i : {i : Fin N // i ≠ k} ↦ f i.1) alpha ∧
      ∀ u : ℕ → U,
        IsMinimizingSeq f lam u ↔
          IsAnchoredMinSeq (f k) (fun i : {i : Fin N // i ≠ k} ↦ f i.1) alpha u := by
  intro alpha
  have hk_pos : 0 < lam k := hlam.1 k
  have hk_ne : lam k ≠ 0 := hk_pos.ne'
  let F := f k
  let G : {i : Fin N // i ≠ k} → U → WithTop ℝ := fun i ↦ f i.1
  have hval : valueFun f lam = (lam k : EReal) * anchoredValueFun F G alpha := by
    rw [valueFun_def, anchoredValueFun_def]
    simp_rw [weightedSum_eq_posSMul_anchored f lam k hk_ne, withTopToEReal_posSMul hk_pos,
      ← erealMulPosOrderIso_apply hk_pos]
    exact ((erealMulPosOrderIso hk_pos).map_iInf _).symm
  refine ⟨?_, ?_⟩
  · ext u
    simp only [mem_minimizers_iff, mem_anchoredMinimizers_iff,
      weightedSum_eq_posSMul_anchored f lam k hk_ne, withTopToEReal_posSMul hk_pos, hval,
      ← erealMulPosOrderIso_apply hk_pos]
    exact (erealMulPosOrderIso hk_pos).injective.eq_iff
  · intro u
    rw [isMinimizingSeq_iff, isAnchoredMinSeq_iff]
    simp_rw [weightedSum_eq_posSMul_anchored f lam k hk_ne, withTopToEReal_posSMul hk_pos]
    rw [hval]
    exact tendsto_ereal_mul_pos_iff hk_pos

end RescalingAndAnchored

/-! ### Subsection 2.2: Exceptional sets on the simplex -/

section NegligibleSimplex

/-- Pulled-back exceptional subset `E_k^Δ = {λ ∈ Δ_N^∘ | (λ_i / λ_k)_{i ≠ k} ∈ E}` of the open
simplex. -/
@[expose] def simplexPullback {N : ℕ} (k : Fin N) (E : Set ({i : Fin N // i ≠ k} → ℝ)) :
    Set (Fin N → ℝ) :=
  {lam ∈ openSimplex N | (fun i : {i : Fin N // i ≠ k} ↦ lam i.1 / lam k) ∈ E}

theorem mem_simplexPullback_iff {N : ℕ} {k : Fin N} {E : Set ({i : Fin N // i ≠ k} → ℝ)}
    {lam : Fin N → ℝ} :
    lam ∈ simplexPullback k E ↔
      lam ∈ openSimplex N ∧ (fun i : {i : Fin N // i ≠ k} ↦ lam i.1 / lam k) ∈ E := Iff.rfl

/-- **Lemma 2.3 (Preservation of negligible sets on the simplex)**: if `E ⊆ (0, +∞)^{N-1}` is
Lebesgue negligible, then
`E_k^Δ ⊆ Δ_N^∘` is negligible with respect to the `(N - 1)`-dimensional Hausdorff/Lebesgue
measure on `Δ_N^∘`. -/
theorem negligible_normalization {N : ℕ} (k : Fin N)
    {E : Set ({i : Fin N // i ≠ k} → ℝ)} (hE_sub : E ⊆ posOrthantSet {i : Fin N // i ≠ k})
    (hE_null : volume E = 0) :
    hausdorffMeasure (N - 1 : ℕ) (simplexPullback k E) = 0 := by
  have heq : simplexPullback k E = simplexRatioInv k '' E :=
    simplexPullback_eq_image_simplexRatioInv k hE_sub
  rw [heq]
  simpa using hausdorffMeasure_simplexRatioInv_image_eq_zero k hE_sub hE_null

end NegligibleSimplex

end Papers.arxiv_2606_24493
