module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13630.MixerDiagnostics

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

/-!
# Local-to-Product Trotter Transport Certification, Gate Counts, and Ideal Vanishing

Formalizes the local-to-product shell-transport certification bounds
(`prop:local-product-transport-bounds`), certified Trotter step count, logical exchange depth,
two-qubit exchange-gate count, local process infidelity (`subsec:shell-transport-transpilation`,
`app:trotter-transport-certification`), exact defect vanishing for the ideal complete-graph mixer,
and concrete intended-domain witnesses on $K_4$ ($m = 3$) of Onah, Hadfield, and Michielsen,
*Separating Geometry From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`),
under standard Lean axioms:

1. **Local certification of product-space transport** (`prop:local-product-transport-bounds`):
   maximal-coupling total-variation bounds `tvDistVec_inducedShellProfile_le`,
   `local_product_lumpability_bound`, `local_product_lumpability_bound_real`,
   `tvDistVec_inducedShellProfile_ideal_le`, `local_product_shell_kernel_bound`,
   `local_product_shell_kernel_bound_real`, and their Trotterized specializations at
   `constructiveXYAngle n`.
2. **Certified Trotter depth, exchange-gate count, and local process infidelity**
   (`eq:certified-trotter-step`, `eq:certified-trotter-depth`,
   `app:trotter-transport-certification`): `certifiedLumpUpperBound`, `certifiedShellUpperBound`,
   closed forms via `sup'_range_min_one_linear_combo`, `IsCertifiedTrotterStep`,
   `certifiedTrotterSteps`, `certifiedExchangeDepth`, `certifiedExchangeGateCount`,
   `globalLumpabilityDefect_certifiedTrotterSteps_le`,
   `globalShellKernelError_certifiedTrotterSteps_le`, `trotter_exchange_gate_count_eq`,
   `trotter_exchange_gate_count_list_eq`, and `localProcessInfidelity`.
3. **Exact ideal vanishing and intended-domain witnesses**: exact zero spreads, errors, and
   defects for `completeXYBlockMixer n β` ($n \ge 2$), together with `witness_ideal_mixer_fin_four`
   and `witness_trotter_fin_four` on $K_4$ with $m = 3$ blocks.

## Main declarations

- `Papers.«arxiv-2607.13630».tvDistVec_inducedShellProfile_le`,
  `Papers.«arxiv-2607.13630».local_product_lumpability_bound`,
  `Papers.«arxiv-2607.13630».local_product_lumpability_bound_real`,
  `Papers.«arxiv-2607.13630».tvDistVec_inducedShellProfile_ideal_le`,
  `Papers.«arxiv-2607.13630».local_product_shell_kernel_bound`,
  `Papers.«arxiv-2607.13630».local_product_shell_kernel_bound_real`,
  `Papers.«arxiv-2607.13630».trotter_local_product_lumpability_bound`,
  `Papers.«arxiv-2607.13630».trotter_local_product_shell_kernel_bound`.
- `Papers.«arxiv-2607.13630».certifiedLumpUpperBound`,
  `Papers.«arxiv-2607.13630».certifiedShellUpperBound`,
  `Papers.«arxiv-2607.13630».IsCertifiedTrotterStep`,
  `Papers.«arxiv-2607.13630».exists_isCertifiedTrotterStep`,
  `Papers.«arxiv-2607.13630».certifiedTrotterSteps`,
  `Papers.«arxiv-2607.13630».isCertifiedTrotterStep_certifiedTrotterSteps`,
  `Papers.«arxiv-2607.13630».one_le_certifiedTrotterSteps`,
  `Papers.«arxiv-2607.13630».certifiedTrotterSteps_le`,
  `Papers.«arxiv-2607.13630».certifiedExchangeDepth`,
  `Papers.«arxiv-2607.13630».certifiedExchangeGateCount`,
  `Papers.«arxiv-2607.13630».globalLumpabilityDefect_certifiedTrotterSteps_le`,
  `Papers.«arxiv-2607.13630».globalShellKernelError_certifiedTrotterSteps_le`,
  `Papers.«arxiv-2607.13630».trotter_exchange_gate_count_eq`,
  `Papers.«arxiv-2607.13630».localProcessInfidelity`.
- `Papers.«arxiv-2607.13630».globalLumpabilityDefect_completeXYBlockMixer`,
  `Papers.«arxiv-2607.13630».globalShellKernelError_completeXYBlockMixer`,
  `Papers.«arxiv-2607.13630».witness_ideal_mixer_fin_four`,
  `Papers.«arxiv-2607.13630».witness_trotter_fin_four`.

## Source correspondence

Formalizes `prop:local-product-transport-bounds` (`eq:lumpability-local-upper-bound`,
`eq:shell-kernel-local-upper-bound`), `eq:trotterized-block-mixer`, `eq:certified-trotter-step`,
`eq:certified-trotter-depth`, and `app:trotter-transport-certification` from
`main.tex` and `app.tex`
(`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

private lemma abs_one_sub_sub_one_sub (a b : ℝ) : |(1 - a) - (1 - b)| = |a - b| := by
  rw [show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]

private lemma norm_eq_of_inner_eq {N : ℕ} {ψ φ : QubitSpace N} (h : ⟪ψ, ψ⟫_ℂ = ⟪φ, φ⟫_ℂ) :
    ‖ψ‖ = ‖φ‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg ψ, norm_nonneg φ]

private lemma finset_sup'_sub_inf'_eq_zero_of_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) (hc : ∀ a ∈ s, f a = c) : s.sup' hs f - s.inf' hs f = 0 := by
  have ⟨a₀, ha₀⟩ := hs
  have hsup : s.sup' hs f = c := le_antisymm (Finset.sup'_le _ _ fun a ha ↦ (hc a ha).le)
    ((hc a₀ ha₀).symm.trans_le (Finset.le_sup' f ha₀))
  have hinf : s.inf' hs f = c := le_antisymm ((Finset.inf'_le f ha₀).trans (hc a₀ ha₀).le)
    (Finset.le_inf' _ _ fun a ha ↦ (hc a ha).ge)
  rw [hsup, hinf, sub_self]

private lemma sum_split_filter_le {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (g : Fin m → ℝ) {t : ℕ} {a b : ℝ} (hcard : (Finset.univ.filter p).card = t)
    (h1 : ∀ i, p i → g i ≤ b) (h0 : ∀ i, ¬ p i → g i ≤ a) :
    ∑ i : Fin m, g i ≤ ((m - t : ℕ) : ℝ) * a + (t : ℝ) * b := by
  let D : Finset (Fin m) := Finset.univ.filter p
  have hDc : Dᶜ.card = m - t := by rw [Finset.card_compl, Fintype.card_fin, hcard]
  rw [← Finset.sum_add_sum_compl D]
  have s1 : ∑ i ∈ D, g i ≤ (t : ℝ) * b :=
    (Finset.sum_le_sum fun i hi ↦ h1 i (Finset.mem_filter.mp hi).2).trans_eq
      (by rw [Finset.sum_const, hcard, nsmul_eq_mul])
  have s0 : ∑ i ∈ Dᶜ, g i ≤ ((m - t : ℕ) : ℝ) * a :=
    (Finset.sum_le_sum fun i hi ↦ h0 i fun hp ↦
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)).trans_eq
      (by rw [Finset.sum_const, hDc, nsmul_eq_mul])
  linarith

/-! ### 1. Local Certification of Product-Space Transport (`prop:local-product-transport-bounds`) -/

section LocalProductTransportBounds

private noncomputable def exists_perm_matching_diff {m n : ℕ} {y x x' : Fin m → Fin n}
    (hdist : hammingDist x y = hammingDist x' y) :
    {e : Equiv.Perm (Fin m) // ∀ b : Fin m, x b ≠ y b ↔ x' (e b) ≠ y (e b)} := by
  classical
  let D : Finset (Fin m) := Finset.univ.filter fun b ↦ x b ≠ y b
  let D' : Finset (Fin m) := Finset.univ.filter fun b ↦ x' b ≠ y b
  have hcardD : D.card = D'.card := hdist
  have e₁ : {b : Fin m // b ∈ D} ≃ {b : Fin m // b ∈ D'} :=
    Fintype.equivOfCardEq (by simp [hcardD])
  have e₂ : {b : Fin m // b ∉ D} ≃ {b : Fin m // b ∉ D'} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hcardD])
  let e : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ D)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ D')))
  refine ⟨e, fun b ↦ ?_⟩
  by_cases hb : b ∈ D
  · have hmem : e b ∈ D' := by
      have hsym : (Equiv.sumCompl (· ∈ D)).symm b = Sum.inl ⟨b, hb⟩ :=
        (Equiv.sumCompl (· ∈ D)).injective (by simp)
      change (Equiv.sumCompl (· ∈ D'))
        ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ D)).symm b)) ∈ D'
      rw [hsym]; exact (e₁ ⟨b, hb⟩).2
    exact iff_of_true (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hmem).2
  · have hnot : e b ∉ D' := by
      have hsym : (Equiv.sumCompl (· ∈ D)).symm b = Sum.inr ⟨b, hb⟩ :=
        (Equiv.sumCompl (· ∈ D)).injective (by simp)
      change (Equiv.sumCompl (· ∈ D'))
        ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ D)).symm b)) ∉ D'
      rw [hsym]; exact (e₂ ⟨b, hb⟩).2
    exact iff_of_false (fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩))
      (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Pointwise maximal-coupling bound for two sources $x, x' \in S_t(y)$
(`prop:local-product-transport-bounds`). -/
theorem tvDistVec_inducedShellProfile_le {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y : Fin m → Fin n) {t : ℕ} {x x' : Fin m → Fin n}
    (hx : x ∈ TauCeti.hammingSphere y t) (hx' : x' ∈ TauCeti.hammingSphere y t) :
    ProbabilityTheory.tvDistVec (inducedShellProfile U y x) (inducedShellProfile U y x') ≤
      min 1 (((m - t : ℕ) : ℝ) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U) := by
  have hxy : hammingDist x y = t :=
    (hammingDist_comm x y).trans (TauCeti.mem_hammingSphere.mp hx)
  have hx'y : hammingDist x' y = t :=
    (hammingDist_comm x' y).trans (TauCeti.mem_hammingSphere.mp hx')
  obtain ⟨e, he⟩ := exists_perm_matching_diff (hxy.trans hx'y.symm)
  rw [inducedShellProfile_eq_poissonBinomialVec U hU hmap y x,
    inducedShellProfile_eq_poissonBinomialVec U hU hmap y x']
  refine (ProbabilityTheory.tvDistVec_poissonBinomialVec_le
    (fun b ↦ one_sub_localNormKernel_mem_Icc U hU hmap (y b) (x b))
    (fun b ↦ one_sub_localNormKernel_mem_Icc U hU hmap (y b) (x' b)) e).trans
    (min_le_min le_rfl ?_)
  refine sum_split_filter_le (fun b ↦ x b ≠ y b) _ hxy ?_ ?_
  · intro b hb; rw [abs_one_sub_sub_one_sub]
    exact abs_sub_localNormKernel_offDiag_le U hb.symm ((he b).mp hb).symm
  · intro b hb
    rw [not_not.mp hb, not_not.mp fun h ↦ hb ((he b).mpr h), abs_one_sub_sub_one_sub]
    exact abs_sub_localNormKernel_diag_le U (y b) (y (e b))

/-- **Proposition (`prop:local-product-transport-bounds`, `eq:lumpability-local-upper-bound`)**:
$\Delta_{\mathrm{lump}}^{(t)}(U) \le \min\{1, (m - t) \delta_{\mathrm{diag}}(U) +
t \delta_{\mathrm{off}}(U)\}$. -/
theorem local_product_lumpability_bound {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y : Fin m → Fin n) (t : ℕ) :
    shellLumpabilityDefect U y t ≤
      min 1 (((m - t : ℕ) : ℝ) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U) := by
  rw [shellLumpabilityDefect_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun _ hp ↦
      tvDistVec_inducedShellProfile_le U hU hmap y (Finset.mem_product.mp hp).1
        (Finset.mem_product.mp hp).2
  · exact le_min zero_le_one (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (localDiagSpread_nonneg U))
      (mul_nonneg (Nat.cast_nonneg _) (localOffDiagSpread_nonneg U)))

/-- Real-subtraction form of `local_product_lumpability_bound` for shell radii $t \le m$
(`prop:local-product-transport-bounds`, `eq:lumpability-local-upper-bound`). -/
theorem local_product_lumpability_bound_real {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y : Fin m → Fin n) {t : ℕ} (ht : t ≤ m) :
    shellLumpabilityDefect U y t ≤
      min 1 (((m : ℝ) - (t : ℝ)) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U) := by
  simpa [Nat.cast_sub ht] using local_product_lumpability_bound U hU hmap y t

/-- Pointwise maximal-coupling bound comparing `inducedShellProfile U y x` to
`idealShellProfileVec m n β t` (`prop:local-product-transport-bounds`). -/
theorem tvDistVec_inducedShellProfile_ideal_le {m n : ℕ} (hn : 2 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (β : ℝ) (y : Fin m → Fin n) {t : ℕ} {x : Fin m → Fin n}
    (hx : x ∈ TauCeti.hammingSphere y t) :
    ProbabilityTheory.tvDistVec (inducedShellProfile U y x) (idealShellProfileVec m n β t) ≤
      min 1 (((m - t : ℕ) : ℝ) * localDiagError U β + (t : ℝ) * localOffDiagError U β) := by
  have hxy : hammingDist x y = t :=
    (hammingDist_comm x y).trans (TauCeti.mem_hammingSphere.mp hx)
  rw [inducedShellProfile_eq_poissonBinomialVec U hU hmap y x,
    idealShellProfileVec_eq_poissonBinomialVec hn β hx]
  have hideal_mem : ∀ b : Fin m,
      1 - (if y b = x b then idealDiagProb n β else idealOffDiagProb n β) ∈ Set.Icc (0 : ℝ) 1 :=
    fun b ↦ by
      rw [← localNormKernel_completeXYBlockMixer hn β (y b) (x b)]
      exact one_sub_localNormKernel_mem_Icc (completeXYBlockMixer n β)
        (inner_completeXYBlockMixer n β) (completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1)
        (y b) (x b)
  refine (ProbabilityTheory.tvDistVec_poissonBinomialVec_le
    (fun b ↦ one_sub_localNormKernel_mem_Icc U hU hmap (y b) (x b))
    hideal_mem (Equiv.refl (Fin m))).trans (min_le_min le_rfl ?_)
  have hcongr : (∑ b : Fin m, |(1 - localNormKernel U (y b) (x b)) -
      (1 - if y ((Equiv.refl (Fin m)) b) = x ((Equiv.refl (Fin m)) b) then
        idealDiagProb n β else idealOffDiagProb n β)|) =
      ∑ b : Fin m, |localNormKernel U (y b) (x b) -
        if y b = x b then idealDiagProb n β else idealOffDiagProb n β| :=
    Finset.sum_congr rfl fun b _ ↦ abs_one_sub_sub_one_sub _ _
  rw [hcongr]
  refine sum_split_filter_le (fun b ↦ x b ≠ y b) _ hxy ?_ ?_
  · intro b hb
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb]
    exact abs_localNormKernel_offDiag_sub_ideal_le U β hb.symm
  · intro b hb
    rw [not_not.mp hb, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact abs_localNormKernel_diag_sub_ideal_le U β (y b)

/-- **Proposition (`prop:local-product-transport-bounds`, `eq:shell-kernel-local-upper-bound`)**:
for $n \ge 2$, $\Delta_{\mathrm{shell}}^{(t)}(U) \le \min\{1, (m - t) \epsilon_{\mathrm{diag}}(U,
\beta) + t \epsilon_{\mathrm{off}}(U, \beta)\}$. -/
theorem local_product_shell_kernel_bound {m n : ℕ} (hn : 2 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (β : ℝ) (y : Fin m → Fin n) (t : ℕ) :
    shellKernelError U β y t ≤
      min 1 (((m - t : ℕ) : ℝ) * localDiagError U β + (t : ℝ) * localOffDiagError U β) := by
  rw [shellKernelError_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun _ hx ↦
      tvDistVec_inducedShellProfile_ideal_le hn U hU hmap β y hx
  · exact le_min zero_le_one
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (localDiagError_nonneg U β))
        (mul_nonneg (Nat.cast_nonneg _) (localOffDiagError_nonneg U β)))

/-- Real-subtraction form of `local_product_shell_kernel_bound` for $n \ge 2$ and shell radii
$t \le m$ (`prop:local-product-transport-bounds`, `eq:shell-kernel-local-upper-bound`). -/
theorem local_product_shell_kernel_bound_real {m n : ℕ} (hn : 2 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (β : ℝ) (y : Fin m → Fin n) {t : ℕ} (ht : t ≤ m) :
    shellKernelError U β y t ≤
      min 1 (((m : ℝ) - (t : ℝ)) * localDiagError U β + (t : ℝ) * localOffDiagError U β) := by
  simpa [Nat.cast_sub ht] using local_product_shell_kernel_bound hn U hU hmap β y t

/-- Trotterized specialization of `local_product_lumpability_bound` at $\beta_\star$
(`eq:trotterized-block-mixer`, `eq:lumpability-local-upper-bound`). -/
theorem trotter_local_product_lumpability_bound {m n : ℕ} (hn : 1 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n))) (s : ℕ)
    (y : Fin m → Fin n) (t : ℕ) :
    shellLumpabilityDefect (completeXYTrotterBlockMixer n hn order s (constructiveXYAngle n)) y t ≤
      min 1 (((m - t : ℕ) : ℝ) *
          localDiagSpread (completeXYTrotterBlockMixer n hn order s (constructiveXYAngle n)) +
        (t : ℝ) *
          localOffDiagSpread (completeXYTrotterBlockMixer n hn order s (constructiveXYAngle n))) :=
  local_product_lumpability_bound _
    (inner_completeXYTrotterBlockMixer n hn order s (constructiveXYAngle n))
    (completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace n hn order s (constructiveXYAngle n) 1)
    y t

/-- Trotterized specialization of `local_product_shell_kernel_bound` at $\beta_\star$
(`eq:trotterized-block-mixer`, `eq:shell-kernel-local-upper-bound`). -/
theorem trotter_local_product_shell_kernel_bound {m n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n))) (s : ℕ)
    (y : Fin m → Fin n) (t : ℕ) :
    shellKernelError (completeXYTrotterBlockMixer n (by omega) order s (constructiveXYAngle n))
        (constructiveXYAngle n) y t ≤
      min 1 (((m - t : ℕ) : ℝ) * localDiagError
          (completeXYTrotterBlockMixer n (by omega) order s (constructiveXYAngle n))
          (constructiveXYAngle n) +
        (t : ℝ) * localOffDiagError
          (completeXYTrotterBlockMixer n (by omega) order s (constructiveXYAngle n))
          (constructiveXYAngle n)) :=
  local_product_shell_kernel_bound hn _
    (inner_completeXYTrotterBlockMixer n (by omega) order s (constructiveXYAngle n))
    (completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace n (by omega) order s
      (constructiveXYAngle n) 1)
    (constructiveXYAngle n) y t

end LocalProductTransportBounds

/-! ### 2. Certified Trotter Depth, Gate Count, and Local Process Infidelity -/

section CertifiedDepthAndInfidelity

/-- Worst-case certified upper bound $\overline{\Delta}_{\mathrm{lump}}(U)$ across all shells. -/
noncomputable def certifiedLumpUpperBound {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    ℝ :=
  (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) fun t ↦
    min 1 (((m - t : ℕ) : ℝ) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U)

lemma certifiedLumpUpperBound_def {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    certifiedLumpUpperBound m U =
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) fun t ↦
        min 1 (((m - t : ℕ) : ℝ) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U) := by rfl

/-- Worst-case certified upper bound $\overline{\Delta}_{\mathrm{shell}}(U, \beta)$ across all
shells. -/
noncomputable def certifiedShellUpperBound {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (β : ℝ) : ℝ :=
  (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) fun t ↦
    min 1 (((m - t : ℕ) : ℝ) * localDiagError U β + (t : ℝ) * localOffDiagError U β)

lemma certifiedShellUpperBound_def {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    certifiedShellUpperBound m U β =
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)) fun t ↦
        min 1 (((m - t : ℕ) : ℝ) * localDiagError U β + (t : ℝ) * localOffDiagError U β) := by rfl

/-- Global lumpability defect is bounded above by `certifiedLumpUpperBound`. -/
theorem globalLumpabilityDefect_le_certifiedLumpUpperBound {m n : ℕ}
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (y : Fin m → Fin n) :
    globalLumpabilityDefect U y ≤ certifiedLumpUpperBound m U := by
  rw [globalLumpabilityDefect_def, certifiedLumpUpperBound_def]
  exact Finset.sup'_le _ _ fun t ht ↦ (local_product_lumpability_bound U hU hmap y t).trans
    (Finset.le_sup' (f := fun s ↦ min 1 (((m - s : ℕ) : ℝ) * localDiagSpread U +
      (s : ℝ) * localOffDiagSpread U)) ht)

/-- Global shell-kernel error is bounded above by `certifiedShellUpperBound` for $n \ge 2$. -/
theorem globalShellKernelError_le_certifiedShellUpperBound {m n : ℕ} (hn : 2 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (β : ℝ)
    (y : Fin m → Fin n) : globalShellKernelError U β y ≤ certifiedShellUpperBound m U β := by
  rw [globalShellKernelError_def, certifiedShellUpperBound_def]
  exact Finset.sup'_le _ _ fun t ht ↦ (local_product_shell_kernel_bound hn U hU hmap β y t).trans
    (Finset.le_sup' (f := fun s ↦ min 1 (((m - s : ℕ) : ℝ) * localDiagError U β +
      (s : ℝ) * localOffDiagError U β)) ht)

/-- Linear-max simplification:
$\max_{0 \le t \le m} \min\{1, (m - t) a + t b\} = \min\{1, m \max\{a, b\}\}$. -/
theorem sup'_range_min_one_linear_combo (m : ℕ) (a b : ℝ) :
    (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
        (fun t ↦ min 1 (((m - t : ℕ) : ℝ) * a + (t : ℝ) * b)) =
      min 1 ((m : ℝ) * max a b) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun t ht ↦ min_le_min le_rfl ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left a b) (Nat.cast_nonneg (m - t) : (0 : ℝ) ≤ _)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right a b) (Nat.cast_nonneg t : (0 : ℝ) ≤ _)
    have hsum : ((m - t : ℕ) : ℝ) + (t : ℝ) = (m : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel htm]
    linarith [show ((m - t : ℕ) : ℝ) * max a b + (t : ℝ) * max a b = (m : ℝ) * max a b by
      rw [← add_mul, hsum]]
  · rcases le_total a b with hab | hba
    · calc min 1 ((m : ℝ) * max a b)
          = min 1 (((m - m : ℕ) : ℝ) * a + (m : ℝ) * b) := by simp [max_eq_right hab]
        _ ≤ _ := Finset.le_sup' (f := fun t ↦ min 1 (((m - t : ℕ) : ℝ) * a + (t : ℝ) * b))
          (Finset.mem_range.mpr (Nat.lt_succ_self m))
    · calc min 1 ((m : ℝ) * max a b)
          = min 1 (((m - 0 : ℕ) : ℝ) * a + ((0 : ℕ) : ℝ) * b) := by simp [max_eq_left hba]
        _ ≤ _ := Finset.le_sup' (f := fun t ↦ min 1 (((m - t : ℕ) : ℝ) * a + (t : ℝ) * b))
          (Finset.mem_range.mpr (Nat.succ_pos m))

/-- Closed form: $\overline{\Delta}_{\mathrm{lump}}(U) = \min\{1, m \delta_{\mathrm{quot}}(U)\}$.
-/
theorem certifiedLumpUpperBound_eq {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    certifiedLumpUpperBound m U = min 1 ((m : ℝ) * localQuotientDefect U) := by
  rw [certifiedLumpUpperBound_def, localQuotientDefect_def]
  exact sup'_range_min_one_linear_combo m (localDiagSpread U) (localOffDiagSpread U)

/-- Closed form: $\overline{\Delta}_{\mathrm{shell}}(U, \beta) =
\min\{1, m \max\{\epsilon_{\mathrm{diag}}, \epsilon_{\mathrm{off}}\}\}$. -/
theorem certifiedShellUpperBound_eq {n : ℕ} (m : ℕ) (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (β : ℝ) : certifiedShellUpperBound m U β =
      min 1 ((m : ℝ) * max (localDiagError U β) (localOffDiagError U β)) := by
  rw [certifiedShellUpperBound_def]
  exact sup'_range_min_one_linear_combo m (localDiagError U β) (localOffDiagError U β)

section CertifiedSteps
variable (m n : ℕ) (hn : 1 ≤ n)
variable (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n))) (β ε : ℝ)

/-- Certification predicate for $s \ge 1$ Trotter steps over a valid edge-coloring ordering
(`order.Nodup` and `∀ c, c ∈ order`) at positive tolerance $\varepsilon > 0$
(`eq:certified-trotter-step`). -/
def IsCertifiedTrotterStep (s : ℕ) : Prop :=
  1 ≤ s ∧ order.Nodup ∧ (∀ c, c ∈ order) ∧ 0 < ε ∧
    certifiedLumpUpperBound m (completeXYTrotterBlockMixer n hn order s β) ≤ ε ∧
    certifiedShellUpperBound m (completeXYTrotterBlockMixer n hn order s β) β ≤ ε

lemma isCertifiedTrotterStep_iff (s : ℕ) :
    IsCertifiedTrotterStep m n hn order β ε s ↔
      1 ≤ s ∧ order.Nodup ∧ (∀ c, c ∈ order) ∧ 0 < ε ∧
        certifiedLumpUpperBound m (completeXYTrotterBlockMixer n hn order s β) ≤ ε ∧
        certifiedShellUpperBound m (completeXYTrotterBlockMixer n hn order s β) β ≤ ε := by rfl

/-- Certified minimum Trotter step count $s_{\mathrm{cert}}(\varepsilon) =
\min \{s \in \mathbb{N}_{\ge 1} : \text{certified}(s)\}$ (`eq:certified-trotter-step`). -/
noncomputable def certifiedTrotterSteps : ℕ :=
  sInf {s : ℕ | IsCertifiedTrotterStep m n hn order β ε s}

lemma certifiedTrotterSteps_def :
    certifiedTrotterSteps m n hn order β ε =
      sInf {s : ℕ | IsCertifiedTrotterStep m n hn order β ε s} := by rfl

/-- Certified logical exchange depth $D_{\mathrm{cert}}(\varepsilon) = s_{\mathrm{cert}} \cdot
\chi'(K_n)$ (`eq:certified-trotter-depth`). -/
noncomputable def certifiedExchangeDepth : ℕ :=
  certifiedTrotterSteps m n hn order β ε * SimpleGraph.completeGraphChromaticIndex n

lemma certifiedExchangeDepth_def :
    certifiedExchangeDepth m n hn order β ε =
      certifiedTrotterSteps m n hn order β ε * SimpleGraph.completeGraphChromaticIndex n := by rfl

/-- Certified two-qubit exchange gate count $G_{2\mathrm{q}}(\varepsilon) = m s_{\mathrm{cert}}
\binom{n}{2}$ (`app:trotter-transport-certification`). -/
noncomputable def certifiedExchangeGateCount : ℕ :=
  m * certifiedTrotterSteps m n hn order β ε * Nat.choose n 2

lemma certifiedExchangeGateCount_def :
    certifiedExchangeGateCount m n hn order β ε =
      m * certifiedTrotterSteps m n hn order β ε * Nat.choose n 2 := by rfl

end CertifiedSteps

private lemma tendsto_localNormKernel_trotter {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) (a c : Fin n) :
    Filter.Tendsto (fun s : ℕ ↦
        localNormKernel (completeXYTrotterBlockMixer n (by omega) order s β) a c)
      Filter.atTop (nhds (if a = c then idealDiagProb n β else idealOffDiagProb n β)) := by
  have hnum : Filter.Tendsto (fun s : ℕ ↦
      ‖⟪qubitOneHotKet a,
        completeXYTrotterBlockMixer n (by omega) order s β (qubitOneHotKet c)⟫_ℂ‖)
      Filter.atTop (nhds ‖⟪qubitOneHotKet a, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ‖) :=
    (tendsto_inner_qubitOneHotKet_completeXYTrotterBlockMixer hn order hnd hmem β a c).norm
  have hden : Filter.Tendsto (fun s : ℕ ↦
      oneSiteTransferFactor (completeXYTrotterBlockMixer n (by omega) order s β) c)
      Filter.atTop (nhds (oneSiteTransferFactor (completeXYBlockMixer n β) c)) := by
    simp only [oneSiteTransferFactor_def]
    have hsum : ∀ F : Finset (Fin n), Filter.Tendsto (fun s : ℕ ↦ ∑ r ∈ F,
        ‖⟪qubitOneHotKet r,
          completeXYTrotterBlockMixer n (by omega) order s β (qubitOneHotKet c)⟫_ℂ‖)
        Filter.atTop (nhds (∑ r ∈ F,
          ‖⟪qubitOneHotKet r, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ‖)) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
      | insert r F hr ih =>
        simp only [Finset.sum_insert hr]
        exact ((tendsto_inner_qubitOneHotKet_completeXYTrotterBlockMixer
          hn order hnd hmem β r c).norm).add ih
    exact hsum Finset.univ
  have hden_ne : oneSiteTransferFactor (completeXYBlockMixer n β) c ≠ 0 :=
    (oneSiteTransferFactor_pos (completeXYBlockMixer n β) (inner_completeXYBlockMixer n β)
      (completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1) c).ne'
  have hdiv : Filter.Tendsto (fun s : ℕ ↦
      ‖⟪qubitOneHotKet a,
        completeXYTrotterBlockMixer n (by omega) order s β (qubitOneHotKet c)⟫_ℂ‖ /
      oneSiteTransferFactor (completeXYTrotterBlockMixer n (by omega) order s β) c)
      Filter.atTop (nhds (‖⟪qubitOneHotKet a, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ‖ /
        oneSiteTransferFactor (completeXYBlockMixer n β) c)) := hnum.div hden hden_ne
  simpa only [← localNormKernel_def, localNormKernel_completeXYBlockMixer hn β a c] using hdiv

/-- Existence of a certified Trotter step count $s \ge 1$ for any $n \ge 2$, valid edge-coloring
ordering, angle $\beta \in \mathbb{R}$, and tolerance $\varepsilon > 0$ via first-order
Lie--Trotter convergence (`tendsto_inner_qubitOneHotKet_completeXYTrotterBlockMixer`). -/
theorem exists_isCertifiedTrotterStep (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, IsCertifiedTrotterStep m n (by omega) order β ε s := by
  let δ : ℝ := ε / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hev : ∀ p : Fin n × Fin n, ∀ᶠ s in Filter.atTop,
      |localNormKernel (completeXYTrotterBlockMixer n (by omega) order s β) p.1 p.2 -
        (if p.1 = p.2 then idealDiagProb n β else idealOffDiagProb n β)| < δ := fun p ↦ by
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp (tendsto_localNormKernel_trotter hn order hnd hmem β p.1 p.2) δ hδ
    exact Filter.eventually_atTop.mpr ⟨N, fun s hs ↦ by simpa only [Real.dist_eq] using hN s hs⟩
  have hall : ∀ᶠ s in Filter.atTop, ∀ p : Fin n × Fin n,
      |localNormKernel (completeXYTrotterBlockMixer n (by omega) order s β) p.1 p.2 -
        (if p.1 = p.2 then idealDiagProb n β else idealOffDiagProb n β)| < δ :=
    (Filter.eventually_all.mpr hev)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hall
  let s : ℕ := max S 1
  have hs1 : 1 ≤ s := le_max_right S 1
  have hentry : ∀ a c : Fin n,
      |localNormKernel (completeXYTrotterBlockMixer n (by omega) order s β) a c -
        (if a = c then idealDiagProb n β else idealOffDiagProb n β)| ≤ δ := fun a c ↦
    (hS s (le_max_left S 1) (a, c)).le
  let U := completeXYTrotterBlockMixer n (by omega) order s β
  have hdiag_err : localDiagError U β ≤ δ := by
    rw [localDiagError_def]; split_ifs with h
    · exact Finset.sup'_le _ _ fun a _ ↦ by
        simpa using hentry a a
    · exact hδ.le
  have hoff_err : localOffDiagError U β ≤ δ := by
    rw [localOffDiagError_def]; split_ifs with h
    · exact Finset.sup'_le _ _ fun p hp ↦ by
        have hne : p.1 ≠ p.2 := mem_offDiagPairs.mp hp
        simpa [hne] using hentry p.1 p.2
    · exact hδ.le
  have hdiag_sp : localDiagSpread U ≤ 2 * δ := by
    rw [localDiagSpread_def]; split_ifs with h
    · have hsup_le : Finset.univ.sup' h (fun a ↦ localNormKernel U a a) ≤ idealDiagProb n β + δ :=
        Finset.sup'_le _ _ fun a _ ↦ by
          have := (abs_le.mp (by simpa using hentry a a)).2; linarith
      have hinf_ge : idealDiagProb n β - δ ≤ Finset.univ.inf' h (fun a ↦ localNormKernel U a a) :=
        Finset.le_inf' _ _ fun a _ ↦ by
          have := (abs_le.mp (by simpa using hentry a a)).1; linarith
      linarith
    · positivity
  have hoff_sp : localOffDiagSpread U ≤ 2 * δ := by
    rw [localOffDiagSpread_def]; split_ifs with h
    · have hsup_le :
          (offDiagPairs n).sup' h (fun p ↦ localNormKernel U p.1 p.2) ≤ idealOffDiagProb n β + δ :=
        Finset.sup'_le _ _ fun p hp ↦ by
          have hne : p.1 ≠ p.2 := mem_offDiagPairs.mp hp
          have := (abs_le.mp (by simpa [hne] using hentry p.1 p.2)).2; linarith
      have hinf_ge :
          idealOffDiagProb n β - δ ≤ (offDiagPairs n).inf' h (fun p ↦ localNormKernel U p.1 p.2) :=
        Finset.le_inf' _ _ fun p hp ↦ by
          have hne : p.1 ≠ p.2 := mem_offDiagPairs.mp hp
          have := (abs_le.mp (by simpa [hne] using hentry p.1 p.2)).1; linarith
      linarith
    · positivity
  have hm_bd : (m : ℝ) * (2 * δ) ≤ ε := by
    have hmul : (m : ℝ) * (2 * δ) = ((m : ℝ) / ((m : ℝ) + 1)) * ε := by
      dsimp only [δ]; field_simp
    have hdiv_le : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [hmul]; exact mul_le_of_le_one_left hε.le hdiv_le
  have hlump : certifiedLumpUpperBound m U ≤ ε := by
    rw [certifiedLumpUpperBound_eq, localQuotientDefect_def]
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (max_le hdiag_sp hoff_sp)
      (Nat.cast_nonneg m)).trans hm_bd)
  have hshell : certifiedShellUpperBound m U β ≤ ε := by
    rw [certifiedShellUpperBound_eq]
    have hmax : max (localDiagError U β) (localOffDiagError U β) ≤ 2 * δ :=
      max_le (hdiag_err.trans (by linarith)) (hoff_err.trans (by linarith))
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hmax
      (Nat.cast_nonneg m)).trans hm_bd)
  exact ⟨s, hs1, hnd, hmem, hε, hlump, hshell⟩

/-- `certifiedTrotterSteps` satisfies `IsCertifiedTrotterStep` whenever $n \ge 2$, `order` covers
all colors without duplicates, and $\varepsilon > 0$. -/
lemma isCertifiedTrotterStep_certifiedTrotterSteps (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsCertifiedTrotterStep m n (by omega) order β ε
      (certifiedTrotterSteps m n (by omega) order β ε) := by
  rw [certifiedTrotterSteps_def]
  have hne : ({s : ℕ | IsCertifiedTrotterStep m n (by omega) order β ε s} : Set ℕ).Nonempty :=
    exists_isCertifiedTrotterStep m hn order hnd hmem β hε
  exact Nat.sInf_mem hne

/-- For $n \ge 2$, valid `order`, and $0 < \varepsilon$, `1 ≤ certifiedTrotterSteps`. -/
lemma one_le_certifiedTrotterSteps (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ certifiedTrotterSteps m n (by omega) order β ε :=
  ((isCertifiedTrotterStep_iff ..).mp
    (isCertifiedTrotterStep_certifiedTrotterSteps m hn order hnd hmem β hε)).1

/-- Minimality of `certifiedTrotterSteps`. -/
lemma certifiedTrotterSteps_le {m n : ℕ} {hn : 1 ≤ n}
    {order : List (Fin (SimpleGraph.completeGraphChromaticIndex n))} {β ε : ℝ} {s : ℕ}
    (hs : IsCertifiedTrotterStep m n hn order β ε s) :
    certifiedTrotterSteps m n hn order β ε ≤ s := by
  rw [certifiedTrotterSteps_def]; exact Nat.sInf_le hs

/-- At `certifiedTrotterSteps` ($n \ge 2$, valid `order`, $\varepsilon > 0$), the global
lumpability defect is at most $\varepsilon$. -/
theorem globalLumpabilityDefect_certifiedTrotterSteps_le (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → Fin n) :
    globalLumpabilityDefect
      (completeXYTrotterBlockMixer n (by omega) order
        (certifiedTrotterSteps m n (by omega) order β ε) β) y ≤ ε :=
  (globalLumpabilityDefect_le_certifiedLumpUpperBound _
    (inner_completeXYTrotterBlockMixer n (by omega) order _ β)
    (completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace n (by omega) order _ β 1) y).trans
    ((isCertifiedTrotterStep_iff ..).mp
      (isCertifiedTrotterStep_certifiedTrotterSteps m hn order hnd hmem β hε)).2.2.2.2.1

/-- For $n \ge 2$, valid `order`, and $\varepsilon > 0$, at `certifiedTrotterSteps` the global
shell-kernel error is at most $\varepsilon$. -/
theorem globalShellKernelError_certifiedTrotterSteps_le (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (β : ℝ) {ε : ℝ} (hε : 0 < ε)
    (y : Fin m → Fin n) :
    globalShellKernelError
      (completeXYTrotterBlockMixer n (by omega) order
        (certifiedTrotterSteps m n (by omega) order β ε) β) β y ≤ ε :=
  (globalShellKernelError_le_certifiedShellUpperBound hn _
    (inner_completeXYTrotterBlockMixer n (by omega) order _ β)
    (completeXYTrotterBlockMixer_mapsTo_fixedWeightSubspace n (by omega) order _ β 1) β y).trans
    ((isCertifiedTrotterStep_iff ..).mp
      (isCertifiedTrotterStep_certifiedTrotterSteps m hn order hnd hmem β hε)).2.2.2.2.2

/-- Exact two-qubit exchange gate count (`app:trotter-transport-certification`): for $n \ge 1$ and
any color ordering covering all colors, the total number of single-edge XY gates across $m$ blocks
and $s$ steps equals $m s \binom{n}{2}$. -/
theorem trotter_exchange_gate_count_eq (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hmem : ∀ c, c ∈ order) (s : ℕ) :
    m * s * ∑ c ∈ order.toFinset, (SimpleGraph.completeGraphMatching n hn c).card =
      m * s * Nat.choose n 2 := by
  have huniv : order.toFinset = Finset.univ := by ext c; simp [hmem c]
  rw [huniv, SimpleGraph.sum_card_completeGraphMatching n hn]

/-- List-sum gate-count identity for any duplicate-free ordering of all edge colors. -/
theorem trotter_exchange_gate_count_list_eq (m n : ℕ) (hn : 1 ≤ n)
    (order : List (Fin (SimpleGraph.completeGraphChromaticIndex n)))
    (hnd : order.Nodup) (hmem : ∀ c, c ∈ order) (s : ℕ) :
    m * s * (order.map fun c ↦ (SimpleGraph.completeGraphMatching n hn c).card).sum =
      m * s * Nat.choose n 2 := by
  rw [← List.sum_toFinset _ hnd, trotter_exchange_gate_count_eq m n hn order hmem s]

/-- Local process infidelity $\varepsilon_{\mathrm{F}}^{\mathrm{loc}}(U, \beta) =
1 - |\mathrm{Tr}_{\mathcal{H}_1}(U_M^{(b)}(\beta)^\dagger U)|^2 / n^2$
(`app:trotter-transport-certification`). -/
noncomputable def localProcessInfidelity {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    ℝ :=
  1 - ‖∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a),
    U (qubitOneHotKet a)⟫_ℂ‖ ^ 2 / (n : ℝ) ^ 2

lemma localProcessInfidelity_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    localProcessInfidelity U β =
      1 - ‖∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a), U (qubitOneHotKet a)⟫_ℂ‖ ^ 2 /
        (n : ℝ) ^ 2 := by rfl

/-- For $n \ge 1$ and any unitary $U$, `localProcessInfidelity U β ∈ [0, 1]`. -/
theorem localProcessInfidelity_mem_Icc {n : ℕ} (hn : 1 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) (β : ℝ) :
    localProcessInfidelity U β ∈ Set.Icc (0 : ℝ) 1 := by
  rw [localProcessInfidelity_def]
  have hnorm_le :
      ‖∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a), U (qubitOneHotKet a)⟫_ℂ‖ ≤
        (n : ℝ) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun a _ ↦
      (norm_inner_le_norm _ _).trans_eq (by
        rw [norm_completeXYBlockMixer, norm_eq_of_inner_eq (hU _ _), norm_qubitOneHotKet, mul_one])
      ).trans_eq (by simp)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_le : ‖∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a),
    U (qubitOneHotKet a)⟫_ℂ‖ ^ 2 ≤
      (n : ℝ) ^ 2 := by
    have hnn := norm_nonneg
      (∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a), U (qubitOneHotKet a)⟫_ℂ)
    nlinarith
  have hdiv_le := (div_le_one (sq_pos_of_pos hnpos)).mpr hsq_le
  have hdiv_nn : 0 ≤
    ‖∑ a : Fin n, ⟪completeXYBlockMixer n β (qubitOneHotKet a), U (qubitOneHotKet a)⟫_ℂ‖ ^ 2
      / (n : ℝ) ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩

/-- For $n \ge 1$, the ideal complete-graph block mixer has zero local process infidelity. -/
theorem localProcessInfidelity_ideal_eq_zero {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    localProcessInfidelity (completeXYBlockMixer n β) β = 0 := by
  rw [localProcessInfidelity_def]
  have hsum : (∑ a : Fin n,
      ⟪completeXYBlockMixer n β (qubitOneHotKet a),
        completeXYBlockMixer n β (qubitOneHotKet a)⟫_ℂ) =
      (n : ℂ) := by simp_rw [inner_completeXYBlockMixer, inner_qubitOneHotKet_self]; simp
  rw [hsum, Complex.norm_natCast, div_self (sq_pos_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).ne',
    sub_self]

end CertifiedDepthAndInfidelity

/-! ### 3. Exact Vanishing for the Ideal Mixer and Concrete Intended-Domain Witnesses -/

section IdealVanishingAndWitnesses

/-- The ideal complete-graph mixer has zero local diagonal spread ($n \ge 2$). -/
theorem localDiagSpread_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    localDiagSpread (completeXYBlockMixer n β) = 0 := by
  rw [localDiagSpread_def]; split_ifs with h
  · exact finset_sup'_sub_inf'_eq_zero_of_const h _ (idealDiagProb n β) fun a _ ↦ by
      rw [localNormKernel_completeXYBlockMixer hn β a a, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rfl

/-- The ideal complete-graph mixer has zero local off-diagonal spread ($n \ge 2$). -/
theorem localOffDiagSpread_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    localOffDiagSpread (completeXYBlockMixer n β) = 0 := by
  rw [localOffDiagSpread_def]; split_ifs with h
  · exact finset_sup'_sub_inf'_eq_zero_of_const h _ (idealOffDiagProb n β) fun p hp ↦ by
      rw [localNormKernel_completeXYBlockMixer hn β p.1 p.2,
        ite_eq_right_iff.mpr fun h ↦ absurd h (mem_offDiagPairs.mp hp)]
  · rfl

/-- The ideal complete-graph mixer has zero local quotient defect ($n \ge 2$). -/
theorem localQuotientDefect_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    localQuotientDefect (completeXYBlockMixer n β) = 0 := by
  rw [localQuotientDefect_def, localDiagSpread_completeXYBlockMixer hn β,
    localOffDiagSpread_completeXYBlockMixer hn β, max_self]

/-- The ideal complete-graph mixer has zero local diagonal error ($n \ge 2$). -/
theorem localDiagError_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    localDiagError (completeXYBlockMixer n β) β = 0 := by
  refine le_antisymm ?_ (localDiagError_nonneg _ _)
  rw [localDiagError_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun a _ ↦ by
      rw [localNormKernel_completeXYBlockMixer hn β a a, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        sub_self, abs_zero]
  · exact le_rfl

/-- The ideal complete-graph mixer has zero local off-diagonal error ($n \ge 2$). -/
theorem localOffDiagError_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    localOffDiagError (completeXYBlockMixer n β) β = 0 := by
  refine le_antisymm ?_ (localOffDiagError_nonneg _ _)
  rw [localOffDiagError_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun p hp ↦ by
      rw [localNormKernel_completeXYBlockMixer hn β p.1 p.2,
        ite_eq_right_iff.mpr fun h ↦ absurd h (mem_offDiagPairs.mp hp), sub_self, abs_zero]
  · exact le_rfl

/-- The ideal complete-graph mixer has zero shell-level lumpability defect ($n \ge 2$). -/
theorem shellLumpabilityDefect_completeXYBlockMixer {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y : Fin m → Fin n) (t : ℕ) : shellLumpabilityDefect (completeXYBlockMixer n β) y t = 0 := by
  have hle := local_product_lumpability_bound (completeXYBlockMixer n β)
    (inner_completeXYBlockMixer n β) (completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1) y t
  rw [localDiagSpread_completeXYBlockMixer hn β,
    localOffDiagSpread_completeXYBlockMixer hn β] at hle
  simp only [mul_zero, add_zero, min_eq_right zero_le_one] at hle
  exact le_antisymm hle (shellLumpabilityDefect_nonneg _ _ _)

/-- The ideal complete-graph mixer has zero global lumpability defect ($n \ge 2$). -/
theorem globalLumpabilityDefect_completeXYBlockMixer {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y : Fin m → Fin n) : globalLumpabilityDefect (completeXYBlockMixer n β) y = 0 := by
  refine le_antisymm ?_ (globalLumpabilityDefect_nonneg _ _)
  rw [globalLumpabilityDefect_def]
  exact Finset.sup'_le _ _ fun t _ ↦ (shellLumpabilityDefect_completeXYBlockMixer hn β y t).le

/-- The ideal complete-graph mixer has zero shell-kernel error ($n \ge 2$). -/
theorem shellKernelError_completeXYBlockMixer {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y : Fin m → Fin n) (t : ℕ) : shellKernelError (completeXYBlockMixer n β) β y t = 0 := by
  have hle := local_product_shell_kernel_bound hn (completeXYBlockMixer n β)
    (inner_completeXYBlockMixer n β) (completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1) β y t
  rw [localDiagError_completeXYBlockMixer hn β, localOffDiagError_completeXYBlockMixer hn β] at hle
  simp only [mul_zero, add_zero, min_eq_right zero_le_one] at hle
  exact le_antisymm hle (shellKernelError_nonneg _ _ _ _)

/-- The ideal complete-graph mixer has zero global shell-kernel error ($n \ge 2$). -/
theorem globalShellKernelError_completeXYBlockMixer {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y : Fin m → Fin n) : globalShellKernelError (completeXYBlockMixer n β) β y = 0 := by
  refine le_antisymm ?_ (globalShellKernelError_nonneg _ _ _)
  rw [globalShellKernelError_def]
  exact Finset.sup'_le _ _ fun t _ ↦ (shellKernelError_completeXYBlockMixer hn β y t).le

/-- Concrete intended-domain witness for the ideal complete-graph XY mixer on $K_4$ with $m = 3$
blocks at the constructive angle $\beta_\star$. -/
theorem witness_ideal_mixer_fin_four :
    let y : Fin 3 → Fin 4 := ![0, 1, 2]
    let β := constructiveXYAngle 4
    adjSpectralNorm (⊤ : SimpleGraph (Fin 4)) = 3 ∧
      oneSiteTransferFactor (graphXYBlockMixer (⊤ : SimpleGraph (Fin 4)) β) 0 = 2 ∧
      partitionLumpabilityDefect (completeXYBlockMixer 4 β) (localHammingPartition 0) = 0 ∧
      localQuotientDefect (completeXYBlockMixer 4 β) = 0 ∧
      globalLumpabilityDefect (completeXYBlockMixer 4 β) y = 0 ∧
      globalShellKernelError (completeXYBlockMixer 4 β) β y = 0 ∧
      localProcessInfidelity (completeXYBlockMixer 4 β) β = 0 := by
  intro y β
  refine ⟨by rw [adjSpectralNorm_top (n := 4) (by decide)]; norm_num, ?_,
    partitionLumpabilityDefect_complete_hammingPartition (by decide) β 0,
    localQuotientDefect_completeXYBlockMixer (by decide) β,
    globalLumpabilityDefect_completeXYBlockMixer (by decide) β y,
    globalShellKernelError_completeXYBlockMixer (by decide) β y,
    localProcessInfidelity_ideal_eq_zero (by decide) β⟩
  rw [oneSiteTransferFactor_graphXYBlockMixer_top (by decide) β 0,
    oneLayerTransferWeight_constructiveXYAngle (by decide)]
  norm_num

/-- Concrete intended-domain witness for the edge-colored first-order Trotterized mixer on $K_4$
with $m = 3$ blocks at the constructive angle $\beta_\star$ and nontrivial tolerance
$\varepsilon = 1 / 100$. -/
theorem witness_trotter_fin_four :
    let order : List (Fin (SimpleGraph.completeGraphChromaticIndex 4)) := List.finRange _
    let β := constructiveXYAngle 4
    let s_cert := certifiedTrotterSteps 3 4 (by decide) order β (1 / 100)
    let U := completeXYTrotterBlockMixer 4 (by decide) order s_cert β
    let y : Fin 3 → Fin 4 := ![0, 1, 2]
    SimpleGraph.completeGraphChromaticIndex 4 = 3 ∧
      1 ≤ s_cert ∧
      certifiedExchangeGateCount 3 4 (by decide) order β (1 / 100) = 3 * s_cert * 6 ∧
      3 * s_cert *
          (order.map fun c ↦ (SimpleGraph.completeGraphMatching 4 (by decide) c).card).sum =
        3 * s_cert * 6 ∧
      (∀ t : ℕ, shellLumpabilityDefect U y t ≤
        min 1 (((3 - t : ℕ) : ℝ) * localDiagSpread U + (t : ℝ) * localOffDiagSpread U)) ∧
      (∀ t : ℕ, shellKernelError U β y t ≤
        min 1 (((3 - t : ℕ) : ℝ) * localDiagError U β + (t : ℝ) * localOffDiagError U β)) ∧
      localProcessInfidelity U β ∈ Set.Icc (0 : ℝ) 1 ∧
      globalLumpabilityDefect U y ≤ 1 / 100 ∧
      globalShellKernelError U β y ≤ 1 / 100 := by
  intro order β s_cert U y
  have hnd : order.Nodup := List.nodup_finRange _
  have hmem : ∀ c, c ∈ order := fun c ↦ List.mem_finRange c
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  have hch : Nat.choose 4 2 = 6 := by decide
  refine ⟨by rw [SimpleGraph.completeGraphChromaticIndex_def]; decide,
    one_le_certifiedTrotterSteps 3 (by decide) order hnd hmem β hε, ?_, ?_,
    fun t ↦ trotter_local_product_lumpability_bound (by decide) order s_cert y t,
    fun t ↦ trotter_local_product_shell_kernel_bound (by decide) order s_cert y t,
    localProcessInfidelity_mem_Icc (by decide) U
      (inner_completeXYTrotterBlockMixer 4 (by decide) order s_cert β) β,
    globalLumpabilityDefect_certifiedTrotterSteps_le 3 (by decide) order hnd hmem β hε y,
    globalShellKernelError_certifiedTrotterSteps_le 3 (by decide) order hnd hmem β hε y⟩
  · rw [certifiedExchangeGateCount_def, hch]
  · rw [trotter_exchange_gate_count_list_eq 3 4 (by decide) order hnd hmem s_cert, hch]

end IdealVanishingAndWitnesses

end Papers.arxiv_2607_13630
