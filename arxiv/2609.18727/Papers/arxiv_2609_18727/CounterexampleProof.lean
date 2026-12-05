module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import Papers.arxiv_2609_18727.CounterexampleChannel
public import Papers.arxiv_2609_18727.PostSDPI

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Upper Bounds on the Proposed Capacity of $\mathcal R$ and Disproof of Theorem 1

Formalization of Section 3.3 (`Capacity from [pon26]`, lines 299–423) of Chun Hei Michael Shiu,
*"Counterexample to a Proposed Capacity Characterization of the Relay Channel"*
(`arXiv:2609.18727v1`).

For the binary counterexample relay channel $\mathcal R$ (`counterexampleRelayChannel`) defined in
Section 3.1, we prove:
1. **Decode-forward rate bound** (lines 301–324): for every single-letter input distribution
   $p(a, b, x_r)$, $I(A, B; Y_r \mid X_r) \le 1 - h_2(1/4)$ and
   $I(A, B, X_r; B, Z) \le 2 - h_2(1/4)$, yielding
   $$R_{\mathrm{DF}}(\mathcal R) \le 1 - h_2(1/4)$$
   (`decodeForwardRate_counterexampleRelayChannel_le`).
2. **Compress-forward relaxation and conditional independence** (lines 326–375): for every
   factorized 5-tuple distribution
   $p = \mathrm{relayCompressionJointPMF}\,p_{\mathrm{Input}}\,\mathcal R\,K$ with any finite
   auxiliary compression alphabet $\hat{\mathcal Y}_r$, we establish the Markov conditional
   independences $Z \perp (A, B, Y_r, \hat{Y}_r) \mid X_r$ and
   $\hat{Y}_r \perp (A, B) \mid (Y_r, X_r)$, the objective decomposition
   $$I(A, B; \hat{Y}_r, Y_d \mid X_r) = H(B \mid X_r) + I(A; \hat{Y}_r \mid B, X_r)$$, and the
   simplified constraint equivalence
   $$I(\hat{Y}_r; Y_r \mid X_r) \le I(\hat{Y}_r, X_r; Y_d) \iff
     I(\hat{Y}_r; Y_r \mid B, X_r) \le I(X_r; Y_d)$$.
3. **Post-SDPI conditional contraction and relaxation bound** (lines 388–411): conditioning on each
   $(B = b, X_r = x_r)$ fiber yields a $\mathrm{BSC}(1/4)$ Markov chain $A \to Y_r \to \hat{Y}_r$;
   averaging Theorem 3 (`PostSDPI.lean`) across $(b, x_r)$ gives
   $$I(A; \hat{Y}_r \mid B, X_r) \le \frac{1}{4} I(Y_r; \hat{Y}_r \mid B, X_r)$$, and combining
   with the simplified constraint proves
   $$I(A, B; \hat{Y}_r, Y_d \mid X_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}$$
   (`pmfCondMutualInfo_objective_le_of_constraint_counterexample`), proving the relaxed optimization
   bound
   $$I^*(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}$$
   (`relaxedCFRate_counterexampleRelayChannel_le`) and hence
   $$R_{\mathrm{U-CF}}(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}, \qquad
     R_{\mathrm{C-CF}}(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}.$$
4. **Main counterexample theorems** (lines 413–422): for every finite auxiliary compression
   alphabet $\hat{\mathcal Y}_r$,
   $$C_{\mathrm{prop}}(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}
     < 2 - h_2(1/4) \le C(\mathcal R),$$
   so `¬ SatisfiesProposedCapacityCharacterization counterexampleRelayChannel Yhat`
   (`not_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`), and taking the
   alphabet-free supremum over $\mathrm{Fin}\,k$ ($k \in \mathbb{N}$) yields
   $$\sup_{k \in \mathbb{N}} C_{\mathrm{prop}}(\mathcal R, \mathrm{Fin}\,k)
     \le \frac{5}{4} - \frac{h_2(1/4)}{4} < C(\mathcal R)$$
   (`proposedCapacitySup_lt_relayCapacity_counterexampleRelayChannel`) and
   `¬ ∃ k : ℕ, SatisfiesProposedCapacityCharacterization counterexampleRelayChannel (Fin k)`
   (`not_exists_fin_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`),
   disproving the proposed relay channel capacity characterization of Theorem 1 (Theorem 4 in
   [pon26]). We also prove that both `uncoordinatedCFFeasibleSet counterexampleRelayChannel Yhat`
   and `coordinatedCFFeasibleSet counterexampleRelayChannel Yhat` are nonempty on any finite
   nonempty auxiliary alphabet `Yhat`.

## Main declarations

- `pmfCondEntropy_yr_given_input_counterexample`,
  `pmfCondMutualInfo_xs_yr_given_xr_counterexample_le`,
  `pmfCondEntropy_yd_given_input_counterexample`,
  `pmfMutualInfo_input_yd_counterexample_le`,
  `decodeForwardRate_counterexampleRelayChannel_le`.
- `pmfCondMutualInfo_xs_z_given_yhat_b_xr_counterexample`,
  `pmfCondMutualInfo_yhat_z_given_b_xr_counterexample`,
  `pmfCondEntropy_z_given_b_xr_counterexample`,
  `pmfCondMutualInfo_yhat_b_given_yr_xr_counterexample`.
- `pmfCondMutualInfo_objective_rewrite_counterexample`,
  `pmfCondMutualInfo_constraint_lhs_rewrite_counterexample`,
  `pmfMutualInfo_constraint_rhs_rewrite_counterexample`,
  `constraint_simplified_iff_counterexample`.
- `pmfCondMutualInfo_a_yhat_le_quarter_yr_yhat_counterexample`,
  `pmfCondMutualInfo_objective_le_of_constraint_counterexample`.
- `uncoordinatedCFFeasibleSet_counterexampleRelayChannel_nonempty`,
  `coordinatedCFFeasibleSet_counterexampleRelayChannel_nonempty`,
  `relaxedCFRate_counterexampleRelayChannel_le`,
  `relaxedCFRate_counterexampleRelayChannel_lt_targetRate`,
  `relaxedCFRate_lt_relayCapacity_counterexampleRelayChannel`,
  `uncoordinatedCFRate_counterexampleRelayChannel_le`,
  `coordinatedCFRate_counterexampleRelayChannel_le`,
  `proposedCapacity_counterexampleRelayChannel_le`,
  `proposedCapacity_counterexampleRelayChannel_lt_targetRate`,
  `proposedCapacity_lt_relayCapacity_counterexampleRelayChannel`,
  `not_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`,
  `proposedCapacitySup_counterexampleRelayChannel_le`,
  `proposedCapacitySup_lt_relayCapacity_counterexampleRelayChannel`,
  `not_exists_fin_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`.

## Source correspondence

In `main.tex` (Section 3.3, lines 299–423):
- Lines 301–324 (decode-forward rate upper bound $R_{\mathrm{DF}} \le 1 - h_2(1/4)$):
  `pmfCondEntropy_yr_given_input_counterexample`,
  `pmfCondMutualInfo_xs_yr_given_xr_counterexample_le`,
  `pmfCondEntropy_yd_given_input_counterexample`,
  `pmfMutualInfo_input_yd_counterexample_le`,
  `decodeForwardRate_counterexampleRelayChannel_le`.
- Lines 326–351:
  `pmfCondMutualInfo_xs_z_given_yhat_b_xr_counterexample`,
  `pmfCondMutualInfo_yhat_z_given_b_xr_counterexample`,
  `pmfCondEntropy_z_given_b_xr_counterexample`,
  `pmfCondMutualInfo_yhat_b_given_yr_xr_counterexample`.
- Lines 352–357:
  `pmfCondMutualInfo_objective_rewrite_counterexample`.
- Lines 359–374:
  `pmfCondMutualInfo_constraint_lhs_rewrite_counterexample`,
  `pmfMutualInfo_constraint_rhs_rewrite_counterexample`,
  `constraint_simplified_iff_counterexample`.
- Lines 388–399:
  `pmfCondMutualInfo_a_yhat_le_quarter_yr_yhat_counterexample`.
- Lines 400–411 (upper bound $\frac{5}{4} - \frac{1}{4} h_2(1/4)$ on relaxed objective $I^*$):
  `pmfCondMutualInfo_objective_le_of_constraint_counterexample`,
  `relaxedCFRate_counterexampleRelayChannel_le`,
  `relaxedCFRate_counterexampleRelayChannel_lt_targetRate`,
  `relaxedCFRate_lt_relayCapacity_counterexampleRelayChannel`,
  `uncoordinatedCFRate_counterexampleRelayChannel_le`,
  `coordinatedCFRate_counterexampleRelayChannel_le`.
- Lines 413–422 (strict gap $C_{\mathrm{prop}} \le \frac{5}{4} - \frac{1}{4} h_2(1/4) <
  2 - h_2(1/4) \le C(\mathcal R)$ and disproof of Theorem 1):
  `proposedCapacity_counterexampleRelayChannel_le`,
  `proposedCapacity_counterexampleRelayChannel_lt_targetRate`,
  `proposedCapacity_lt_relayCapacity_counterexampleRelayChannel`,
  `not_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`,
  `proposedCapacitySup_counterexampleRelayChannel_le`,
  `proposedCapacitySup_lt_relayCapacity_counterexampleRelayChannel`,
  `not_exists_fin_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_18727

/-! ### Support congruence, fiber pushforwards, and Markov-stage factorization helpers -/

section InformationCalculusHelpers

variable {Ω α β γ δ α' β' γ' : Type*}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [Fintype α'] [Fintype β'] [Fintype γ']

omit [Fintype α] in
private lemma map_congr_of_support (p : PMF Ω) {X₁ X₂ : Ω → α}
    (h : ∀ ω ∈ p.support, X₁ ω = X₂ ω) : p.map X₁ = p.map X₂ := by
  classical
  ext a
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : ω ∈ p.support
  · rw [h ω hω]
  · rw [PMF.mem_support_iff, not_not] at hω
    simp [hω]

private lemma pmfRVEntropy_congr (p : PMF Ω) {X₁ X₂ : Ω → α}
    (h : ∀ ω ∈ p.support, X₁ ω = X₂ ω) : pmfRVEntropy p X₁ = pmfRVEntropy p X₂ := by
  rw [pmfRVEntropy_def, pmfRVEntropy_def, map_congr_of_support p h]

private lemma pmfCondEntropy_congr (p : PMF Ω) {X₁ X₂ : Ω → α} {Y₁ Y₂ : Ω → β}
    (hX : ∀ ω ∈ p.support, X₁ ω = X₂ ω) (hY : ∀ ω ∈ p.support, Y₁ ω = Y₂ ω) :
    pmfCondEntropy p X₁ Y₁ = pmfCondEntropy p X₂ Y₂ := by
  have hXY : ∀ ω ∈ p.support, (X₁ ω, Y₁ ω) = (X₂ ω, Y₂ ω) :=
    fun ω hω ↦ by rw [hX ω hω, hY ω hω]
  rw [pmfCondEntropy_def, pmfCondEntropy_def, pmfRVEntropy_congr p hXY, pmfRVEntropy_congr p hY]

private lemma pmfMutualInfo_congr (p : PMF Ω) {X₁ X₂ : Ω → α} {Y₁ Y₂ : Ω → β}
    (hX : ∀ ω ∈ p.support, X₁ ω = X₂ ω) (hY : ∀ ω ∈ p.support, Y₁ ω = Y₂ ω) :
    pmfMutualInfo p X₁ Y₁ = pmfMutualInfo p X₂ Y₂ := by
  have hXY : ∀ ω ∈ p.support, (X₁ ω, Y₁ ω) = (X₂ ω, Y₂ ω) :=
    fun ω hω ↦ by rw [hX ω hω, hY ω hω]
  rw [pmfMutualInfo_def, pmfMutualInfo_def, pmfRVEntropy_congr p hX, pmfRVEntropy_congr p hY,
    pmfRVEntropy_congr p hXY]

private lemma pmfCondMutualInfo_congr (p : PMF Ω) {X₁ X₂ : Ω → α} {Y₁ Y₂ : Ω → β}
    {Z₁ Z₂ : Ω → γ} (hX : ∀ ω ∈ p.support, X₁ ω = X₂ ω)
    (hY : ∀ ω ∈ p.support, Y₁ ω = Y₂ ω) (hZ : ∀ ω ∈ p.support, Z₁ ω = Z₂ ω) :
    pmfCondMutualInfo p X₁ Y₁ Z₁ = pmfCondMutualInfo p X₂ Y₂ Z₂ := by
  have hYZ : ∀ ω ∈ p.support, (Y₁ ω, Z₁ ω) = (Y₂ ω, Z₂ ω) :=
    fun ω hω ↦ by rw [hY ω hω, hZ ω hω]
  rw [pmfCondMutualInfo_def, pmfCondMutualInfo_def, pmfCondEntropy_congr p hX hZ,
    pmfCondEntropy_congr p hX hYZ]

private lemma pmfCondEntropy_comp_injective_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    {f : β → β'} (hf : Function.Injective f) :
    pmfCondEntropy p X (f ∘ Y) = pmfCondEntropy p X Y := by
  rw [pmfCondEntropy_def, pmfCondEntropy_def, pmfRVEntropy_comp_injective p Y hf]
  have hinj : Function.Injective (fun z : α × β ↦ (z.1, f z.2)) :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (hf (Prod.mk.inj h).2)
  have heq : (fun ω ↦ (X ω, (f ∘ Y) ω)) =
      (fun z : α × β ↦ (z.1, f z.2)) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [heq, pmfRVEntropy_comp_injective p _ hinj]

private lemma pmfCondMutualInfo_comp_equiv_right (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (e : β ≃ β') :
    pmfCondMutualInfo p X (e ∘ Y) Z = pmfCondMutualInfo p X Y Z := by
  rw [pmfCondMutualInfo_def, pmfCondMutualInfo_def]
  have heq : (fun ω ↦ ((e ∘ Y) ω, Z ω)) =
      (e.prodCongr (Equiv.refl γ)) ∘ (fun ω ↦ (Y ω, Z ω)) := rfl
  rw [heq, pmfCondEntropy_comp_equiv_right]

private lemma pmfCondMutualInfo_comp_equiv_left (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (e : α ≃ α') :
    pmfCondMutualInfo p (e ∘ X) Y Z = pmfCondMutualInfo p X Y Z := by
  rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_comp_equiv_right, pmfCondMutualInfo_comm]

private lemma pmfCondMutualInfo_comp_equiv_cond (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (e : γ ≃ γ') :
    pmfCondMutualInfo p X Y (e ∘ Z) = pmfCondMutualInfo p X Y Z := by
  rw [pmfCondMutualInfo_def, pmfCondMutualInfo_def, pmfCondEntropy_comp_equiv_right p X Z e]
  have heq : (fun ω ↦ (Y ω, (e ∘ Z) ω)) =
      ((Equiv.refl β).prodCongr e) ∘ (fun ω ↦ (Y ω, Z ω)) := rfl
  rw [heq, pmfCondEntropy_comp_equiv_right]

omit [Fintype α] [Fintype β] in
private lemma map_fiberCond_apply (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (x : α) (hx : p.map X x ≠ 0) (y : β) :
    (p.fiberCond X x hx).map Y y =
      p.map (fun ω ↦ (X ω, Y ω)) (x, y) * (p.map X x)⁻¹ := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hX : X ω = x
  · have hmem : ω ∈ X ⁻¹' ({x} : Set α) := hX
    rw [Set.indicator_of_mem hmem]
    by_cases hY : Y ω = y <;> simp [hX, hY]
  · have hnot : ω ∉ X ⁻¹' ({x} : Set α) := hX
    rw [Set.indicator_of_notMem hnot]
    simp [Ne.symm hX]

omit [Fintype α] [Fintype β] [Fintype γ] in
private lemma map_prod_fiberCond_apply (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (z : γ) (hz : p.map Z z ≠ 0) (x : α) (y : β) :
    (p.fiberCond Z z hz).map (fun ω ↦ (X ω, Y ω)) (x, y) =
      p.map (fun ω ↦ ((Z ω, X ω), Y ω)) ((z, x), y) * (p.map Z z)⁻¹ := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hZ : Z ω = z
  · have hmem : ω ∈ Z ⁻¹' ({z} : Set γ) := hZ
    rw [Set.indicator_of_mem hmem]
    by_cases hX : X ω = x <;> by_cases hY : Y ω = y <;> simp [hZ, hX, hY]
  · have hnot : ω ∉ Z ⁻¹' ({z} : Set γ) := hZ
    rw [Set.indicator_of_notMem hnot]
    simp [Ne.symm hZ]

omit [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] in
private lemma map_triple_fiberCond_apply (p : PMF Ω) (A : Ω → α) (Y : Ω → β) (U : Ω → δ)
    (Z : Ω → γ) (z : γ) (hz : p.map Z z ≠ 0) (a : α) (y : β) (u : δ) :
    (p.fiberCond Z z hz).map (fun ω ↦ (A ω, Y ω, U ω)) (a, y, u) =
      p.map (fun ω ↦ (((Z ω, A ω), Y ω), U ω)) (((z, a), y), u) * (p.map Z z)⁻¹ := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hZ : Z ω = z
  · have hmem : ω ∈ Z ⁻¹' ({z} : Set γ) := hZ
    rw [Set.indicator_of_mem hmem]
    by_cases hA : A ω = a <;> by_cases hY : Y ω = y <;> by_cases hU : U ω = u <;>
      simp [hZ, hA, hY, hU, and_assoc]
  · have hnot : ω ∉ Z ⁻¹' ({z} : Set γ) := hZ
    rw [Set.indicator_of_notMem hnot]
    simp [Ne.symm hZ]

omit [Fintype α] [Fintype β] in
private lemma map_fiberCond_eq_of_map_prod_eq (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (x : α) (hx : p.map X x ≠ 0) (q : PMF β)
    (h : ∀ y : β, p.map (fun ω ↦ (X ω, Y ω)) (x, y) = p.map X x * q y) :
    (p.fiberCond X x hx).map Y = q := by
  ext y
  rw [map_fiberCond_apply, h y, mul_right_comm,
    ENNReal.mul_inv_cancel hx ((p.map X).apply_ne_top x), one_mul]

private lemma pmfCondEntropy_eq_const_of_map_prod_eq (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (ν : α → PMF β) (c : ℝ)
    (hprod : ∀ (x : α) (y : β), p.map (fun ω ↦ (X ω, Y ω)) (x, y) = p.map X x * ν x y)
    (hent : ∀ x : α, pmfShannonEntropyReal (ν x) / Real.log 2 = c) :
    pmfCondEntropy p Y X = c := by
  rw [pmfCondEntropy_eq_sum_fiberCond]
  have hterm : ∀ x : α,
      (if hx : p.map X x ≠ 0 then
        (p.map X x).toReal * pmfRVEntropy (p.fiberCond X x hx) Y
      else 0) = (p.map X x).toReal * c := fun x ↦ by
    by_cases hx : p.map X x ≠ 0
    · rw [dite_eq_left hx, pmfRVEntropy_def,
        map_fiberCond_eq_of_map_prod_eq p X Y x hx (ν x) (hprod x), hent x]
    · push Not at hx
      rw [dite_eq_right (not_not.mpr hx), hx, ENNReal.toReal_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, (p.map X).sum_toReal_eq_one, one_mul]

private lemma pmfCondMutualInfo_eq_zero_of_map_prod_eq (p : PMF Ω) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (ν : γ → PMF β)
    (hprod : ∀ (z : γ) (x : α) (y : β),
      p.map (fun ω ↦ ((Z ω, X ω), Y ω)) ((z, x), y) =
        p.map (fun ω ↦ (Z ω, X ω)) (z, x) * ν z y) :
    pmfCondMutualInfo p X Y Z = 0 := by
  refine pmfCondMutualInfo_eq_zero_of_fiber_indep p X Y Z fun z hz ↦ ?_
  set pz := p.fiberCond Z z hz
  have hjoint : pz.map (fun ω ↦ (X ω, Y ω)) =
      channelJointPMF (pz.map X) (fun _ ↦ ν z) := by
    ext ⟨x, y⟩
    rw [map_prod_fiberCond_apply p X Y Z z hz x y, hprod z x y, mul_right_comm,
      ← map_fiberCond_apply p Z X z hz x, channelJointPMF_apply]
  have hY : pz.map Y = ν z := by
    have h1 : (pz.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = pz.map Y := by
      rw [PMF.map_comp]; rfl
    rw [← h1, hjoint, map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]
  rw [hY]; exact hjoint

private lemma pmfMutualInfo_eq_map_prod (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfo p X Y = pmfMutualInfo (p.map fun ω ↦ (X ω, Y ω)) Prod.fst Prod.snd := by
  rw [pmfMutualInfo_def, pmfMutualInfo_def, pmfRVEntropy_def, pmfRVEntropy_def,
    pmfRVEntropy_def, pmfRVEntropy_def, pmfRVEntropy_def, pmfRVEntropy_def,
    PMF.map_comp, PMF.map_comp,
    show (p.map fun ω ↦ (X ω, Y ω)).map (fun z : α × β ↦ (z.1, z.2)) =
      p.map (fun ω ↦ (X ω, Y ω)) from PMF.map_id _]
  rfl

private lemma map_prod_eq_channelJointPMF_of_markov {S T P U : Type*}
    (p : PMF Ω) (Φ : Ω → S) (T_rv : Ω → T) (π : S → P) (W : P → PMF T)
    (hMarkov : p.map (fun ω ↦ (Φ ω, T_rv ω)) = channelJointPMF (p.map Φ) (W ∘ π))
    (f : S → U) (φ : U → P) (hπ : ∀ s, π s = φ (f s)) :
    p.map (fun ω ↦ (f (Φ ω), T_rv ω)) = channelJointPMF (p.map (f ∘ Φ)) (W ∘ φ) := by
  have hcomp : p.map (fun ω ↦ (f (Φ ω), T_rv ω)) =
      (p.map (fun ω ↦ (Φ ω, T_rv ω))).map (fun z : S × T ↦ (f z.1, z.2)) := by
    rw [PMF.map_comp]; rfl
  have hfΦ : p.map (f ∘ Φ) = (p.map Φ).map f := (PMF.map_comp Φ p f).symm
  have hW : W ∘ π = (W ∘ φ) ∘ f := funext fun s ↦ congrArg W (hπ s)
  rw [hcomp, hMarkov, hW, hfΦ, channelJointPMF_def, channelJointPMF_def,
    PMF.map_bind, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  congr 1; funext ω
  dsimp [Function.comp]
  rw [PMF.map_comp]; rfl

private lemma pmfCondEntropy_eq_const_of_markov {S P : Type*}
    (p : PMF Ω) (Φ : Ω → S) (T_rv : Ω → β) (π : S → P) (W : P → PMF β)
    (hMarkov : p.map (fun ω ↦ (Φ ω, T_rv ω)) = channelJointPMF (p.map Φ) (W ∘ π))
    (fZ : S → α) (φ : α → P) (hπ : ∀ s, π s = φ (fZ s)) (c : ℝ)
    (hent : ∀ p₀ : P, pmfShannonEntropyReal (W p₀) / Real.log 2 = c) :
    pmfCondEntropy p T_rv (fZ ∘ Φ) = c := by
  have hjoint := map_prod_eq_channelJointPMF_of_markov p Φ T_rv π W hMarkov fZ φ hπ
  refine pmfCondEntropy_eq_const_of_map_prod_eq p (fZ ∘ Φ) T_rv (W ∘ φ) c
    (fun x y ↦ ?_) (fun x ↦ hent (φ x))
  change (p.map fun ω ↦ (fZ (Φ ω), T_rv ω)) (x, y) = _
  rw [hjoint, channelJointPMF_apply]

private lemma pmfCondMutualInfo_eq_zero_of_markov {S P : Type*}
    (p : PMF Ω) (Φ : Ω → S) (T_rv : Ω → β) (π : S → P) (W : P → PMF β)
    (hMarkov : p.map (fun ω ↦ (Φ ω, T_rv ω)) = channelJointPMF (p.map Φ) (W ∘ π))
    (fX : S → α) (fZ : S → γ) (φ : γ → P) (hπ : ∀ s, π s = φ (fZ s)) :
    pmfCondMutualInfo p (fX ∘ Φ) T_rv (fZ ∘ Φ) = 0 := by
  have hjoint := map_prod_eq_channelJointPMF_of_markov p Φ T_rv π W hMarkov
    (fun s ↦ (fZ s, fX s)) (fun zx : γ × α ↦ φ zx.1) (fun s ↦ hπ s)
  refine pmfCondMutualInfo_eq_zero_of_map_prod_eq p (fX ∘ Φ) T_rv (fZ ∘ Φ) (W ∘ φ)
    fun z x y ↦ ?_
  change (p.map fun ω ↦ ((fZ (Φ ω), fX (Φ ω)), T_rv ω)) ((z, x), y) = _
  rw [hjoint, channelJointPMF_apply]; rfl

end InformationCalculusHelpers

/-! ### Section 3.3 (Part 1): Decode-Forward Rate Upper Bound $R_{\mathrm{DF}} \le 1 - h_2(1/4)$ -/

/-- Under `relaySingleLetterPMF pInput counterexampleRelayChannel`, the first destination output
coordinate $Y_{d,1}$ equals the second source input coordinate $B = X_{s,2}$ everywhere on the
support. -/
theorem fst_yd_eq_snd_xs_of_mem_support_relaySingleLetterPMF
    (pInput : PMF ((Bool × Bool) × Bool))
    {ω : (Bool × Bool) × Bool × Bool × (Bool × Bool)}
    (hω : ω ∈ (relaySingleLetterPMF pInput counterexampleRelayChannel).support) :
    ω.2.2.2.1 = ω.1.2 := by
  rcases ω with ⟨⟨a, b⟩, xr, yr, ⟨b', z⟩⟩
  rw [PMF.mem_support_iff, relaySingleLetterPMF_apply,
    counterexampleRelayChannel_apply] at hω
  by_contra hne
  rw [ite_eq_right hne, mul_zero] at hω
  exact hω rfl

private lemma map_input_yr_relaySingleLetterPMF (pInput : PMF ((Bool × Bool) × Bool)) :
    (relaySingleLetterPMF pInput counterexampleRelayChannel).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) =
    channelJointPMF pInput (fun x ↦ bscQuarter x.1.1) := by
  rw [relaySingleLetterPMF_def, channelJointPMF_def, PMF.map_bind]
  congr 1; funext ⟨⟨a, b⟩, xr⟩
  have h1 : ((counterexampleRelayChannel ((a, b), xr)).map
      (fun y : Bool × (Bool × Bool) ↦ ((a, b), xr, y.1, y.2))).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) =
      ((counterexampleRelayChannel ((a, b), xr)).map Prod.fst).map
        (Prod.mk ((a, b), xr)) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, map_fst_counterexampleRelayChannel]

private lemma map_input_z_relaySingleLetterPMF (pInput : PMF ((Bool × Bool) × Bool)) :
    (relaySingleLetterPMF pInput counterexampleRelayChannel).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.2.2)) =
    channelJointPMF pInput (fun x ↦ bscQuarter x.2) := by
  rw [relaySingleLetterPMF_def, channelJointPMF_def, PMF.map_bind]
  congr 1; funext ⟨⟨a, b⟩, xr⟩
  have h1 : ((counterexampleRelayChannel ((a, b), xr)).map
      (fun y : Bool × (Bool × Bool) ↦ ((a, b), xr, y.1, y.2))).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.2.2)) =
      ((counterexampleRelayChannel ((a, b), xr)).map (fun y ↦ y.2.2)).map
        (Prod.mk ((a, b), xr)) := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, map_snd_snd_counterexampleRelayChannel]

/-- Conditional entropy $H(Y_r \mid X_s, X_r) = h_2(1/4)$ under the single-letter joint law of
`counterexampleRelayChannel` (Section 3.3, lines 309–311). -/
theorem pmfCondEntropy_yr_given_input_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) :
    pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) =
    binaryEntropyQuarter := by
  set p := relaySingleLetterPMF pInput counterexampleRelayChannel
  have hMarkov : p.map (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) =
      channelJointPMF (p.map (fun ω ↦ (ω.1, ω.2.1)))
        (bscQuarter ∘ fun x : (Bool × Bool) × Bool ↦ x.1.1) := by
    rw [map_input_relaySingleLetterPMF]; exact map_input_yr_relaySingleLetterPMF pInput
  exact pmfCondEntropy_eq_const_of_markov p (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.1)
    (fun x ↦ x.1.1) bscQuarter hMarkov id (fun x ↦ x.1.1) (fun _ ↦ rfl)
    binaryEntropyQuarter pmfEntropyBase_two_bscQuarter

/-- First decode-forward mutual information upper bound (Section 3.3, lines 308–312):
for every input distribution `pInput` on `counterexampleRelayChannel`,
$$I(A, B; Y_r \mid X_r) \le 1 - h_2(1/4).$$ -/
theorem pmfCondMutualInfo_xs_yr_given_xr_counterexample_le
    (pInput : PMF ((Bool × Bool) × Bool)) :
    pmfCondMutualInfo (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
    1 - binaryEntropyQuarter := by
  set p := relaySingleLetterPMF pInput counterexampleRelayChannel
  rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_def,
    pmfCondEntropy_yr_given_input_counterexample]
  have h1 : pmfCondEntropy p (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfRVEntropy p (fun ω ↦ ω.2.2.1) :=
    pmfCondEntropy_le_pmfRVEntropy p _ _
  have h2 : pmfRVEntropy p (fun ω ↦ ω.2.2.1) ≤ 1 :=
    pmfRVEntropy_bool_le_one p _
  linarith

/-- Conditional entropy $H(Y_d \mid X_s, X_r) = h_2(1/4)$ under the single-letter joint law of
`counterexampleRelayChannel` (Section 3.3, lines 316–319). -/
theorem pmfCondEntropy_yd_given_input_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) :
    pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ ω.2.2.2) (fun ω ↦ (ω.1, ω.2.1)) =
    binaryEntropyQuarter := by
  have hcongr :
      pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
        (fun ω ↦ ω.2.2.2) (fun ω ↦ (ω.1, ω.2.1)) =
      pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
        (fun ω ↦ (ω.1.2, ω.2.2.2.2)) (fun ω ↦ (ω.1, ω.2.1)) :=
    pmfCondEntropy_congr (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (X₁ := fun ω ↦ ω.2.2.2) (X₂ := fun ω ↦ (ω.1.2, ω.2.2.2.2))
      (Y₁ := fun ω ↦ (ω.1, ω.2.1)) (Y₂ := fun ω ↦ (ω.1, ω.2.1))
      (fun _ hω ↦ Prod.ext (fst_yd_eq_snd_xs_of_mem_support_relaySingleLetterPMF pInput hω) rfl)
      (fun _ _ ↦ rfl)
  have hMarkov :
      (relaySingleLetterPMF pInput counterexampleRelayChannel).map
        (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.2.2)) =
      channelJointPMF
        ((relaySingleLetterPMF pInput counterexampleRelayChannel).map (fun ω ↦ (ω.1, ω.2.1)))
        (bscQuarter ∘ fun x : (Bool × Bool) × Bool ↦ x.2) := by
    rw [map_input_relaySingleLetterPMF]; exact map_input_z_relaySingleLetterPMF pInput
  have hZ_val :
      pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
        (fun ω ↦ ω.2.2.2.2) (fun ω ↦ (ω.1, ω.2.1)) =
      binaryEntropyQuarter :=
    pmfCondEntropy_eq_const_of_markov (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)
      (fun x ↦ x.2) bscQuarter hMarkov id (fun x ↦ x.2) (fun _ ↦ rfl)
      binaryEntropyQuarter pmfEntropyBase_two_bscQuarter
  have hB0 :
      pmfCondEntropy (relaySingleLetterPMF pInput counterexampleRelayChannel)
        (fun ω ↦ ω.1.2) (fun ω ↦ (ω.2.2.2.2, ω.1, ω.2.1)) = 0 :=
    pmfCondEntropy_of_determined (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ ω.1.2) (fun ω ↦ (ω.2.2.2.2, ω.1, ω.2.1))
      (fun x ↦ x.2.1.2) (fun _ _ ↦ rfl)
  rw [hcongr, pmfCondEntropy_prod_left, hZ_val, hB0, add_zero]

/-- Second decode-forward mutual information upper bound (Section 3.3, lines 315–320):
for every input distribution `pInput` on `counterexampleRelayChannel`,
$$I(A, B, X_r; B, Z) \le 2 - h_2(1/4).$$ -/
theorem pmfMutualInfo_input_yd_counterexample_le
    (pInput : PMF ((Bool × Bool) × Bool)) :
    pmfMutualInfo (relaySingleLetterPMF pInput counterexampleRelayChannel)
      (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2) ≤
    2 - binaryEntropyQuarter := by
  rw [pmfMutualInfo_eq_sub_pmfCondEntropy_right,
    pmfCondEntropy_yd_given_input_counterexample]
  generalize relaySingleLetterPMF pInput counterexampleRelayChannel = p
  have h1 : pmfRVEntropy p (fun ω ↦ ω.2.2.2) ≤
      pmfRVEntropy p (fun ω ↦ ω.2.2.2.1) + pmfRVEntropy p (fun ω ↦ ω.2.2.2.2) :=
    pmfRVEntropy_prod_le_add p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.2.2)
  have h2 : pmfRVEntropy p (fun ω ↦ ω.2.2.2.1) ≤ 1 := pmfRVEntropy_bool_le_one p _
  have h3 : pmfRVEntropy p (fun ω ↦ ω.2.2.2.2) ≤ 1 := pmfRVEntropy_bool_le_one p _
  linarith

/-- **Decode-forward rate upper bound for $\mathcal R$** (Section 3.3, line 323):
$$R_{\mathrm{DF}}(\mathcal R) \le 1 - h_2(1/4).$$ -/
theorem decodeForwardRate_counterexampleRelayChannel_le :
    decodeForwardRate counterexampleRelayChannel ≤ 1 - binaryEntropyQuarter := by
  refine decodeForwardRate_le_of_forall_le counterexampleRelayChannel
    one_sub_binaryEntropyQuarter_pos.le fun pInput ↦ ?_
  exact (min_le_left _ _).trans (pmfCondMutualInfo_xs_yr_given_xr_counterexample_le pInput)

/-! ### Section 3.3 (Part 2): Compress-Forward Independences and Constraint Simplification -/

section CompressForwardAnalysis

variable {Yhat : Type*} [Fintype Yhat]

omit [Fintype Yhat] in
/-- Under `relayCompressionJointPMF pInput counterexampleRelayChannel K`, the first destination
output coordinate $Y_{d,1}$ equals the second source input coordinate $B = X_{s,2}$ everywhere on
the support. -/
theorem fst_yd_eq_snd_xs_of_mem_support_relayCompressionJointPMF
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat)
    {ω : (Bool × Bool) × Bool × Bool × Yhat × (Bool × Bool)}
    (hω : ω ∈ (relayCompressionJointPMF pInput counterexampleRelayChannel K).support) :
    ω.2.2.2.2.1 = ω.1.2 := by
  rcases ω with ⟨⟨a, b⟩, xr, yr, yhat, ⟨b', z⟩⟩
  rw [PMF.mem_support_iff, relayCompressionJointPMF_apply,
    counterexampleRelayChannel_apply] at hω
  by_contra hne
  rw [ite_eq_right hne, zero_mul, mul_zero] at hω
  exact hω rfl

omit [Fintype Yhat] in
private lemma map_input_relayCompressionJointPMF
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ (ω.1, ω.2.1)) = pInput := by
  have h1 : (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ (ω.1, ω.2.1)) =
      ((relayCompressionJointPMF pInput counterexampleRelayChannel K).map
        (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.2))).map (fun ω ↦ (ω.1, ω.2.1)) := by
    rw [PMF.map_comp]; rfl
  rw [h1, map_dropYhat_relayCompressionJointPMF, map_input_relaySingleLetterPMF]

omit [Fintype Yhat] in
private lemma map_stageA_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) =
    channelJointPMF
      ((relayCompressionJointPMF pInput counterexampleRelayChannel K).map
        (fun ω ↦ (ω.1, ω.2.1)))
      (bscQuarter ∘ fun x : (Bool × Bool) × Bool ↦ x.1.1) := by
  rw [map_input_relayCompressionJointPMF]
  have h1 : (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) =
      ((relayCompressionJointPMF pInput counterexampleRelayChannel K).map
        (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.2))).map
        (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)) := by
    rw [PMF.map_comp]; rfl
  rw [h1, map_dropYhat_relayCompressionJointPMF]
  exact map_input_yr_relaySingleLetterPMF pInput

omit [Fintype Yhat] in
private lemma map_stageB_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1)) =
    channelJointPMF
      ((relayCompressionJointPMF pInput counterexampleRelayChannel K).map
        (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1)))
      ((fun yx : Bool × Bool ↦ K yx.1 yx.2) ∘
        fun s : ((Bool × Bool) × Bool) × Bool ↦ (s.2, s.1.2)) := by
  rw [map_stageA_counterexample, map_input_relayCompressionJointPMF,
    relayCompressionJointPMF_def, channelJointPMF_def, channelJointPMF_def,
    PMF.map_bind, PMF.bind_bind]
  congr 1; funext ⟨⟨a, b⟩, xr⟩
  rw [counterexampleRelayChannel_def]
  dsimp only [Function.comp_apply]
  rw [PMF.bind_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext yr
  rw [PMF.bind_map, PMF.map_bind]
  dsimp only [Function.comp_apply]
  have hconst : (fun z : Bool ↦
      ((K yr xr).map (fun yhat ↦ ((a, b), xr, yr, yhat, (b, z)))).map
        (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1))) =
      fun _ : Bool ↦ (K yr xr).map (Prod.mk (((a, b), xr), yr)) := by
    funext z
    rw [PMF.map_comp]; rfl
  rw [hconst, PMF.bind_const]

omit [Fintype Yhat] in
private lemma map_stageC_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ ((((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1), ω.2.2.2.2.2)) =
    channelJointPMF
      ((relayCompressionJointPMF pInput counterexampleRelayChannel K).map
        (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1)))
      (bscQuarter ∘ fun s : (((Bool × Bool) × Bool) × Bool) × Yhat ↦ s.1.1.2) := by
  rw [map_stageB_counterexample, map_stageA_counterexample, map_input_relayCompressionJointPMF,
    relayCompressionJointPMF_def, channelJointPMF_def, channelJointPMF_def, channelJointPMF_def,
    PMF.map_bind, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext ⟨⟨a, b⟩, xr⟩
  rw [counterexampleRelayChannel_def]
  dsimp only [Function.comp_apply]
  rw [PMF.bind_bind, PMF.map_bind, PMF.bind_map]
  congr 1; funext yr
  rw [PMF.bind_map, PMF.map_bind]
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map]
  have h1 : (fun z : Bool ↦
      ((K yr xr).map (fun yhat ↦ ((a, b), xr, yr, yhat, (b, z)))).map
        (fun ω ↦ ((((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1), ω.2.2.2.2.2))) =
      fun z : Bool ↦
        (K yr xr).map (fun yhat ↦ (((((a, b), xr), yr), yhat), z)) := by
    funext z; rw [PMF.map_comp]; rfl
  rw [h1]
  exact PMF.bind_comm (bscQuarter xr) (K yr xr)
    (fun z yhat ↦ PMF.pure (((((a, b), xr), yr), yhat), z))

/-- Conditional independence $I(A, B; Z \mid (\hat{Y}_r, B), X_r) = 0$ from Eq. (10)
(`\label{eq: markov 1}`, $Z \perp (A, B, Y_r, \hat{Y}_r) \mid X_r$, used in line 354). -/
theorem pmfCondMutualInfo_xs_z_given_yhat_b_xr_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ((ω.2.2.2.1, ω.1.2), ω.2.1)) = 0 :=
  pmfCondMutualInfo_eq_zero_of_markov
    (relayCompressionJointPMF pInput counterexampleRelayChannel K)
    (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1)) (fun ω ↦ ω.2.2.2.2.2)
    (fun s ↦ s.1.1.2) bscQuarter (map_stageC_counterexample pInput K)
    (fun s ↦ s.1.1.1) (fun s ↦ ((s.2, s.1.1.1.2), s.1.1.2)) (fun z ↦ z.2) (fun _ ↦ rfl)

/-- Conditional independence $I(\hat{Y}_r; Z \mid B, X_r) = 0$ from Eq. (10)
(`\label{eq: markov 1}`, $Z \perp (A, B, Y_r, \hat{Y}_r) \mid X_r$, used in line 368). -/
theorem pmfCondMutualInfo_yhat_z_given_b_xr_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
      (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ (ω.1.2, ω.2.1)) = 0 :=
  pmfCondMutualInfo_eq_zero_of_markov
    (relayCompressionJointPMF pInput counterexampleRelayChannel K)
    (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1)) (fun ω ↦ ω.2.2.2.2.2)
    (fun s ↦ s.1.1.2) bscQuarter (map_stageC_counterexample pInput K)
    (fun s ↦ s.2) (fun s ↦ (s.1.1.1.2, s.1.1.2)) (fun z ↦ z.2) (fun _ ↦ rfl)

omit [Fintype Yhat] in
/-- Conditional entropy $H(Z \mid B, X_r) = h_2(1/4)$ from Eq. (10)
(`\label{eq: markov 1}`, used in lines 407–409). -/
theorem pmfCondEntropy_z_given_b_xr_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    pmfCondEntropy (relayCompressionJointPMF pInput counterexampleRelayChannel K)
      (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ (ω.1.2, ω.2.1)) =
    binaryEntropyQuarter :=
  pmfCondEntropy_eq_const_of_markov
    (relayCompressionJointPMF pInput counterexampleRelayChannel K)
    (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1)) (fun ω ↦ ω.2.2.2.2.2)
    (fun s ↦ s.1.1.2) bscQuarter (map_stageC_counterexample pInput K)
    (fun s ↦ (s.1.1.1.2, s.1.1.2)) (fun z ↦ z.2) (fun _ ↦ rfl)
    binaryEntropyQuarter pmfEntropyBase_two_bscQuarter

/-- Conditional independence $I(\hat{Y}_r; B \mid Y_r, X_r) = 0$ from Eq. (11)
(`\label{eq: markov 2}`, $\hat{Y}_r \perp (A, B) \mid (Y_r, X_r)$, used in line 361). -/
theorem pmfCondMutualInfo_yhat_b_given_yr_xr_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
      (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.1.2) (fun ω ↦ (ω.2.2.1, ω.2.1)) = 0 := by
  rw [pmfCondMutualInfo_comm]
  exact pmfCondMutualInfo_eq_zero_of_markov
    (relayCompressionJointPMF pInput counterexampleRelayChannel K)
    (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1))
    (fun ω ↦ ω.2.2.2.1)
    (fun s ↦ (s.2, s.1.2))
    (fun yx : Bool × Bool ↦ K yx.1 yx.2)
    (map_stageB_counterexample pInput K)
    (fun s ↦ s.1.1.2)
    (fun s ↦ (s.2, s.1.2))
    id
    (fun _ ↦ rfl)

/-- **Objective function decomposition** (Section 3.3, Eq. (12), lines 354–357):
$$I(A, B; \hat{Y}_r, Y_d \mid X_r) = H(B \mid X_r) + I(A; \hat{Y}_r \mid B, X_r).$$ -/
theorem pmfCondMutualInfo_objective_rewrite_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
        (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) =
      pmfCondEntropy (relayCompressionJointPMF pInput counterexampleRelayChannel K)
        (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.1) +
        pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
          (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) := by
  have hxs_z : pmfCondMutualInfo (relayCompressionJointPMF pInput counterexampleRelayChannel K)
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ((ω.2.2.2.1, ω.1.2), ω.2.1)) = 0 :=
    pmfCondMutualInfo_xs_z_given_yhat_b_xr_counterexample pInput K
  have hsupp : ∀ ω ∈ (relayCompressionJointPMF pInput counterexampleRelayChannel K).support,
      ω.2.2.2.2.1 = ω.1.2 :=
    fun _ hω ↦ fst_yd_eq_snd_xs_of_mem_support_relayCompressionJointPMF pInput K hω
  generalize relayCompressionJointPMF pInput counterexampleRelayChannel K = p at hxs_z hsupp ⊢
  have hyd : pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.1)
        (fun ω ↦ (ω.2.2.2.1, (ω.1.2, ω.2.2.2.2.2))) (fun ω ↦ ω.2.1) :=
    pmfCondMutualInfo_congr p (fun _ _ ↦ rfl)
      (fun ω hω ↦ Prod.ext rfl (Prod.ext (hsupp ω hω) rfl))
      (fun _ _ ↦ rfl)
  have hassoc : pmfCondMutualInfo p (fun ω ↦ ω.1)
        (fun ω ↦ (ω.2.2.2.1, (ω.1.2, ω.2.2.2.2.2))) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.1)
        (fun ω ↦ ((ω.2.2.2.1, ω.1.2), ω.2.2.2.2.2)) (fun ω ↦ ω.2.1) :=
    pmfCondMutualInfo_comp_equiv_right p (fun ω ↦ ω.1)
      (fun ω ↦ ((ω.2.2.2.1, ω.1.2), ω.2.2.2.2.2)) (fun ω ↦ ω.2.1)
      (Equiv.prodAssoc Yhat Bool Bool)
  rw [hyd, hassoc, pmfCondMutualInfo_prod_right, hxs_z, add_zero]
  have hcomm : pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.1.2)) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.1.2, ω.2.2.2.1)) (fun ω ↦ ω.2.1) :=
    (pmfCondMutualInfo_comp_equiv_right p (fun ω ↦ ω.1)
      (fun ω ↦ (ω.2.2.2.1, ω.1.2)) (fun ω ↦ ω.2.1) (Equiv.prodComm Yhat Bool)).symm
  rw [hcomm, pmfCondMutualInfo_prod_right]
  congr 1
  · rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_def]
    have hdet : pmfCondEntropy p (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1, ω.2.1)) = 0 :=
      pmfCondEntropy_of_determined p (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1, ω.2.1))
        (fun x ↦ x.1.2) (fun _ _ ↦ rfl)
    rw [hdet, sub_zero]
  · rw [pmfCondMutualInfo_comm p (fun ω ↦ ω.1), pmfCondMutualInfo_comm p (fun ω ↦ ω.1.1),
      pmfCondMutualInfo_def, pmfCondMutualInfo_def]
    congr 1
    let f : Bool × (Bool × Bool) → (Bool × Bool) × (Bool × Bool) :=
      fun z ↦ ((z.1, z.2.1), z.2)
    have hinj : Function.Injective f :=
      fun ⟨a₁, ⟨b₁, xr₁⟩⟩ ⟨a₂, ⟨b₂, xr₂⟩⟩ h ↦
        Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2
    have hcomp_eq : (fun ω : (Bool × Bool) × Bool × Bool × Yhat × (Bool × Bool) ↦
        (ω.1, (ω.1.2, ω.2.1))) = f ∘ (fun ω ↦ (ω.1.1, (ω.1.2, ω.2.1))) := rfl
    rw [hcomp_eq]
    exact pmfCondEntropy_comp_injective_right p (fun ω ↦ ω.2.2.2.1)
      (fun ω ↦ (ω.1.1, (ω.1.2, ω.2.1))) hinj

/-- **Constraint left-hand side decomposition** (Section 3.3, lines 360–364):
$$I(\hat{Y}_r; Y_r \mid X_r) = I(\hat{Y}_r; B \mid X_r) + I(\hat{Y}_r; Y_r \mid B, X_r).$$ -/
theorem pmfCondMutualInfo_constraint_lhs_rewrite_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.1) +
        pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) := by
  intro p
  have h1 : pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.2.2.1, ω.1.2)) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) := by
    rw [pmfCondMutualInfo_prod_right,
      pmfCondMutualInfo_yhat_b_given_yr_xr_counterexample pInput K, add_zero]
  have h2 : pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.2.2.1, ω.1.2)) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.1.2, ω.2.2.1)) (fun ω ↦ ω.2.1) :=
    (pmfCondMutualInfo_comp_equiv_right p (fun ω ↦ ω.2.2.2.1)
      (fun ω ↦ (ω.2.2.1, ω.1.2)) (fun ω ↦ ω.2.1) (Equiv.prodComm Bool Bool)).symm
  rw [← h1, h2, pmfCondMutualInfo_prod_right]

/-- **Constraint right-hand side decomposition** (Section 3.3, lines 366–370):
$$I(\hat{Y}_r, X_r; Y_d) = I(X_r; Y_d) + I(\hat{Y}_r; B \mid X_r).$$ -/
theorem pmfMutualInfo_constraint_rhs_rewrite_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    pmfMutualInfo p (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2) =
      pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) +
        pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.1) := by
  intro p
  rw [pmfMutualInfo_prod_left]
  congr 1
  have hyd : pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.2.2) (fun ω ↦ ω.2.1) =
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1)
        (fun ω ↦ (ω.1.2, ω.2.2.2.2.2)) (fun ω ↦ ω.2.1) :=
    pmfCondMutualInfo_congr p (fun _ _ ↦ rfl)
      (fun ω hω ↦ Prod.ext
        (fst_yd_eq_snd_xs_of_mem_support_relayCompressionJointPMF pInput K hω) rfl)
      (fun _ _ ↦ rfl)
  rw [hyd, pmfCondMutualInfo_prod_right,
    pmfCondMutualInfo_yhat_z_given_b_xr_counterexample pInput K, add_zero]

/-- **Simplified compress-forward constraint equivalence** (Section 3.3, Eq. (13), lines
371–374): subtracting $I(\hat{Y}_r; B \mid X_r)$ from both
sides simplifies $I(\hat{Y}_r; Y_r \mid X_r) \le I(\hat{Y}_r, X_r; Y_d)$ to
$$I(\hat{Y}_r; Y_r \mid B, X_r) \le I(X_r; Y_d).$$ -/
theorem constraint_simplified_iff_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    (pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfMutualInfo p (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)) ↔
    (pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) ≤
      pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2)) := by
  intro p
  rw [pmfCondMutualInfo_constraint_lhs_rewrite_counterexample pInput K,
    pmfMutualInfo_constraint_rhs_rewrite_counterexample pInput K]
  constructor <;> intro h <;> linarith

/-! ### Section 3.3 (Part 3): Post-SDPI Conditional Contraction and Relaxation Upper Bound -/

omit [Fintype Yhat] in
/-- On each positive-probability fiber $(B, X_r) = (b, x_r)$ of
`p = relayCompressionJointPMF pInput counterexampleRelayChannel K`, the conditional joint law of
$(A, Y_r, \hat{Y}_r)$ is the Markov triple `markovTriplePMF p_A bscQuarter (fun yr ↦ K yr xr)`
(Section 3.3, lines 388–392). -/
theorem map_fiberCond_bx_markovTriple_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat)
    (bx : Bool × Bool)
    (hbx : (relayCompressionJointPMF pInput counterexampleRelayChannel K).map
      (fun ω ↦ (ω.1.2, ω.2.1)) bx ≠ 0) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    let p_bx := p.fiberCond (fun ω ↦ (ω.1.2, ω.2.1)) bx hbx
    p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.1, ω.2.2.2.1)) =
      markovTriplePMF (p_bx.map (fun ω ↦ ω.1.1)) bscQuarter (fun yr ↦ K yr bx.2) := by
  intro p p_bx
  have hStepB := map_prod_eq_channelJointPMF_of_markov p
    (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1))
    (fun ω ↦ ω.2.2.2.1)
    (fun s ↦ (s.2, s.1.2))
    (fun yx : Bool × Bool ↦ K yx.1 yx.2)
    (map_stageB_counterexample pInput K)
    (fun s ↦ (((s.1.1.2, s.1.2), s.1.1.1), s.2))
    (fun z : ((Bool × Bool) × Bool) × Bool ↦ (z.2, z.1.1.2))
    (fun _ ↦ rfl)
  have hStepA := map_prod_eq_channelJointPMF_of_markov p
    (fun ω ↦ (ω.1, ω.2.1))
    (fun ω ↦ ω.2.2.1)
    (fun s ↦ s.1.1)
    bscQuarter
    (map_stageA_counterexample pInput K)
    (fun s ↦ ((s.1.2, s.2), s.1.1))
    (fun z : (Bool × Bool) × Bool ↦ z.2)
    (fun _ ↦ rfl)
  ext ⟨a, yr, yhat⟩
  rw [map_triple_fiberCond_apply p (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1)
      (fun ω ↦ (ω.1.2, ω.2.1)) bx hbx a yr yhat,
    markovTriplePMF_apply]
  have hB_eval : p.map (fun ω ↦ ((((ω.1.2, ω.2.1), ω.1.1), ω.2.2.1), ω.2.2.2.1))
      (((bx, a), yr), yhat) =
      p.map (fun ω ↦ (((ω.1.2, ω.2.1), ω.1.1), ω.2.2.1)) ((bx, a), yr) * K yr bx.2 yhat := by
    rw [hStepB, channelJointPMF_apply]; rfl
  have hA_eval : p.map (fun ω ↦ (((ω.1.2, ω.2.1), ω.1.1), ω.2.2.1)) ((bx, a), yr) =
      p.map (fun ω ↦ ((ω.1.2, ω.2.1), ω.1.1)) (bx, a) * bscQuarter a yr := by
    rw [hStepA, channelJointPMF_apply]; rfl
  rw [hB_eval, hA_eval,
    show p.map (fun ω ↦ ((ω.1.2, ω.2.1), ω.1.1)) (bx, a) * bscQuarter a yr * K yr bx.2 yhat *
        (p.map (fun ω ↦ (ω.1.2, ω.2.1)) bx)⁻¹ =
      (p.map (fun ω ↦ ((ω.1.2, ω.2.1), ω.1.1)) (bx, a) *
        (p.map (fun ω ↦ (ω.1.2, ω.2.1)) bx)⁻¹) * bscQuarter a yr * K yr bx.2 yhat by ring,
    ← map_fiberCond_apply p (fun ω ↦ (ω.1.2, ω.2.1)) (fun ω ↦ ω.1.1) bx hbx a]

/-- **Post-SDPI conditional contraction inequality on $\mathcal R$** (Section 3.3, Eq. (14),
lines 393–399):
$$I(A; \hat{Y}_r \mid B, X_r) \le \frac{1}{4} I(Y_r; \hat{Y}_r \mid B, X_r).$$ -/
theorem pmfCondMutualInfo_a_yhat_le_quarter_yr_yhat_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    pmfCondMutualInfo p (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) ≤
      (1 / 4 : ℝ) *
        pmfCondMutualInfo p (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) := by
  intro p
  rw [pmfCondMutualInfo_eq_sum_fiberCond, pmfCondMutualInfo_eq_sum_fiberCond, Finset.mul_sum]
  refine Finset.sum_le_sum fun bx _ ↦ ?_
  by_cases hbx : p.map (fun ω ↦ (ω.1.2, ω.2.1)) bx ≠ 0
  · rw [dite_eq_left hbx, dite_eq_left hbx, mul_left_comm (1 / 4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    set p_bx := p.fiberCond (fun ω ↦ (ω.1.2, ω.2.1)) bx hbx
    set pA := p_bx.map (fun ω ↦ ω.1.1)
    set V : DiscreteChannel Bool Yhat := fun yr ↦ K yr bx.2
    have htriple : p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.1, ω.2.2.2.1)) =
        markovTriplePMF pA bscQuarter V :=
      map_fiberCond_bx_markovTriple_counterexample pInput K bx hbx
    have hAU_map : p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.2.1)) =
        channelJointPMF pA (channelComp bscQuarter V) := by
      have h1 : p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.2.1)) =
          (p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.1, ω.2.2.2.1))).map (fun z ↦ (z.1, z.2.2)) := by
        rw [PMF.map_comp]; rfl
      rw [h1, htriple, map_fst_trd_markovTriplePMF]
    have hYU_map : p_bx.map (fun ω ↦ (ω.2.2.1, ω.2.2.2.1)) =
        channelJointPMF (channelOutputPMF pA bscQuarter) V := by
      have h1 : p_bx.map (fun ω ↦ (ω.2.2.1, ω.2.2.2.1)) =
          (p_bx.map (fun ω ↦ (ω.1.1, ω.2.2.1, ω.2.2.2.1))).map (fun z ↦ (z.2.1, z.2.2)) := by
        rw [PMF.map_comp]; rfl
      rw [h1, htriple, map_snd_trd_markovTriplePMF]
    have hAU_mi : pmfMutualInfo p_bx (fun ω ↦ ω.1.1) (fun ω ↦ ω.2.2.2.1) =
        channelMutualInfo pA (channelComp bscQuarter V) := by
      rw [pmfMutualInfo_eq_map_prod, hAU_map, pmfMutualInfo_channelJointPMF]
    have hYU_mi : pmfMutualInfo p_bx (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1) =
        channelMutualInfo (channelOutputPMF pA bscQuarter) V := by
      rw [pmfMutualInfo_eq_map_prod, hYU_map, pmfMutualInfo_channelJointPMF]
    rw [hAU_mi, hYU_mi, bscQuarter_def]
    exact channelMutualInfo_channelComp_binarySymmetricChannel_quarter_le
      (by norm_num) (by norm_num) pA V
  · rw [dite_eq_right hbx, dite_eq_right hbx, mul_zero]

/-- **Upper bound on the relaxed compress-forward objective for $\mathcal R$**
(Section 3.3, lines 403–411): for any input distribution `pInput` and compression kernel `K`
satisfying the relaxed constraint $I(\hat{Y}_r; Y_r \mid X_r) \le I(\hat{Y}_r, X_r; Y_d)$,
$$I(A, B; \hat{Y}_r, Y_d \mid X_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem pmfCondMutualInfo_objective_le_of_constraint_counterexample
    (pInput : PMF ((Bool × Bool) × Bool)) (K : Bool → Bool → PMF Yhat)
    (hconstr :
      let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfMutualInfo p (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)) :
    let p := relayCompressionJointPMF pInput counterexampleRelayChannel K
    pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤
      5 / 4 - binaryEntropyQuarter / 4 := by
  intro p
  have hobj := pmfCondMutualInfo_objective_rewrite_counterexample pInput K
  have hsdpi := pmfCondMutualInfo_a_yhat_le_quarter_yr_yhat_counterexample pInput K
  have hsimp := (constraint_simplified_iff_counterexample pInput K).mp hconstr
  have hcomm_yr : pmfCondMutualInfo p (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1)
      (fun ω ↦ (ω.1.2, ω.2.1)) =
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1.2, ω.2.1)) :=
    pmfCondMutualInfo_comm p _ _ _
  have hHB_cond : pmfCondEntropy p (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.1) =
      pmfRVEntropy p (fun ω ↦ ω.1.2) - pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.1.2) := by
    rw [pmfMutualInfo_comm, pmfMutualInfo_eq_sub_pmfCondEntropy]; ring
  have hIXrYd : pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) =
      pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.1.2) +
        (pmfCondEntropy p (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ω.1.2) - binaryEntropyQuarter) := by
    have hyd : pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) =
        pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ (ω.1.2, ω.2.2.2.2.2)) :=
      pmfMutualInfo_congr p (fun _ _ ↦ rfl)
        (fun ω hω ↦ Prod.ext
          (fst_yd_eq_snd_xs_of_mem_support_relayCompressionJointPMF pInput K hω) rfl)
    rw [hyd, pmfMutualInfo_prod_right]
    congr 1
    rw [pmfCondMutualInfo_comm, pmfCondMutualInfo_def,
      pmfCondEntropy_prod_comm_right p (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1.2),
      pmfCondEntropy_z_given_b_xr_counterexample pInput K]
  have hHB_le : pmfRVEntropy p (fun ω ↦ ω.1.2) ≤ 1 := pmfRVEntropy_bool_le_one p _
  have hIBXr_nonneg : 0 ≤ pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.1.2) :=
    pmfMutualInfo_nonneg p _ _
  have hHZB_le : pmfCondEntropy p (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ω.1.2) ≤ 1 :=
    (pmfCondEntropy_le_pmfRVEntropy p _ _).trans (pmfRVEntropy_bool_le_one p _)
  linarith

/-! ### Section 3.3 (Part 4): Inhabitation of Feasible Sets and Disproof of Theorem 1 -/

/-- On any finite nonempty auxiliary compression alphabet `Yhat`, the uniform independent
compress-forward triplet `T` with uniform input distribution on $((A, B), X_r)$, uniform prior on
`Yhat`, and uniform reverse-compression channel on `Yr = Bool` belongs to both
`uncoordinatedCFFeasibleSet counterexampleRelayChannel Yhat` and
`coordinatedCFFeasibleSet counterexampleRelayChannel Yhat`. -/
def uniformCounterexampleCFTriplet [Nonempty Yhat] :
    CompressForwardTriplet (Bool × Bool) Bool Bool Yhat :=
  CompressForwardTriplet.ofIndependent
    (PMF.uniformFintype (Bool × Bool))
    (PMF.uniformFintype Bool)
    (fun _ _ ↦ PMF.uniformFintype Bool)
    (fun _ ↦ PMF.uniformFintype Yhat)

@[simp]
private lemma pInput_uniformCounterexampleCFTriplet [Nonempty Yhat] :
    (uniformCounterexampleCFTriplet (Yhat := Yhat)).pInput =
      channelJointPMF (PMF.uniformFintype (Bool × Bool)) (fun _ ↦ PMF.uniformFintype Bool) :=
  rfl

@[simp]
private lemma pRev_uniformCounterexampleCFTriplet [Nonempty Yhat]
    (yhat : Yhat) (xr : Bool) :
    (uniformCounterexampleCFTriplet (Yhat := Yhat)).pRev yhat xr = PMF.uniformFintype Bool :=
  rfl

@[simp]
private lemma pPrior_uniformCounterexampleCFTriplet [Nonempty Yhat] (xr : Bool) :
    (uniformCounterexampleCFTriplet (Yhat := Yhat)).pPrior xr = PMF.uniformFintype Yhat :=
  rfl

private lemma forwardRelayChannel_uniformCounterexampleCFTriplet
    [Nonempty Yhat] (yhat : Yhat) (xr : Bool) :
    forwardRelayChannel counterexampleRelayChannel
      (uniformCounterexampleCFTriplet (Yhat := Yhat)) yhat xr =
      PMF.uniformFintype Bool := by
  set T := uniformCounterexampleCFTriplet (Yhat := Yhat)
  rw [forwardRelayChannel_def]
  by_cases hxr : T.pInput.map Prod.snd xr ≠ 0
  · rw [dite_eq_left hxr]
    ext yr
    apply (ENNReal.toReal_eq_toReal_iff'
      ((((T.pInput.fiberCond Prod.snd xr hxr).bind counterexampleRelayChannel).map
        Prod.fst).apply_ne_top yr)
      ((PMF.uniformFintype Bool).apply_ne_top yr)).mp
    have hmap : ((T.pInput.fiberCond Prod.snd xr hxr).bind counterexampleRelayChannel).map
        Prod.fst =
        (T.pInput.fiberCond Prod.snd xr hxr).bind
          (fun x ↦ bscQuarter x.1.1) := by
      rw [PMF.map_bind]
      congr 1; funext ⟨⟨a, b⟩, xr'⟩
      exact map_fst_counterexampleRelayChannel a b xr'
    have hfiber : T.pInput.fiberCond Prod.snd xr hxr =
        (PMF.uniformFintype (Bool × Bool)).map (fun ab ↦ (ab, xr)) := by
      rw [← PMF.map_id (T.pInput.fiberCond Prod.snd xr hxr)]
      refine map_fiberCond_eq_of_map_prod_eq T.pInput Prod.snd id xr hxr
        ((PMF.uniformFintype (Bool × Bool)).map (fun ab ↦ (ab, xr))) fun ⟨ab, xr'⟩ ↦ ?_
      rw [show T.pInput =
        channelJointPMF (PMF.uniformFintype (Bool × Bool)) (fun _ ↦ PMF.uniformFintype Bool)
        from pInput_uniformCounterexampleCFTriplet,
        map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]
      have h1 : (channelJointPMF (PMF.uniformFintype (Bool × Bool))
          (fun _ ↦ PMF.uniformFintype Bool)).map
          (fun ω : (Bool × Bool) × Bool ↦ (ω.2, ω)) (xr, (ab, xr')) =
          if xr' = xr then
            PMF.uniformFintype Bool xr * PMF.uniformFintype (Bool × Bool) ab
          else 0 := by
        rw [PMF.map_apply, tsum_eq_single (ab, xr')]
        · by_cases hxx : xr' = xr
          · subst hxx; simp [channelJointPMF_apply, mul_comm]
          · have hne : (xr, (ab, xr')) ≠ (xr', (ab, xr')) :=
              fun h ↦ hxx (Prod.mk.inj h).1.symm
            simp [hxx, hne]
        · intro x hx
          have hne : (xr, (ab, xr')) ≠ (x.2, x) := fun h ↦ hx (Prod.mk.inj h).2.symm
          simp [hne]
      have h2 : (PMF.uniformFintype (Bool × Bool)).map (fun ab' ↦ (ab', xr)) (ab, xr') =
          if xr' = xr then PMF.uniformFintype (Bool × Bool) ab else 0 := by
        rw [PMF.map_apply, tsum_eq_single ab]
        · by_cases hxx : xr' = xr
          · subst hxx; simp
          · have hne : (ab, xr') ≠ (ab, xr) := fun h ↦ hxx (Prod.mk.inj h).2
            simp [hxx, hne]
        · intro ab' hab'
          have hne : (ab, xr') ≠ (ab', xr) := fun h ↦ hab' (Prod.mk.inj h).1.symm
          simp [hne]
      dsimp only [id]
      rw [h1, h2]
      split_ifs <;> simp
    rw [hmap, hfiber, PMF.bind_map]
    change (channelOutputPMF (PMF.uniformFintype (Bool × Bool))
      (fun ab : Bool × Bool ↦ bscQuarter ab.1) yr).toReal =
      (PMF.uniformFintype Bool yr).toReal
    rw [toReal_channelOutputPMF_apply, Fintype.sum_prod_type]
    simp_rw [toReal_bscQuarter_apply]
    cases yr <;> simp [PMF.uniformFintype_apply] <;> norm_num
  · rw [dite_eq_right hxr]

private lemma isCorrelated_uniformCounterexampleCFTriplet [Nonempty Yhat] :
    (uniformCounterexampleCFTriplet (Yhat := Yhat)).IsCorrelated counterexampleRelayChannel := by
  intro yhat xr
  rw [forwardRelayChannel_uniformCounterexampleCFTriplet,
    pRev_uniformCounterexampleCFTriplet]

private lemma cfCompressionKernel_uniformCounterexampleCFTriplet [Nonempty Yhat]
    (yr xr : Bool) :
    cfCompressionKernel (uniformCounterexampleCFTriplet (Yhat := Yhat)) yr xr =
      PMF.uniformFintype Yhat := by
  rw [cfCompressionKernel_def,
    show (uniformCounterexampleCFTriplet (Yhat := Yhat)).pPrior =
      (fun _ ↦ PMF.uniformFintype Yhat) from rfl,
    show (uniformCounterexampleCFTriplet (Yhat := Yhat)).pRev =
      (fun _ _ ↦ PMF.uniformFintype Bool) from rfl,
    bayesCompressionKernel_def]
  set joint : PMF (Yhat × Bool) :=
    (PMF.uniformFintype Yhat).bind fun yhat ↦
      (PMF.uniformFintype Bool).map fun yr' ↦ (yhat, yr')
  have hjoint_eq : joint =
      channelJointPMF (PMF.uniformFintype Yhat) (fun _ ↦ PMF.uniformFintype Bool) := rfl
  by_cases hyr : joint.map Prod.snd yr ≠ 0
  · rw [dite_eq_left hyr]
    have hfib : joint.fiberCond Prod.snd yr hyr =
        (PMF.uniformFintype Yhat).map (fun yhat ↦ (yhat, yr)) := by
      rw [← PMF.map_id (joint.fiberCond Prod.snd yr hyr)]
      refine map_fiberCond_eq_of_map_prod_eq joint Prod.snd id yr hyr
        ((PMF.uniformFintype Yhat).map (fun yhat ↦ (yhat, yr))) fun ⟨yhat, yr'⟩ ↦ ?_
      rw [hjoint_eq, map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]
      have h1 : (channelJointPMF (PMF.uniformFintype Yhat)
          (fun _ ↦ PMF.uniformFintype Bool)).map
          (fun z : Yhat × Bool ↦ (z.2, z)) (yr, (yhat, yr')) =
          if yr' = yr then
            PMF.uniformFintype Bool yr * PMF.uniformFintype Yhat yhat
          else 0 := by
        rw [PMF.map_apply, tsum_eq_single (yhat, yr')]
        · by_cases hyy : yr' = yr
          · subst hyy; simp [channelJointPMF_apply, mul_comm]
          · have hne : (yr, (yhat, yr')) ≠ (yr', (yhat, yr')) :=
              fun h ↦ hyy (Prod.mk.inj h).1.symm
            simp [hyy, hne]
        · intro z hz
          have hne : (yr, (yhat, yr')) ≠ (z.2, z) := fun h ↦ hz (Prod.mk.inj h).2.symm
          simp [hne]
      have h2 : (PMF.uniformFintype Yhat).map (fun yhat' ↦ (yhat', yr)) (yhat, yr') =
          if yr' = yr then PMF.uniformFintype Yhat yhat else 0 := by
        rw [PMF.map_apply, tsum_eq_single yhat]
        · by_cases hyy : yr' = yr
          · subst hyy; simp
          · have hne : (yhat, yr') ≠ (yhat, yr) := fun h ↦ hyy (Prod.mk.inj h).2
            simp [hyy, hne]
        · intro yhat' hyhat'
          have hne : (yhat, yr') ≠ (yhat', yr) := fun h ↦ hyhat' (Prod.mk.inj h).1.symm
          simp [hne]
      dsimp only [id]
      rw [h1, h2]
      split_ifs <;> simp
    rw [hfib, PMF.map_comp,
      show Prod.fst ∘ (fun yhat : Yhat ↦ (yhat, yr)) = id from rfl,
      PMF.map_id]
  · rw [dite_eq_right hyr]

private lemma isUncoordinatedCFFeasible_uniformCounterexampleCFTriplet [Nonempty Yhat] :
    IsUncoordinatedCFFeasible counterexampleRelayChannel
      (uniformCounterexampleCFTriplet (Yhat := Yhat)) := by
  set T := uniformCounterexampleCFTriplet (Yhat := Yhat)
  rw [isUncoordinatedCFFeasible_iff]
  have hcor : T.IsCorrelated counterexampleRelayChannel :=
    isCorrelated_uniformCounterexampleCFTriplet
  have hjoint_eq : cfJointPMF counterexampleRelayChannel T =
      forwardJointPMF counterexampleRelayChannel T :=
    cfJointPMF_eq_forwardJointPMF_of_isCorrelated hcor
  refine ⟨CompressForwardTriplet.isIndependent_ofIndependent _ _ _ _,
    by rw [hjoint_eq], ?_⟩
  rw [cfJointPMF_def]
  set p := relayCompressionJointPMF T.pInput counterexampleRelayChannel (cfCompressionKernel T)
  have hlhs0 : pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) = 0 := by
    rw [pmfCondMutualInfo_comm]
    have hStageB := map_stageB_counterexample T.pInput (cfCompressionKernel T)
    have hW_const : ((fun yx : Bool × Bool ↦ cfCompressionKernel T yx.1 yx.2) ∘
        fun s : ((Bool × Bool) × Bool) × Bool ↦ (s.2, s.1.2)) =
        (fun _ : Unit ↦ PMF.uniformFintype Yhat) ∘
          (fun _ : ((Bool × Bool) × Bool) × Bool ↦ ()) :=
      funext fun s ↦ cfCompressionKernel_uniformCounterexampleCFTriplet s.2 s.1.2
    rw [hW_const] at hStageB
    exact pmfCondMutualInfo_eq_zero_of_markov p
      (fun ω ↦ ((ω.1, ω.2.1), ω.2.2.1))
      (fun ω ↦ ω.2.2.2.1)
      (fun _ ↦ ())
      (fun _ ↦ PMF.uniformFintype Yhat)
      hStageB
      (fun s ↦ s.2)
      (fun s ↦ s.1.2)
      (fun _ ↦ ())
      (fun _ ↦ rfl)
  have hrhs_pos : 0 < pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) := by
    have hle : pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2) ≤
        pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) := by
      rw [pmfMutualInfo_comm p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2),
        pmfMutualInfo_comm p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2)]
      exact pmfMutualInfo_le_prod_left p (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ ω.2.2.2.2.2) (fun ω ↦ ω.2.1)
    have hStageC := map_prod_eq_channelJointPMF_of_markov p
      (fun ω ↦ (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2.1))
      (fun ω ↦ ω.2.2.2.2.2)
      (fun s ↦ s.1.1.2)
      bscQuarter
      (map_stageC_counterexample T.pInput (cfCompressionKernel T))
      (fun s ↦ s.1.1.2)
      id
      (fun _ ↦ rfl)
    have hXr_unif : p.map (fun ω ↦ ω.2.1) = PMF.uniformFintype Bool := by
      have h1 : p.map (fun ω ↦ ω.2.1) =
          (p.map (fun ω ↦ (ω.1, ω.2.1))).map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [h1, map_input_relayCompressionJointPMF,
        show T.pInput =
          channelJointPMF (PMF.uniformFintype (Bool × Bool)) (fun _ ↦ PMF.uniformFintype Bool)
          from pInput_uniformCounterexampleCFTriplet,
        map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]
    have hXZ_joint : p.map (fun ω ↦ (ω.2.1, ω.2.2.2.2.2)) =
        channelJointPMF (PMF.uniformFintype Bool) bscQuarter := by
      rw [hStageC]
      change channelJointPMF (p.map fun ω ↦ ω.2.1) bscQuarter = _
      rw [hXr_unif]
    have hXZ_mi : pmfMutualInfo p (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2) =
        1 - binaryEntropyQuarter := by
      rw [pmfMutualInfo_eq_map_prod, hXZ_joint, pmfMutualInfo_channelJointPMF, bscQuarter_def,
        channelMutualInfo_uniformFintype_binarySymmetricChannel, binaryEntropyQuarter_def]
    linarith [one_sub_binaryEntropyQuarter_pos]
  rwa [hlhs0]

/-- The uncoordinated-CF feasible set $\mathcal P_{\mathrm{ind-feasible}}$ of
`counterexampleRelayChannel` is nonempty on any finite nonempty auxiliary compression alphabet
`Yhat`. -/
theorem uncoordinatedCFFeasibleSet_counterexampleRelayChannel_nonempty [Nonempty Yhat] :
    (uncoordinatedCFFeasibleSet counterexampleRelayChannel Yhat).Nonempty :=
  ⟨uniformCounterexampleCFTriplet (Yhat := Yhat),
    isUncoordinatedCFFeasible_uniformCounterexampleCFTriplet⟩

/-- The coordinated-CF feasible set $\mathcal P_{\mathrm{cor-feasible}}$ of
`counterexampleRelayChannel` is nonempty on any finite nonempty auxiliary compression alphabet
`Yhat`. -/
theorem coordinatedCFFeasibleSet_counterexampleRelayChannel_nonempty [Nonempty Yhat] :
    (coordinatedCFFeasibleSet counterexampleRelayChannel Yhat).Nonempty := by
  set T := uniformCounterexampleCFTriplet (Yhat := Yhat)
  refine ⟨T, ?_⟩
  have hind := isUncoordinatedCFFeasible_uniformCounterexampleCFTriplet (Yhat := Yhat)
  have hcor : T.IsCorrelated counterexampleRelayChannel :=
    isCorrelated_uniformCounterexampleCFTriplet
  have hjoint_eq : cfJointPMF counterexampleRelayChannel T =
      forwardJointPMF counterexampleRelayChannel T :=
    cfJointPMF_eq_forwardJointPMF_of_isCorrelated hcor
  rw [mem_coordinatedCFFeasibleSet_iff, isCoordinatedCFFeasible_iff]
  rw [isUncoordinatedCFFeasible_iff] at hind
  refine ⟨hcor, hind.2.1, ?_⟩
  rw [← hjoint_eq]
  exact hind.2.2.trans_le
    (pmfMutualInfo_le_prod_left (cfJointPMF counterexampleRelayChannel T)
      (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2))

/-- **Relaxed compress-forward optimization upper bound $I^*$ for $\mathcal R$**
(Section 3.3, Eqs. (7)–(9) and lines 403–411): for every finite auxiliary compression alphabet
`Yhat`,
$$I^*(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem relaxedCFRate_counterexampleRelayChannel_le :
    relaxedCFRate counterexampleRelayChannel Yhat ≤
      5 / 4 - binaryEntropyQuarter / 4 :=
  relaxedCFRate_le_of_forall_le counterexampleRelayChannel
    (by linarith [binaryEntropyQuarter_lt_one])
    fun pInput K hconstr ↦
      pmfCondMutualInfo_objective_le_of_constraint_counterexample pInput K
        (isRelaxedCFFeasible_iff.mp hconstr)

/-- **Strict gap between $I^*(\mathcal R, \hat{\mathcal Y}_r)$ and the achievable rate
$2 - h_2(1/4)$** (Section 3.3, lines 414–420): for every finite auxiliary compression alphabet
`Yhat`,
$$I^*(\mathcal R, \hat{\mathcal Y}_r) < 2 - h_2(1/4).$$ -/
theorem relaxedCFRate_counterexampleRelayChannel_lt_targetRate :
    relaxedCFRate counterexampleRelayChannel Yhat < 2 - binaryEntropyQuarter :=
  relaxedCFRate_counterexampleRelayChannel_le.trans_lt
    proposedBound_lt_targetRate_counterexample

/-- **Strict gap between $I^*(\mathcal R, \hat{\mathcal Y}_r)$ and the operational capacity
$C(\mathcal R)$** (Section 3.3, lines 414–422): for every finite auxiliary compression alphabet
`Yhat`,
$$I^*(\mathcal R, \hat{\mathcal Y}_r) < C(\mathcal R).$$ -/
theorem relaxedCFRate_lt_relayCapacity_counterexampleRelayChannel :
    relaxedCFRate counterexampleRelayChannel Yhat <
      relayCapacity counterexampleRelayChannel :=
  relaxedCFRate_counterexampleRelayChannel_lt_targetRate.trans_le
    two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample

/-- **Uncoordinated compress-forward rate upper bound for $\mathcal R$**
(Section 3.3, lines 345 and 403–411): for every finite auxiliary compression alphabet `Yhat`,
$$R_{\mathrm{U-CF}}(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem uncoordinatedCFRate_counterexampleRelayChannel_le :
    uncoordinatedCFRate counterexampleRelayChannel Yhat ≤
      5 / 4 - binaryEntropyQuarter / 4 :=
  (uncoordinatedCFRate_le_relaxedCFRate counterexampleRelayChannel).trans
    relaxedCFRate_counterexampleRelayChannel_le

/-- **Coordinated compress-forward rate upper bound for $\mathcal R$**
(Section 3.3, lines 345 and 403–411): for every finite auxiliary compression alphabet `Yhat`,
$$R_{\mathrm{C-CF}}(\mathcal R, \hat{\mathcal Y}_r) \le \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem coordinatedCFRate_counterexampleRelayChannel_le :
    coordinatedCFRate counterexampleRelayChannel Yhat ≤
      5 / 4 - binaryEntropyQuarter / 4 :=
  (coordinatedCFRate_le_relaxedCFRate counterexampleRelayChannel).trans
    relaxedCFRate_counterexampleRelayChannel_le

/-- **Proposed capacity upper bound for $\mathcal R$** (Section 3.3, lines 414–418):
for every finite auxiliary compression alphabet `Yhat`,
$$C_{\mathrm{prop}}(\mathcal R, \hat{\mathcal Y}_r) =
  \max\{R_{\mathrm{U-CF}}, R_{\mathrm{C-CF}}, R_{\mathrm{DF}}\} \le
  \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem proposedCapacity_counterexampleRelayChannel_le :
    proposedCapacity counterexampleRelayChannel Yhat ≤
      5 / 4 - binaryEntropyQuarter / 4 := by
  rw [proposedCapacity_def]
  refine max_le uncoordinatedCFRate_counterexampleRelayChannel_le (max_le
    coordinatedCFRate_counterexampleRelayChannel_le ?_)
  exact decodeForwardRate_counterexampleRelayChannel_le.trans
    decodeForwardBound_lt_proposedBound_counterexample.le

/-- **Strict gap between $C_{\mathrm{prop}}(\mathcal R)$ and the achievable rate $2 - h_2(1/4)$**
(Section 3.3, lines 418–420): for every finite auxiliary compression alphabet `Yhat`,
$$C_{\mathrm{prop}}(\mathcal R, \hat{\mathcal Y}_r) < 2 - h_2(1/4).$$ -/
theorem proposedCapacity_counterexampleRelayChannel_lt_targetRate :
    proposedCapacity counterexampleRelayChannel Yhat < 2 - binaryEntropyQuarter :=
  proposedCapacity_counterexampleRelayChannel_le.trans_lt
    proposedBound_lt_targetRate_counterexample

/-- **Main Counterexample Inequality (`arXiv:2609.18727v1`, Section 3.3, lines 414–422)**:
for every finite auxiliary compression alphabet `Yhat`, the proposed capacity
$C_{\mathrm{prop}}(\mathcal R, \hat{\mathcal Y}_r)$ is strictly smaller than the operational
relay channel capacity $C(\mathcal R)$:
$$C_{\mathrm{prop}}(\mathcal R, \hat{\mathcal Y}_r) < C(\mathcal R).$$ -/
theorem proposedCapacity_lt_relayCapacity_counterexampleRelayChannel :
    proposedCapacity counterexampleRelayChannel Yhat <
      relayCapacity counterexampleRelayChannel :=
  proposedCapacity_counterexampleRelayChannel_lt_targetRate.trans_le
    two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample

/-- **Disproof of the Proposed Relay Channel Capacity Characterization
(`arXiv:2609.18727v1`, Section 3.3, lines 413–422)**:
for every finite auxiliary compression alphabet `Yhat`, the counterexample relay channel
$\mathcal R$ violates the proposed capacity characterization of Theorem 1 (Theorem 4 in [pon26]):
$$\neg\,\mathrm{SatisfiesProposedCapacityCharacterization}\,\mathcal R\,\hat{\mathcal Y}_r.$$ -/
theorem not_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel :
    ¬ SatisfiesProposedCapacityCharacterization counterexampleRelayChannel Yhat := by
  rw [satisfiesProposedCapacityCharacterization_iff]
  exact proposedCapacity_lt_relayCapacity_counterexampleRelayChannel.ne'

end CompressForwardAnalysis

/-- **Alphabet-free proposed capacity supremum upper bound for $\mathcal R$**
(Section 3.3, lines 414–418): taking the supremum over all finite auxiliary compression alphabets
$\mathrm{Fin}\,k$ ($k \in \mathbb{N}$),
$$\sup_{k \in \mathbb{N}} C_{\mathrm{prop}}(\mathcal R, \mathrm{Fin}\,k) \le
  \frac{5}{4} - \frac{h_2(1/4)}{4}.$$ -/
theorem proposedCapacitySup_counterexampleRelayChannel_le :
    proposedCapacitySup counterexampleRelayChannel ≤
      5 / 4 - binaryEntropyQuarter / 4 :=
  proposedCapacitySup_le_of_forall_le counterexampleRelayChannel
    (by linarith [binaryEntropyQuarter_lt_one])
    fun k ↦ proposedCapacity_counterexampleRelayChannel_le (Yhat := Fin k)

/-- **Alphabet-free strict capacity gap for $\mathcal R$** (`arXiv:2609.18727v1`, Section 3.3,
lines 414–422):
$$\sup_{k \in \mathbb{N}} C_{\mathrm{prop}}(\mathcal R, \mathrm{Fin}\,k) < C(\mathcal R).$$ -/
theorem proposedCapacitySup_lt_relayCapacity_counterexampleRelayChannel :
    proposedCapacitySup counterexampleRelayChannel <
      relayCapacity counterexampleRelayChannel :=
  (proposedCapacitySup_counterexampleRelayChannel_le.trans_lt
    proposedBound_lt_targetRate_counterexample).trans_le
    two_sub_binaryEntropyQuarter_le_relayCapacity_counterexample

/-- **Alphabet-free disproof of the proposed capacity characterization on $\mathcal R$**
(`arXiv:2609.18727v1`, Section 3.3, lines 413–422): no finite auxiliary compression alphabet
$\mathrm{Fin}\,k$ makes the proposed capacity characterization of Theorem 1 hold for
$\mathcal R$. -/
theorem not_exists_fin_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel :
    ¬ ∃ k : ℕ, SatisfiesProposedCapacityCharacterization counterexampleRelayChannel (Fin k) :=
  fun ⟨k, hk⟩ ↦
    not_satisfiesProposedCapacityCharacterization_counterexampleRelayChannel (Yhat := Fin k) hk

end Papers.arxiv_2609_18727

end
