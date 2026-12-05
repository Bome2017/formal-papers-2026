module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.StateSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stability of State-Linear Systems and Decay of Response Maps

Formalizes global uniform exponential stability (GUES) for state-linear systems (SLSs), uniform
decay (UD) and uniform exponential decay (UED) for families of state-output response maps, the
trajectory exponential decay bound, and the full equivalence theorem linking GUES realizability,
finite Hankel rank, UD, UED, and minimal SLS realizations.

## Main declarations

- `Papers.arxiv_2607_03849.SLS.IsGUESWith`, `Papers.arxiv_2607_03849.SLS.IsGUES`:
  bounded initial states and uniform exponential decay `‖A_w‖₂ ≤ C_g β^{|w|}`.
- `Papers.arxiv_2607_03849.SLS.IsGUESWith.state_bound`: uniform exponential trajectory bound
  `‖x_S(x₀, w)‖₂ ≤ C_g β^{|w|} ‖x₀‖₂`.
- `Papers.arxiv_2607_03849.IsUD`, `Papers.arxiv_2607_03849.isUD_iff_tendsto_sSup`:
  uniform boundedness and uniform decay to zero in word length.
- `Papers.arxiv_2607_03849.IsUEDWith`, `Papers.arxiv_2607_03849.IsUED`:
  uniform exponential decay `‖H_j(w)‖₂ ≤ C_{ed} β^{|w|}` (`0 < β < 1`).
- `Papers.arxiv_2607_03849.sls_guesWith_implies_isUEDWith`,
  `Papers.arxiv_2607_03849.minimal_sls_isGUES_of_isUD`,
  `Papers.arxiv_2607_03849.minimal_sls_isGUESWith_of_isUEDWith`: core implications.
- `Papers.arxiv_2607_03849.exists_gues_sls_iff`,
  `Papers.arxiv_2607_03849.minimal_sls_isGUESWith`,
  `Papers.arxiv_2607_03849.isUED_of_finite_hankel_isUD`: parts (A), (B), and (C) of the main
  SLS stability theorem.

## Source correspondence

Corresponds to Section 3 (`\label{def:sls:gues}`, and
Theorem 3.1 `\label{main:theo}`) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. GUES for State-Linear Systems -/

namespace SLS

variable {U : Type*} {n ny : ℕ} {J : Type*}

/-- Global uniform exponential stability (GUES) of an SLS `S` with decay rate `β ∈ (0, 1)`:
the initial-state family `{B_j}_{j ∈ J}` is bounded and `∃ C_g ≥ 1, ∀ w, ‖A_w‖₂ ≤ C_g β^{|w|}`. -/
def IsGUESWith (S : SLS U n ny J) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ j : J, euclidNorm (S.B j) ≤ M) ∧
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ w : List U, l2Norm (wordProd S.A w) ≤ Cg * β ^ w.length

/-- Unfolded definition of `SLS.IsGUESWith`. -/
theorem isGUESWith_def (S : SLS U n ny J) (β : ℝ) :
    S.IsGUESWith β ↔
      0 < β ∧ β < 1 ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ j : J, euclidNorm (S.B j) ≤ M) ∧
        ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ w : List U, l2Norm (wordProd S.A w) ≤ Cg * β ^ w.length :=
  Iff.rfl

/-- An SLS is GUES if it is GUES with some decay rate `β ∈ (0, 1)`. -/
def IsGUES (S : SLS U n ny J) : Prop :=
  ∃ β : ℝ, S.IsGUESWith β

/-- Boundedness of the initial-state family is equivalent to `BddAbove` of its Euclidean norms. -/
theorem bddAbove_range_euclidNorm_iff (B : J → (Fin n → ℝ)) :
    BddAbove (Set.range fun j ↦ euclidNorm (B j)) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ j : J, euclidNorm (B j) ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max 0 M, le_max_left _ _, fun j ↦ ?_⟩
    exact (hM ⟨j, rfl⟩).trans (le_max_right _ _)
  · rintro ⟨M, _, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hM j

/-- Trajectory exponential decay for a GUES SLS: every solution satisfies
`‖x_S(x₀, w)‖₂ ≤ C_g β^{|w|} ‖x₀‖₂`. -/
theorem IsGUESWith.state_bound {S : SLS U n ny J} {β : ℝ} (h : S.IsGUESWith β) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ (w : List U) (x₀ : Fin n → ℝ),
      euclidNorm (S.toSSR.state x₀ w) ≤ Cg * β ^ w.length * euclidNorm x₀ := by
  obtain ⟨_, _, _, Cg, hCg1, hAw⟩ := h
  refine ⟨Cg, hCg1, fun w x₀ ↦ ?_⟩
  rw [toSSR_state]
  exact (l2Norm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hAw w) (euclidNorm_nonneg x₀))

/-- Strict trajectory bound `‖x_S(x₀, w)‖₂ < C β^{|w|} ‖x₀‖₂` for nonzero `x₀`. -/
theorem IsGUESWith.state_strict_bound {S : SLS U n ny J} {β : ℝ} (h : S.IsGUESWith β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : List U) {x₀ : Fin n → ℝ}, x₀ ≠ 0 →
      euclidNorm (S.toSSR.state x₀ w) < C * β ^ w.length * euclidNorm x₀ := by
  obtain ⟨hβ0, _, _, Cg, hCg1, hAw⟩ := h
  refine ⟨Cg + 1, by linarith, fun w x₀ hx0 ↦ ?_⟩
  have hnorm_pos : 0 < euclidNorm x₀ :=
    lt_of_le_of_ne (euclidNorm_nonneg _) (Ne.symm (mt (euclidNorm_eq_zero_iff x₀).mp hx0))
  have hpow_pos : 0 < β ^ w.length := pow_pos hβ0 w.length
  calc euclidNorm (S.toSSR.state x₀ w)
      = euclidNorm (wordProd S.A w *ᵥ x₀) := by rw [toSSR_state]
    _ ≤ l2Norm (wordProd S.A w) * euclidNorm x₀ := l2Norm_mulVec _ _
    _ ≤ (Cg * β ^ w.length) * euclidNorm x₀ :=
        mul_le_mul_of_nonneg_right (hAw w) (euclidNorm_nonneg _)
    _ < ((Cg + 1) * β ^ w.length) * euclidNorm x₀ := by
        refine mul_lt_mul_of_pos_right ?_ hnorm_pos
        exact mul_lt_mul_of_pos_right (by linarith) hpow_pos

end SLS

/-! ### 2. Uniform Decay (UD) and Uniform Exponential Decay (UED) -/

section DecayDefs

variable {U : Type*} {ny : ℕ} {J : Type*}

/-- Uniform decay (UD) of a family `Ψ` of SO response maps: uniform boundedness across all
`j ∈ J, w ∈ U*` together with uniform convergence to `0` as `|w| → ∞`. -/
def IsUD (Ψ : J → List U → Fin ny → ℝ) : Prop :=
  (∃ S : ℝ, 0 ≤ S ∧ ∀ (j : J) (w : List U), euclidNorm (Ψ j w) ≤ S) ∧
    ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ (w : List U), w.length = t → ∀ j : J,
      euclidNorm (Ψ j w) ≤ ε

/-- Unfolded definition of `IsUD`. -/
theorem isUD_def (Ψ : J → List U → Fin ny → ℝ) :
    IsUD Ψ ↔
      (∃ S : ℝ, 0 ≤ S ∧ ∀ (j : J) (w : List U), euclidNorm (Ψ j w) ≤ S) ∧
        ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ (w : List U), w.length = t → ∀ j : J,
          euclidNorm (Ψ j w) ≤ ε :=
  Iff.rfl

/-- Equivalence between `IsUD` and the `sup`/`lim` formulation for nonempty `U` and `J`. -/
theorem isUD_iff_tendsto_sSup [Nonempty U] [Nonempty J] (Ψ : J → List U → Fin ny → ℝ) :
    IsUD Ψ ↔
      BddAbove {r | ∃ j w, r = euclidNorm (Ψ j w)} ∧
        Filter.Tendsto
          (fun t ↦ sSup {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)})
          Filter.atTop (nhds 0) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hne_t :
      ∀ t : ℕ, {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)}.Nonempty :=
    fun t ↦ ⟨euclidNorm (Ψ j₀ (List.replicate t u₀)), j₀, List.replicate t u₀,
      List.length_replicate, rfl⟩
  have hbdd_iff : BddAbove {r | ∃ j w, r = euclidNorm (Ψ j w)} ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ (j : J) (w : List U), euclidNorm (Ψ j w) ≤ S := by
    constructor
    · rintro ⟨S, hS⟩
      refine ⟨max 0 S, le_max_left _ _, fun j w ↦ (hS ⟨j, w, rfl⟩).trans (le_max_right _ _)⟩
    · rintro ⟨S, _, hS⟩
      refine ⟨S, ?_⟩
      rintro _ ⟨j, w, rfl⟩
      exact hS j w
  constructor
  · rintro ⟨hbdd, hlim⟩
    refine ⟨hbdd_iff.mpr hbdd, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hlim (ε / 2) (half_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hsup_nonneg :
        0 ≤ sSup {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} := by
      have hmem : euclidNorm (Ψ j₀ (List.replicate t u₀)) ∈
          {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} :=
        ⟨j₀, List.replicate t u₀, List.length_replicate, rfl⟩
      have hbd_t :
          BddAbove {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} := by
        refine ⟨ε / 2, ?_⟩
        rintro _ ⟨j, w, hw, rfl⟩
        exact hT t ht w hw j
      exact (euclidNorm_nonneg _).trans (le_csSup hbd_t hmem)
    have hsup_le :
        sSup {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} ≤ ε / 2 := by
      refine csSup_le (hne_t t) ?_
      rintro _ ⟨j, w, hw, rfl⟩
      exact hT t ht w hw j
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    linarith
  · rintro ⟨hbdd, hlim⟩
    obtain ⟨S, hS0, hS⟩ := hbdd_iff.mp hbdd
    refine ⟨⟨S, hS0, hS⟩, fun ε hε ↦ ?_⟩
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨T, hT⟩ := hlim ε hε
    refine ⟨T, fun t ht w hw j ↦ ?_⟩
    have hbd_t : BddAbove {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} := by
      refine ⟨S, ?_⟩
      rintro _ ⟨j', w', _, rfl⟩
      exact hS j' w'
    have hle_sup : euclidNorm (Ψ j w) ≤
        sSup {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} :=
      le_csSup hbd_t ⟨j, w, hw, rfl⟩
    have hdist : sSup {r | ∃ (j : J) (w : List U), w.length = t ∧ r = euclidNorm (Ψ j w)} < ε := by
      have h1 := hT t ht
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    exact hle_sup.trans hdist.le

/-- Uniform exponential decay (UED) of `Ψ` with decay rate `β ∈ (0, 1)`:
`∃ C_{ed} ≥ 1, ∀ j w, ‖H_j(w)‖₂ ≤ C_{ed} β^{|w|}`. -/
def IsUEDWith (Ψ : J → List U → Fin ny → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∃ Ced : ℝ, 1 ≤ Ced ∧
    ∀ (j : J) (w : List U), euclidNorm (Ψ j w) ≤ Ced * β ^ w.length

/-- Unfolded definition of `IsUEDWith`. -/
theorem isUEDWith_def (Ψ : J → List U → Fin ny → ℝ) (β : ℝ) :
    IsUEDWith Ψ β ↔
      0 < β ∧ β < 1 ∧ ∃ Ced : ℝ, 1 ≤ Ced ∧
        ∀ (j : J) (w : List U), euclidNorm (Ψ j w) ≤ Ced * β ^ w.length :=
  Iff.rfl

/-- Uniform exponential decay (UED) of `Ψ` with some decay rate `β ∈ (0, 1)`. -/
def IsUED (Ψ : J → List U → Fin ny → ℝ) : Prop :=
  ∃ β : ℝ, IsUEDWith Ψ β

/-- UED implies UD. -/
theorem IsUEDWith.isUD {Ψ : J → List U → Fin ny → ℝ} {β : ℝ} (h : IsUEDWith Ψ β) :
    IsUD Ψ := by
  obtain ⟨hβ0, hβ1, Ced, hCed, hbd⟩ := h
  refine ⟨⟨Ced, by linarith, fun j w ↦ ?_⟩, fun ε hε ↦ ?_⟩
  · have hpow : β ^ w.length ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    exact (hbd j w).trans (mul_le_of_le_one_right (by linarith) hpow)
  · have htend : Filter.Tendsto (fun t : ℕ ↦ Ced * β ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul Ced
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨T, hT⟩ := htend ε hε
    refine ⟨T, fun t ht w hw j ↦ ?_⟩
    have h1 := hT t ht
    have hnn : 0 ≤ Ced * β ^ t := mul_nonneg (by linarith) (pow_nonneg hβ0.le t)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    rw [← hw] at h1
    exact (hbd j w).trans h1.le

/-- `IsUED` implies `IsUD`. -/
theorem IsUED.isUD {Ψ : J → List U → Fin ny → ℝ} (h : IsUED Ψ) : IsUD Ψ :=
  let ⟨_, hβ⟩ := h
  hβ.isUD

end DecayDefs

/-! ### 3. Main Implications and Equivalence Theorem -/

section MainTheorem

variable {U : Type*} {ny : ℕ} {J : Type*}

/-- **(I)**: If an SLS `S` realizes `Ψ` and is GUES with rate `β`, then `Ψ` is UED with rate `β`. -/
theorem sls_guesWith_implies_isUEDWith {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ) {β : ℝ} (hgues : S.IsGUESWith β) :
    IsUEDWith Ψ β := by
  obtain ⟨hβ0, hβ1, ⟨M, hM0, hB⟩, Cg, hCg1, hAw⟩ := hgues
  refine ⟨hβ0, hβ1, max 1 (Cg * l2Norm S.C * M), le_max_left _ _, fun j w ↦ ?_⟩
  have h1 : euclidNorm (Ψ j w) ≤ l2Norm S.C * l2Norm (wordProd S.A w) * euclidNorm (S.B j) := by
    rw [hreal j w]
    calc euclidNorm (S.C *ᵥ (wordProd S.A w *ᵥ S.B j))
        ≤ l2Norm S.C * euclidNorm (wordProd S.A w *ᵥ S.B j) := l2Norm_mulVec _ _
      _ ≤ l2Norm S.C * (l2Norm (wordProd S.A w) * euclidNorm (S.B j)) :=
          mul_le_mul_of_nonneg_left (l2Norm_mulVec _ _) (l2Norm_nonneg _)
      _ = l2Norm S.C * l2Norm (wordProd S.A w) * euclidNorm (S.B j) := by ring
  have h2 : l2Norm S.C * l2Norm (wordProd S.A w) * euclidNorm (S.B j) ≤
      (Cg * l2Norm S.C * M) * β ^ w.length := by
    calc l2Norm S.C * l2Norm (wordProd S.A w) * euclidNorm (S.B j)
        ≤ l2Norm S.C * (Cg * β ^ w.length) * M := by
          refine mul_le_mul ?_ (hB j) (euclidNorm_nonneg _) ?_
          · exact mul_le_mul_of_nonneg_left (hAw w) (l2Norm_nonneg _)
          · exact mul_nonneg (l2Norm_nonneg _) (mul_nonneg (by linarith) (pow_nonneg hβ0.le _))
      _ = (Cg * l2Norm S.C * M) * β ^ w.length := by ring
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hβ0.le _)))

/-- Common bound on `‖O A_u R‖₂` and `‖A_u‖₂` from reachability/observability matrices `R` and `O`
of a minimal realization `S` of `Ψ`. -/
private lemma l2Norm_wordProd_le_reachObs {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ)
    (v w : Fin n → List U) (j : Fin n → J)
    (O_left : Matrix (Fin n) (Fin (n * ny)) ℝ) (hOL : O_left * obsMatrix S w = 1)
    (Rinv : Matrix (Fin n) (Fin n) ℝ) (hRR : reachMatrix S v j * Rinv = 1)
    (u : List U) :
    l2Norm (wordProd S.A u) ≤ l2Norm O_left * l2Norm Rinv *
      ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) := by
  have hfact :
      wordProd S.A u = O_left * (obsMatrix S w * wordProd S.A u * reachMatrix S v j) * Rinv := by
    calc wordProd S.A u = 1 * wordProd S.A u * 1 := by simp
      _ = (O_left * obsMatrix S w) * wordProd S.A u * (reachMatrix S v j * Rinv) := by
          rw [hOL, hRR]
      _ = O_left * (obsMatrix S w * wordProd S.A u * reachMatrix S v j) * Rinv := by
          simp only [Matrix.mul_assoc]
  have hblock : l2Norm (obsMatrix S w * wordProd S.A u * reachMatrix S v j) ≤
      ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) := by
    have hle := l2Norm_blockProd_le (obsMatrix S w * wordProd S.A u * reachMatrix S v j)
    refine hle.trans_eq ?_
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext r
    rw [hreal (j i) (v i ++ u ++ w l), List.append_assoc, wordProd_append, wordProd_append,
      ← Matrix.mulVec_mulVec (S.B (j i)) (wordProd S.A (w l) * wordProd S.A u)
        (wordProd S.A (v i)),
      Matrix.mulVec_mulVec _ S.C (wordProd S.A (w l) * wordProd S.A u),
      ← Matrix.mul_assoc S.C (wordProd S.A (w l)) (wordProd S.A u)]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, reachMatrix_apply,
      obsMatrix_apply_pair]
  calc l2Norm (wordProd S.A u)
      = l2Norm (O_left * (obsMatrix S w * wordProd S.A u * reachMatrix S v j) * Rinv) := by
          rw [← hfact]
    _ ≤ l2Norm (O_left * (obsMatrix S w * wordProd S.A u * reachMatrix S v j)) * l2Norm Rinv :=
          l2Norm_mul _ _
    _ ≤ (l2Norm O_left * l2Norm (obsMatrix S w * wordProd S.A u * reachMatrix S v j)) *
          l2Norm Rinv :=
          mul_le_mul_of_nonneg_right (l2Norm_mul _ _) (l2Norm_nonneg _)
    _ = l2Norm O_left * l2Norm Rinv *
          l2Norm (obsMatrix S w * wordProd S.A u * reachMatrix S v j) := by
          ring
    _ ≤ l2Norm O_left * l2Norm Rinv *
          ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) :=
          mul_le_mul_of_nonneg_left hblock (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))

/-- Bounding initial states `B_j` for a minimal SLS realization of a bounded response family. -/
private lemma init_bound_of_reachObs {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hreal : S.Realizes Ψ)
    (w : Fin n → List U)
    (O_left : Matrix (Fin n) (Fin (n * ny)) ℝ) (hOL : O_left * obsMatrix S w = 1)
    {M_bd : ℝ} (hM_nonneg : 0 ≤ M_bd) (hbd : ∀ j u, euclidNorm (Ψ j u) ≤ M_bd) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : J, euclidNorm (S.B j) ≤ M := by
  refine ⟨l2Norm O_left * ((n : ℝ) * M_bd),
    mul_nonneg (l2Norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hM_nonneg), fun j ↦ ?_⟩
  have hid : S.B j = O_left *ᵥ (obsMatrix S w *ᵥ S.B j) := by
    rw [Matrix.mulVec_mulVec, hOL, Matrix.one_mulVec]
  have hOB : euclidNorm (obsMatrix S w *ᵥ S.B j) ≤ (n : ℝ) * M_bd := by
    refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hM_nonneg)).mp ?_
    have hsq : euclidNorm (obsMatrix S w *ᵥ S.B j) ^ 2 =
        ∑ l : Fin n, euclidNorm (Ψ j (w l)) ^ 2 := by
      rw [euclidNorm_sq_eq, ← Fintype.sum_equiv finProdFinEquiv
        (fun p ↦ ((obsMatrix S w *ᵥ S.B j) (finProdFinEquiv p)) ^ 2)
        (fun row ↦ ((obsMatrix S w *ᵥ S.B j) row) ^ 2) (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [euclidNorm_sq_eq]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [hreal j (w l), Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, obsMatrix_apply_pair]
    rw [hsq]
    have hsum_le : ∑ l : Fin n, euclidNorm (Ψ j (w l)) ^ 2 ≤ ∑ _l : Fin n, M_bd ^ 2 :=
      Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (euclidNorm_nonneg _) (hbd j (w l)) 2
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact le_self_pow₀ (by exact_mod_cast hn) (by omega)
    exact mul_le_mul_of_nonneg_right hn (sq_nonneg M_bd)
  calc euclidNorm (S.B j) = euclidNorm (O_left *ᵥ (obsMatrix S w *ᵥ S.B j)) := by rw [← hid]
    _ ≤ l2Norm O_left * euclidNorm (obsMatrix S w *ᵥ S.B j) := l2Norm_mulVec _ _
    _ ≤ l2Norm O_left * ((n : ℝ) * M_bd) := mul_le_mul_of_nonneg_left hOB (l2Norm_nonneg _)

/-- Submultiplicative block-splitting decay: if `‖A_u‖₂ ≤ K_bd` everywhere and `‖A_u‖₂ ≤ 1/2`
for `|u| ≥ T` (`T ≥ 1`), then `‖A_w‖₂ ≤ C_g β^{|w|}` for `β = (1/2)^{1/T}` and `C_g ≥ 1`. -/
private lemma wordProd_exp_decay_of_block_contraction {n : ℕ} (A : U → Matrix (Fin n) (Fin n) ℝ)
    (K_bd : ℝ) (_hK : 0 ≤ K_bd) (hbd : ∀ w : List U, l2Norm (wordProd A w) ≤ K_bd)
    (T : ℕ) (hT : 1 ≤ T) (hcontr : ∀ w : List U, w.length ≥ T → l2Norm (wordProd A w) ≤ 1 / 2) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∃ Cg : ℝ, 1 ≤ Cg ∧
      ∀ w : List U, l2Norm (wordProd A w) ≤ Cg * β ^ w.length := by
  let β : ℝ := (1 / 2 : ℝ) ^ (1 / (T : ℝ))
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ1 : β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hβT : β ^ T = 1 / 2 := by
    rw [← Real.rpow_natCast β T, ← Real.rpow_mul (by norm_num)]
    simp [hTpos.ne']
  have hq : ∀ (k : ℕ) (w : List U), w.length = k →
      l2Norm (wordProd A w) ≤ max 1 K_bd * (1 / 2 : ℝ) ^ (w.length / T) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hlen
      by_cases hk : k < T
      · have hdiv : w.length / T = 0 := Nat.div_eq_of_lt (hlen ▸ hk)
        rw [hdiv, pow_zero, mul_one]
        exact (hbd w).trans (le_max_right _ _)
      · have hge : T ≤ w.length := hlen ▸ Nat.le_of_not_lt hk
        have hw_split : w.take T ++ w.drop T = w := List.take_append_drop T w
        have htake_len : (w.take T).length = T := List.length_take_of_le hge
        have hdrop_len : (w.drop T).length = w.length - T := List.length_drop
        have hdrop_lt : (w.drop T).length < k := by rw [hdrop_len, ← hlen]; omega
        have h1 : l2Norm (wordProd A w) ≤
            l2Norm (wordProd A (w.drop T)) * l2Norm (wordProd A (w.take T)) := by
          conv_lhs => rw [← hw_split]
          exact l2Norm_wordProd_append A (w.take T) (w.drop T)
        have h2 := ih (w.drop T).length hdrop_lt (w.drop T) rfl
        have h3 := hcontr (w.take T) (htake_len.ge)
        have hdiv : w.length / T = (w.drop T).length / T + 1 := by
          rw [hdrop_len]
          exact Nat.div_eq_sub_div hT hge
        rw [hdiv, pow_succ]
        calc l2Norm (wordProd A w)
            ≤ l2Norm (wordProd A (w.drop T)) * l2Norm (wordProd A (w.take T)) := h1
          _ ≤ (max 1 K_bd * (1 / 2 : ℝ) ^ ((w.drop T).length / T)) * (1 / 2) :=
              mul_le_mul h2 h3 (l2Norm_nonneg _)
                (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _))
          _ = max 1 K_bd * ((1 / 2 : ℝ) ^ ((w.drop T).length / T) * (1 / 2)) := by ring
  let Cg : ℝ := max 1 K_bd / β ^ T
  have hCg1 : 1 ≤ Cg := by
    have hle1 : 1 ≤ max 1 K_bd := le_max_left _ _
    have hle2 : β ^ T ≤ 1 := by rw [hβT]; norm_num
    rw [le_div_iff₀ (pow_pos hβ0 T)]
    linarith
  refine ⟨β, hβ0, hβ1, Cg, hCg1, fun w ↦ ?_⟩
  refine (hq w.length w rfl).trans ?_
  have hpow_le : (1 / 2 : ℝ) ^ (w.length / T) ≤ β ^ w.length / β ^ T := by
    rw [le_div_iff₀ (pow_pos hβ0 T), ← hβT, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hβ0.le hβ1.le (by
      have hdiv := Nat.div_add_mod w.length T
      have hmod := Nat.mod_lt w.length (by omega : 0 < T)
      omega)
  calc max 1 K_bd * (1 / 2 : ℝ) ^ (w.length / T)
      ≤ max 1 K_bd * (β ^ w.length / β ^ T) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = Cg * β ^ w.length := by simp only [Cg]; ring

/-- **(II)**: If `Ψ` is UD, then every minimal SLS realization of `Ψ` is GUES. -/
theorem minimal_sls_isGUES_of_isUD [Nonempty U] {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hmin : S.IsMinimal Ψ) (hud : IsUD Ψ) :
    S.IsGUES := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1 / 2, by norm_num, by norm_num, ⟨0, le_rfl, fun j ↦ ?_⟩, 1, le_rfl, fun w ↦ ?_⟩
    · have : S.B j = 0 := Subsingleton.elim _ _
      rw [this, euclidNorm_zero]
    · have : wordProd S.A w = 0 := Subsingleton.elim _ _
      rw [this, l2Norm_zero]
      positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨⟨M_bd, hM0, hbd⟩, hlim⟩ := hud
    obtain ⟨v, w, j, hR_rank, hO_rank⟩ := exists_reachObs_matrices S Ψ hmin
    obtain ⟨O_left, hOL⟩ := exists_leftInv_of_rank_eq hO_rank
    have hR_unit : IsUnit (reachMatrix S v j) := isUnit_of_rank_eq hR_rank
    let uR := hR_unit.unit
    let Rinv : Matrix (Fin n) (Fin n) ℝ := ↑uR⁻¹
    have hRR : reachMatrix S v j * Rinv = 1 := uR.mul_inv
    have hB_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ j0 : J, euclidNorm (S.B j0) ≤ M :=
      init_bound_of_reachObs S Ψ hmin.1 w O_left hOL hM0 hbd
    let K_norm : ℝ := l2Norm O_left * l2Norm Rinv
    have hK_nonneg : 0 ≤ K_norm := mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)
    let K_bd : ℝ := K_norm * ((n : ℝ) * (n : ℝ) * M_bd)
    have hK_bd_nonneg : 0 ≤ K_bd := by positivity
    have hAw_bd : ∀ u : List U, l2Norm (wordProd S.A u) ≤ K_bd := fun u ↦ by
      have h1 := l2Norm_wordProd_le_reachObs S Ψ hmin.1 v w j O_left hOL Rinv hRR u
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK_nonneg
      calc ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l))
          ≤ ∑ _l : Fin n, ∑ _i : Fin n, M_bd :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ hbd _ _
        _ = (n : ℝ) * (n : ℝ) * M_bd := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    let denom : ℝ := (K_norm + 1) * ((n : ℝ) * (n : ℝ))
    have hdenom_pos : 0 < denom := by
      have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      positivity
    obtain ⟨N, hN⟩ := hlim (1 / (2 * denom)) (by positivity)
    let T : ℕ := max N 1
    have hT : 1 ≤ T := le_max_right N 1
    have hcontr : ∀ u : List U, u.length ≥ T → l2Norm (wordProd S.A u) ≤ 1 / 2 := by
      intro u hu
      have h1 := l2Norm_wordProd_le_reachObs S Ψ hmin.1 v w j O_left hOL Rinv hRR u
      refine h1.trans ?_
      have hsum : ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) ≤
          (n : ℝ) * (n : ℝ) * (1 / (2 * denom)) := by
        calc ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l))
            ≤ ∑ _l : Fin n, ∑ _i : Fin n, (1 / (2 * denom)) := by
              refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              refine hN (v i ++ u ++ w l).length ?_ _ rfl (j i)
              simp only [List.length_append]
              have hNT : N ≤ T := le_max_left N 1
              omega
          _ = (n : ℝ) * (n : ℝ) * (1 / (2 * denom)) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc K_norm * ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l))
          ≤ K_norm * ((n : ℝ) * (n : ℝ) * (1 / (2 * denom))) :=
            mul_le_mul_of_nonneg_left hsum hK_nonneg
        _ ≤ (K_norm + 1) * ((n : ℝ) * (n : ℝ)) * (1 / (2 * denom)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
        _ = 1 / 2 := by simp only [denom]; field_simp [hdenom_pos.ne']
    obtain ⟨β, hβ0, hβ1, Cg, hCg1, hAw⟩ :=
      wordProd_exp_decay_of_block_contraction S.A K_bd hK_bd_nonneg hAw_bd T hT hcontr
    exact ⟨β, hβ0, hβ1, hB_bd, Cg, hCg1, hAw⟩

/-- **(III)**: If `Ψ` is UED with rate `β`, then every minimal SLS realization of `Ψ` is GUES with
the same rate `β`. -/
theorem minimal_sls_isGUESWith_of_isUEDWith [Nonempty U] {n : ℕ} (S : SLS U n ny J)
    (Ψ : J → List U → Fin ny → ℝ) (hmin : S.IsMinimal Ψ) {β : ℝ} (hued : IsUEDWith Ψ β) :
    S.IsGUESWith β := by
  have hud := IsUEDWith.isUD hued
  obtain ⟨hβ0, hβ1, Ced, hCed, hbd⟩ := hued
  obtain ⟨⟨M_bd, hM0, hbd_ud⟩, _⟩ := hud
  obtain ⟨v, w, j, hR_rank, hO_rank⟩ := exists_reachObs_matrices S Ψ hmin
  obtain ⟨O_left, hOL⟩ := exists_leftInv_of_rank_eq hO_rank
  have hR_unit : IsUnit (reachMatrix S v j) := isUnit_of_rank_eq hR_rank
  let uR := hR_unit.unit
  let Rinv : Matrix (Fin n) (Fin n) ℝ := ↑uR⁻¹
  have hRR : reachMatrix S v j * Rinv = 1 := uR.mul_inv
  have hB_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ j0 : J, euclidNorm (S.B j0) ≤ M :=
    init_bound_of_reachObs S Ψ hmin.1 w O_left hOL hM0 hbd_ud
  let C_vw : ℝ := ∑ l : Fin n, ∑ i : Fin n, Ced * β ^ ((v i).length + (w l).length)
  let Cg : ℝ := max 1 (l2Norm O_left * l2Norm Rinv * C_vw)
  refine ⟨hβ0, hβ1, hB_bd, Cg, le_max_left _ _, fun u ↦ ?_⟩
  have h1 := l2Norm_wordProd_le_reachObs S Ψ hmin.1 v w j O_left hOL Rinv hRR u
  have hsum : ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) ≤
      C_vw * β ^ u.length := by
    have hterm : ∀ l i : Fin n,
        euclidNorm (Ψ (j i) (v i ++ u ++ w l)) ≤
          (Ced * β ^ ((v i).length + (w l).length)) * β ^ u.length := fun l i ↦ by
      refine (hbd (j i) (v i ++ u ++ w l)).trans_eq ?_
      simp only [List.length_append]
      rw [show (v i).length + u.length + (w l).length =
        ((v i).length + (w l).length) + u.length by omega, pow_add]
      ring
    calc ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l))
        ≤ ∑ l : Fin n, ∑ i : Fin n, (Ced * β ^ ((v i).length + (w l).length)) * β ^ u.length :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun i _ ↦ hterm l i
      _ = C_vw * β ^ u.length := by
          simp only [C_vw, Finset.sum_mul]
  calc l2Norm (wordProd S.A u)
      ≤ l2Norm O_left * l2Norm Rinv *
          ∑ l : Fin n, ∑ i : Fin n, euclidNorm (Ψ (j i) (v i ++ u ++ w l)) := h1
    _ ≤ l2Norm O_left * l2Norm Rinv * (C_vw * β ^ u.length) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
    _ = (l2Norm O_left * l2Norm Rinv * C_vw) * β ^ u.length := by ring
    _ ≤ Cg * β ^ u.length := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hβ0.le _)

/-- A family of SO response maps admits a GUES SLS realization if and only if it is uniformly
decaying and has finite Hankel rank. -/
theorem exists_gues_sls_iff [Nonempty U] (Ψ : J → List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SLS U n ny J), S.Realizes Ψ ∧ S.IsGUES) ↔
      IsUD Ψ ∧ Module.Finite ℝ (hankelSpace Ψ) := by
  constructor
  · rintro ⟨n, S, hreal, β, hgues⟩
    have hued := sls_guesWith_implies_isUEDWith S Ψ hreal hgues
    exact ⟨hued.isUD, (realizes_sls_iff_finite_hankelSpace Ψ).mp ⟨n, S, hreal⟩⟩
  · rintro ⟨hud, hfin⟩
    let P : ℕ → Prop := fun m ↦ ∃ S : SLS U m ny J, S.Realizes Ψ
    have hex : ∃ m, P m := (realizes_sls_iff_finite_hankelSpace Ψ).mpr hfin
    classical
    let n := Nat.find hex
    obtain ⟨S, hS⟩ := Nat.find_spec hex
    have hmin : S.IsMinimal Ψ := ⟨hS, fun {n'} S' hS' ↦ Nat.find_min' hex ⟨S', hS'⟩⟩
    exact ⟨n, S, hS, minimal_sls_isGUES_of_isUD S Ψ hmin hud⟩

/-- If `Ψ` is UED with rate `β`, then every minimal SLS realization of `Ψ` is GUES with the
same rate `β`. -/
theorem minimal_sls_isGUESWith [Nonempty U] (Ψ : J → List U → Fin ny → ℝ)
    {β : ℝ} (hued : IsUEDWith Ψ β) {n : ℕ} (S : SLS U n ny J) (hmin : S.IsMinimal Ψ) :
    S.IsGUESWith β :=
  minimal_sls_isGUESWith_of_isUEDWith S Ψ hmin hued

/-- If `Ψ` has finite Hankel rank and is UD, then `Ψ` is UED. -/
theorem isUED_of_finite_hankel_isUD [Nonempty U] (Ψ : J → List U → Fin ny → ℝ)
    (hfin : Module.Finite ℝ (hankelSpace Ψ)) (hud : IsUD Ψ) :
    IsUED Ψ := by
  obtain ⟨n, S, hreal, β, hgues⟩ := (exists_gues_sls_iff Ψ).mpr ⟨hud, hfin⟩
  exact ⟨β, sls_guesWith_implies_isUEDWith S Ψ hreal hgues⟩

end MainTheorem

end

end Papers.arxiv_2607_03849
