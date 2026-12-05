module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiandong Zou, Jianshu Li, Jing Huang, Pan
   Zhou, "Variational Speculative Decoding: Rethinking Draft Training from Token Likelihood to
   Sequence Acceptance", arXiv:2602.05774 (v6), https://arxiv.org/abs/2602.05774v6. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05774.Defs
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Speculative Decoding Unbiasedness and Variational Lower Bound (`arXiv:2602.05774v6`)

Formalizes the speculative decoding preliminary and Theorem 1 of *Variational Speculative Decoding:
Rethinking Draft Training from Token Likelihood to Sequence Acceptance* (`arXiv:2602.05774v6`):

* Section 3 (`sec/pre.tex:6-10`): unbiasedness of single-step speculative draft–verify–resample
  decoding (`speculativeStepProb_eq_target`).
* Section 4.4 (`eq:accepted_len_cond`, `eq:EA_def`): tail probabilities, conditional expectation,
  and tower-law representation of the accepted draft length.
* Theorem 1 (`thm:variational_identity`, `sec/method.tex:167-178`, Appendix C.1
  `sec/app.tex:217-276`): pointwise and expected path-validity lower bounds, Jensen's inequality
  for `exp ∘ log`, the ELBO bound `ℒ_VSD ≤ E[log κ]`, the main lower bound
  `𝒜(q_ψ; x) ≥ ℓ * exp(ℒ_VSD(q_ψ; x))`, multiplicative gain under objective improvements, and
  boundary properties of the self-evaluated VSD objective.

All declarations live in `namespace Papers.arxiv_2602_05774` and rely only on standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2602_05774

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory InformationTheory MeasureTheory

section SingleStepUnbiasedness

private theorem mul_min_one_div_eq_min {a b : ℝ} (ha : 0 < a) :
    a * min 1 (b / a) = min a b := by
  rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ b ha.ne']

private theorem min_add_max_zero_sub (a b : ℝ) :
    min a b + max 0 (b - a) = b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero]

private theorem residualMass_nonneg {V : Type*} (p q : PMF V) (v : V) :
    0 ≤ residualMass p q v :=
  le_max_left 0 _

private theorem min_add_residualMass {V : Type*} (p q : PMF V) (v : V) :
    min (q v).toReal (p v).toReal + residualMass p q v = (p v).toReal :=
  min_add_max_zero_sub (q v).toReal (p v).toReal

private theorem sum_residualMass_eq_one_sub {V : Type*} [Fintype V]
    (p q : PMF V) (hq : ∀ v, q v ≠ 0) :
    (∑ u : V, residualMass p q u) =
      1 - ∑ u : V, (q u).toReal * min 1 ((p u).toReal / (q u).toReal) := by
  have hpoint : ∀ u : V,
      (q u).toReal * min 1 ((p u).toReal / (q u).toReal) + residualMass p q u = (p u).toReal := by
    intro u
    have hq_pos : 0 < (q u).toReal := ENNReal.toReal_pos (hq u) (PMF.apply_ne_top q u)
    rw [mul_min_one_div_eq_min hq_pos, min_add_residualMass]
  have hsum :
      (∑ u : V, (q u).toReal * min 1 ((p u).toReal / (q u).toReal)) +
        ∑ u : V, residualMass p q u = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpoint]
    exact PMF.sum_toReal_eq_one p
  linarith

/-- **Single-step speculative decoding unbiasedness** (`sec/pre.tex:6-10`): when the draft
distribution `q` has full support on `V`, drafting from `q`, accepting with probability
`min(1, p(v) / q(v))`, and resampling on rejection from the normalized positive residual
`max(0, p - q)` yields exact output probability `p(v)` for every token `v`. -/
theorem speculativeStepProb_eq_target {V : Type*} [Fintype V]
    (p q : PMF V) (hq : ∀ v, q v ≠ 0) (v : V) :
    speculativeStepProb p q v = (p v).toReal := by
  change (q v).toReal * min 1 ((p v).toReal / (q v).toReal) +
      (1 - ∑ u : V, (q u).toReal * min 1 ((p u).toReal / (q u).toReal)) *
        (residualMass p q v / ∑ u : V, residualMass p q u) = (p v).toReal
  rw [← sum_residualMass_eq_one_sub p q hq]
  have hq_pos : 0 < (q v).toReal := ENNReal.toReal_pos (hq v) (PMF.apply_ne_top q v)
  rw [mul_min_one_div_eq_min hq_pos]
  by_cases hR : (∑ u : V, residualMass p q u) = 0
  · have hv0 : residualMass p q v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ residualMass_nonneg p q u).mp hR v
        (Finset.mem_univ v)
    rw [hR, zero_mul, add_zero]
    have hadd := min_add_residualMass p q v
    rw [hv0, add_zero] at hadd
    exact hadd
  · rw [mul_div_cancel₀ _ hR]
    exact min_add_residualMass p q v

end SingleStepUnbiasedness

section AcceptedLength

/-- Tail probability identity `P(A(x, z) ≥ k | x, z) = S_k(x, z)` for `0 ≤ k ≤ ℓ`
(`sec/method.tex:146-156`). -/
theorem acceptedLengthPMF_tail_eq_survivalProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) {k : ℕ} (hk : k ≤ ℓ) :
    (∑ j : Fin (ℓ + 1) with k ≤ j.1, (acceptedLengthPMF p q z j).toReal) =
      survivalProb p q z k := by
  have haux : ∀ d : ℕ, d ≤ ℓ →
      (∑ j : Fin (ℓ + 1) with ℓ - d ≤ j.1, (acceptedLengthPMF p q z j).toReal) =
        survivalProb p q z (ℓ - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hfilt : (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ ℓ ≤ j.1) = {Fin.last ℓ} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_last]
        omega
      rw [hfilt, Finset.sum_singleton, acceptedLengthPMF_apply_toReal]
      simp
    | succ d ih =>
      intro hd
      have hmlt : ℓ - (d + 1) < ℓ := by omega
      have hsucc : ℓ - (d + 1) + 1 = ℓ - d := by omega
      let m : Fin (ℓ + 1) := ⟨ℓ - (d + 1), by omega⟩
      have hfilt :
          (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ ℓ - (d + 1) ≤ j.1) =
            insert m (Finset.univ.filter fun j : Fin (ℓ + 1) ↦ ℓ - d ≤ j.1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, m]
        omega
      have hnotmem : m ∉ Finset.univ.filter fun j : Fin (ℓ + 1) ↦ ℓ - d ≤ j.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]
        omega
      rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hd),
        acceptedLengthPMF_apply_toReal]
      simp only [m, hmlt, ↓reduceIte, hsucc, sub_add_cancel]
  have hsub : ℓ - (ℓ - k) = k := Nat.sub_sub_self hk
  rw [← hsub]
  exact haux (ℓ - k) (Nat.sub_le ℓ k)

/-- Conditional expectation of accepted draft length via the tail-sum formula
(`eq:accepted_len_cond`, `sec/method.tex:149-156`):
`E[A(x, z) | x, z] = ∑_{k=1}^ℓ S_k(x, z)`. -/
theorem expected_acceptedLengthPMF_eq_sum_survivalProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    (∑ j : Fin (ℓ + 1), (j.1 : ℝ) * (acceptedLengthPMF p q z j).toReal) =
      ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k := by
  have hrhs :
      (∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k) =
        ∑ k ∈ Finset.Icc 1 ℓ,
          ∑ j : Fin (ℓ + 1) with k ≤ j.1, (acceptedLengthPMF p q z j).toReal := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (acceptedLengthPMF_tail_eq_survivalProb p q z (Finset.mem_Icc.mp hk).2).symm
  rw [hrhs]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 ℓ).filter (fun k ↦ k ≤ j.1) = Finset.Icc 1 j.1 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hj : j.1 ≤ ℓ := Nat.lt_succ_iff.mp j.2
    omega
  rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- Tower-law identity for expected accepted draft length (`eq:EA_def`, `sec/method.tex:157-164`):
`𝒜(q_ψ; x) = E_{z ~ q_ψ}[E[A(x, z) | x, z]]`. -/
theorem expectedAcceptedLength_eq_tower {ℓ : ℕ} {V : Type*} [Fintype V]
    (p q : AutoregressiveLaw ℓ V) :
    expectedAcceptedLength p q =
      ∑ z : Fin ℓ → V, (q.seqPMF z).toReal *
        ∑ j : Fin (ℓ + 1), (j.1 : ℝ) * (acceptedLengthPMF p q z j).toReal := by
  change (∑ z : Fin ℓ → V, (q.seqPMF z).toReal * ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k) = _
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [expected_acceptedLengthPMF_eq_sum_survivalProb]

end AcceptedLength

section VariationalLowerBound

/-- Pointwise path-validity lower bound on conditional expected accepted length
(`eq:A_ge_Lkappa_pointwise`, `sec/app.tex:229-238`):
`∑_{k=1}^ℓ S_k(x, z) ≥ ℓ * κ(x, z)`. -/
theorem sum_survivalProb_ge_mul_pathValidityProb {ℓ : ℕ} {V : Type*}
    (p q : AutoregressiveLaw ℓ V) (z : Fin ℓ → V) :
    ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k ≥ (ℓ : ℝ) * pathValidityProb p q z := by
  have hle :
      (∑ _k ∈ Finset.Icc 1 ℓ, pathValidityProb p q z) ≤
        ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← survivalProb_length p q z]
    exact survivalProb_antitone p q z (Finset.mem_Icc.mp hk).2
  have hconst : (∑ _k ∈ Finset.Icc 1 ℓ, pathValidityProb p q z) =
      (ℓ : ℝ) * pathValidityProb p q z := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  exact hconst ▸ hle

/-- Expected path-validity lower bound on expected accepted length (`eq:A_ge_Lkappa`,
`sec/app.tex:239-243`): `𝒜(q_ψ; x) ≥ ℓ * E_{z ~ q_ψ}[κ(x, z)]`. -/
theorem expectedAcceptedLength_ge_mul_expect_pathValidityProb {ℓ : ℕ} {V : Type*} [Fintype V]
    (p q : AutoregressiveLaw ℓ V) :
    expectedAcceptedLength p q ≥
      (ℓ : ℝ) * ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * pathValidityProb p q z := by
  change (ℓ : ℝ) * (∑ z : Fin ℓ → V, (q.seqPMF z).toReal * pathValidityProb p q z) ≤
    ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * ∑ k ∈ Finset.Icc 1 ℓ, survivalProb p q z k
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hmul :
      (ℓ : ℝ) * ((q.seqPMF z).toReal * pathValidityProb p q z) =
        (q.seqPMF z).toReal * ((ℓ : ℝ) * pathValidityProb p q z) := by ring
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (sum_survivalProb_ge_mul_pathValidityProb p q z)
    ENNReal.toReal_nonneg

/-- Discrete Jensen inequality for `exp ∘ log` (`eq:jensen_kappa`, `sec/app.tex:246-252`):
for any finite probability mass function `q` and function `κ` positive on `supp(q)`,
`E_q[κ] ≥ exp(E_q[log κ])`. -/
theorem expect_ge_exp_expect_log {α : Type*} [Fintype α] (q : PMF α) {κ : α → ℝ}
    (hκ : ∀ z, q z ≠ 0 → 0 < κ z) :
    (∑ z : α, (q z).toReal * κ z) ≥ Real.exp (∑ z : α, (q z).toReal * Real.log (κ z)) := by
  set m : ℝ := ∑ z : α, (q z).toReal * Real.log (κ z)
  have hpoint : ∀ z : α,
      (q z).toReal * (Real.exp m * (Real.log (κ z) - m + 1)) ≤ (q z).toReal * κ z := by
    intro z
    by_cases hqz : q z = 0
    · simp [hqz]
    · have hpos : 0 < κ z := hκ z hqz
      have hexp : Real.exp m * (Real.log (κ z) - m + 1) ≤ κ z := by
        have h1 : Real.log (κ z) - m + 1 ≤ Real.exp (Real.log (κ z) - m) :=
          Real.add_one_le_exp (Real.log (κ z) - m)
        have h2 : Real.exp m * (Real.log (κ z) - m + 1) ≤
            Real.exp m * Real.exp (Real.log (κ z) - m) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
        rw [← Real.exp_add, add_sub_cancel, Real.exp_log hpos] at h2
        exact h2
      exact mul_le_mul_of_nonneg_left hexp ENNReal.toReal_nonneg
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hpoint z
  have hlhs :
      (∑ z : α, (q z).toReal * (Real.exp m * (Real.log (κ z) - m + 1))) = Real.exp m := by
    have hrew : ∀ z : α,
        (q z).toReal * (Real.exp m * (Real.log (κ z) - m + 1)) =
          Real.exp m * ((q z).toReal * Real.log (κ z) + (q z).toReal * (1 - m)) := fun z ↦ by ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one q]
    change Real.exp m * (m + 1 * (1 - m)) = Real.exp m
    ring
  rw [hlhs] at hsum
  exact hsum

/-- Lower bound on expected accepted length in terms of expected log path validity
(`eq:A_lower_by_Elogkappa`, `sec/app.tex:253-259`):
`𝒜(q_ψ; x) ≥ ℓ * exp(E_{z ~ q_ψ}[log κ(x, z)])`. -/
theorem expectedAcceptedLength_ge_mul_exp_expect_log {ℓ : ℕ} {V : Type*} [Fintype V]
    (p q : AutoregressiveLaw ℓ V)
    (hκ : ∀ z, q.seqPMF z ≠ 0 → 0 < pathValidityProb p q z) :
    expectedAcceptedLength p q ≥
      (ℓ : ℝ) * Real.exp (∑ z : Fin ℓ → V,
        (q.seqPMF z).toReal * Real.log (pathValidityProb p q z)) :=
  le_trans
    (mul_le_mul_of_nonneg_left (expect_ge_exp_expect_log q.seqPMF hκ) (Nat.cast_nonneg ℓ))
    (expectedAcceptedLength_ge_mul_expect_pathValidityProb p q)

/-- Non-negativity of KL divergence implies the VSD objective is bounded above by expected
log path validity (`eq:ELBO_le_Elogkappa`, `sec/app.tex:262-266`). -/
theorem vsdObjective_le_expect_log {α : Type*} [Fintype α] [MeasurableSpace α]
    (p q : PMF α) (κ : α → ℝ) :
    vsdObjective p q κ ≤ ∑ z : α, (q z).toReal * Real.log (κ z) :=
  sub_le_self _ ENNReal.toReal_nonneg

/-- **Theorem 1** (`thm:variational_identity`, `eq:A_lower_by_Elogkappa1`, `eq:A_lower_by_ELBO`,
`sec/method.tex:167-177`, `sec/app.tex:217-276`): the expected accepted draft length is lower
bounded by `ℓ * exp(ℒ_VSD(q_ψ; x))`. -/
theorem expectedAcceptedLength_ge_mul_exp_selfVsdObjective {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p q : AutoregressiveLaw ℓ V)
    (hκ : ∀ z, q.seqPMF z ≠ 0 → 0 < pathValidityProb p q z) :
    expectedAcceptedLength p q ≥ (ℓ : ℝ) * Real.exp (selfVsdObjective p q) := by
  have h1 : selfVsdObjective p q ≤
      ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z) :=
    vsdObjective_le_expect_log p.seqPMF q.seqPMF (pathValidityProb p q)
  exact le_trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (Nat.cast_nonneg ℓ))
    (expectedAcceptedLength_ge_mul_exp_expect_log p q hκ)

/-- Multiplicative gain on the accepted-length lower bound (`sec/method.tex:178`,
`sec/app.tex:274-275`): an additive increase `L₂ ≥ L₁ + Δ` in the VSD objective multiplies the
guaranteed accepted-length lower bound by `exp(Δ)`. -/
theorem mul_exp_vsdObjective_gain {ℓ : ℕ} {L₁ L₂ Δ : ℝ} (h : L₂ ≥ L₁ + Δ) :
    (ℓ : ℝ) * Real.exp L₂ ≥ Real.exp Δ * ((ℓ : ℝ) * Real.exp L₁) := by
  have hrew : Real.exp Δ * ((ℓ : ℝ) * Real.exp L₁) = (ℓ : ℝ) * Real.exp (L₁ + Δ) := by
    rw [Real.exp_add]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Nat.cast_nonneg ℓ)

/-- The self-evaluated VSD objective is always non-positive, since `κ(x, z) ∈ [0, 1]` and
`D_KL ≥ 0`. -/
theorem selfVsdObjective_le_zero {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p q : AutoregressiveLaw ℓ V) :
    selfVsdObjective p q ≤ 0 := by
  have h1 : selfVsdObjective p q ≤
      ∑ z : Fin ℓ → V, (q.seqPMF z).toReal * Real.log (pathValidityProb p q z) :=
    vsdObjective_le_expect_log p.seqPMF q.seqPMF (pathValidityProb p q)
  refine le_trans h1 (Finset.sum_nonpos fun z _ ↦ ?_)
  exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
    (Real.log_nonpos (pathValidityProb_nonneg p q z) (pathValidityProb_le_one p q z))

/-- When the draft law equals the target law, the self-evaluated VSD objective attains its global
maximum `0`. -/
theorem selfVsdObjective_self_eq_zero {ℓ : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (Fin ℓ → V)] (p : AutoregressiveLaw ℓ V) :
    selfVsdObjective p p = 0 := by
  change (∑ z : Fin ℓ → V, (p.seqPMF z).toReal * Real.log (pathValidityProb p p z)) -
      (klDiv p.seqPMF.toMeasure p.seqPMF.toMeasure).toReal = 0
  have hsum :
      (∑ z : Fin ℓ → V, (p.seqPMF z).toReal * Real.log (pathValidityProb p p z)) = 0 := by
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : p.seqPMF z = 0
    · simp [hz]
    · have hsteps : ∀ i : Fin ℓ, p.step i (prefixTake i z) (z i) ≠ 0 := by
        rw [AutoregressiveLaw.seqPMF_apply] at hz
        exact fun i ↦ Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)
      rw [pathValidityProb_self hsteps, Real.log_one, mul_zero]
  rw [hsum, klDiv_self, ENNReal.toReal_zero, sub_zero]

end VariationalLowerBound

end Papers.arxiv_2602_05774

end
