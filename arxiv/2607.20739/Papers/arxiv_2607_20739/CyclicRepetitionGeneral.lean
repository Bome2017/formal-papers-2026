module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_20739.CyclicRepetitionConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Cyclic Repetition: General-`c` `iIndepFun` Convergence

Unconditional decoded `ProbabilityTheory.iIndepFun` second-moment variance bounds and geometric
convergence for
`pgcCrTraj` across all `0 < c`, `0 < n`, and `s < n`, under standard Lean axioms without
`[SecondCountableTopology E]`, via the $S_t$-zeroed trajectory `pgcCrZeroTraj` and
`sum_range_one_add_pow_le_sharp`.

## Main declarations

* `Papers.arxiv_2607_20739.lemma_cr2_decoded_iIndepFun_general`
* `Papers.arxiv_2607_20739.theorem_cr_real_decoded_general_lr`
* `Papers.arxiv_2607_20739.theorem_cr_real_decoded_general`

From `preprint.tex` (`arXiv:2607.20739v1`, Section V-C, App. F).
-/

public section
namespace Papers.arxiv_2607_20739
open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

section PGCCRZeroDef
variable {Ω Ωs E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pgcCrDecodedGradByHolder_congr_crG {n s c t : ℕ} {K : Finset ℕ}
    {g₁ g₂ : ℕ → ℕ → ℕ → E} (hg : ∀ step ≤ t, ∀ i r, g₁ step i r = g₂ step i r) :
    pgcCrDecodedGradByHolder n s c t K g₁ = pgcCrDecodedGradByHolder n s c t K g₂ := by
  simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
  congr 1; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ hg (t - l) (Nat.sub_le t l) _ _

/-- $S_t$-zeroed auxiliary PGC-CR trajectory: identical to `pgcCrTraj`, except every oracle call
on `{(step, i, r) | step = pgcCrEvalStep c t i r}` replaces `G i (β_zero step ω) (Z step i r ω)`
with `gradF (β_zero step ω)`. -/
private noncomputable def pgcCrZeroTraj (n s c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) : ℕ → Ω → E
  | 0, _ => β₀
  | u + 1, ω => pgcCrZeroTraj n s c t η β₀ gradF G Z J u ω -
      η • pgcCrDecodedGradByHolder n s c u (J u ω) (fun step i r ↦
        if _h : step ≤ u then
          if step = pgcCrEvalStep c t i r then gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω)
          else G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω) (Z step i r ω)
        else 0)
termination_by u => u

private lemma pgcCrZeroTraj_zero (n s c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (ω : Ω) :
    pgcCrZeroTraj n s c t η β₀ gradF G Z J 0 ω = β₀ := by rw [pgcCrZeroTraj]

private lemma pgcCrZeroTraj_succ (n s c t : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E)
    (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (u : ℕ) (ω : Ω) :
    pgcCrZeroTraj n s c t η β₀ gradF G Z J (u + 1) ω =
      pgcCrZeroTraj n s c t η β₀ gradF G Z J u ω -
        η • pgcCrDecodedGradByHolder n s c u (J u ω) (fun step i r ↦
          if step = pgcCrEvalStep c t i r then gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω)
          else G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω) (Z step i r ω)) := by
  rw [pgcCrZeroTraj]; congr 2
  exact pgcCrDecodedGradByHolder_congr_crG fun _ hstep _ _ ↦ by simp only [hstep, ↓reduceDIte]

/-- For all `v ≤ t - (c - 1)`, `pgcCrZeroTraj` coincides identically with `pgcCrTraj`. -/
private lemma pgcCrZeroTraj_eq_of_le_sub {n s c t : ℕ} (hc : 0 < c) (η : ℝ) (β₀ : E)
    (gradF : E → E) (G : ℕ → E → Ωs → E) (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ)
    {v : ℕ} (hv : v ≤ t - (c - 1)) (ω : Ω) :
    pgcCrZeroTraj n s c t η β₀ gradF G Z J v ω = pgcCrTraj n s c η β₀ G Z J v ω := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    cases v with
    | zero => rw [pgcCrZeroTraj_zero, pgcCrTraj_zero]
    | succ w =>
      rw [pgcCrZeroTraj_succ, pgcCrTraj_succ, ih w (Nat.lt_succ_self w) (by omega)]
      congr 2; refine pgcCrDecodedGradByHolder_congr_crG fun step hstep i r ↦ ?_
      have hge := pgcCrEvalStep_ge_sub hc t i r
      simp only [show step ≠ pgcCrEvalStep c t i r by omega, ↓reduceIte,
        ih step (Nat.lt_succ_of_le hstep) (by omega)]

/-- **Active-window closure:** for `u < t`, `l < c`, and `j : ℕ`, setting `r = pgcSlot c u l`
and `step = u - l`, either `step = pgcCrEvalStep c t ((j + r) % n) r` or
`pgcCrZeroTraj ... step ω = pgcCrTraj ... step ω` identically. -/
private lemma pgcCrEvalStep_active_closure {n s c t u l : ℕ} (hc : 0 < c)
    (hu_lt : u < t) (j : ℕ) (η : ℝ) (β₀ : E) (gradF : E → E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) :
    let r := pgcSlot c u l; let step := u - l
    step = pgcCrEvalStep c t ((j + r) % n) r ∨
      ∀ ω, pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω = pgcCrTraj n s c η β₀ G Z J step ω := by
  dsimp only; set r := pgcSlot c u l; set step := u - l
  by_cases hle : step ≤ t - (c - 1)
  · exact Or.inr fun ω ↦ pgcCrZeroTraj_eq_of_le_sub hc η β₀ gradF G Z J hle ω
  · left; have hgt : t - (c - 1) < step := Nat.lt_of_not_le hle
    have hdiff_lt : t - step < c := by omega
    have hr_cast : (r : ℤ) = ((u : ℤ) - 1 - (l : ℤ)) % (c : ℤ) := by
      dsimp only [r]
      rw [pgcSlot_def, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.2 hc).ne')]
    have hmod_eq : ((t : ℤ) - 1 - (r : ℤ)) % (c : ℤ) = ((t - step : ℕ) : ℤ) := by
      calc ((t : ℤ) - 1 - (r : ℤ)) % (c : ℤ)
          = (((t : ℤ) - 1) % (c : ℤ) - ((u : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) % (c : ℤ) := by
            rw [hr_cast, Int.sub_emod, Int.emod_emod]
        _ = ((t - step : ℕ) : ℤ) % (c : ℤ) := by
            rw [← Int.sub_emod, show ((t : ℤ) - 1) - ((u : ℤ) - 1 - (l : ℤ)) =
              ((t - step : ℕ) : ℤ) by dsimp only [step]; omega]
        _ = ((t - step : ℕ) : ℤ) :=
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hdiff_lt)
    rw [pgcCrEvalStep_def, show pgcSlot c t r = t - step by
      rw [pgcSlot_def, hmod_eq, Int.toNat_natCast]]; omega

private lemma pgcCrZeroTraj_diff_step_split {n s c t u : ℕ} (hc : 0 < c) (hu_lt : u < t)
    (η : ℝ) (β₀ : E) (gradF : E → E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (K : Finset ℕ) (ω : Ω) :
    let β := pgcCrTraj n s c η β₀ G Z J; let β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
    let d_grad : ℕ → ℕ → ℕ → E := fun step i r ↦
      if step = pgcCrEvalStep c t i r then gradF (β step ω) - gradF (β_zero step ω) else 0
    let d_noise : ℕ → ℕ → ℕ → E := fun step i r ↦
      if step = pgcCrEvalStep c t i r then G i (β step ω) (Z step i r ω) - gradF (β step ω) else 0
    pgcCrDecodedGradByHolder n s c u K (fun step i r ↦ G i (β step ω) (Z step i r ω)) -
      pgcCrDecodedGradByHolder n s c u K (fun step i r ↦
        if step = pgcCrEvalStep c t i r then gradF (β_zero step ω)
        else G i (β_zero step ω) (Z step i r ω)) =
      pgcCrDecodedGradByHolder n s c u K d_grad + pgcCrDecodedGradByHolder n s c u K d_noise := by
  dsimp only; simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def, ← smul_sub,
    ← sum_sub_distrib, ← smul_add, ← sum_add_distrib]
  congr 1; refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  by_cases hst : u - l = pgcCrEvalStep c t ((j + pgcSlot c u l) % n) (pgcSlot c u l)
  · simp only [hst, ↓reduceIte]; abel
  · rcases pgcCrEvalStep_active_closure (s := s) hc hu_lt j η β₀ gradF G Z J (l := l) with
      heq | hβ_eq
    · exact (hst heq).elim
    · simp only [hst, ↓reduceIte, hβ_eq ω, sub_self, add_zero]

end PGCCRZeroDef

section PGCCRPrefixSets

private abbrev crPrefixG (t : ℕ) : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
  {idx | (∃ p, idx = Sum.inl p ∧ p.1 < t) ∨ (∃ k, idx = Sum.inr k ∧ k < t)}
private abbrev crTargetSetG (c t : ℕ) : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
  {idx | ∃ step i r, idx = Sum.inl (step, i, r) ∧ step = pgcCrEvalStep c t i r}
private abbrev crZeroPrefixG (c t u : ℕ) : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := crPrefixG u \ crTargetSetG c t

private lemma crPrefixG_mono {s t : ℕ} (hst : s ≤ t) : crPrefixG s ⊆ crPrefixG t := by
  rintro idx (⟨p, rfl, hp⟩ | ⟨k, rfl, hk⟩)
  exacts [Or.inl ⟨p, rfl, lt_of_lt_of_le hp hst⟩, Or.inr ⟨k, rfl, lt_of_lt_of_le hk hst⟩]
private lemma crZeroPrefixG_mono {c t u v : ℕ} (huv : u ≤ v) :
    crZeroPrefixG c t u ⊆ crZeroPrefixG c t v := fun _ h ↦ ⟨crPrefixG_mono huv h.1, h.2⟩
private lemma inl_not_mem_crPrefixG (t i r : ℕ) : Sum.inl (t, i, r) ∉ crPrefixG t := by
  rintro (⟨p, heq, hp⟩ | ⟨_, heq, _⟩) <;> cases heq; exact Nat.lt_irrefl t hp
private lemma inl_mem_crPrefixG_succ {step t : ℕ} (h : step ≤ t) (i r : ℕ) :
    Sum.inl (step, i, r) ∈ crPrefixG (t + 1) := Or.inl ⟨(step, i, r), rfl, Nat.lt_succ_of_le h⟩
private lemma inl_mem_crZeroPrefixG_succ {c t step u i r : ℕ} (hstep : step ≤ u)
    (hne : step ≠ pgcCrEvalStep c t i r) : Sum.inl (step, i, r) ∈ crZeroPrefixG c t (u + 1) :=
  ⟨inl_mem_crPrefixG_succ hstep i r, by rintro ⟨_, _, _, heq, hst⟩; cases heq; exact hne hst⟩
private lemma inr_mem_crZeroPrefixG_succ (c t u : ℕ) : Sum.inr u ∈ crZeroPrefixG c t (u + 1) :=
  ⟨Or.inr ⟨u, rfl, Nat.lt_succ_self u⟩, by rintro ⟨_, _, _, heq, _⟩; cases heq⟩
private lemma inl_eval_not_mem_crZeroPrefixG (c t u i r : ℕ) :
    Sum.inl (pgcCrEvalStep c t i r, i, r) ∉ crZeroPrefixG c t u :=
  fun h ↦ h.2 ⟨pgcCrEvalStep c t i r, i, r, rfl, rfl⟩
private lemma crPrefixG_sub_diff_inr {u k : ℕ} (hk : k ≤ u) :
    crPrefixG k ⊆ crPrefixG (u + 1) \ {Sum.inr u} := fun _ hidx ↦
  ⟨crPrefixG_mono (Nat.lt_succ_of_le hk).le hidx, by
    rintro rfl; rcases hidx with ⟨_, heq, _⟩ | ⟨m, heq, hm⟩ <;> cases heq; omega⟩

end PGCCRPrefixSets

section PGCCRStochasticHelpers

private lemma memLp_sum_finset_crG {Ω E ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma pgcCrJointSource_meas_crG {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t)) :
    ∀ idx : (ℕ × ℕ × ℕ) ⊕ ℕ, Measurable (pgcCrJointSource Z J idx)
  | Sum.inl (s, i, r) => by
    change Measurable (fun ω ↦ _); simp_rw [pgcCrJointSource_inl]
    exact measurable_inl.comp (hZ_meas s i r)
  | Sum.inr t => by
    change Measurable (fun ω ↦ _); simp_rw [pgcCrJointSource_inr]
    exact measurable_inr.comp (hJ_meas t)

private lemma measurable_Z_blockSigma_crG {Ω Ωs : Type*} [MeasurableSpace Ωs]
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ} {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)}
    {step i r : ℕ} (hmem : Sum.inl (step, i, r) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S]
      (Z step i r) := fun U hU ↦ by
  have hV : MeasurableSet (Sum.inl '' U : Set (Ωs ⊕ Finset ℕ)) := measurableSet_sum_iff.2
    ⟨by simpa [Set.preimage_image_eq _ Sum.inl_injective] using hU,
      by rw [show Sum.inr ⁻¹' (Sum.inl '' U : Set (Ωs ⊕ Finset ℕ)) = ∅ by ext; simp]; exact .empty⟩
  rw [show (Z step i r) ⁻¹' U = (pgcCrJointSource Z J (Sum.inl (step, i, r))) ⁻¹' (Sum.inl '' U)
    from by ext ω; simp [pgcCrJointSource_inl]]
  exact (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := pgcCrJointSource Z J) (i := Sum.inl (step, i, r)) hmem) hV

private lemma measurable_J_blockSigma_crG {Ω Ωs : Type*} [MeasurableSpace Ωs]
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ} {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {t : ℕ}
    (hmem : Sum.inr t ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] (J t) := by
  have hret : Measurable (Sum.elim (fun _ : Ωs ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
    measurable_const.sumElim measurable_id
  simpa [Function.comp_def, pgcCrJointSource_inr] using hret.comp
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := pgcCrJointSource Z J)
      (i := Sum.inr t) hmem)

private lemma indepFun_Z_of_not_mem_blockSigma_crG {Ω Ωs : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ωs]
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {step i r : ℕ} (hnot : Sum.inl (step, i, r) ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] X) :
    IndepFun X (Z step i r) P := by
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    simpa [measure_univ] using congrArg P (Set.eq_empty_of_isEmpty (Set.univ : Set Ω))
  simpa [Function.comp_def, pgcCrJointSource_inl] using
    (indepFun_blockSigma_singleton hJoint_indep (pgcCrJointSource_meas_crG hZ_meas hJ_meas)
      hnot hX).comp measurable_id (measurable_id.sumElim (measurable_const (a := Z step i r ω₀)))

private lemma indepFun_J_of_not_mem_blockSigma_crG {Ω Ωs : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace Ωs] {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {t : ℕ} (hnot : Sum.inr t ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] X) :
    IndepFun X (J t) P := by
  have hret : Measurable (Sum.elim (fun _ : Ωs ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
    measurable_const.sumElim measurable_id
  simpa [Function.comp_def, pgcCrJointSource_inr] using
    (indepFun_blockSigma_singleton hJoint_indep (pgcCrJointSource_meas_crG hZ_meas hJ_meas)
      hnot hX).comp measurable_id hret

private lemma pgcCrDecoded_memLp_and_powerset_crG {Ω Ωs E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n s c u : ℕ} {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) {g : Ω → ℕ → ℕ → ℕ → E}
    (hg_L2 : ∀ step ≤ u, ∀ i r, MemLp (fun ω ↦ g ω step i r) 2 P)
    (hg_sm_glob : ∀ step ≤ u, ∀ i r, StronglyMeasurable (fun ω ↦ g ω step i r))
    (hg_sm_blk : ∀ step ≤ u, ∀ i r, StronglyMeasurable[TauCeti.Probability.blockSigma
      (pgcCrJointSource Z J) (crPrefixG (u + 1) \ {Sum.inr u})] (fun ω ↦ g ω step i r)) :
    let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c u K (g ω)
    (∀ K, MemLp (fK K) 2 P) ∧ MemLp (fun ω ↦ fK (J u ω) ω) 2 P ∧
      ∫ ω, ‖fK (J u ω) ω‖ ^ 2 ∂P = (((range n).powersetCard (n - s)).card : ℝ)⁻¹ *
        ∑ K ∈ (range n).powersetCard (n - s), ∫ ω, ‖fK K ω‖ ^ 2 ∂P := by
  dsimp only; let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c u K (g ω)
  have hfK_sm : ∀ (m : MeasurableSpace Ω),
      (∀ step ≤ u, ∀ i r, StronglyMeasurable[m] fun ω ↦ g ω step i r) →
      ∀ K, StronglyMeasurable[m] (fK K) := fun m hm K ↦ by
    simp only [fK, pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
    exact (Finset.stronglyMeasurable_fun_sum (m := m) K fun j _ ↦ Finset.stronglyMeasurable_fun_sum
      (m := m) (range c) fun l _ ↦ hm (u - l) (Nat.sub_le u l) _ _).const_smul _
  have hfK_L2 : ∀ K, MemLp (fK K) 2 P := fun K ↦ by
    simp only [fK, pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
    exact (memLp_sum_finset_crG K fun j _ ↦ memLp_sum_finset_crG (range c) fun l _ ↦
      hg_L2 (u - l) (Nat.sub_le u l) _ _).const_smul _
  have hY_int : ∀ K ∈ (range n).powersetCard (n - s), Integrable (fun ω ↦ ‖fK K ω‖ ^ 2) P :=
    fun K _ ↦ (hfK_L2 K).integrable_norm_pow (by norm_num)
  have hpow := integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas u) (hJ_map u) hY_int
    fun K _ ↦ (indepFun_J_of_not_mem_blockSigma_crG hZ_meas hJ_meas hJoint_indep
      (show Sum.inr u ∉ crPrefixG (u + 1) \ {Sum.inr u} from fun h ↦ h.2 rfl)
      ((continuous_pow 2).comp continuous_norm |>.comp_stronglyMeasurable
        (hfK_sm _ hg_sm_blk K)).measurable).symm
  exact ⟨hfK_L2, (memLp_two_iff_integrable_sq_norm (stronglyMeasurable_comp_finset inferInstance
    (hJ_meas u) (hfK_sm _ hg_sm_glob)).aestronglyMeasurable).2 hpow.1, hpow.2⟩

private lemma pgcCrZeroTraj_stronglyMeasurable_factor {Ω Ωs E : Type*} [MeasurableSpace Ωs]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n s c t : ℕ) (η : ℝ) (β₀ : E) {gradF : E → E} (hgrad_cont : Continuous gradF)
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (u : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
      (crZeroPrefixG c t u)] (pgcCrZeroTraj n s c t η β₀ gradF G Z J u) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    cases u with
    | zero =>
      rw [show pgcCrZeroTraj n s c t η β₀ gradF G Z J 0 = fun _ ↦ β₀ from
        funext (pgcCrZeroTraj_zero n s c t η β₀ gradF G Z J)]; exact stronglyMeasurable_const
    | succ v =>
      let mV := TauCeti.Probability.blockSigma (pgcCrJointSource Z J) (crZeroPrefixG c t (v + 1))
      let gStep : ℕ → ℕ → ℕ → Ω → E := fun step i r ω ↦
        if step = pgcCrEvalStep c t i r then gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω)
        else G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω) (Z step i r ω)
      have hterm_sm : ∀ step ≤ v, ∀ i r, StronglyMeasurable[mV] (gStep step i r) :=
        fun step hstep i r ↦ by
          have hβs_sm : StronglyMeasurable[mV] (pgcCrZeroTraj n s c t η β₀ gradF G Z J step) :=
            (ih step (Nat.lt_succ_of_le hstep)).mono (TauCeti.Probability.blockSigma_mono
              (crZeroPrefixG_mono (Nat.lt_succ_of_le hstep).le))
          by_cases hst : step = pgcCrEvalStep c t i r
          · rw [show gStep step i r = fun ω ↦ gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z J step
              ω) from funext fun _ ↦ by simp only [gStep, hst, ↓reduceIte]]
            exact hgrad_cont.comp_stronglyMeasurable hβs_sm
          · rw [show gStep step i r = fun ω ↦ G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω)
              (Z step i r ω) from funext fun _ ↦ by simp only [gStep, hst, ↓reduceIte]]
            exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk
              (measurable_Z_blockSigma_crG (inl_mem_crZeroPrefixG_succ hstep hst)))
      let fK : Finset ℕ → Ω → E := fun K ω ↦
        pgcCrDecodedGradByHolder n s c v K (fun step i r ↦ gStep step i r ω)
      have hdec_sm : StronglyMeasurable[mV] (fun ω ↦ fK (J v ω) ω) :=
        stronglyMeasurable_comp_finset mV
          (measurable_J_blockSigma_crG (inr_mem_crZeroPrefixG_succ c t v)) fun K ↦ by
            simp only [fK, pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
            exact (Finset.stronglyMeasurable_fun_sum (m := mV) K fun j _ ↦
              Finset.stronglyMeasurable_fun_sum (m := mV) (range c) fun l _ ↦
                hterm_sm (v - l) (Nat.sub_le v l) _ _).const_smul _
      rw [show pgcCrZeroTraj n s c t η β₀ gradF G Z J (v + 1) = fun ω ↦
          pgcCrZeroTraj n s c t η β₀ gradF G Z J v ω - η • fK (J v ω) ω from
        funext (pgcCrZeroTraj_succ n s c t η β₀ gradF G Z J v)]
      exact ((ih v (Nat.lt_succ_self v)).mono (TauCeti.Probability.blockSigma_mono
        (crZeroPrefixG_mono (Nat.le_succ v)))).sub (hdec_sm.const_smul _)

private lemma pgcCrZeroTraj_memLp {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n s c t : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {μ : ℕ → Measure Ωs}
    [∀ i, IsProbabilityMeasure (μ i)] {G : ℕ → E → Ωs → E}
    (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) (η : ℝ) (β₀ : E) (u : ℕ) :
    MemLp (pgcCrZeroTraj n s c t η β₀ gradF G Z J u) 2 P := by
  let W := pgcCrJointSource Z J; have hW_meas := pgcCrJointSource_meas_crG hZ_meas hJ_meas
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    cases u with
    | zero =>
      rw [show pgcCrZeroTraj n s c t η β₀ gradF G Z J 0 = fun _ ↦ β₀ from
        funext (pgcCrZeroTraj_zero n s c t η β₀ gradF G Z J)]; exact memLp_const β₀
    | succ v =>
      let gZ : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦
        if step = pgcCrEvalStep c t i r then gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω)
        else G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J step ω) (Z step i r ω)
      have hL2_s : ∀ step ≤ v, ∀ i r, MemLp (fun ω ↦ gZ ω step i r) 2 P := fun step hstep i r ↦ by
        have hgrad_L2 := memLp_grad_of_hasLipschitzGrad hsmooth (ih step (Nat.lt_succ_of_le hstep))
        by_cases hst : step = pgcCrEvalStep c t i r
        · rw [show (fun ω ↦ gZ ω step i r) = fun ω ↦ gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z
              J step ω) from funext fun _ ↦ by simp only [gZ, hst, ↓reduceIte]]
          exact hgrad_L2
        · rw [show (fun ω ↦ gZ ω step i r) = fun ω ↦ G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J
              step ω) (Z step i r ω) from funext fun _ ↦ by simp only [gZ, hst, ↓reduceIte]]
          have hβs_fac := pgcCrZeroTraj_stronglyMeasurable_factor n s c t η β₀
            hsmooth.continuous_grad hG_sm Z J step
          exact (memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
            (hG_var i) (hβs_fac.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx))
            hgrad_L2 (hZ_meas step i r) (hZ_map step i r) (indepFun_Z_of_not_mem_blockSigma_crG
              hZ_meas hJ_meas hJoint_indep (S := crZeroPrefixG c t step)
              (fun h ↦ inl_not_mem_crPrefixG step i r h.1) hβs_fac.measurable)).1
      have hsm_blk : ∀ step ≤ v, ∀ i r,
          StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefixG (v + 1) \ {Sum.inr v})]
            (fun ω ↦ gZ ω step i r) := fun step hstep i r ↦ by
        have hβs_sm := (pgcCrZeroTraj_stronglyMeasurable_factor n s c t η β₀
          hsmooth.continuous_grad hG_sm Z J step).mono
          (TauCeti.Probability.blockSigma_mono fun _ h ↦ crPrefixG_sub_diff_inr hstep h.1)
        by_cases hst : step = pgcCrEvalStep c t i r
        · rw [show (fun ω ↦ gZ ω step i r) = fun ω ↦ gradF (pgcCrZeroTraj n s c t η β₀ gradF G Z
              J step ω) from funext fun _ ↦ by simp only [gZ, hst, ↓reduceIte]]
          exact hsmooth.continuous_grad.comp_stronglyMeasurable hβs_sm
        · rw [show (fun ω ↦ gZ ω step i r) = fun ω ↦ G i (pgcCrZeroTraj n s c t η β₀ gradF G Z J
              step ω) (Z step i r ω) from funext fun _ ↦ by simp only [gZ, hst, ↓reduceIte]]
          exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk
            (measurable_Z_blockSigma_crG ⟨inl_mem_crPrefixG_succ hstep i r, by simp⟩))
      have hdec_L2 := (pgcCrDecoded_memLp_and_powerset_crG (n := n) (s := s) (c := c) (u := v)
        hZ_meas hJ_meas hJ_map hJoint_indep hL2_s (fun step hstep i r ↦
          (hsm_blk step hstep i r).mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦
            hW_meas idx)) hsm_blk).2.1
      rw [show pgcCrZeroTraj n s c t η β₀ gradF G Z J (v + 1) = fun ω ↦ pgcCrZeroTraj n s c t η β₀
          gradF G Z J v ω - η • pgcCrDecodedGradByHolder n s c v (J v ω) (gZ ω) from
        funext (pgcCrZeroTraj_succ n s c t η β₀ gradF G Z J v)]
      exact (ih v (Nat.lt_succ_self v)).sub (hdec_L2.const_smul _)

private lemma pgcCrZeroTraj_grad_inner_delta_zero {Ω Ωs E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ωs] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {n s c t u : ℕ}
    {L ξ : ℝ} {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)] {G : ℕ → E → Ωs → E}
    (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) (η : ℝ) (β₀ : E) (i r : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J; let β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
    let st := pgcCrEvalStep c t i r
    Integrable (fun ω ↦ ⟪gradF (β_zero u ω), G i (β st ω) (Z st i r ω) - gradF (β st ω)⟫) P ∧
      ∫ ω, ⟪gradF (β_zero u ω), G i (β st ω) (Z st i r ω) - gradF (β st ω)⟫ ∂P = 0 := by
  dsimp only; set st := pgcCrEvalStep c t i r; let W := pgcCrJointSource Z J
  have hW_meas := pgcCrJointSource_meas_crG hZ_meas hJ_meas
  have hgzu_L2 := memLp_grad_of_hasLipschitzGrad hsmooth
    (pgcCrZeroTraj_memLp (c := c) (t := t) hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas
      hJ_map hJoint_indep η β₀ u)
  have hδ_L2 := (pgcCrEval_memLp_and_var (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp
    hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t i r).2.1
  let S_both : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := crZeroPrefixG c t u ∪ crPrefixG st
  have hnot_both : Sum.inl (st, i, r) ∉ S_both := by
    rintro (h1 | h2); exacts [inl_eval_not_mem_crZeroPrefixG c t u i r h1,
      inl_not_mem_crPrefixG st i r h2]
  have hgzu_sm_S := hsmooth.continuous_grad.comp_stronglyMeasurable
    ((pgcCrZeroTraj_stronglyMeasurable_factor n s c t η β₀ hsmooth.continuous_grad hG_sm Z J u).mono
      (TauCeti.Probability.blockSigma_mono (Set.subset_union_left : crZeroPrefixG c t u ⊆ S_both)))
  have hβs_sm_S := (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J st).mono
    (TauCeti.Probability.blockSigma_mono (Set.subset_union_right : crPrefixG st ⊆ S_both))
  exact ⟨integrable_inner_of_memLp hgzu_L2 hδ_L2, integral_inner_oracle_noise_zero (hG_sm i)
    hsmooth.continuous_grad (hG_memLp i) (hG_mean i)
    (hgzu_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx))
    (hβs_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx))
    hgzu_L2 hδ_L2 (hZ_meas st i r) (hZ_map st i r) (indepFun_Z_of_not_mem_blockSigma_crG
      hZ_meas hJ_meas hJoint_indep hnot_both (hgzu_sm_S.measurable.prodMk hβs_sm_S.measurable))⟩

end PGCCRStochasticHelpers

section PGCCRL2CrossHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_sum_erase_eq_zero {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {f : ι → Ω → E} (horth : ∀ a ∈ T, ∀ b ∈ T.erase a,
      Integrable (fun ω ↦ ⟪f a ω, f b ω⟫) P ∧ ∫ ω, ⟪f a ω, f b ω⟫ ∂P = 0) :
    ∫ ω, (∑ a ∈ T, ∑ b ∈ T.erase a, ⟪f a ω, f b ω⟫) ∂P = 0 := by
  rw [integral_sum_finset T fun a ha ↦ integrable_sum_finset (T.erase a) fun b hb ↦
    (horth a ha b hb).1]
  exact sum_eq_zero fun a ha ↦ (integral_sum_finset (T.erase a) fun b hb ↦
    (horth a ha b hb).1).trans (sum_eq_zero fun b hb ↦ (horth a ha b hb).2)

private lemma integral_norm_sum_sq_eq_sum_of_orth {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {f : ι → Ω → E} (hf : ∀ a ∈ T, MemLp (f a) 2 P)
    (horth : ∀ a ∈ T, ∀ b ∈ T.erase a,
      Integrable (fun ω ↦ ⟪f a ω, f b ω⟫) P ∧ ∫ ω, ⟪f a ω, f b ω⟫ ∂P = 0) :
    ∫ ω, ‖∑ a ∈ T, f a ω‖ ^ 2 ∂P = ∑ a ∈ T, ∫ ω, ‖f a ω‖ ^ 2 ∂P := by
  have hrew : (fun ω ↦ ‖∑ a ∈ T, f a ω‖ ^ 2) =
      fun ω ↦ (∑ a ∈ T, ‖f a ω‖ ^ 2) + ∑ a ∈ T, ∑ b ∈ T.erase a, ⟪f a ω, f b ω⟫ := funext fun ω ↦ by
    have h := norm_sum_sq_add_cross_decomp T (fun a ↦ f a ω) (fun _ ↦ (0 : E))
    simp only [sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, zero_add, inner_zero_left, mul_zero, add_zero] at h; exact h
  have hsq_int : ∀ a ∈ T, Integrable (fun ω ↦ ‖f a ω‖ ^ 2) P :=
    fun a ha ↦ (hf a ha).integrable_norm_pow (by norm_num)
  rw [hrew, integral_add (integrable_sum_finset T hsq_int) (integrable_sum_finset T fun a ha ↦
      integrable_sum_finset (T.erase a) fun b hb ↦ (horth a ha b hb).1),
    integral_sum_erase_eq_zero T horth, add_zero, integral_sum_finset T hsq_int]

private lemma integral_norm_sum_sq_le_of_orth_delta {ι : Type*} [DecidableEq ι] (T : Finset ι)
    {g m : ι → Ω → E} (hm : ∀ a ∈ T, MemLp (m a) 2 P)
    (hδ : ∀ a ∈ T, MemLp (fun ω ↦ g a ω - m a ω) 2 P)
    (horth_δ : ∀ a ∈ T, ∀ b ∈ T.erase a, Integrable (fun ω ↦ ⟪g a ω - m a ω, g b ω - m b ω⟫) P ∧
      ∫ ω, ⟪g a ω - m a ω, g b ω - m b ω⟫ ∂P = 0)
    {C : ℝ} (hcross_m : ∫ ω, (∑ a ∈ T, ⟪∑ b ∈ T, m b ω, g a ω - m a ω⟫) ∂P ≤ C) :
    ∫ ω, ‖∑ a ∈ T, g a ω‖ ^ 2 ∂P ≤ (T.card : ℝ) * (∑ a ∈ T, ∫ ω, ‖m a ω‖ ^ 2 ∂P) +
      (∑ a ∈ T, ∫ ω, ‖g a ω - m a ω‖ ^ 2 ∂P) + 2 * C := by
  let δ : ι → Ω → E := fun a ω ↦ g a ω - m a ω
  have hsum_m_L2 := memLp_sum_finset_crG T hm
  have hm_sq_int := hsum_m_L2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hm_a_sq : ∀ a ∈ T, Integrable (fun ω ↦ ‖m a ω‖ ^ 2) P :=
    fun a ha ↦ (hm a ha).integrable_norm_pow (by norm_num)
  have hδ_sq_int := integrable_sum_finset T fun a ha ↦ (hδ a ha).integrable_norm_pow (by norm_num)
  have hsum_m_bd : ∫ ω, ‖∑ a ∈ T, m a ω‖ ^ 2 ∂P ≤ (T.card : ℝ) * ∑ a ∈ T, ∫ ω, ‖m a ω‖ ^ 2 ∂P := by
    have hmono := integral_mono hm_sq_int ((integrable_sum_finset T hm_a_sq).const_mul _)
      fun ω ↦ norm_sum_sq_le_card_mul_sum_norm_sq T (fun a ↦ m a ω)
    rwa [integral_const_mul, integral_sum_finset T hm_a_sq] at hmono
  have h12_int : Integrable (fun ω ↦ ‖∑ a ∈ T, m a ω‖ ^ 2 + ∑ a ∈ T, ‖δ a ω‖ ^ 2) P :=
    hm_sq_int.add hδ_sq_int
  have hcross_δ_int := integrable_sum_finset T fun a ha ↦
    integrable_sum_finset (T.erase a) fun b hb ↦ (horth_δ a ha b hb).1
  have h123_int : Integrable (fun ω ↦ (‖∑ a ∈ T, m a ω‖ ^ 2 + ∑ a ∈ T, ‖δ a ω‖ ^ 2) +
      ∑ a ∈ T, ∑ b ∈ T.erase a, ⟪δ a ω, δ b ω⟫) P :=
    h12_int.add hcross_δ_int
  rw [show (fun ω ↦ ‖∑ a ∈ T, g a ω‖ ^ 2) = fun ω ↦ ((‖∑ a ∈ T, m a ω‖ ^ 2 +
      ∑ a ∈ T, ‖δ a ω‖ ^ 2) + ∑ a ∈ T, ∑ b ∈ T.erase a, ⟪δ a ω, δ b ω⟫) +
      2 * ∑ a ∈ T, ⟪∑ b ∈ T, m b ω, δ a ω⟫ from
      funext fun ω ↦ norm_sum_sq_add_cross_decomp T (fun a ↦ g a ω) (fun a ↦ m a ω),
    integral_add h123_int ((integrable_sum_finset T fun a ha ↦
      integrable_inner_of_memLp hsum_m_L2 (hδ a ha)).const_mul 2),
    integral_add h12_int hcross_δ_int,
    integral_add hm_sq_int hδ_sq_int, integral_const_mul,
    integral_sum_erase_eq_zero T horth_δ, add_zero,
    integral_sum_finset T fun a ha ↦ (hδ a ha).integrable_norm_pow (by norm_num)]
  linarith

private lemma integral_sum_inner_sub_zero_cs_le {ι₁ ι₂ : Type*}
    (T₁ : Finset ι₁) (T₂ : Finset ι₂) {m mz : ι₁ → Ω → E} {δ : ι₂ → Ω → E}
    (hm : ∀ q ∈ T₁, MemLp (m q) 2 P) (hmz : ∀ q ∈ T₁, MemLp (mz q) 2 P)
    (hδ : ∀ p ∈ T₂, MemLp (δ p) 2 P)
    (hzero : ∀ q ∈ T₁, ∀ p ∈ T₂, ∫ ω, ⟪mz q ω, δ p ω⟫ ∂P = 0)
    {A : ℝ} (hA : ∀ q ∈ T₁, l2Norm P (fun ω ↦ m q ω - mz q ω) ≤ A) :
    ∫ ω, (∑ p ∈ T₂, ⟪∑ q ∈ T₁, m q ω, δ p ω⟫) ∂P ≤
      (T₁.card : ℝ) * A * l2Norm P (fun ω ↦ ∑ p ∈ T₂, δ p ω) := by
  have hsum_δ_L2 := memLp_sum_finset_crG T₂ hδ
  rw [show (fun ω ↦ ∑ p ∈ T₂, ⟪∑ q ∈ T₁, m q ω, δ p ω⟫) =
      fun ω ↦ ∑ q ∈ T₁, ⟪m q ω, ∑ p ∈ T₂, δ p ω⟫ from by ext ω; simp_rw [← inner_sum, sum_inner],
    integral_sum_finset T₁ fun q hq ↦ integrable_inner_of_memLp (hm q hq) hsum_δ_L2]
  have hterm : ∀ q ∈ T₁, ∫ ω, ⟪m q ω, ∑ p ∈ T₂, δ p ω⟫ ∂P ≤
      A * l2Norm P (fun ω ↦ ∑ p ∈ T₂, δ p ω) := fun q hq ↦ by
    have hdiff_L2 : MemLp (fun ω ↦ m q ω - mz q ω) 2 P := (hm q hq).sub (hmz q hq)
    have hzero_q : ∫ ω, ⟪mz q ω, ∑ p ∈ T₂, δ p ω⟫ ∂P = 0 := by
      rw [show (fun ω ↦ ⟪mz q ω, ∑ p ∈ T₂, δ p ω⟫) = fun ω ↦ ∑ p ∈ T₂, ⟪mz q ω, δ p ω⟫ from by
        ext ω; simp_rw [inner_sum],
        integral_sum_finset T₂ fun p hp ↦ integrable_inner_of_memLp (hmz q hq) (hδ p hp)]
      exact sum_eq_zero (hzero q hq)
    rw [show (fun ω ↦ ⟪m q ω, ∑ p ∈ T₂, δ p ω⟫) =
        fun ω ↦ ⟪m q ω - mz q ω, ∑ p ∈ T₂, δ p ω⟫ + ⟪mz q ω, ∑ p ∈ T₂, δ p ω⟫ from by
        ext ω; rw [inner_sub_left]; ring,
      integral_add (integrable_inner_of_memLp hdiff_L2 hsum_δ_L2)
        (integrable_inner_of_memLp (hmz q hq) hsum_δ_L2), hzero_q, add_zero]
    exact (integral_inner_le_l2Norm_mul hdiff_L2 hsum_δ_L2).trans
      (mul_le_mul_of_nonneg_right (hA q hq) (l2Norm_nonneg _ _))
  exact (sum_le_sum hterm).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_assoc])

private lemma pgcCr_powerset_second_moment_eq {n s c u : ℕ} (hs : s < n) (hc : 0 < c)
    (g : Ω → ℕ → ℕ → ℕ → E) (hY_int : ∀ K ∈ (range n).powersetCard (n - s),
      Integrable (fun ω ↦ ‖pgcCrDecodedGradByHolder n s c u K (g ω)‖ ^ 2) P)
    (hwBar_int : Integrable (fun ω ↦ ‖pgcCrAvgGradByHolder n c (pgcCrEvalStep c u) (g ω)‖ ^ 2) P)
    (hw_int : ∀ j, Integrable (fun ω ↦ ‖(c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c u (g ω) j‖ ^ 2) P) :
    (((range n).powersetCard (n - s)).card : ℝ)⁻¹ * ∑ K ∈ (range n).powersetCard (n - s),
        ∫ ω, ‖pgcCrDecodedGradByHolder n s c u K (g ω)‖ ^ 2 ∂P =
      (1 - stragglerAlpha n s) * ∫ ω, ‖pgcCrAvgGradByHolder n c (pgcCrEvalStep c u) (g ω)‖ ^ 2 ∂P +
        stragglerAlpha n s * ((n : ℝ)⁻¹ * ∑ j ∈ range n,
          ∫ ω, ‖(c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c u (g ω) j‖ ^ 2 ∂P) := by
  have hsum_w_int := integrable_sum_finset (range n) fun j _ ↦ hw_int j
  rw [← integral_sum_finset ((range n).powersetCard (n - s)) hY_int, ← integral_const_mul,
    integral_congr_ae (Filter.Eventually.of_forall
      fun ω ↦ pgcCrDecodedGradByHolder_second_moment hs hc (g ω)),
    integral_add (hwBar_int.const_mul _) ((hsum_w_int.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sum_finset (range n) fun j _ ↦ hw_int j]
end PGCCRL2CrossHelpers

section PGCCRAlgHelpers
private abbrev crK (c : ℕ) : ℝ :=
  if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)

private noncomputable abbrev crKappa (n s c : ℕ) : ℝ :=
  crK c * Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ))

private lemma mul_lr_le_inv_nc {n c : ℕ} (hn : 0 < n) (hc : 0 < c) {L ξ η : ℝ}
    (hL0 : 0 ≤ L) (hξ0 : 0 ≤ ξ) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ))) :
    L * η ≤ 1 / ((n : ℝ) * (c : ℝ)) := by
  by_cases hL : L = 0
  · subst hL; rw [zero_mul]; positivity
  · have : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
    have : 0 < ((n * c : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hn hc)
    have : 0 < ((n * c : ℕ) : ℝ) + ξ := by linarith
    exact (mul_le_mul_of_nonneg_left hη_le hL0).trans
      ((by field_simp : L * (1 / (L * (((n * c : ℕ) : ℝ) + ξ))) =
        1 / (((n * c : ℕ) : ℝ) + ξ)).le.trans
        (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))

private lemma pgcCr_stab_coeff_le_inv_c {n s c : ℕ} (hn : 0 < n) (hs : s < n) (hc : 0 < c)
    {L ξ η : ℝ} (hL0 : 0 ≤ L) (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ))) :
    crKappa n s c * L * η ≤ crKappa n s c * L * η * Real.sqrt (n : ℝ) ∧
      crKappa n s c * L * η * Real.sqrt (n : ℝ) ≤ crK c / (c : ℝ) := by
  have hK0 : 0 ≤ crK c := by dsimp only [crK]; split_ifs <;> positivity
  have hκ0 : 0 ≤ crKappa n s c := mul_nonneg hK0 (Real.sqrt_nonneg _)
  have hsqn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.2 hn)
  have hsqns : (1 : ℝ) ≤ Real.sqrt ((n - s : ℕ) : ℝ) :=
    Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.2 (Nat.sub_pos_of_lt hs))
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
  refine ⟨by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hsqn (mul_nonneg (mul_nonneg hκ0 hL0) hη0), ?_⟩
  calc crKappa n s c * L * η * Real.sqrt (n : ℝ)
      = crKappa n s c * (L * η) * Real.sqrt (n : ℝ) := by ring
    _ ≤ crKappa n s c * (1 / ((n : ℝ) * (c : ℝ))) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_lr_le_inv_nc hn hc hL0 hξ0 hη_le) hκ0) (Real.sqrt_nonneg _)
    _ = crK c / ((c : ℝ) * Real.sqrt ((n - s : ℕ) : ℝ)) := by
        have hsq_prod : Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * Real.sqrt (n : ℝ) =
            (n : ℝ) / Real.sqrt ((n - s : ℕ) : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), div_mul_eq_mul_div,
            Real.mul_self_sqrt (Nat.cast_nonneg n)]
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'; have : (c : ℝ) ≠ 0 := hc_pos.ne'
        have : Real.sqrt ((n - s : ℕ) : ℝ) ≠ 0 := by linarith
        rw [show crKappa n s c * (1 / ((n : ℝ) * (c : ℝ))) * Real.sqrt (n : ℝ) =
          crK c * (Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * Real.sqrt (n : ℝ)) *
            (1 / ((n : ℝ) * (c : ℝ))) from by dsimp only [crKappa]; ring, hsq_prod]
        field_simp
    _ ≤ crK c / (c : ℝ) := div_le_div_of_nonneg_left hK0 hc_pos
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqns hc_pos.le)

private lemma pgcCr_kappa_step_compat {n s c : ℕ} (hn : 0 < n) (hs : s < n) (hc : 0 < c)
    {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    ((n * c : ℕ) : ℝ) + ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * crK c / (c : ℝ)) * ξ +
        2 * crKappa n s c * ξ ≤ ((n * c : ℕ) : ℝ) * (((n * c : ℕ) : ℝ) + ξ) := by
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hns_r : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.sub_pos_of_lt hs)
  have hdiv_le : (n : ℝ) / ((n - s : ℕ) : ℝ) ≤ (n : ℝ) := div_le_self (by positivity) hns_r
  have hdiv_ξ : (n : ℝ) / ((n - s : ℕ) : ℝ) * ξ ≤ (n : ℝ) * ξ :=
    mul_le_mul_of_nonneg_right hdiv_le hξ0
  have hsqrt_ξ : Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ξ ≤ (n : ℝ) * ξ :=
    mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))) hξ0
  dsimp only [crKappa]
  by_cases hc4 : c ≤ 4
  · interval_cases c
    · rw [show crK 1 = 0 from by dsimp only [crK]; norm_num]; push_cast; nlinarith
    · rw [show crK 2 = 1 from by dsimp only [crK]; norm_num]; push_cast; nlinarith [hdiv_ξ, hsqrt_ξ]
    · rw [show crK 3 = 3 from by dsimp only [crK]; norm_num]; push_cast; nlinarith [hdiv_ξ, hsqrt_ξ]
    · rw [show crK 4 = 4 from by dsimp only [crK]; norm_num]; push_cast; nlinarith [hdiv_ξ, hsqrt_ξ]
  · have hc5_r : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 5 ≤ c)
    have hcm1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [crK]; simp only [show ¬(c ≤ 2) by omega, show ¬(c ≤ 4) by omega, ↓reduceIte, hcm1]
    have hdiv_c : 2 * (2 * ((c : ℝ) - 1)) / (c : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.2 hc)]; linarith
    have h1 : ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * (2 * ((c : ℝ) - 1)) / (c : ℝ)) * ξ ≤
        ((n : ℝ) + 4) * ξ := by linarith [mul_le_mul_of_nonneg_right hdiv_c hξ0]
    have h2 : 2 * (2 * ((c : ℝ) - 1) * Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ))) * ξ ≤
        4 * ((c : ℝ) - 1) * (n : ℝ) * ξ := by
      linarith [mul_le_mul_of_nonneg_left hsqrt_ξ (show 0 ≤ 4 * ((c : ℝ) - 1) by linarith)]
    have hnc5 : (5 : ℝ) ≤ (n : ℝ) * (c : ℝ) := by nlinarith
    have hlin0 : 0 ≤ 3 * (n : ℝ) * (c : ℝ) - 3 * (n : ℝ) + 4 := by nlinarith
    have hlin_ξ : (3 * (n : ℝ) * (c : ℝ) - 3 * (n : ℝ) + 4) * ξ ≤
        3 * (n : ℝ) * (c : ℝ) - 3 * (n : ℝ) + 4 := by nlinarith
    push_cast; nlinarith
end PGCCRAlgHelpers

section PGCCRStabilityAndMain
variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace Ωs]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

section PGCCRStabilityPrivate
variable {n s c : ℕ} {L ξ η : ℝ} {F : E → ℝ} {gradF : E → E}
  (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {μ : ℕ → Measure Ωs}
  [∀ i, IsProbabilityMeasure (μ i)] {G : ℕ → E → Ωs → E}
  (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
  (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
  (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
  (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
  {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
  (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
  (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
  (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) (β₀ : E)

include hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep

omit [CompleteSpace E] hG_mean in
private lemma pgcCr_decoded_dGrad_l2_bd [IsProbabilityMeasure P] {t u : ℕ} (hs : s < n)
    (hc : 0 < c) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k ≤ u, l2Norm P (fun ω ↦
      pgcCrTraj n s c η β₀ G Z J k ω - pgcCrZeroTraj n s c t η β₀ gradF G Z J k ω) ≤ M) :
    let β := pgcCrTraj n s c η β₀ G Z J; let β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
    let d_grad : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦
      if step = pgcCrEvalStep c t i r then gradF (β step ω) - gradF (β_zero step ω) else 0
    MemLp (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω) (d_grad ω)) 2 P ∧
      l2Norm P (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω) (d_grad ω)) ≤ L * M := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  set β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
  let d_grad : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦
    if step = pgcCrEvalStep c t i r then gradF (β step ω) - gradF (β_zero step ω) else 0
  have hW_meas := pgcCrJointSource_meas_crG hZ_meas hJ_meas
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦ pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ k
  have hβz_L2 : ∀ k, MemLp (β_zero k) 2 P := fun k ↦ pgcCrZeroTraj_memLp hsmooth hG_sm hG_memLp
    hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ k
  have hd_pos : ∀ {step i r}, step = pgcCrEvalStep c t i r → (fun ω ↦ d_grad ω step i r) =
      fun ω ↦ gradF (β step ω) - gradF (β_zero step ω) :=
    fun h ↦ funext fun _ ↦ by simp only [d_grad, h, ↓reduceIte]
  have hd_neg : ∀ {step i r}, step ≠ pgcCrEvalStep c t i r → (fun ω ↦ d_grad ω step i r) =
      fun _ ↦ 0 := fun h ↦ funext fun _ ↦ by simp only [d_grad, h, ↓reduceIte]
  have hterm_L2 : ∀ step ≤ u, ∀ i r, MemLp (fun ω ↦ d_grad ω step i r) 2 P := fun step _ i r ↦ by
    by_cases hst : step = pgcCrEvalStep c t i r
    · rw [hd_pos hst]; exact (memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 step)).sub
        (memLp_grad_of_hasLipschitzGrad hsmooth (hβz_L2 step))
    · rw [hd_neg hst]; exact MemLp.zero
  have hterm_blk : ∀ step ≤ u, ∀ i r, StronglyMeasurable[TauCeti.Probability.blockSigma
      (pgcCrJointSource Z J) (crPrefixG (u + 1) \ {Sum.inr u})] (fun ω ↦ d_grad ω step i r) :=
    fun step hstep i r ↦ by
      by_cases hst : step = pgcCrEvalStep c t i r
      · rw [hd_pos hst]
        exact (hsmooth.continuous_grad.comp_stronglyMeasurable
          ((pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J step).mono
            (TauCeti.Probability.blockSigma_mono (crPrefixG_sub_diff_inr hstep)))).sub
          (hsmooth.continuous_grad.comp_stronglyMeasurable
            ((pgcCrZeroTraj_stronglyMeasurable_factor n s c t η β₀ hsmooth.continuous_grad
              hG_sm Z J step).mono (TauCeti.Probability.blockSigma_mono
                (fun _ h ↦ crPrefixG_sub_diff_inr hstep h.1))))
      · rw [hd_neg hst]; exact stronglyMeasurable_const
  have hdec := pgcCrDecoded_memLp_and_powerset_crG (n := n) (s := s) (c := c) (u := u)
    hZ_meas hJ_meas hJ_map hJoint_indep hterm_L2 (fun step hstep i r ↦
      (hterm_blk step hstep i r).mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦
        hW_meas idx)) hterm_blk
  let S := (range n).powersetCard (n - s)
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c u K (d_grad ω)
  have hLM_nn : 0 ≤ L * M := mul_nonneg hsmooth.nonneg hM0
  have hfK_le : ∀ K ∈ S, l2Norm P (fK K) ≤ L * M := fun K hK ↦ by
    rw [show fK K = fun ω ↦ (((n - s : ℕ) : ℝ) * (c : ℝ))⁻¹ • ∑ j ∈ K, ∑ l ∈ range c,
        d_grad ω (u - l) ((j + pgcSlot c u l) % n) (pgcSlot c u l) from funext fun ω ↦ by
      simp only [fK, pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def,
        one_div_mul_pgcCrMu hn, one_div], l2Norm_const_smul, abs_of_nonneg (by positivity)]
    have hterm_le : ∀ j ∈ K, ∀ l ∈ range c, l2Norm P (fun ω ↦
        d_grad ω (u - l) ((j + pgcSlot c u l) % n) (pgcSlot c u l)) ≤ L * M := fun j _ l _ ↦ by
      by_cases hst : u - l = pgcCrEvalStep c t ((j + pgcSlot c u l) % n) (pgcSlot c u l)
      · rw [hd_pos hst]; exact (l2Norm_grad_sub_le_of_hasLipschitzGrad hsmooth (hβ_L2 _)
          (hβz_L2 _)).trans (mul_le_mul_of_nonneg_left (hM _ (Nat.sub_le u l)) hsmooth.nonneg)
      · rw [hd_neg hst, l2Norm_zero']; exact hLM_nn
    have htot : l2Norm P (fun ω ↦ ∑ j ∈ K, ∑ l ∈ range c, d_grad ω (u - l)
        ((j + pgcSlot c u l) % n) (pgcSlot c u l)) ≤ ((n - s : ℕ) : ℝ) * (c : ℝ) * (L * M) :=
      (l2Norm_sum_le K fun j _ ↦ memLp_sum_finset_crG (range c) fun l _ ↦
        hterm_L2 (u - l) (Nat.sub_le u l) _ _).trans ((sum_le_sum fun j _ ↦
        l2Norm_sum_le (range c) fun l _ ↦ hterm_L2 (u - l) (Nat.sub_le u l) _ _).trans
          ((sum_le_sum fun j hj ↦ sum_le_sum fun l hl ↦ hterm_le j hj l hl).trans_eq
            (by simp [(mem_powersetCard.1 hK).2]; ring)))
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq <| by
      have : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns.ne'
      have : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'; field_simp
  refine ⟨hdec.2.1, ?_⟩; rw [l2Norm_def, ← Real.sqrt_sq hLM_nn]; refine Real.sqrt_le_sqrt ?_
  rw [hdec.2.2]
  have hSc_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 <| by
    dsimp [S]; rw [card_powersetCard, card_range]; exact (Nat.choose_pos (Nat.sub_le n s)).ne'
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun K hK ↦ (l2Norm_sq P (fK K)).symm ▸
    pow_le_pow_left₀ (l2Norm_nonneg _ _) (hfK_le K hK) 2) (by positivity)).trans_eq
    (by rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSc_ne, one_mul])

private lemma pgcCr_decoded_dNoise_l2_bd [IsProbabilityMeasure P] {t u : ℕ} (hs : s < n)
    (hc : 0 < c) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β (pgcCrEvalStep c t i r) ω)
      (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)
    let R_t : ℝ := Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    let d_noise : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦
      if step = pgcCrEvalStep c t i r then G i (β step ω) (Z step i r ω) - gradF (β step ω) else 0
    MemLp (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω) (d_noise ω)) 2 P ∧
      l2Norm P (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω) (d_noise ω)) ≤
        Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * (1 / ((n * c : ℕ) : ℝ)) * R_t := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β (pgcCrEvalStep c t i r) ω)
    (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)
  let R_t : ℝ := Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
  let d_noise : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦
    if step = pgcCrEvalStep c t i r then G i (β step ω) (Z step i r ω) - gradF (β step ω) else 0
  have hW_meas := pgcCrJointSource_meas_crG hZ_meas hJ_meas
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hd_pos : ∀ {step i r}, step = pgcCrEvalStep c t i r → (fun ω ↦ d_noise ω step i r) =
      δ_t i r := fun h ↦ funext fun _ ↦ by simp only [d_noise, h, ↓reduceIte, δ_t]
  have hd_neg : ∀ {step i r}, step ≠ pgcCrEvalStep c t i r → (fun ω ↦ d_noise ω step i r) =
      fun _ ↦ 0 := fun h ↦ funext fun _ ↦ by simp only [d_noise, h, ↓reduceIte]
  have hterm_L2 : ∀ step i r, MemLp (fun ω ↦ d_noise ω step i r) 2 P := fun step i r ↦ by
    by_cases hst : step = pgcCrEvalStep c t i r
    · rw [hd_pos hst]; exact (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map
        hJ_meas hJ_map hJoint_indep η β₀ t i r).2.1
    · rw [hd_neg hst]; exact MemLp.zero
  have hterm_blk : ∀ step ≤ u, ∀ i r, StronglyMeasurable[TauCeti.Probability.blockSigma
      (pgcCrJointSource Z J) (crPrefixG (u + 1) \ {Sum.inr u})] (fun ω ↦ d_noise ω step i r) :=
    fun step hstep i r ↦ by
      by_cases hst : step = pgcCrEvalStep c t i r
      · rw [hd_pos hst]
        have hβs_sm := (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J
          (pgcCrEvalStep c t i r)).mono (TauCeti.Probability.blockSigma_mono
            (hst ▸ crPrefixG_sub_diff_inr hstep))
        exact ((hG_sm i).comp_measurable (hβs_sm.measurable.prodMk
          (measurable_Z_blockSigma_crG ⟨hst ▸ inl_mem_crPrefixG_succ hstep i r, by simp⟩))).sub
            (hsmooth.continuous_grad.comp_stronglyMeasurable hβs_sm)
      · rw [hd_neg hst]; exact stronglyMeasurable_const
  have hdec := pgcCrDecoded_memLp_and_powerset_crG (n := n) (s := s) (c := c) (u := u)
    hZ_meas hJ_meas hJ_map hJoint_indep (fun step _ i r ↦ hterm_L2 step i r)
    (fun step hstep i r ↦ (hterm_blk step hstep i r).mono
      (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)) hterm_blk
  have horth_dnoise : ∀ s₁ i₁ r₁ s₂ i₂ r₂, (i₁, r₁) ≠ (i₂, r₂) →
      Integrable (fun ω ↦ ⟪d_noise ω s₁ i₁ r₁, d_noise ω s₂ i₂ r₂⟫) P ∧
        ∫ ω, ⟪d_noise ω s₁ i₁ r₁, d_noise ω s₂ i₂ r₂⟫ ∂P = 0 := fun s₁ i₁ r₁ s₂ i₂ r₂ hne ↦ by
    by_cases h1 : s₁ = pgcCrEvalStep c t i₁ r₁ <;> by_cases h2 : s₂ = pgcCrEvalStep c t i₂ r₂
    · rw [show (fun ω ↦ ⟪d_noise ω s₁ i₁ r₁, d_noise ω s₂ i₂ r₂⟫) = fun ω ↦ ⟪δ_t i₁ r₁ ω,
          δ_t i₂ r₂ ω⟫ from funext fun _ ↦ by simp only [d_noise, h1, h2, ↓reduceIte, δ_t]]
      exact pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
        hJ_meas hJ_map hJoint_indep η β₀ t hne
    all_goals simp [d_noise, h1, h2]
  have hnorm_le_δ : ∀ step i r, ∫ ω, ‖d_noise ω step i r‖ ^ 2 ∂P ≤ ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P :=
    fun step i r ↦ by
      by_cases h1 : step = pgcCrEvalStep c t i r
      · simp only [d_noise, h1, ↓reduceIte, δ_t, le_rfl]
      · simp only [d_noise, h1, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, integral_zero]; positivity
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c u K (d_noise ω)
  let wBar : Ω → E := fun ω ↦ pgcCrAvgGradByHolder n c (pgcCrEvalStep c u) (d_noise ω)
  let w : ℕ → Ω → E := fun j ω ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c u (d_noise ω) j
  have hwBar_eq : wBar = fun ω ↦ ((n * c : ℕ) : ℝ)⁻¹ •
      ∑ p ∈ range n ×ˢ range c, d_noise ω (pgcCrEvalStep c u p.1 p.2) p.1 p.2 :=
    funext fun ω ↦ by dsimp only [wBar]; rw [pgcCrAvgGradByHolder_def, ← sum_product']
  have hwBar_sq : Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P := by
    rw [hwBar_eq]; exact ((memLp_sum_finset_crG (range n ×ˢ range c) fun p _ ↦
      hterm_L2 _ _ _).const_smul _).integrable_norm_pow (by norm_num)
  have hw_sq : ∀ j, Integrable (fun ω ↦ ‖w j ω‖ ^ 2) P := fun j ↦ by
    rw [show w j = fun ω ↦ (c : ℝ)⁻¹ • ∑ l ∈ range c, d_noise ω (u - l)
        ((j + pgcSlot c u l) % n) (pgcSlot c u l) from funext fun ω ↦ by
      dsimp only [w]; rw [pgcCrWorkerGradByHolder_def]]
    exact ((memLp_sum_finset_crG (range c) fun l _ ↦
      hterm_L2 _ _ _).const_smul _).integrable_norm_pow (by norm_num)
  have hR_sq : ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P = R_t ^ 2 :=
    (Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have hbar_bound : ∫ ω, ‖wBar ω‖ ^ 2 ∂P ≤ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ * R_t ^ 2 := by
    rw [show (fun ω ↦ ‖wBar ω‖ ^ 2) = fun ω ↦ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖∑ p ∈ range n ×ˢ range c, d_noise ω (pgcCrEvalStep c u p.1 p.2) p.1 p.2‖ ^ 2 from
      funext fun ω ↦ by rw [hwBar_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        inv_pow], integral_const_mul, integral_norm_sum_sq_eq_sum_of_orth (range n ×ˢ range c)
        (fun p _ ↦ hterm_L2 _ _ _) fun p _ q hq ↦
          horth_dnoise _ p.1 p.2 _ q.1 q.2 (mem_erase.1 hq).1.symm]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum fun p _ ↦ hnorm_le_δ _ p.1 p.2).trans_eq
      ((sum_product' (range n) (range c) _).trans hR_sq)) (by positivity)
  have hsum_work : ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (c : ℝ)⁻¹ ^ 2 * R_t ^ 2 := by
    have hw_bound : ∀ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (c : ℝ)⁻¹ ^ 2 * ∑ l ∈ range c,
        ∫ ω, ‖δ_t ((j + pgcSlot c u l) % n) (pgcSlot c u l) ω‖ ^ 2 ∂P := fun j _ ↦ by
      rw [show (fun ω ↦ ‖w j ω‖ ^ 2) = fun ω ↦ (c : ℝ)⁻¹ ^ 2 *
          ‖∑ l ∈ range c, d_noise ω (u - l) ((j + pgcSlot c u l) % n) (pgcSlot c u l)‖ ^ 2 from
        funext fun ω ↦ by dsimp only [w]; rw [pgcCrWorkerGradByHolder_def, norm_smul,
          Real.norm_of_nonneg (by positivity), mul_pow, inv_pow], integral_const_mul,
        integral_norm_sum_sq_eq_sum_of_orth (range c) (fun l _ ↦ hterm_L2 _ _ _)
          fun l₁ hl₁ l₂ hl₂ ↦ horth_dnoise _ _ _ _ _ _ fun heq ↦ (mem_erase.1 hl₂).1.symm
            (pgcSlot_inj hc u (mem_range.1 hl₁) (mem_range.1 (mem_of_mem_erase hl₂))
              (Prod.mk.inj heq).2)]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun l _ ↦ hnorm_le_δ _ _ _) (by positivity)
    have h2 := pgcCrByHolder_full_worker_sum_eq (E := ℝ) (n := n) (c := c) (t := u) hn hc
      (fun _ i r ↦ ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    simp only [pgcCrWorkerGradByHolder_def] at h2
    exact (sum_le_sum hw_bound).trans_eq (by rw [← mul_sum, h2, hR_sq])
  have hcoeff : (1 - stragglerAlpha n s) * (((n * c : ℕ) : ℝ) ^ 2)⁻¹ +
      stragglerAlpha n s * (n : ℝ)⁻¹ * (c : ℝ)⁻¹ ^ 2 =
      ((n : ℝ) / ((n - s : ℕ) : ℝ)) * (1 / ((n * c : ℕ) : ℝ)) ^ 2 := by
    rw [← one_add_stragglerAlpha_mul hs]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'; push_cast; field_simp; ring
  refine ⟨hdec.2.1, ?_⟩; rw [l2Norm_def]
  have hcomb_sq : ∫ ω, ‖fK (J u ω) ω‖ ^ 2 ∂P ≤
      ((n : ℝ) / ((n - s : ℕ) : ℝ)) * ((1 / ((n * c : ℕ) : ℝ)) * R_t) ^ 2 := by
    rw [hdec.2.2, pgcCr_powerset_second_moment_eq (u := u) hs hc d_noise
      (fun K _ ↦ (hdec.1 K).integrable_norm_pow (by norm_num)) hwBar_sq hw_sq]
    exact (add_le_add (mul_le_mul_of_nonneg_left hbar_bound
      (sub_nonneg.2 (stragglerAlpha_le_one hs))) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_work (by positivity))
      (stragglerAlpha_nonneg n s))).trans_eq (by rw [mul_pow, ← mul_assoc (_ / _), ← hcoeff]; ring)
  exact (Real.sqrt_le_sqrt hcomb_sq).trans_eq <| by
    rw [Real.sqrt_mul (by positivity),
      Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)), mul_assoc]

private lemma pgcCrZeroTraj_l2_stability [IsProbabilityMeasure P] (hn : 0 < n) (hs : s < n)
    (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    {t u : ℕ} (hu : u ≤ t) :
    let β := pgcCrTraj n s c η β₀ G Z J; let β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
    let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β (pgcCrEvalStep c t i r) ω)
      (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)
    let R_t : ℝ := Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    l2Norm P (fun ω ↦ β u ω - β_zero u ω) ≤ (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t ∧
      l2Norm P (fun ω ↦ gradF (β u ω) - gradF (β_zero u ω)) ≤
        L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  set β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
  let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β (pgcCrEvalStep c t i r) ω)
    (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)
  let R_t : ℝ := Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
  let B : ℝ := (η / ((n * c : ℕ) : ℝ)) * Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * R_t
  have hB0 : 0 ≤ B := by positivity
  have hLη0 : 0 ≤ 1 + L * η := by have hL0 := hsmooth.nonneg; positivity
  have hβ_L2 : ∀ k, MemLp (β k) 2 P := fun k ↦ pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ k
  have hβz_L2 : ∀ k, MemLp (β_zero k) 2 P := fun k ↦ pgcCrZeroTraj_memLp hsmooth hG_sm hG_memLp
    hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ k
  have hzero_sub : ∀ {q}, q ≤ t - (c - 1) → (fun ω ↦ β q ω - β_zero q ω) = fun _ ↦ 0 :=
    fun hq ↦ funext fun ω ↦ by
      simp only [β, β_zero, pgcCrZeroTraj_eq_of_le_sub hc η β₀ gradF G Z J hq ω, sub_self]
  have hfull : ∀ k, t - (c - 1) + k ≤ t →
      l2Norm P (fun ω ↦ β (t - (c - 1) + k) ω - β_zero (t - (c - 1) + k) ω) ≤
        (∑ j ∈ range k, (1 + L * η) ^ j) * B := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk_le; cases k with
      | zero =>
        rw [add_zero, hzero_sub le_rfl, l2Norm_zero', Finset.range_zero, sum_empty, zero_mul]
      | succ k' =>
        let v := t - (c - 1) + k'; have hv_lt : v < t := by omega
        let S_k : ℝ := (∑ j ∈ range k', (1 + L * η) ^ j) * B
        have hSk0 : 0 ≤ S_k := mul_nonneg (sum_nonneg fun _ _ ↦ pow_nonneg hLη0 _) hB0
        have hMk : ∀ q ≤ v, l2Norm P (fun ω ↦ β q ω - β_zero q ω) ≤ S_k := fun q hq ↦ by
          by_cases hq_le : q ≤ t - (c - 1)
          · rw [hzero_sub hq_le, l2Norm_zero']; exact hSk0
          · obtain ⟨j, hj_eq⟩ : ∃ j, q = t - (c - 1) + j := ⟨q - (t - (c - 1)), by omega⟩
            exact (hj_eq ▸ ih j (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right
              (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : j ≤ k'))
                fun _ _ _ ↦ pow_nonneg hLη0 _) hB0)
        have hfG := pgcCr_decoded_dGrad_l2_bd hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas
          hJ_map hJoint_indep β₀ hs hc hSk0 hMk
        have hfN := pgcCr_decoded_dNoise_l2_bd (η := η) hsmooth hG_sm hG_memLp hG_mean hG_var
          hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ (t := t) (u := v) hs hc
        let fG : Ω → E := fun ω ↦ pgcCrDecodedGradByHolder n s c v (J v ω) (fun step i r ↦
          if step = pgcCrEvalStep c t i r then gradF (β step ω) - gradF (β_zero step ω) else 0)
        let fN : Ω → E := fun ω ↦ pgcCrDecodedGradByHolder n s c v (J v ω) (fun step i r ↦
          if step = pgcCrEvalStep c t i r then G i (β step ω) (Z step i r ω) - gradF (β step ω)
          else 0)
        have hstep_le : l2Norm P (fun ω ↦ β (v + 1) ω - β_zero (v + 1) ω) ≤ S_k + η * (L * S_k +
            Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ)) * (1 / ((n * c : ℕ) : ℝ)) * R_t) := by
          rw [show (fun ω ↦ β (v + 1) ω - β_zero (v + 1) ω) =
              fun ω ↦ (β v ω - β_zero v ω) - η • (fG ω + fN ω) from funext fun ω ↦ by
            dsimp only [β, β_zero, fG, fN]
            rw [pgcCrTraj_succ, pgcCrZeroTraj_succ, sub_sub_sub_comm, ← smul_sub,
              pgcCrZeroTraj_diff_step_split (n := n) (s := s) hc hv_lt η β₀ gradF G Z J
                (J v ω) ω]]
          refine ((l2Norm_sub_le ((hβ_L2 v).sub (hβz_L2 v))
              ((hfG.1.add hfN.1).const_smul η)).trans (add_le_add (hMk v le_rfl) ?_)).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hfG.2 hfN.2) hη0))
          change l2Norm P (fun ω ↦ η • (fG ω + fN ω)) ≤ _
          rw [l2Norm_const_smul, abs_of_nonneg hη0]
          exact mul_le_mul_of_nonneg_left (l2Norm_add_le hfG.1 hfN.1) hη0
        have halg : (1 + L * η) * (∑ j ∈ range k', (1 + L * η) ^ j) + 1 =
            ∑ j ∈ range (k' + 1), (1 + L * η) ^ j := by
          rw [mul_sum, sum_range_succ', pow_zero]
          congr 1; exact sum_congr rfl fun x _ ↦ (pow_succ' _ _).symm
        rw [show v + 1 = t - (c - 1) + (k' + 1) from by omega] at hstep_le
        exact hstep_le.trans_eq (by dsimp only [S_k, B]; rw [← halg]; ring)
  have hΔ_bd : l2Norm P (fun ω ↦ β u ω - β_zero u ω) ≤
      (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t := by
    by_cases hule : u ≤ t - (c - 1)
    · rw [hzero_sub hule, l2Norm_zero']; dsimp only [crKappa, crK]; split_ifs <;> positivity
    · obtain ⟨m, hm_eq⟩ : ∃ m, u = t - (c - 1) + m := ⟨u - (t - (c - 1)), by omega⟩
      have hLη_le : L * η ≤ (c : ℝ)⁻¹ := (mul_lr_le_inv_nc hn hc hsmooth.nonneg hξ0 hη_le).trans <|
        by have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
           rw [← one_div (c : ℝ)]; exact one_div_le_one_div_of_le (Nat.cast_pos.2 hc) (by nlinarith)
      rw [hm_eq]; exact (hfull m (by omega)).trans ((mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (range_mono (show m ≤ c - 1 by omega)) fun _ _ _ ↦
          pow_nonneg hLη0 _).trans (sum_range_one_add_pow_le_sharp hc
            (mul_nonneg hsmooth.nonneg hη0) hLη_le)) hB0).trans_eq
        (by dsimp only [crKappa, B]; ring))
  exact ⟨hΔ_bd, (l2Norm_grad_sub_le_of_hasLipschitzGrad hsmooth (hβ_L2 u) (hβz_L2 u)).trans
    (by linarith [mul_le_mul_of_nonneg_left hΔ_bd hsmooth.nonneg])⟩

private lemma pgcCr_decoded_cross_t_lower_bound [IsProbabilityMeasure P] (hn : 0 < n) (hs : s < n)
    (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    (t : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let s_idx : ℕ → ℕ := fun k ↦ pgcCrEvalStep c t (k / c) (k % c)
    let g_idx : ℕ → ℕ → Ω → E := fun step k ω ↦ G (k / c) (β step ω) (Z step (k / c) (k % c) ω)
    (∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ⟪gradF (β t ω), g_idx (s_idx k) k ω - gradF (β (s_idx k) ω)⟫) P) ∧
      -((crKappa n s c * L * η / ((n * c : ℕ) : ℝ)) *
          ∑ k ∈ range (n * c), ∫ ω, ‖g_idx (s_idx k) k ω - gradF (β (s_idx k) ω)‖ ^ 2 ∂P) ≤
        ∑ k ∈ range (n * c),
          ∫ ω, ⟪gradF (β t ω), g_idx (s_idx k) k ω - gradF (β (s_idx k) ω)⟫ ∂P := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  set β_zero := pgcCrZeroTraj n s c t η β₀ gradF G Z J
  let s_idx : ℕ → ℕ := fun k ↦ pgcCrEvalStep c t (k / c) (k % c)
  let g_idx : ℕ → ℕ → Ω → E := fun step k ω ↦ G (k / c) (β step ω) (Z step (k / c) (k % c) ω)
  let δ_k : ℕ → Ω → E := fun k ω ↦ g_idx (s_idx k) k ω - gradF (β (s_idx k) ω)
  have hm_t_L2 := memLp_grad_of_hasLipschitzGrad hsmooth (pgcCrTraj_memLp (c := c) hsmooth hG_sm
    hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t)
  have hmz_t_L2 := memLp_grad_of_hasLipschitzGrad hsmooth (pgcCrZeroTraj_memLp (c := c) (t := t)
    hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t)
  have hδ_L2 : ∀ k, MemLp (δ_k k) 2 P := fun k ↦ (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp
    hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t (k / c) (k % c)).2.1
  refine ⟨fun k _ ↦ integrable_inner_of_memLp hm_t_L2 (hδ_L2 k), ?_⟩
  have hdiff_k_int : ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ⟪gradF (β t ω) - gradF (β_zero t ω), δ_k k ω⟫) P :=
    fun k _ ↦ integrable_inner_of_memLp (hm_t_L2.sub hmz_t_L2) (hδ_L2 k)
  have hsplit_sum : ∑ k ∈ range (n * c), ∫ ω, ⟪gradF (β t ω), δ_k k ω⟫ ∂P =
      ∫ ω, ⟪gradF (β t ω) - gradF (β_zero t ω), ∑ k ∈ range (n * c), δ_k k ω⟫ ∂P := by
    have hpt : ∀ k ∈ range (n * c), ∫ ω, ⟪gradF (β t ω), δ_k k ω⟫ ∂P =
        ∫ ω, ⟪gradF (β t ω) - gradF (β_zero t ω), δ_k k ω⟫ ∂P := fun k hk ↦ by
      have hz := pgcCrZeroTraj_grad_inner_delta_zero (c := c) (t := t) (u := t) hsmooth hG_sm
        hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ (k / c) (k % c)
      rw [show (fun ω ↦ ⟪gradF (β t ω), δ_k k ω⟫) = fun ω ↦ ⟪gradF (β t ω) - gradF (β_zero t ω),
          δ_k k ω⟫ + ⟪gradF (β_zero t ω), δ_k k ω⟫ from funext fun ω ↦ by rw [inner_sub_left]; ring,
        integral_add (hdiff_k_int k hk) hz.1, hz.2, add_zero]
    rw [sum_congr rfl hpt, ← integral_sum_finset (range (n * c)) hdiff_k_int]
    congr 1; ext ω; rw [← inner_sum]
  have hδ_sum_norm_sq := integral_norm_sum_sq_eq_sum_of_orth (range (n * c))
    (fun k _ ↦ hδ_L2 k) fun k₁ _ k₂ hk₂ ↦ pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp
      hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t fun heq ↦
        (mem_erase.1 hk₂).1 <| by
          simp only [Prod.mk.injEq] at heq
          rw [← Nat.div_add_mod k₂ c, ← Nat.div_add_mod k₁ c, heq.1, heq.2]
  have hR_eq : Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖G i (β (pgcCrEvalStep c t i r) ω)
      (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P) =
      l2Norm P (fun ω ↦ ∑ k ∈ range (n * c), δ_k k ω) := by
    rw [l2Norm_def, hδ_sum_norm_sq]
    exact congrArg Real.sqrt (sum_range_mul_eq_sum_range n c hc _).symm
  have hstab := (pgcCrZeroTraj_l2_stability hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
    hJ_meas hJ_map hJoint_indep β₀ hn hs hc hξ0 hη0 hη_le (t := t) (u := t) le_rfl).2
  dsimp only at hstab; rw [hR_eq] at hstab; rw [hsplit_sum]
  calc -((crKappa n s c * L * η / ((n * c : ℕ) : ℝ)) * ∑ k ∈ range (n * c), ∫ ω, ‖δ_k k ω‖ ^ 2 ∂P)
      = -(L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) *
          l2Norm P (fun ω ↦ ∑ k ∈ range (n * c), δ_k k ω) *
          l2Norm P (fun ω ↦ ∑ k ∈ range (n * c), δ_k k ω)) := by
        rw [← hδ_sum_norm_sq, ← l2Norm_sq]; ring
    _ ≤ -(l2Norm P (fun ω ↦ gradF (β t ω) - gradF (β_zero t ω)) *
          l2Norm P (fun ω ↦ ∑ k ∈ range (n * c), δ_k k ω)) :=
        neg_le_neg (mul_le_mul_of_nonneg_right hstab (l2Norm_nonneg _ _))
    _ ≤ ∫ ω, ⟪gradF (β t ω) - gradF (β_zero t ω), ∑ k ∈ range (n * c), δ_k k ω⟫ ∂P :=
        neg_l2Norm_mul_le_integral_inner (hm_t_L2.sub hmz_t_L2)
          (memLp_sum_finset_crG (range (n * c)) fun k _ ↦ hδ_L2 k)

private lemma pgcCr_eval_sum_sq_bd [IsProbabilityMeasure P] {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (idx : ι → ℕ × ℕ) (hn : 0 < n) (hs : s < n) (hc : 0 < c) (hξ0 : 0 ≤ ξ)
    (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ))) (t : ℕ)
    (hinj : ∀ a ∈ T, ∀ b ∈ T.erase a, idx a ≠ idx b) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let s_idx : ι → ℕ := fun a ↦ pgcCrEvalStep c t (idx a).1 (idx a).2
    let g_T : ι → Ω → E := fun a ω ↦ G (idx a).1 (β (s_idx a) ω) (Z (s_idx a) (idx a).1 (idx a).2 ω)
    let m_T : ι → Ω → E := fun a ω ↦ gradF (β (s_idx a) ω)
    let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦ G i (β (pgcCrEvalStep c t i r) ω)
      (Z (pgcCrEvalStep c t i r) i r ω) - gradF (β (pgcCrEvalStep c t i r) ω)
    let R_t : ℝ := Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    ∫ ω, ‖∑ a ∈ T, g_T a ω‖ ^ 2 ∂P ≤
      (T.card : ℝ) * (∑ a ∈ T, ∫ ω, ‖m_T a ω‖ ^ 2 ∂P) + (∑ a ∈ T, ∫ ω, ‖g_T a ω - m_T a ω‖ ^ 2 ∂P) +
        2 * ((T.card : ℝ) * (L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t) *
          l2Norm P (fun ω ↦ ∑ a ∈ T, (g_T a ω - m_T a ω))) := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  let s_idx : ι → ℕ := fun a ↦ pgcCrEvalStep c t (idx a).1 (idx a).2
  let g_T : ι → Ω → E := fun a ω ↦ G (idx a).1 (β (s_idx a) ω) (Z (s_idx a) (idx a).1 (idx a).2 ω)
  let m_T : ι → Ω → E := fun a ω ↦ gradF (β (s_idx a) ω)
  have hstep_L2 := pgcCrStep_memLp (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀
  have hδ_L2 : ∀ a, MemLp (fun ω ↦ g_T a ω - m_T a ω) 2 P := fun a ↦ (pgcCrEval_memLp_and_var
    hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t
    (idx a).1 (idx a).2).2.1
  exact integral_norm_sum_sq_le_of_orth_delta T
    (fun a _ ↦ (hstep_L2 (s_idx a) (idx a).1 (idx a).2).2) (fun a _ ↦ hδ_L2 a)
    (fun a ha b hb ↦ pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep η β₀ t (hinj a ha b hb))
    (integral_sum_inner_sub_zero_cs_le T T
      (fun a _ ↦ (hstep_L2 (s_idx a) (idx a).1 (idx a).2).2)
      (fun a _ ↦ memLp_grad_of_hasLipschitzGrad hsmooth (pgcCrZeroTraj_memLp hsmooth hG_sm hG_memLp
        hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ (s_idx a)))
      (fun a _ ↦ hδ_L2 a)
      (fun a _ b _ ↦ (pgcCrZeroTraj_grad_inner_delta_zero hsmooth hG_sm hG_memLp hG_mean hG_var
        hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ (idx b).1 (idx b).2).2)
      (A := L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * Real.sqrt (∑ i ∈ range n, ∑ r ∈ range c,
        ∫ ω, ‖G i (β (pgcCrEvalStep c t i r) ω) (Z (pgcCrEvalStep c t i r) i r ω) -
          gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P))
      fun a _ ↦ (pgcCrZeroTraj_l2_stability hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
        hJ_meas hJ_map hJoint_indep β₀ hn hs hc hξ0 hη0 hη_le (pgcCrEvalStep_le c t _ _)).2)

private lemma pgcCr_wBar_and_worker_bd [IsProbabilityMeasure P] (hn : 0 < n) (hs : s < n)
    (hc : 0 < c) (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    (t : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
    let wBar : Ω → E := fun ω ↦ pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) (gEval ω)
    let w : ℕ → Ω → E := fun j ω ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t (gEval ω) j
    let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦
      gEval ω (pgcCrEvalStep c t i r) i r - gradF (β (pgcCrEvalStep c t i r) ω)
    let M_sum : ℝ := ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P
    let R_t_sq : ℝ := ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P
    Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P ∧ (∀ j, Integrable (fun ω ↦ ‖w j ω‖ ^ 2) P) ∧
      ∫ ω, ‖wBar ω‖ ^ 2 ∂P ≤ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
        (((n * c : ℕ) : ℝ) * M_sum + (1 + 2 * crK c / (c : ℝ)) * R_t_sq) ∧
      (n : ℝ)⁻¹ * ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
        (((n * c : ℕ) : ℝ) * M_sum + ((n : ℝ) + 2 * crK c / (c : ℝ)) * R_t_sq) := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
  let wBar : Ω → E := fun ω ↦ pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) (gEval ω)
  let w : ℕ → Ω → E := fun j ω ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t (gEval ω) j
  let δ_t : ℕ → ℕ → Ω → E := fun i r ω ↦
    gEval ω (pgcCrEvalStep c t i r) i r - gradF (β (pgcCrEvalStep c t i r) ω)
  let M_sum : ℝ := ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P
  let R_t_sq : ℝ := ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P
  let R_t : ℝ := Real.sqrt R_t_sq
  have hstep_L2 := pgcCrStep_memLp (n := n) (s := s) (c := c) hsmooth hG_sm hG_memLp hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀
  have hδt_L2 : ∀ i r, MemLp (δ_t i r) 2 P := fun i r ↦ (pgcCrEval_memLp_and_var hsmooth hG_sm
    hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t i r).2.1
  have hwBar_eq : wBar = fun ω ↦ ((n * c : ℕ) : ℝ)⁻¹ •
      ∑ p ∈ range n ×ˢ range c, gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2 :=
    funext fun ω ↦ by dsimp only [wBar]; rw [pgcCrAvgGradByHolder_def, ← sum_product']
  have hwBar_int : Integrable (fun ω ↦ ‖wBar ω‖ ^ 2) P := by
    rw [hwBar_eq]; exact ((memLp_sum_finset_crG (range n ×ˢ range c) fun p _ ↦
      (hstep_L2 _ p.1 p.2).1).const_smul _).integrable_norm_pow (by norm_num)
  have hw_int : ∀ j, Integrable (fun ω ↦ ‖w j ω‖ ^ 2) P := fun j ↦ by
    rw [show w j = fun ω ↦ (c : ℝ)⁻¹ • ∑ l ∈ range c, gEval ω (t - l)
        ((j + pgcSlot c t l) % n) (pgcSlot c t l) from funext fun ω ↦ by
      dsimp only [w]; rw [pgcCrWorkerGradByHolder_def]]
    exact ((memLp_sum_finset_crG (range c) fun l _ ↦
      (hstep_L2 _ _ _).1).const_smul _).integrable_norm_pow (by norm_num)
  have hcoeff_bd := pgcCr_stab_coeff_le_inv_c hn hs hc hsmooth.nonneg hξ0 hη0 hη_le
  have hRtsq0 : 0 ≤ R_t_sq :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hRt_sq_pos : R_t ^ 2 = R_t_sq := Real.sq_sqrt hRtsq0
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hnc_ne : ((n * c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hn hc).ne'
  have hbar_bd : ∫ ω, ‖wBar ω‖ ^ 2 ∂P ≤ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
      (((n * c : ℕ) : ℝ) * M_sum + (1 + 2 * crK c / (c : ℝ)) * R_t_sq) := by
    let S_B := range n ×ˢ range c
    have hsum_bd := pgcCr_eval_sum_sq_bd hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep β₀ S_B (fun p ↦ p) hn hs hc hξ0 hη0 hη_le t
      fun _ _ q hq ↦ (mem_erase.1 hq).1.symm
    dsimp only at hsum_bd
    have hδ_sum_eq : ∑ p ∈ S_B, ∫ ω, ‖gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2 -
        gradF (β (pgcCrEvalStep c t p.1 p.2) ω)‖ ^ 2 ∂P = R_t_sq :=
      sum_product' (range n) (range c) (fun i r ↦ ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    have hm_sum_eq : ∑ p ∈ S_B, ∫ ω, ‖gradF (β (pgcCrEvalStep c t p.1 p.2) ω)‖ ^ 2 ∂P = M_sum :=
      sum_product' (range n) (range c)
        (fun i r ↦ ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P)
    have hR_eq : l2Norm P (fun ω ↦ ∑ p ∈ S_B, (gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2 -
        gradF (β (pgcCrEvalStep c t p.1 p.2) ω))) = R_t := by
      rw [l2Norm_def, integral_norm_sum_sq_eq_sum_of_orth S_B (f := fun p ↦ δ_t p.1 p.2)
        (fun p _ ↦ hδt_L2 p.1 p.2) fun p _ q hq ↦ pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp
          hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t (mem_erase.1 hq).1.symm,
        hδ_sum_eq]
    rw [show (fun ω ↦ ‖wBar ω‖ ^ 2) = fun ω ↦ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖∑ p ∈ S_B, gEval ω (pgcCrEvalStep c t p.1 p.2) p.1 p.2‖ ^ 2 from funext fun ω ↦ by
      rw [hwBar_eq, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow],
      integral_const_mul]
    rw [hR_eq, show (S_B.card : ℝ) = ((n * c : ℕ) : ℝ) by simp [S_B], hm_sum_eq, hδ_sum_eq]
      at hsum_bd
    have halg : 2 * (((n * c : ℕ) : ℝ) * (L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t) *
        R_t) ≤ 2 * crK c / (c : ℝ) * R_t_sq := by
      rw [show 2 * (((n * c : ℕ) : ℝ) * (L * (crKappa n s c * η / ((n * c : ℕ) : ℝ)) * R_t) *
          R_t) = 2 * (crKappa n s c * L * η) * R_t_sq by rw [← hRt_sq_pos]; field_simp]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcoeff_bd.1.trans hcoeff_bd.2)
        (by norm_num)) hRtsq0).trans_eq (by ring)
    refine mul_le_mul_of_nonneg_left (hsum_bd.trans ?_) (by positivity)
    dsimp only [R_t] at halg ⊢; linarith
  have hwork_bd : (n : ℝ)⁻¹ * ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
      (((n * c : ℕ) : ℝ) * M_sum + ((n : ℝ) + 2 * crK c / (c : ℝ)) * R_t_sq) := by
    let R_w : ℕ → ℝ := fun j ↦
      l2Norm P (fun ω ↦ ∑ l ∈ range c, δ_t ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω)
    have hR_w_sq : ∀ j ∈ range n, R_w j ^ 2 = ∑ l ∈ range c,
        ∫ ω, ‖δ_t ((j + pgcSlot c t l) % n) (pgcSlot c t l) ω‖ ^ 2 ∂P := fun j _ ↦ by
      rw [l2Norm_sq]; exact integral_norm_sum_sq_eq_sum_of_orth (range c) (fun l _ ↦ hδt_L2 _ _)
        fun l₁ hl₁ l₂ hl₂ ↦ pgcCr_cross_delta_eq_zero hsmooth hG_sm hG_memLp hG_mean hG_var
          hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ t fun heq ↦ (mem_erase.1 hl₂).1.symm
          (pgcSlot_inj hc t (mem_range.1 hl₁) (mem_range.1 (mem_of_mem_erase hl₂))
            (Prod.mk.inj heq).2)
    have hR_w_sum_sq : ∑ j ∈ range n, R_w j ^ 2 = R_t_sq := by
      rw [sum_congr rfl hR_w_sq]
      simpa only [pgcCrWorkerGradByHolder_def] using pgcCrByHolder_full_worker_sum_eq (E := ℝ)
        (n := n) (c := c) (t := t) hn hc (fun _ i r ↦ ∫ ω, ‖δ_t i r ω‖ ^ 2 ∂P)
    have hR_w_cs : ∑ j ∈ range n, R_w j ≤ Real.sqrt (n : ℝ) * R_t := by
      have hsum_nn : 0 ≤ ∑ j ∈ range n, R_w j := sum_nonneg fun j _ ↦ l2Norm_nonneg _ _
      have hsq : (∑ j ∈ range n, R_w j) ^ 2 ≤ (n : ℝ) * R_t ^ 2 :=
        (by rw [Real.norm_of_nonneg hsum_nn] :
          (∑ j ∈ range n, R_w j) ^ 2 = ‖∑ j ∈ range n, R_w j‖ ^ 2).trans_le <|
          (norm_sum_sq_le_card_mul_sum_norm_sq (range n) R_w).trans_eq <| by
            rw [card_range, hRt_sq_pos, ← hR_w_sum_sq]
            exact congrArg ((n : ℝ) * ·) (sum_congr rfl fun j _ ↦ by
              dsimp only [R_w]; rw [Real.norm_of_nonneg (l2Norm_nonneg _ _)])
      rw [← Real.sqrt_sq hsum_nn]; exact (Real.sqrt_le_sqrt hsq).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (Real.sqrt_nonneg _)])
    let S_m : ℝ := ∑ l ∈ range c, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P
    have hw_j_bd : ∀ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (c : ℝ)⁻¹ ^ 2 *
        ((c : ℝ) * S_m + R_w j ^ 2 + 2 * (crKappa n s c * L * η / (n : ℝ)) * R_t * R_w j) :=
      fun j hj ↦ by
      let idx_j : ℕ → ℕ × ℕ := fun l ↦ ((j + pgcSlot c t l) % n, pgcSlot c t l)
      have hsum_bd := pgcCr_eval_sum_sq_bd hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
        hJ_meas hJ_map hJoint_indep β₀ (range c) idx_j hn hs hc hξ0 hη0 hη_le t
        fun l₁ hl₁ l₂ hl₂ heq ↦ (mem_erase.1 hl₂).1.symm (pgcSlot_inj hc t (mem_range.1 hl₁)
          (mem_range.1 (mem_of_mem_erase hl₂)) (Prod.mk.inj heq).2)
      dsimp only at hsum_bd
      have hrew_g : ∀ ω, (∑ l ∈ range c, G (idx_j l).1 (β (pgcCrEvalStep c t (idx_j l).1
          (idx_j l).2) ω) (Z (pgcCrEvalStep c t (idx_j l).1 (idx_j l).2) (idx_j l).1 (idx_j l).2
            ω)) = pgcCrWorkerGradByHolder n c t (gEval ω) j := fun ω ↦ by
        rw [pgcCrWorkerGradByHolder_def]; exact sum_congr rfl fun l hl ↦ by
          dsimp only [idx_j, gEval]; rw [pgcCrEvalStep_pgcSlot hc t n j (mem_range.1 hl)]
      have hrew_m : ∑ l ∈ range c, ∫ ω, ‖gradF (β (pgcCrEvalStep c t (idx_j l).1
          (idx_j l).2) ω)‖ ^ 2 ∂P = S_m := sum_congr rfl fun l hl ↦ by
        dsimp only [idx_j]; rw [pgcCrEvalStep_pgcSlot hc t n j (mem_range.1 hl)]
      rw [show (fun ω ↦ ‖w j ω‖ ^ 2) = fun ω ↦ (c : ℝ)⁻¹ ^ 2 *
          ‖pgcCrWorkerGradByHolder n c t (gEval ω) j‖ ^ 2 from funext fun ω ↦ by
        dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow],
        integral_const_mul]; simp_rw [← hrew_g]
      refine mul_le_mul_of_nonneg_left (hsum_bd.trans_eq ?_) (by positivity)
      rw [hrew_m, hR_w_sq j hj, card_range]
      dsimp only [R_w, R_t, δ_t, gEval, idx_j, β]; push_cast; field_simp; ring
    have hm_full : (n : ℝ) * S_m = M_sum := by
      dsimp only [S_m, M_sum]
      rw [← pgcCrByHolder_full_worker_sum_eq (E := ℝ) (n := n) (c := c) (t := t) hn hc
          (fun step _ _ ↦ ∫ ω, ‖gradF (β step ω)‖ ^ 2 ∂P),
        show (n : ℝ) * ∑ l ∈ range c, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P =
          ∑ _j ∈ range n, ∑ l ∈ range c, ∫ ω, ‖gradF (β (t - l) ω)‖ ^ 2 ∂P from by
            rw [sum_const, card_range, nsmul_eq_mul]]
      exact sum_congr rfl fun _ _ ↦ by rw [pgcCrWorkerGradByHolder_def]
    have hsum_w : ∑ j ∈ range n, ∫ ω, ‖w j ω‖ ^ 2 ∂P ≤ (c : ℝ)⁻¹ ^ 2 * ((c : ℝ) * M_sum +
        R_t_sq + 2 * (crKappa n s c * L * η / (n : ℝ)) * R_t * (∑ j ∈ range n, R_w j)) :=
      (sum_le_sum hw_j_bd).trans_eq <| by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
          hR_w_sum_sq, ← mul_sum, ← hm_full]; ring
    have hκ0 : 0 ≤ crKappa n s c := by dsimp only [crKappa, crK]; split_ifs <;> positivity
    have hcoeff_nn : 0 ≤ 2 * (crKappa n s c * L * η / (n : ℝ)) * R_t := by
      have hL0 := hsmooth.nonneg; positivity
    refine ((mul_le_mul_of_nonneg_left hsum_w (by positivity)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_w_cs hcoeff_nn))
        (by positivity)) (by positivity))).trans ?_
    rw [show (n : ℝ)⁻¹ * ((c : ℝ)⁻¹ ^ 2 * ((c : ℝ) * M_sum + R_t_sq +
        2 * (crKappa n s c * L * η / (n : ℝ)) * R_t * (Real.sqrt (n : ℝ) * R_t))) =
        (((n * c : ℕ) : ℝ) ^ 2)⁻¹ * (((n * c : ℕ) : ℝ) * M_sum +
          ((n : ℝ) + 2 * crKappa n s c * L * η * Real.sqrt (n : ℝ)) * R_t_sq) by
      rw [mul_assoc (2 * (crKappa n s c * L * η / (n : ℝ))),
        show R_t * (Real.sqrt (n : ℝ) * R_t) = Real.sqrt (n : ℝ) * R_t_sq by
          rw [mul_left_comm, ← sq, hRt_sq_pos]]
      push_cast; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (by simpa only [mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left hcoeff_bd.2 (by norm_num : (0 : ℝ) ≤ 2))) hRtsq0)) (by positivity)
  exact ⟨hwBar_int, hw_int, hbar_bd, hwork_bd⟩
end PGCCRStabilityPrivate

/-- **Lemma 4** for genuine `iIndepFun` decoded `pgcCrTraj` across all
`0 < n`, `s < n`, `0 < c`, and `0 ≤ η ≤ 1 / (L * (n * c + ξ))`. -/
theorem lemma_cr2_decoded_iIndepFun_general [IsProbabilityMeasure P] {n s c : ℕ}
    (hn : 0 < n) (hs : s < n) (hc : 0 < c) {L ξ η : ℝ} (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η)
    (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) (β₀ : E) (t : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let gHat : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s c t (J t ω) (fun step i r ↦ G i (β step ω) (Z step i r ω))
    let K : ℝ :=
      if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
    let ξ_eff : ℝ := ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * K / (c : ℝ)) * ξ
    Integrable (fun ω ↦ ‖gHat ω‖ ^ 2) P ∧ ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≤
      ((((n * c : ℕ) : ℝ) + ξ_eff) / ((n * c : ℕ) : ℝ) ^ 2) *
        ∑ i ∈ range n, ∑ r ∈ range c, ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P := by
  dsimp only; set β := pgcCrTraj n s c η β₀ G Z J
  let gEval : Ω → ℕ → ℕ → ℕ → E := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
  let fK : Finset ℕ → Ω → E := fun K ω ↦ pgcCrDecodedGradByHolder n s c t K (gEval ω)
  let α : ℝ := stragglerAlpha n s
  let ξ_eff : ℝ := ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * crK c / (c : ℝ)) * ξ
  have hY_int : ∀ M ∈ (range n).powersetCard (n - s), Integrable (fun ω ↦ ‖fK M ω‖ ^ 2) P :=
    fun M _ ↦ (pgcCrDecoded_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ t M).integrable_norm_pow (by norm_num)
  have hpow := integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas t) (hJ_map t) hY_int
    fun M _ ↦ ((pgcCrDecoded_indepFun_J hG_sm hZ_meas hJ_meas hJoint_indep t M).comp
      measurable_id measurable_snd).comp measurable_id
        ((continuous_pow 2).comp continuous_norm).measurable
  have hbd := pgcCr_wBar_and_worker_bd hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas
    hJ_map hJoint_indep β₀ hn hs hc hξ0 hη0 hη_le t
  dsimp only at hbd
  let M_sum : ℝ := ∑ i ∈ range n, ∑ r ∈ range c,
    ∫ ω, ‖gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P
  let R_t_sq : ℝ := ∑ i ∈ range n, ∑ r ∈ range c,
    ∫ ω, ‖gEval ω (pgcCrEvalStep c t i r) i r - gradF (β (pgcCrEvalStep c t i r) ω)‖ ^ 2 ∂P
  have hR_var : R_t_sq ≤ ξ * M_sum := by
    rw [mul_sum]; refine sum_le_sum fun i _ ↦ ?_; rw [mul_sum]
    exact sum_le_sum fun r _ ↦ (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas
      hZ_map hJ_meas hJ_map hJoint_indep η β₀ t i r).2.2
  have hcomb_R : (1 - α) * (1 + 2 * crK c / (c : ℝ)) + α * ((n : ℝ) + 2 * crK c / (c : ℝ)) =
      (n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * crK c / (c : ℝ) := by
    linarith [one_add_stragglerAlpha_mul hs]
  have hK0 : 0 ≤ crK c := by dsimp only [crK]; split_ifs <;> positivity
  refine ⟨hpow.1, ?_⟩
  calc ∫ ω, ‖fK (J t ω) ω‖ ^ 2 ∂P
      = (1 - α) * ∫ ω, ‖pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) (gEval ω)‖ ^ 2 ∂P +
          α * ((n : ℝ)⁻¹ * ∑ j ∈ range n,
            ∫ ω, ‖(c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t (gEval ω) j‖ ^ 2 ∂P) := by
        rw [hpow.2, pgcCr_powerset_second_moment_eq (u := t) hs hc gEval hY_int hbd.1 hbd.2.1]
    _ ≤ (1 - α) * ((((n * c : ℕ) : ℝ) ^ 2)⁻¹ * (((n * c : ℕ) : ℝ) * M_sum +
          (1 + 2 * crK c / (c : ℝ)) * R_t_sq)) + α * ((((n * c : ℕ) : ℝ) ^ 2)⁻¹ *
          (((n * c : ℕ) : ℝ) * M_sum + ((n : ℝ) + 2 * crK c / (c : ℝ)) * R_t_sq)) :=
        add_le_add (mul_le_mul_of_nonneg_left hbd.2.2.1 (sub_nonneg.2 (stragglerAlpha_le_one hs)))
          (mul_le_mul_of_nonneg_left hbd.2.2.2 (stragglerAlpha_nonneg n s))
    _ = (((n * c : ℕ) : ℝ) ^ 2)⁻¹ * (((n * c : ℕ) : ℝ) * M_sum +
          ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * crK c / (c : ℝ)) * R_t_sq) := by
        rw [← hcomb_R]; ring
    _ ≤ ((((n * c : ℕ) : ℝ) + ξ_eff) / ((n * c : ℕ) : ℝ) ^ 2) * M_sum :=
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hR_var (by positivity))) (by positivity)).trans_eq
          (by dsimp only [ξ_eff]; ring)

/-- **Theorem 2 (, App. F )** for genuine `iIndepFun` decoded
`pgcCrTraj` across all `0 < n`, `s < n`, `0 < c`, `0 ≤ ξ < 1`, `0 ≤ γ < 1`, and
`0 ≤ η ≤ 1 / (L * (n * c + ξ))`, giving rate `(1 - η * lam * (1 - γ)) ^ t`. -/
theorem theorem_cr_real_decoded_general_lr [IsProbabilityMeasure P] {n s c : ℕ}
    (hn : 0 < n) (hs : s < n) (hc : 0 < c) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hη_le : η ≤ 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar) {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * c),
      let β := pgcCrTraj n s c η β₀ G Z J; let st := pgcCrEvalStep c t (k / c) (k % c)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s c η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - η * lam * (1 - γ)) ^ t * (F β₀ - F βStar) := by
  set β := pgcCrTraj n s c η β₀ G Z J
  let s_idx : ℕ → ℕ → ℕ := fun u k ↦ pgcCrEvalStep c u (k / c) (k % c)
  let g_idx : ℕ → ℕ → Ω → E := fun step k ω ↦ G (k / c) (β step ω) (Z step (k / c) (k % c) ω)
  let gHat : ℕ → Ω → E := fun u ω ↦
    pgcCrDecodedGradByHolder n s c u (J u ω) (fun step i r ↦ G i (β step ω) (Z step i r ω))
  let K : ℝ :=
    if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ)
  let ξ_eff : ℝ := ((n : ℝ) / ((n - s : ℕ) : ℝ) + 2 * K / (c : ℝ)) * ξ
  let κ : ℝ := K * Real.sqrt ((n : ℝ) / ((n - s : ℕ) : ℝ))
  have hκ0 : 0 ≤ κ := mul_nonneg (by dsimp only [K]; split_ifs <;> positivity) (Real.sqrt_nonneg _)
  have hβ_L2 : ∀ u, MemLp (β u) 2 P := fun u ↦ pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ u
  have hm_L2 : ∀ u, MemLp (fun ω ↦ gradF (β u ω)) 2 P :=
    fun u ↦ memLp_grad_of_hasLipschitzGrad hsmooth (hβ_L2 u)
  have hF_int : ∀ u, Integrable (fun ω ↦ F (β u ω)) P := fun u ↦
    ((integrable_sub_of_hasLipschitzGrad_memLp hsmooth hmin (hβ_L2 u)).add
      (integrable_const (F βStar))).congr (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)
  have hgrad_sq : ∀ u, Integrable (fun ω ↦ ‖gradF (β u ω)‖ ^ 2) P :=
    fun u ↦ (hm_L2 u).integrable_norm_pow (by norm_num)
  have hg_sq : ∀ u, ∀ k ∈ range (n * c), Integrable (fun ω ↦ ‖g_idx (s_idx u k) k ω‖ ^ 2) P :=
    fun u k _ ↦ (pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ (s_idx u k) (k / c) (k % c)).1.integrable_norm_pow (by norm_num)
  have hdiff_s_sq : ∀ u, ∀ k ∈ range (n * c),
      Integrable (fun ω ↦ ‖gradF (β u ω) - gradF (β (s_idx u k) ω)‖ ^ 2) P :=
    fun u k _ ↦ ((hm_L2 u).sub (hm_L2 _)).integrable_norm_pow (by norm_num)
  have hlem2 := fun u ↦ lemma_cr2_decoded_iIndepFun_general hn hs hc hξ0 hη0 hη_le hsmooth
    hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep β₀ u
  have hhat_var : ∀ u, ∫ ω, ‖gHat u ω‖ ^ 2 ∂P ≤
      ((((n * c : ℕ) : ℝ) + ξ_eff) / ((n * c : ℕ) : ℝ) ^ 2) *
        ∑ k ∈ range (n * c), ∫ ω, ‖gradF (β (s_idx u k) ω)‖ ^ 2 ∂P := fun u ↦
    (hlem2 u).2.trans_eq (congrArg _ (sum_range_mul_eq_sum_range n c hc
      (fun i r ↦ ∫ ω, ‖gradF (β (pgcCrEvalStep c u i r) ω)‖ ^ 2 ∂P)).symm)
  exact theorem_cr_decoded_general_lr (Nat.mul_pos hn hc) hlam hL hξ0 hγ0 hγ1 hη0
    hκ0 hη_le (pgcCr_kappa_step_compat hn hs hc hξ0 hξ1) hconv hsmooth
    (pgcCrTraj_zero n s c η β₀ G Z J) (pgcCrTraj_succ n s c η β₀ G Z J)
    hF_int hgrad_sq hg_sq hdiff_s_sq (fun u ↦ (hlem2 u).1)
    (fun u ↦ cr_decoded_unbiased_aux hs hc hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep β₀ u) hhat_var
    (fun u ↦ pgcCr_decoded_cross_t_lower_bound hsmooth hG_sm hG_memLp hG_mean hG_var hZ_meas hZ_map
      hJ_meas hJ_map hJoint_indep β₀ hn hs hc hξ0 hη0 hη_le u)
    (fun u k _ ↦ (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas
      hJ_map hJoint_indep η β₀ u (k / c) (k % c)).2.2) hstale t

/-- **Theorem 2 (, App. F )** for genuine `iIndepFun` decoded
`pgcCrTraj` at threshold `η = 1 / (L * (n * c + ξ))` across all `0 < n`, `s < n`, and `0 < c`. -/
theorem theorem_cr_real_decoded_general [IsProbabilityMeasure P] {n s c : ℕ}
    (hn : 0 < n) (hs : s < n) (hc : 0 < c) {lam L ξ γ η : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hη_eq : η = 1 / (L * (((n * c : ℕ) : ℝ) + ξ)))
    {F : E → ℝ} {gradF : E → E} {βStar β₀ : E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmin : IsMinOn F univ βStar) {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t)) (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (hstale : ∀ t, ∀ k ∈ range (n * c),
      let β := pgcCrTraj n s c η β₀ G Z J; let st := pgcCrEvalStep c t (k / c) (k % c)
      ∫ ω, ‖gradF (β t ω) - gradF (β st ω)‖ ^ 2 ∂P ≤ γ * ∫ ω, ‖gradF (β t ω)‖ ^ 2 ∂P)
    (t : ℕ) :
    (∫ ω, F (pgcCrTraj n s c η β₀ G Z J t ω) ∂P) - F βStar ≤
      (1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ))) ^ t * (F β₀ - F βStar) := by
  have hgen := theorem_cr_real_decoded_general_lr hn hs hc hlam hL hξ0 hξ1 hγ0 hγ1
    (by rw [hη_eq]; positivity) hη_eq.le hconv hsmooth hmin hG_sm hG_memLp hG_mean hG_var
    hZ_meas hZ_map hJ_meas hJ_map hJoint_indep hstale t
  rwa [show 1 - η * lam * (1 - γ) = 1 - lam * (1 - γ) / (L * (((n * c : ℕ) : ℝ) + ξ)) from by
    rw [hη_eq]; ring] at hgen
end PGCCRStabilityAndMain
end Papers.arxiv_2607_20739
