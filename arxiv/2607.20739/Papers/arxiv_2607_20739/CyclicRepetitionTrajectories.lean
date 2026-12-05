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
public import Papers.arxiv_2607_20739.CyclicRepetition
public import Papers.arxiv_2607_20739.OracleFubini

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding with Cyclic Repetition: Genuine `iIndepFun` Decoded Trajectories

Constructs the genuine stochastic-oracle + random-straggler PGC-CR iterate trajectory
`pgcCrTraj` driven by a jointly independent (`ProbabilityTheory.iIndepFun`) family combining
partition oracle noises `Z step i r` and uniform non-straggler subset draws `J t` (via a
universe-polymorphic sum codomain `Ωs ⊕ Finset ℕ`), without `[SecondCountableTopology E]`.
Establishes measurability, `MemLp _ 2 P` closure, pairwise noise orthogonality, and `c = 2`
leave-one-out inner-product bounds used by `CyclicRepetitionConvergence.lean`.

## Main declarations

* `Papers.arxiv_2607_20739.pgcCrJointSource`: joint `(Z, J)` noise-and-straggler process over
  `(ℕ × ℕ × ℕ) ⊕ ℕ` with universe-polymorphic codomain `Ωs ⊕ Finset ℕ`.
* `Papers.arxiv_2607_20739.pgcCrTraj`, `Papers.arxiv_2607_20739.pgcCrTraj_zero`,
  `Papers.arxiv_2607_20739.pgcCrTraj_succ`: recursive stochastic PGC-CR trajectory using the
  real Section V-B decoded estimator `pgcCrDecodedGradByHolder`.
* `Papers.arxiv_2607_20739.pgcCrTraj_stronglyMeasurable_factor`,
  `Papers.arxiv_2607_20739.pgcCrTraj_memLp`,
  `Papers.arxiv_2607_20739.pgcCrEval_memLp_and_var`,
  `Papers.arxiv_2607_20739.pgcCrStep_memLp`,
  `Papers.arxiv_2607_20739.pgcCrDecoded_memLp`,
  `Papers.arxiv_2607_20739.pgcCrDecoded_indepFun_J`: `TauCeti.Probability.blockSigma`
  measurability, `MemLp _ 2 P` closure, independence from `J t`, and Fubini conditional noise
  variance bounds for all `0 < n`, `s < n`, `0 < c`, and `t : ℕ`.
* `Papers.arxiv_2607_20739.pgcCr_cross_delta_eq_zero`: zero pairwise cross-expectation between
  distinct gradient noises `δ_{i₁, r₁}` and `δ_{i₂, r₂}` for all `0 < c`.
* `Papers.arxiv_2607_20739.cr_eval_grad_inner_zero`,
  `Papers.arxiv_2607_20739.cr_c2_loo_inner_bounds`: forward-step gradient-noise orthogonality
  and `c = 2` leave-one-out convex monotonicity + Lipschitz smoothness bounds (`κ = 1`).

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section V-B & Section V-C: genuine `iIndepFun` instantiation of decoded
  PGC-CR (`pgcCrTraj`) with random uniform `(n - s)`-of-`n` non-straggler subsets `J t`,
  establishing the measurability, square-integrability, and `c = 2` leave-one-out estimates
  consumed by `CyclicRepetitionConvergence.lean`.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Recursive `iIndepFun` Decoded PGC-CR Trajectory -/

section PGCCRTrajectory

variable {Ω Ωs E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint stochastic source combining partition gradient oracle noises `Z step i r` and
non-straggler subset draws `J t` into a single universe-polymorphic `Ωs ⊕ Finset ℕ` process. -/
def pgcCrJointSource (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) :
    (ℕ × ℕ × ℕ) ⊕ ℕ → Ω → Ωs ⊕ Finset ℕ
  | Sum.inl (step, i, r), ω => Sum.inl (Z step i r ω)
  | Sum.inr t, ω => Sum.inr (J t ω)

@[simp]
theorem pgcCrJointSource_inl (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ)
    (step i r : ℕ) (ω : Ω) :
    pgcCrJointSource Z J (Sum.inl (step, i, r)) ω = Sum.inl (Z step i r ω) := by
  simp [pgcCrJointSource]

@[simp]
theorem pgcCrJointSource_inr (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ)
    (t : ℕ) (ω : Ω) :
    pgcCrJointSource Z J (Sum.inr t) ω = Sum.inr (J t ω) := by
  simp [pgcCrJointSource]

private lemma pgcCrDecodedGradByHolder_congr {n s c t : ℕ} {K : Finset ℕ}
    {g₁ g₂ : ℕ → ℕ → ℕ → E} (hg : ∀ step ≤ t, ∀ i r, g₁ step i r = g₂ step i r) :
    pgcCrDecodedGradByHolder n s c t K g₁ = pgcCrDecodedGradByHolder n s c t K g₂ := by
  simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
  congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
  exact hg (t - l) (Nat.sub_le t l) _ _

/-- Recursive decoded PGC-CR iterate trajectory `β^{(t)}` driven by partition stochastic gradient
oracles `G i`, noise array `Z step i r`, and non-straggler subset process `J t`:
`β^{(t+1)} = β^{(t)} - η • pgcCrDecodedGradByHolder n s c t (J t) g_t`. -/
noncomputable def pgcCrTraj (n s c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) : ℕ → Ω → E
  | 0, _ => β₀
  | t + 1, ω =>
      pgcCrTraj n s c η β₀ G Z J t ω -
        η • pgcCrDecodedGradByHolder n s c t (J t ω)
          (fun step i r ↦
            if _h : step ≤ t then
              G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)
            else 0)
termination_by t => t

@[simp, grind =]
theorem pgcCrTraj_zero (n s c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (ω : Ω) :
    pgcCrTraj n s c η β₀ G Z J 0 ω = β₀ := by
  rw [pgcCrTraj]

theorem pgcCrTraj_succ (n s c : ℕ) (η : ℝ) (β₀ : E) (G : ℕ → E → Ωs → E)
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (t : ℕ) (ω : Ω) :
    pgcCrTraj n s c η β₀ G Z J (t + 1) ω =
      pgcCrTraj n s c η β₀ G Z J t ω -
        η • pgcCrDecodedGradByHolder n s c t (J t ω)
          (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) := by
  rw [pgcCrTraj]
  congr 2
  refine pgcCrDecodedGradByHolder_congr fun step hstep i r ↦ ?_
  simp [hstep]

end PGCCRTrajectory

/-! ### Combinatorial Slot Helpers and Block-Sigma Measurability -/

section PGCCRStochastic

variable {Ω Ωs E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace Ωs] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every cyclic slot index `pgcSlot c t l` lies strictly below `c` when `0 < c`. -/
theorem pgcSlot_lt {c : ℕ} (hc : 0 < c) (t l : ℕ) : pgcSlot c t l < c := by
  rw [pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have h0 : 0 ≤ (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) := Int.emod_nonneg _ hc_pos.ne'
  have hlt : (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) < (c : ℤ) := Int.emod_lt_of_pos _ hc_pos
  omega

/-- Injectivity of `pgcSlot c t` on `Finset.range c`. -/
theorem pgcSlot_inj {c : ℕ} (hc : 0 < c) (t : ℕ) {l₁ l₂ : ℕ}
    (hl₁ : l₁ < c) (hl₂ : l₂ < c) (heq : pgcSlot c t l₁ = pgcSlot c t l₂) : l₁ = l₂ := by
  rw [pgcSlot_def, pgcSlot_def] at heq
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have h0₁ : 0 ≤ (((t : ℤ) - 1 - (l₁ : ℤ)) % (c : ℤ)) := Int.emod_nonneg _ hc_pos.ne'
  have h0₂ : 0 ≤ (((t : ℤ) - 1 - (l₂ : ℤ)) % (c : ℤ)) := Int.emod_nonneg _ hc_pos.ne'
  have hmod : (((t : ℤ) - 1 - (l₁ : ℤ)) % (c : ℤ)) = (((t : ℤ) - 1 - (l₂ : ℤ)) % (c : ℤ)) := by
    omega
  have hsub : (((l₂ : ℤ) - (l₁ : ℤ)) % (c : ℤ)) = 0 := by
    have hdiff : ((l₂ : ℤ) - (l₁ : ℤ)) =
        (((t : ℤ) - 1 - (l₁ : ℤ)) - ((t : ℤ) - 1 - (l₂ : ℤ))) := by ring
    rw [hdiff, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  rcases le_total l₁ l₂ with hle | hge
  · have hlt : (((l₂ : ℤ) - (l₁ : ℤ)) % (c : ℤ)) = (l₂ : ℤ) - (l₁ : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have hsub' : (((l₁ : ℤ) - (l₂ : ℤ)) % (c : ℤ)) = 0 := by
      have hdiff : ((l₁ : ℤ) - (l₂ : ℤ)) =
          (((t : ℤ) - 1 - (l₂ : ℤ)) - ((t : ℤ) - 1 - (l₁ : ℤ))) := by ring
      rw [hdiff, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hlt : (((l₁ : ℤ) - (l₂ : ℤ)) % (c : ℤ)) = (l₁ : ℤ) - (l₂ : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-- Involution identity `pgcSlot c t (pgcSlot c t l) = l` for `l < c`. -/
theorem pgcSlot_idem {c : ℕ} (hc : 0 < c) (t : ℕ) {l : ℕ} (hl : l < c) :
    pgcSlot c t (pgcSlot c t l) = l := by
  rw [pgcSlot_def, pgcSlot_def]
  have hc_pos : (0 : ℤ) < (c : ℤ) := Int.natCast_pos.2 hc
  have h0 : 0 ≤ (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) := Int.emod_nonneg _ hc_pos.ne'
  rw [Int.toNat_of_nonneg h0]
  have hsub :
      ((t : ℤ) - 1 - ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) % (c : ℤ) = (l : ℤ) % (c : ℤ) := by
    have hzero : (t : ℤ) - 1 - ((t : ℤ) - 1 - (l : ℤ)) = (l : ℤ) := by ring
    calc
      ((t : ℤ) - 1 - ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) % (c : ℤ)
          = (((t : ℤ) - 1) % (c : ℤ) - (((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) % (c : ℤ)) %
              (c : ℤ) := Int.sub_emod _ _ _
      _ = (((t : ℤ) - 1) % (c : ℤ) - ((t : ℤ) - 1 - (l : ℤ)) % (c : ℤ)) % (c : ℤ) := by
            rw [Int.emod_emod]
      _ = ((t : ℤ) - 1 - ((t : ℤ) - 1 - (l : ℤ))) % (c : ℤ) := (Int.sub_emod _ _ _).symm
      _ = (l : ℤ) % (c : ℤ) := by rw [hzero]
  rw [hsub, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- Evaluation step corresponding to holder slot `r = pgcSlot c t l` equals `t - l`. -/
theorem pgcCrEvalStep_pgcSlot {c : ℕ} (hc : 0 < c) (t n j : ℕ) {l : ℕ} (hl : l < c) :
    pgcCrEvalStep c t ((j + pgcSlot c t l) % n) (pgcSlot c t l) = t - l := by
  rw [pgcCrEvalStep_def, pgcSlot_idem hc t hl]

private lemma pgcSlot_one_eq (t l : ℕ) : pgcSlot 1 t l = 0 := by
  have := pgcSlot_lt one_pos t l
  omega

/-- For `c = 1`, every PGC-CR evaluation step coincides with the current step `t`. -/
theorem pgcCrEvalStep_one_eq (t i r : ℕ) : pgcCrEvalStep 1 t i r = t := by
  rw [pgcCrEvalStep_def, pgcSlot_one_eq]
  simp

private lemma pgcSlot_two_succ_one_eq (u : ℕ) : pgcSlot 2 (u + 1) 1 = pgcSlot 2 u 0 := by
  rw [pgcSlot_def, pgcSlot_def]
  have heq : (((u + 1 : ℕ) : ℤ) - 1 - (1 : ℕ)) = ((u : ℤ) - 1 - (0 : ℕ)) := by
    push_cast
    ring
  rw [heq]

private lemma pgcSlot_two_succ_eq_one_iff {u r : ℕ} (hr : r < 2) :
    pgcSlot 2 (u + 1) r = 1 ↔ r = pgcSlot 2 u 0 := by
  have h1 : pgcSlot 2 (u + 1) (pgcSlot 2 u 0) = 1 := by
    rw [← pgcSlot_two_succ_one_eq u]
    exact pgcSlot_idem (by norm_num) (u + 1) (by norm_num)
  constructor
  · intro h
    exact pgcSlot_inj (by norm_num) (u + 1) hr (pgcSlot_lt (by norm_num) u 0) (h.trans h1.symm)
  · intro h
    rw [h, h1]

/-- For `c = 2`, every PGC-CR evaluation step equals either `t` or (when `t = u + 1`) `u`. -/
theorem pgcCrEvalStep_two_cases (t i r : ℕ) :
    pgcCrEvalStep 2 t i r = t ∨ (∃ u, t = u + 1 ∧ pgcCrEvalStep 2 (u + 1) i r = u) := by
  rw [pgcCrEvalStep_def]
  have hlt : pgcSlot 2 t r < 2 := pgcSlot_lt (by norm_num) t r
  cases t with
  | zero =>
    left
    simp
  | succ u =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
    · left
      have : pgcSlot 2 (u + 1) r = 0 := by omega
      simp [this]
    · right
      exact ⟨u, rfl, by simp [pgcCrEvalStep_def, h1]⟩

private def pgcCrWorkerFor (n i r : ℕ) : ℕ :=
  (n + i - r % n) % n

private lemma pgcCrWorkerFor_lt {n : ℕ} (hn : 0 < n) (i r : ℕ) :
    pgcCrWorkerFor n i r < n :=
  Nat.mod_lt _ hn

private lemma pgcCrWorkerFor_spec {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) (r : ℕ) :
    (pgcCrWorkerFor n i r + r) % n = i := by
  dsimp only [pgcCrWorkerFor]
  have hrmod : r % n < n := Nat.mod_lt r hn
  have hr_eq : r = n * (r / n) + r % n := (Nat.div_add_mod r n).symm
  have h1 : ((n + i - r % n) % n + r) % n = (n + i - r % n + r) % n :=
    Nat.mod_add_mod _ n r
  have h2 : n + i - r % n + r = i + n * (r / n + 1) := by
    rw [Nat.mul_add, mul_one]
    omega
  rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private lemma pgcCrWorkerFor_unique {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < n) (r : ℕ)
    {j : ℕ} (hj : j < n) (hmod : (j + r) % n = i) : j = pgcCrWorkerFor n i r := by
  set j₀ := pgcCrWorkerFor n i r
  have hj₀ : j₀ < n := pgcCrWorkerFor_lt hn i r
  have hj₀_mod : (j₀ + r) % n = i := pgcCrWorkerFor_spec hn hi r
  have hq₁ : n * ((j + r) / n) + i = j + r := by
    rw [← hmod]
    exact Nat.div_add_mod (j + r) n
  have hq₂ : n * ((j₀ + r) / n) + i = j₀ + r := by
    rw [← hj₀_mod]
    exact Nat.div_add_mod (j₀ + r) n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq : (j + r) / n + 1 ≤ (j₀ + r) / n := by
      by_contra hle
      have hle' : (j₀ + r) / n ≤ (j + r) / n := by omega
      have hmul : n * ((j₀ + r) / n) ≤ n * ((j + r) / n) := Nat.mul_le_mul_left n hle'
      omega
    have hmul : n * ((j + r) / n + 1) ≤ n * ((j₀ + r) / n) := Nat.mul_le_mul_left n hq
    rw [Nat.mul_add, mul_one] at hmul
    omega
  · have hq : (j₀ + r) / n + 1 ≤ (j + r) / n := by
      by_contra hle
      have hle' : (j + r) / n ≤ (j₀ + r) / n := by omega
      have hmul : n * ((j + r) / n) ≤ n * ((j₀ + r) / n) := Nat.mul_le_mul_left n hle'
      omega
    have hmul : n * ((j₀ + r) / n + 1) ≤ n * ((j + r) / n) := Nat.mul_le_mul_left n hq
    rw [Nat.mul_add, mul_one] at hmul
    omega

/-- Flattens a rectangular double sum over `range n × range c` into a single sum over
`range (n * c)` indexed by `(m / c, m % c)`. -/
theorem sum_range_mul_eq_sum_range {F : Type*} [AddCommMonoid F] (n c : ℕ)
    (hc : 0 < c) (f : ℕ → ℕ → F) :
    ∑ m ∈ range (n * c), f (m / c) (m % c) = ∑ i ∈ range n, ∑ r ∈ range c, f i r := by
  induction n with
  | zero => simp
  | @succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < c := mem_range.1 hr
    have hdiv : (n * c + r) / c = n := by
      rw [Nat.mul_comm n c, Nat.mul_add_div hc, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (n * c + r) % c = r := by
      rw [Nat.mul_comm n c, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    rw [hdiv, hmod]

private abbrev crPrefix (t : ℕ) : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
  {idx | (∃ p, idx = Sum.inl p ∧ p.1 < t) ∨ (∃ k, idx = Sum.inr k ∧ k < t)}

private lemma crPrefix_mono {s t : ℕ} (hst : s ≤ t) : crPrefix s ⊆ crPrefix t := by
  intro idx h
  rcases h with ⟨p, rfl, hp⟩ | ⟨k, rfl, hk⟩
  · exact Or.inl ⟨p, rfl, lt_of_lt_of_le hp hst⟩
  · exact Or.inr ⟨k, rfl, lt_of_lt_of_le hk hst⟩

private lemma inl_not_mem_crPrefix (t i r : ℕ) : Sum.inl (t, i, r) ∉ crPrefix t := by
  rintro (⟨p, heq, hp⟩ | ⟨_, heq, _⟩)
  · cases heq
    exact Nat.lt_irrefl t hp
  · cases heq

private lemma inr_not_mem_crPrefix (t : ℕ) : Sum.inr t ∉ crPrefix t := by
  rintro (⟨_, heq, _⟩ | ⟨k, heq, hk⟩)
  · cases heq
  · cases heq
    exact Nat.lt_irrefl t hk

private lemma inl_mem_crPrefix_succ {step t : ℕ} (h : step ≤ t) (i r : ℕ) :
    Sum.inl (step, i, r) ∈ crPrefix (t + 1) :=
  Or.inl ⟨(step, i, r), rfl, Nat.lt_succ_of_le h⟩

private lemma inr_mem_crPrefix_succ (t : ℕ) : Sum.inr t ∈ crPrefix (t + 1) :=
  Or.inr ⟨t, rfl, Nat.lt_succ_self t⟩

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma memLp_sum_finset {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_L2 : MemLp (f a) 2 P := hf a (mem_insert_self a s)
    have hs_L2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hrew : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun _ ↦ sum_insert ha
    rw [hrew]
    exact ha_L2.add hs_L2

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma pgcCrJointSource_meas {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t)) :
    ∀ idx : (ℕ × ℕ × ℕ) ⊕ ℕ, Measurable (pgcCrJointSource Z J idx)
  | Sum.inl (step, i, r) => measurable_inl.comp (hZ_meas step i r)
  | Sum.inr t => measurable_inr.comp (hJ_meas t)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma measurable_Z_blockSigma {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {step i r : ℕ} (hmem : Sum.inl (step, i, r) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] (Z step i r) := by
  intro U hU
  have hV : MeasurableSet (Sum.inl '' U : Set (Ωs ⊕ Finset ℕ)) := by
    rw [measurableSet_sum_iff]
    refine ⟨?_, ?_⟩
    · simpa [Set.preimage_image_eq _ Sum.inl_injective] using hU
    · have hemp : Sum.inr ⁻¹' (Sum.inl '' U : Set (Ωs ⊕ Finset ℕ)) = ∅ := by
        ext x; simp
      rw [hemp]
      exact MeasurableSet.empty
  have hpre :
      (Z step i r) ⁻¹' U =
        (pgcCrJointSource Z J (Sum.inl (step, i, r))) ⁻¹' (Sum.inl '' U) := by
    ext ω
    simp [pgcCrJointSource_inl]
  rw [hpre]
  exact (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := pgcCrJointSource Z J) (i := Sum.inl (step, i, r)) hmem) hV

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma measurable_J_blockSigma {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {t : ℕ} (hmem : Sum.inr t ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] (J t) := by
  have hret : Measurable (Sum.elim (fun _ : Ωs ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
    measurable_const.sumElim measurable_id
  have hcomp := hret.comp (TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := pgcCrJointSource Z J) (i := Sum.inr t) hmem)
  simpa [Function.comp_def, pgcCrJointSource_inr] using hcomp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma indepFun_Z_of_not_mem_blockSigma {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {step i r : ℕ} (hnot : Sum.inl (step, i, r) ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] X) :
    IndepFun X (Z step i r) P := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    have h0 : P Set.univ = 0 := by rw [hemp, measure_empty]
    simp [measure_univ] at h0
  obtain ⟨ω₀⟩ := hne
  have hind := indepFun_blockSigma_singleton hJoint_indep (pgcCrJointSource_meas hZ_meas hJ_meas)
    hnot hX
  have hret : Measurable (Sum.elim (id : Ωs → Ωs) (fun _ : Finset ℕ ↦ Z step i r ω₀)) :=
    measurable_id.sumElim measurable_const
  have hcomp := hind.comp measurable_id hret
  simpa [Function.comp_def, pgcCrJointSource_inl] using hcomp

omit [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma indepFun_J_of_not_mem_blockSigma {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)} {t : ℕ} (hnot : Sum.inr t ∉ S)
    {α : Type*} [MeasurableSpace α] {X : Ω → α}
    (hX : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S] X) :
    IndepFun X (J t) P := by
  have hind := indepFun_blockSigma_singleton hJoint_indep (pgcCrJointSource_meas hZ_meas hJ_meas)
    hnot hX
  have hret : Measurable (Sum.elim (fun _ : Ωs ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
    measurable_const.sumElim measurable_id
  have hcomp := hind.comp measurable_id hret
  simpa [Function.comp_def, pgcCrJointSource_inr] using hcomp

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma sm_prodMk_meas {m : MeasurableSpace Ω} {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : StronglyMeasurable[m] f)
    (hg : Measurable[m] g) : Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  hf.measurable.prodMk hg

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma sm_prodMk_sm {m : MeasurableSpace Ω} {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [BorelSpace β] {f : Ω → α} {g : Ω → β} (hf : StronglyMeasurable[m] f)
    (hg : StronglyMeasurable[m] g) : Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  hf.measurable.prodMk hg.measurable

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma measurable_ite_m {m : MeasurableSpace Ω} {α : Type*} [MeasurableSpace α]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω})
    {f g : Ω → α} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ if p ω then f ω else g ω) :=
  Measurable.ite hp hf hg

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace Ωs]
  [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_sq_measurable_m {m : MeasurableSpace Ω} {f : Ω → E}
    (hf : StronglyMeasurable[m] f) : Measurable[m] (fun ω ↦ ‖f ω‖ ^ 2) :=
  ((continuous_pow 2).comp continuous_norm).measurable.comp hf.measurable

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [CompleteSpace E] in
/-- `pgcCrTraj ... t` is strongly measurable with respect to the past noise-and-straggler
sigma-algebra `TauCeti.Probability.blockSigma (pgcCrJointSource Z J) (crPrefix t)`. -/
theorem pgcCrTraj_stronglyMeasurable_factor (n s c : ℕ) (η : ℝ) (β₀ : E)
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (Z : ℕ → ℕ → ℕ → Ω → Ωs) (J : ℕ → Ω → Finset ℕ) (t : ℕ) :
    StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
      {idx | (∃ p : ℕ × ℕ × ℕ, idx = Sum.inl p ∧ p.1 < t) ∨
        (∃ k : ℕ, idx = Sum.inr k ∧ k < t)}]
      (pgcCrTraj n s c η β₀ G Z J t) := by
  let W := pgcCrJointSource Z J
  change StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix t)]
    (pgcCrTraj n s c η β₀ G Z J t)
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hzero : pgcCrTraj n s c η β₀ G Z J 0 = fun _ ↦ β₀ :=
        funext (pgcCrTraj_zero n s c η β₀ G Z J)
      rw [hzero]
      exact stronglyMeasurable_const
    | succ u =>
      let mU : MeasurableSpace Ω := TauCeti.Probability.blockSigma W (crPrefix (u + 1))
      have hu_sm : StronglyMeasurable[mU] (pgcCrTraj n s c η β₀ G Z J u) :=
        (ih u (Nat.lt_succ_self u)).mono
          (TauCeti.Probability.blockSigma_mono (crPrefix_mono (Nat.le_succ u)))
      have hterm_sm :
          ∀ step ≤ u, ∀ i r,
            StronglyMeasurable[mU]
              (fun ω ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) := by
        intro step hstep i r
        have hstep_lt : step < u + 1 := Nat.lt_succ_of_le hstep
        have hβs_sm : StronglyMeasurable[mU] (pgcCrTraj n s c η β₀ G Z J step) :=
          (ih step hstep_lt).mono (TauCeti.Probability.blockSigma_mono (crPrefix_mono hstep_lt.le))
        have hZ_meas : Measurable[mU] (Z step i r) :=
          measurable_Z_blockSigma (inl_mem_crPrefix_succ hstep i r)
        exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk hZ_meas)
      have hK_sm :
          ∀ K : Finset ℕ,
            StronglyMeasurable[mU] (fun ω ↦ pgcCrDecodedGradByHolder n s c u K
              (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) := by
        intro K
        simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
        refine (Finset.stronglyMeasurable_fun_sum (m := mU) K fun j _ ↦ ?_).const_smul _
        refine Finset.stronglyMeasurable_fun_sum (m := mU) (range c) fun l _ ↦ ?_
        exact hterm_sm (u - l) (Nat.sub_le u l) _ _
      have hdec_sm :
          StronglyMeasurable[mU] (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω)
            (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) :=
        stronglyMeasurable_comp_finset mU (measurable_J_blockSigma (inr_mem_crPrefix_succ u)) hK_sm
      have hrew :
          pgcCrTraj n s c η β₀ G Z J (u + 1) =
            fun ω ↦ pgcCrTraj n s c η β₀ G Z J u ω -
              η • pgcCrDecodedGradByHolder n s c u (J u ω)
                (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) :=
        funext (pgcCrTraj_succ n s c η β₀ G Z J u)
      rw [hrew]
      exact hu_sm.sub (hdec_sm.const_smul _)

omit [CompleteSpace E] in
private lemma pgcCr_eval_memLp_aux {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    {η : ℝ} {β₀ : E} (t : ℕ) :
    MemLp (pgcCrTraj n s c η β₀ G Z J t) 2 P := by
  let W := pgcCrJointSource Z J
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have hzero : pgcCrTraj n s c η β₀ G Z J 0 = fun _ ↦ β₀ :=
        funext (pgcCrTraj_zero n s c η β₀ G Z J)
      rw [hzero]
      exact memLp_const β₀
    | succ u =>
      have hu_L2 : MemLp (pgcCrTraj n s c η β₀ G Z J u) 2 P := ih u (Nat.lt_succ_self u)
      have hterm_L2 :
          ∀ step ≤ u, ∀ i r,
            MemLp (fun ω ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) 2 P := by
        intro step hstep i r
        have hstep_lt : step < u + 1 := Nat.lt_succ_of_le hstep
        have hβs_L2 : MemLp (pgcCrTraj n s c η β₀ G Z J step) 2 P := ih step hstep_lt
        have hβs_sm_fac := pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J step
        have hβs_sm : StronglyMeasurable (pgcCrTraj n s c η β₀ G Z J step) :=
          hβs_sm_fac.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
        have hgrad_L2 : MemLp (fun ω ↦ gradF (pgcCrTraj n s c η β₀ G Z J step ω)) 2 P :=
          memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
        have hind : IndepFun (pgcCrTraj n s c η β₀ G Z J step) (Z step i r) P :=
          indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep
            (inl_not_mem_crPrefix step i r) hβs_sm_fac.measurable
        exact (memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
          (hG_var i) hβs_sm hgrad_L2 (hZ_meas step i r) (hZ_map step i r) hind).1
      have hK_L2 :
          ∀ K ∈ powersetCard (n - s) (range n),
            MemLp (fun ω ↦ pgcCrDecodedGradByHolder n s c u K
              (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) 2 P := by
        intro K _
        simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
        refine (memLp_sum_finset K fun j _ ↦ memLp_sum_finset (range c) fun l _ ↦ ?_).const_smul _
        exact hterm_L2 (u - l) (Nat.sub_le u l) _ _
      have hterm_sm :
          ∀ step ≤ u, ∀ i r,
            StronglyMeasurable
              (fun ω ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) := by
        intro step hstep i r
        have hβs_sm : StronglyMeasurable (pgcCrTraj n s c η β₀ G Z J step) :=
          (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J step).mono
            (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
        exact (hG_sm i).comp_measurable (hβs_sm.measurable.prodMk (hZ_meas step i r))
      have hK_sm_glob :
          ∀ K : Finset ℕ,
            StronglyMeasurable (fun ω ↦ pgcCrDecodedGradByHolder n s c u K
              (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) := by
        intro K
        simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
        refine (Finset.stronglyMeasurable_fun_sum K fun j _ ↦
          Finset.stronglyMeasurable_fun_sum (range c) fun l _ ↦
            hterm_sm (u - l) (Nat.sub_le u l) _ _).const_smul _
      have hdec_sm :
          StronglyMeasurable (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω)
            (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) :=
        stronglyMeasurable_comp_finset inferInstance (hJ_meas u) hK_sm_glob
      have hK_sq :
          ∀ K ∈ powersetCard (n - s) (range n),
            Integrable (fun ω ↦ ‖pgcCrDecodedGradByHolder n s c u K
              (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))‖ ^ 2) P :=
        fun K hK ↦ (hK_L2 K hK).integrable_norm_pow (by norm_num)
      have hK_indep :
          ∀ K ∈ powersetCard (n - s) (range n),
            IndepFun (J u) (fun ω ↦ ‖pgcCrDecodedGradByHolder n s c u K
              (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))‖ ^ 2) P := by
        intro K _
        have hK_sm_pref :
            StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix (u + 1) \ {Sum.inr u})]
              (fun ω ↦ pgcCrDecodedGradByHolder n s c u K
                (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) := by
          simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
          refine (Finset.stronglyMeasurable_fun_sum
            (m := TauCeti.Probability.blockSigma W (crPrefix (u + 1) \ {Sum.inr u})) K fun j _ ↦
            Finset.stronglyMeasurable_fun_sum
              (m := TauCeti.Probability.blockSigma W (crPrefix (u + 1) \ {Sum.inr u}))
              (range c) fun l _ ↦ ?_).const_smul _
          have hstep_le : u - l ≤ u := Nat.sub_le u l
          have hβ_sub : crPrefix (u - l) ⊆ crPrefix (u + 1) \ {Sum.inr u} := by
            intro idx hidx
            refine ⟨crPrefix_mono (Nat.lt_succ_of_le hstep_le).le hidx, ?_⟩
            intro heq
            rw [Set.mem_singleton_iff] at heq
            rw [heq] at hidx
            rcases hidx with ⟨_, heq', _⟩ | ⟨k, heq', hk⟩
            · cases heq'
            · cases heq'
              omega
          have hβs_sm :
              StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix (u + 1) \ {Sum.inr u})]
                (pgcCrTraj n s c η β₀ G Z J (u - l)) :=
            (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J (u - l)).mono
              (TauCeti.Probability.blockSigma_mono hβ_sub)
          have hmem_Z : Sum.inl (u - l, (j + pgcSlot c u l) % n, pgcSlot c u l) ∈
              crPrefix (u + 1) \ {Sum.inr u} :=
            ⟨inl_mem_crPrefix_succ hstep_le _ _, by simp⟩
          exact (hG_sm _).comp_measurable
            (sm_prodMk_meas hβs_sm (measurable_Z_blockSigma hmem_Z))
        have hnot : Sum.inr u ∉ crPrefix (u + 1) \ {Sum.inr u} := fun h ↦ h.2 rfl
        exact (indepFun_J_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep hnot
          ((continuous_pow 2).comp continuous_norm |>.comp_stronglyMeasurable
            hK_sm_pref).measurable).symm
      have hpow_int := (integral_uniformPowerset_finset_mul (Nat.sub_le n s) (hJ_meas u) (hJ_map u)
        hK_sq hK_indep).1
      have hdec_L2 :
          MemLp (fun ω ↦ pgcCrDecodedGradByHolder n s c u (J u ω)
            (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω))) 2 P :=
        (memLp_two_iff_integrable_sq_norm hdec_sm.aestronglyMeasurable).2 hpow_int
      have hrew :
          pgcCrTraj n s c η β₀ G Z J (u + 1) =
            fun ω ↦ pgcCrTraj n s c η β₀ G Z J u ω -
              η • pgcCrDecodedGradByHolder n s c u (J u ω)
                (fun step i r ↦ G i (pgcCrTraj n s c η β₀ G Z J step ω) (Z step i r ω)) :=
        funext (pgcCrTraj_succ n s c η β₀ G Z J u)
      rw [hrew]
      exact hu_L2.sub (hdec_L2.const_smul _)

omit [CompleteSpace E] in
/-- Square integrability (`MemLp _ 2 P`) of every decoded PGC-CR iterate `pgcCrTraj ... t`. -/
theorem pgcCrTraj_memLp {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (t : ℕ) :
    MemLp (pgcCrTraj n s c η β₀ G Z J t) 2 P :=
  pgcCr_eval_memLp_aux hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
    hJoint_indep t

omit [CompleteSpace E] in
/-- `MemLp _ 2 P` and conditional Fubini variance bound for each stochastic gradient call at
step `t`, partition `i`, and repetition slot `r` in `pgcCrTraj`. -/
theorem pgcCrEval_memLp_and_var {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (t i r : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let st := pgcCrEvalStep c t i r
    let g : Ω → E := fun ω ↦ G i (β st ω) (Z st i r ω)
    MemLp g 2 P ∧
      MemLp (fun ω ↦ g ω - gradF (β st ω)) 2 P ∧
      ∫ ω, ‖g ω - gradF (β st ω)‖ ^ 2 ∂P ≤ ξ * ∫ ω, ‖gradF (β st ω)‖ ^ 2 ∂P := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  set st := pgcCrEvalStep c t i r
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  have hβs_L2 : MemLp (β st) 2 P :=
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ st
  have hβs_sm_fac := pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J st
  have hβs_sm : StronglyMeasurable (β st) :=
    hβs_sm_fac.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hgrad_L2 : MemLp (fun ω ↦ gradF (β st ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
  have hind : IndepFun (β st) (Z st i r) P :=
    indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep (inl_not_mem_crPrefix st i r)
      hβs_sm_fac.measurable
  exact memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
    (hG_var i) hβs_sm hgrad_L2 (hZ_meas st i r) (hZ_map st i r) hind

/-- Pairwise gradient-noise orthogonality across distinct `(i, r)` evaluations for `pgcCrTraj` at
any step `t` and any pipelining depth `c : ℕ`. -/
theorem pgcCr_cross_delta_eq_zero {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (t : ℕ) {i₁ r₁ i₂ r₂ : ℕ} (hne : (i₁, r₁) ≠ (i₂, r₂)) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let st := fun i r ↦ pgcCrEvalStep c t i r
    let δ : ℕ → ℕ → Ω → E :=
      fun i r ω ↦ G i (β (st i r) ω) (Z (st i r) i r ω) - gradF (β (st i r) ω)
    Integrable (fun ω ↦ ⟪δ i₁ r₁ ω, δ i₂ r₂ ω⟫) P ∧
      ∫ ω, ⟪δ i₁ r₁ ω, δ i₂ r₂ ω⟫ ∂P = 0 := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  set st := fun i r ↦ pgcCrEvalStep c t i r
  let δ : ℕ → ℕ → Ω → E :=
    fun i r ω ↦ G i (β (st i r) ω) (Z (st i r) i r ω) - gradF (β (st i r) ω)
  let W := pgcCrJointSource Z J
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  have hδ1 : MemLp (δ i₁ r₁) 2 P :=
    (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ t i₁ r₁).2.1
  have hδ2 : MemLp (δ i₂ r₂) 2 P :=
    (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ t i₂ r₂).2.1
  refine ⟨integrable_inner_of_memLp hδ1 hδ2, ?_⟩
  have hpair :
      ∀ {a₁ b₁ a₂ b₂ : ℕ}, (a₁, b₁) ≠ (a₂, b₂) → st a₁ b₁ ≤ st a₂ b₂ →
        ∫ ω, ⟪δ a₁ b₁ ω, δ a₂ b₂ ω⟫ ∂P = 0 := by
    intro a₁ b₁ a₂ b₂ hab hle
    let S : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := crPrefix (st a₂ b₂) ∪ {Sum.inl (st a₁ b₁, a₁, b₁)}
    have hnot : Sum.inl (st a₂ b₂, a₂, b₂) ∉ S := by
      intro hmem
      rcases hmem with h1 | h2
      · exact inl_not_mem_crPrefix (st a₂ b₂) a₂ b₂ h1
      · simp only [Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq] at h2
        exact hab (Prod.ext h2.2.1.symm h2.2.2.symm)
    have hβa_sm : StronglyMeasurable[TauCeti.Probability.blockSigma W S] (β (st a₁ b₁)) :=
      (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J (st a₁ b₁)).mono
        (TauCeti.Probability.blockSigma_mono ((crPrefix_mono hle).trans Set.subset_union_left))
    have hZ_a_meas :
        Measurable[TauCeti.Probability.blockSigma W S] (Z (st a₁ b₁) a₁ b₁) :=
      measurable_Z_blockSigma (Set.mem_union_right _ (Set.mem_singleton _))
    have hδa_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma W S] (δ a₁ b₁) :=
      ((hG_sm a₁).comp_measurable (hβa_sm.measurable.prodMk hZ_a_meas)).sub
        (hsmooth.continuous_grad.comp_stronglyMeasurable hβa_sm)
    have hβb_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma W S] (β (st a₂ b₂)) :=
      (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J (st a₂ b₂)).mono
        (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    have hind : IndepFun (fun ω ↦ (δ a₁ b₁ ω, β (st a₂ b₂) ω)) (Z (st a₂ b₂) a₂ b₂) P :=
      indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep hnot
        (hδa_sm_S.measurable.prodMk hβb_sm_S.measurable)
    have hδa_sm : StronglyMeasurable (δ a₁ b₁) :=
      hδa_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
    have hβb_sm : StronglyMeasurable (β (st a₂ b₂)) :=
      hβb_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
    have hδa_L2 : MemLp (δ a₁ b₁) 2 P :=
      (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
        hJoint_indep η β₀ t a₁ b₁).2.1
    have hδb_L2 : MemLp (δ a₂ b₂) 2 P :=
      (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
        hJoint_indep η β₀ t a₂ b₂).2.1
    exact integral_inner_oracle_noise_zero (hG_sm a₂) hsmooth.continuous_grad (hG_memLp a₂)
      (hG_mean a₂) hδa_sm hβb_sm hδa_L2 hδb_L2 (hZ_meas (st a₂ b₂) a₂ b₂)
      (hZ_map (st a₂ b₂) a₂ b₂) hind
  rcases le_total (st i₁ r₁) (st i₂ r₂) with h12 | h21
  · exact hpair hne h12
  · have hswap : ∫ ω, ⟪δ i₁ r₁ ω, δ i₂ r₂ ω⟫ ∂P = ∫ ω, ⟪δ i₂ r₂ ω, δ i₁ r₁ ω⟫ ∂P := by
      congr 1; ext ω; exact real_inner_comm _ _
    rw [hswap]
    exact hpair hne.symm h21

omit [CompleteSpace E] in
/-- `MemLp _ 2 P` for any stochastic gradient call `G i (β step ω) (Z step i r ω)` and
`gradF (β step ω)` along `pgcCrTraj`. -/
theorem pgcCrStep_memLp {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (step i r : ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    MemLp (fun ω ↦ G i (β step ω) (Z step i r ω)) 2 P ∧
      MemLp (fun ω ↦ gradF (β step ω)) 2 P := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  have hβs_L2 : MemLp (β step) 2 P :=
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ step
  have hβs_sm_fac := pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J step
  have hβs_sm : StronglyMeasurable (β step) :=
    hβs_sm_fac.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hgrad_L2 : MemLp (fun ω ↦ gradF (β step ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβs_L2
  have hind : IndepFun (β step) (Z step i r) P :=
    indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep
      (inl_not_mem_crPrefix step i r) hβs_sm_fac.measurable
  exact ⟨(memLp_and_var_oracle_noise (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
    (hG_var i) hβs_sm hgrad_L2 (hZ_meas step i r) (hZ_map step i r) hind).1, hgrad_L2⟩

omit [CompleteSpace E] in
/-- `MemLp _ 2 P` of the decoded PGC-CR estimator evaluated on any fixed subset `K : Finset ℕ`. -/
theorem pgcCrDecoded_memLp {n s c : ℕ} {L ξ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (t : ℕ) (K : Finset ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    MemLp (fun ω ↦ pgcCrDecodedGradByHolder n s c t K
      (fun step i r ↦ G i (β step ω) (Z step i r ω))) 2 P := by
  dsimp only
  simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
  refine (memLp_sum_finset K fun j _ ↦ memLp_sum_finset (range c) fun l _ ↦ ?_).const_smul _
  exact (pgcCrStep_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
    hJoint_indep η β₀ (t - l) _ _).1

omit [IsProbabilityMeasure P] [CompleteSpace E] in
/-- For any fixed candidate subset `K : Finset ℕ`, `J t` is independent of `(β t, fK K)`, where
`fK K` is the decoded PGC-CR estimator at step `t` evaluated on `K`. -/
theorem pgcCrDecoded_indepFun_J {n s c : ℕ} {η : ℝ} {β₀ : E}
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r)) (hJ_meas : ∀ t, Measurable (J t))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P) (t : ℕ) (K : Finset ℕ) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let fK : Ω → E := fun ω ↦
      pgcCrDecodedGradByHolder n s c t K (fun step i r ↦ G i (β step ω) (Z step i r ω))
    IndepFun (J t) (fun ω ↦ (β t ω, fK ω)) P := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  let W := pgcCrJointSource Z J
  let S := crPrefix (t + 1) \ {Sum.inr t}
  have hβt_sm : StronglyMeasurable[TauCeti.Probability.blockSigma W S] (β t) :=
    (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J t).mono
      (TauCeti.Probability.blockSigma_mono fun idx hidx ↦
        ⟨crPrefix_mono (Nat.le_succ t) hidx, fun heq ↦ by
          rw [Set.mem_singleton_iff] at heq
          rw [heq] at hidx
          exact inr_not_mem_crPrefix t hidx⟩)
  have hfK_sm :
      StronglyMeasurable[TauCeti.Probability.blockSigma W S] (fun ω ↦
        pgcCrDecodedGradByHolder n s c t K (fun step i r ↦ G i (β step ω) (Z step i r ω))) := by
    simp only [pgcCrDecodedGradByHolder_def, pgcCrWorkerGradByHolder_def]
    refine (Finset.stronglyMeasurable_fun_sum
      (m := TauCeti.Probability.blockSigma W S) K fun j _ ↦
      Finset.stronglyMeasurable_fun_sum
        (m := TauCeti.Probability.blockSigma W S) (range c) fun l _ ↦ ?_).const_smul _
    have hstep_le : t - l ≤ t := Nat.sub_le t l
    have hβ_sub : crPrefix (t - l) ⊆ S := by
      intro idx hidx
      refine ⟨crPrefix_mono (Nat.lt_succ_of_le hstep_le).le hidx, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff] at heq
      rw [heq] at hidx
      rcases hidx with ⟨_, heq', _⟩ | ⟨k, heq', hk⟩
      · cases heq'
      · cases heq'
        omega
    have hβs_sm : StronglyMeasurable[TauCeti.Probability.blockSigma W S] (β (t - l)) :=
      (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J (t - l)).mono
        (TauCeti.Probability.blockSigma_mono hβ_sub)
    have hmem_Z : Sum.inl (t - l, (j + pgcSlot c t l) % n, pgcSlot c t l) ∈ S :=
      ⟨inl_mem_crPrefix_succ hstep_le _ _, by simp⟩
    exact (hG_sm _).comp_measurable (sm_prodMk_meas hβs_sm (measurable_Z_blockSigma hmem_Z))
  have hnot : Sum.inr t ∉ S := fun h ↦ h.2 rfl
  exact (indepFun_J_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep hnot
    (sm_prodMk_sm hβt_sm hfK_sm)).symm

/-- Orthogonality between `gradF (β u ω)` and stochastic oracle noise at evaluation step
`st = pgcCrEvalStep c t i r` whenever `u ≤ st`. -/
theorem cr_eval_grad_inner_zero {n s c : ℕ} {L ξ : ℝ}
    {F : E → ℝ} {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (η : ℝ) (β₀ : E) (t u i r : ℕ) (hu_le : u ≤ pgcCrEvalStep c t i r) :
    let β := pgcCrTraj n s c η β₀ G Z J
    let st := pgcCrEvalStep c t i r
    let δ : Ω → E := fun ω ↦ G i (β st ω) (Z st i r ω) - gradF (β st ω)
    Integrable (fun ω ↦ ⟪gradF (β u ω), δ ω⟫) P ∧
      ∫ ω, ⟪gradF (β u ω), δ ω⟫ ∂P = 0 := by
  dsimp only
  set β := pgcCrTraj n s c η β₀ G Z J
  set st := pgcCrEvalStep c t i r
  let δ : Ω → E := fun ω ↦ G i (β st ω) (Z st i r ω) - gradF (β st ω)
  let W := pgcCrJointSource Z J
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  have hβu_L2 : MemLp (β u) 2 P :=
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ u
  have hgu_L2 : MemLp (fun ω ↦ gradF (β u ω)) 2 P := memLp_grad_of_hasLipschitzGrad hsmooth hβu_L2
  have hδ_L2 : MemLp δ 2 P :=
    (pgcCrEval_memLp_and_var hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map
      hJoint_indep η β₀ t i r).2.1
  refine ⟨integrable_inner_of_memLp hgu_L2 hδ_L2, ?_⟩
  have hβu_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix st)] (β u) :=
    (pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J u).mono
      (TauCeti.Probability.blockSigma_mono (crPrefix_mono hu_le))
  have hgu_sm_S :
      StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix st)] (fun ω ↦ gradF (β u ω)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm_S
  have hβs_sm_S : StronglyMeasurable[TauCeti.Probability.blockSigma W (crPrefix st)] (β st) :=
    pgcCrTraj_stronglyMeasurable_factor n s c η β₀ hG_sm Z J st
  have hind : IndepFun (fun ω ↦ (gradF (β u ω), β st ω)) (Z st i r) P :=
    indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep (inl_not_mem_crPrefix st i r)
      (hgu_sm_S.measurable.prodMk hβs_sm_S.measurable)
  have hgu_sm : StronglyMeasurable (fun ω ↦ gradF (β u ω)) :=
    hgu_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hβs_sm : StronglyMeasurable (β st) :=
    hβs_sm_S.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  exact integral_inner_oracle_noise_zero (hG_sm i) hsmooth.continuous_grad (hG_memLp i)
    (hG_mean i) hgu_sm hβs_sm hgu_L2 hδ_L2 (hZ_meas st i r) (hZ_map st i r) hind

/-- Leave-one-out convex monotonicity and Lipschitz smoothness lower and upper bounds on
`∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P` for reused step-`u` stochastic gradient noises in `c = 2`
decoded PGC-CR trajectories, yielding `κ = 1` in `theorem_cr_decoded_general_lr`. -/
theorem cr_c2_loo_inner_bounds {n s : ℕ} (hn : 0 < n) (hs : s < n) {lam L ξ η : ℝ}
    (hlam : 0 ≤ lam) (hη : 0 ≤ η) {F : E → ℝ} {gradF : E → E}
    (hconv : StrongConvexOn univ lam F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {μ : ℕ → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ℕ → E → Ωs → E} (hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)))
    (hG_memLp : ∀ i (y : E), MemLp (G i y) 2 (μ i))
    (hG_mean : ∀ i (y : E), ∫ z, G i y z ∂(μ i) = gradF y)
    (hG_var : ∀ i (y : E), ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂(μ i) ≤ ξ * ‖gradF y‖ ^ 2)
    {Z : ℕ → ℕ → ℕ → Ω → Ωs} {J : ℕ → Ω → Finset ℕ}
    (hZ_meas : ∀ step i r, Measurable (Z step i r))
    (hZ_map : ∀ step i r, P.map (Z step i r) = μ i)
    (hJ_meas : ∀ t, Measurable (J t))
    (hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure n (n - s))
    (hJoint_indep : iIndepFun (pgcCrJointSource Z J) P)
    (β₀ : E) (u : ℕ) {i r : ℕ} (hi : i ∈ range n) (hr : r ∈ range 2)
    (hs_prev : pgcCrEvalStep 2 (u + 1) i r = u) :
    let β := pgcCrTraj n s 2 η β₀ G Z J
    let δ : Ω → E := fun ω ↦ G i (β u ω) (Z u i r ω) - gradF (β u ω)
    Integrable (fun ω ↦ ⟪gradF (β (u + 1) ω), δ ω⟫) P ∧
      -(L * (η / (2 * (n : ℝ))) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) ≤
        ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P ∧
      ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P ≤ 0 := by
  dsimp only
  set β := pgcCrTraj n s 2 η β₀ G Z J
  let δ : Ω → E := fun ω ↦ G i (β u ω) (Z u i r ω) - gradF (β u ω)
  let W := pgcCrJointSource Z J
  have hW_meas := pgcCrJointSource_meas hZ_meas hJ_meas
  have hβ1_L2 : MemLp (β (u + 1)) 2 P :=
    pgcCrTraj_memLp hsmooth hG_sm hG_memLp hG_var hZ_meas hZ_map hJ_meas hJ_map hJoint_indep
      η β₀ (u + 1)
  have hg1_L2 : MemLp (fun ω ↦ gradF (β (u + 1) ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hβ1_L2
  have hδ_L2 : MemLp δ 2 P := by
    have h := pgcCrEval_memLp_and_var (n := n) (s := s) (c := 2) hsmooth hG_sm hG_memLp hG_var
      hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η β₀ (u + 1) i r
    dsimp only at h
    simpa [hs_prev, β, δ] using h.2.1
  have hint_main : Integrable (fun ω ↦ ⟪gradF (β (u + 1) ω), δ ω⟫) P :=
    integrable_inner_of_memLp hg1_L2 hδ_L2
  have hr_lt : r < 2 := mem_range.1 hr
  have hi_lt : i < n := mem_range.1 hi
  have hslot_lt : pgcSlot 2 (u + 1) r < 2 := pgcSlot_lt (by norm_num) (u + 1) r
  have hslot_eq1 : pgcSlot 2 (u + 1) r = 1 := by
    rw [pgcCrEvalStep_def] at hs_prev
    omega
  have hr_eq_slot0 : r = pgcSlot 2 u 0 :=
    (pgcSlot_two_succ_eq_one_iff hr_lt).1 hslot_eq1
  have hr1_ne_r : pgcSlot 2 u 1 ≠ r := by
    rw [hr_eq_slot0]
    intro h
    exact absurd (pgcSlot_inj (by norm_num) u (by norm_num) (by norm_num) h) (by norm_num)
  set j₀ : ℕ := pgcCrWorkerFor n i r
  have hj₀_mem : j₀ ∈ range n := mem_range.2 (pgcCrWorkerFor_lt hn i r)
  have hj₀_mod : (j₀ + r) % n = i := pgcCrWorkerFor_spec hn hi_lt r
  let J_clean : Ω → Finset ℕ := fun ω ↦ if J u ω ⊆ range n then J u ω else ∅
  have hJ_clean_sub : ∀ ω, J_clean ω ⊆ range n := fun ω ↦ by
    dsimp only [J_clean]
    split_ifs with h
    · exact h
    · exact empty_subset _
  have hJ_ae : ∀ᵐ ω ∂P, J_clean ω = J u ω := by
    filter_upwards [ae_mem_powersetCard_of_map (hJ_meas u) (hJ_map u)] with ω hω
    have hsub : J u ω ⊆ range n := (mem_powersetCard.1 hω).1
    simp [J_clean, hsub]
  let g_u : ℕ → ℕ → ℕ → Ω → E := fun step a slot ω ↦ G a (β step ω) (Z step a slot ω)
  let c_dec : ℝ := (((n - s : ℕ) * 2 : ℕ) : ℝ)⁻¹
  let w : Ω → ℝ := fun ω ↦ if j₀ ∈ J_clean ω then η * c_dec else 0
  let workerBase : ℕ → Ω → E := fun j ω ↦
    if j = j₀ then
      gradF (β u ω) + g_u (u - 1) ((j + pgcSlot 2 u 1) % n) (pgcSlot 2 u 1) ω
    else
      pgcCrWorkerGradByHolder n 2 u (fun step a slot ↦ g_u step a slot ω) j
  let x_base : Ω → E := fun ω ↦
    β u ω - (η * c_dec) • ∑ j ∈ J_clean ω, workerBase j ω
  have hx_ae_eq : ∀ᵐ ω ∂P, x_base ω - w ω • δ ω = β (u + 1) ω := by
    filter_upwards [hJ_ae] with ω hJω
    have hdec_rew :
        pgcCrDecodedGradByHolder n s 2 u (J u ω)
            (fun step a slot ↦ g_u step a slot ω) =
          c_dec • ∑ j ∈ J_clean ω,
            pgcCrWorkerGradByHolder n 2 u (fun step a slot ↦ g_u step a slot ω) j := by
      rw [pgcCrDecodedGradByHolder_def, hJω, pgcCrMu_def]
      have hns_pos : 0 < n - s := Nat.sub_pos_of_lt hs
      have hdiv :
          (1 : ℝ) / ((n : ℝ) * (((n - s : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (n : ℝ))) = c_dec := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        dsimp only [c_dec]
        push_cast
        field_simp
      rw [hdiv]
    have hworker_j₀ :
        pgcCrWorkerGradByHolder n 2 u (fun step a slot ↦ g_u step a slot ω) j₀ =
          G i (β u ω) (Z u i r ω) +
            g_u (u - 1) ((j₀ + pgcSlot 2 u 1) % n) (pgcSlot 2 u 1) ω := by
      rw [pgcCrWorkerGradByHolder_def, sum_range_succ, sum_range_one]
      simp only [← hr_eq_slot0, tsub_zero, hj₀_mod, g_u]
    have hsum_split :
        ∑ j ∈ J_clean ω,
            pgcCrWorkerGradByHolder n 2 u (fun step a slot ↦ g_u step a slot ω) j =
          (∑ j ∈ J_clean ω, workerBase j ω) + (if j₀ ∈ J_clean ω then δ ω else 0) := by
      by_cases hj0 : j₀ ∈ J_clean ω
      · simp only [hj0, ↓reduceIte]
        rw [← add_sum_erase (J_clean ω) _ hj0,
          ← add_sum_erase (J_clean ω) (fun j ↦ workerBase j ω) hj0]
        have hrest :
            ∑ j ∈ (J_clean ω).erase j₀,
                pgcCrWorkerGradByHolder n 2 u (fun step a slot ↦ g_u step a slot ω) j =
              ∑ j ∈ (J_clean ω).erase j₀, workerBase j ω :=
          sum_congr rfl fun j hj ↦ by
            have hne : j ≠ j₀ := (mem_erase.1 hj).1
            simp [workerBase, hne]
        rw [hrest, hworker_j₀]
        simp only [workerBase, ↓reduceIte, δ]
        abel
      · simp only [hj0, ↓reduceIte, add_zero]
        refine sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := fun heq ↦ hj0 (heq ▸ hj)
        simp [workerBase, hne]
    dsimp only [β]
    rw [pgcCrTraj_succ]
    change x_base ω - w ω • δ ω =
      β u ω - η • pgcCrDecodedGradByHolder n s 2 u (J u ω)
        (fun step a slot ↦ g_u step a slot ω)
    rw [hdec_rew, hsum_split, smul_add, smul_add, smul_smul, smul_smul]
    dsimp only [x_base, w]
    by_cases hj0 : j₀ ∈ J_clean ω
    · simp only [hj0, ↓reduceIte]
      abel
    · simp only [hj0, ↓reduceIte, zero_smul, smul_zero, add_zero, sub_zero]
  let S_loo : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := crPrefix (u + 1) \ {Sum.inl (u, i, r)}
  have hnot_uir : Sum.inl (u, i, r) ∉ S_loo := fun h ↦ h.2 rfl
  have hpref_sub : crPrefix u ⊆ S_loo := by
    intro idx hidx
    refine ⟨crPrefix_mono (Nat.le_succ u) hidx, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    rw [heq] at hidx
    exact inl_not_mem_crPrefix u i r hidx
  have hβu_sm_loo :
      StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (β u) :=
    (pgcCrTraj_stronglyMeasurable_factor n s 2 η β₀ hG_sm Z J u).mono
      (TauCeti.Probability.blockSigma_mono hpref_sub)
  have hJ_clean_meas :
      Measurable[TauCeti.Probability.blockSigma W S_loo] J_clean := by
    have hJu_meas : Measurable[TauCeti.Probability.blockSigma W S_loo] (J u) :=
      measurable_J_blockSigma ⟨inr_mem_crPrefix_succ u, by simp⟩
    have hset : MeasurableSet[TauCeti.Probability.blockSigma W S_loo] {ω | J u ω ⊆ range n} :=
      hJu_meas (Set.to_countable {K : Finset ℕ | K ⊆ range n}).measurableSet
    exact measurable_ite_m hset hJu_meas measurable_const
  have hgu_sm_loo :
      ∀ step a slot, step ≤ u → (step, a, slot) ≠ (u, i, r) →
        StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (g_u step a slot) := by
    intro step a slot hstep hne
    have hβ_step_sm :
        StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (β step) :=
      (pgcCrTraj_stronglyMeasurable_factor n s 2 η β₀ hG_sm Z J step).mono
        (TauCeti.Probability.blockSigma_mono ((crPrefix_mono hstep).trans hpref_sub))
    have hmem_idx : Sum.inl (step, a, slot) ∈ S_loo := by
      refine ⟨inl_mem_crPrefix_succ hstep a slot, ?_⟩
      intro heq
      rw [Set.mem_singleton_iff, Sum.inl.injEq] at heq
      exact hne heq
    exact (hG_sm a).comp_measurable (sm_prodMk_meas hβ_step_sm (measurable_Z_blockSigma hmem_idx))
  have hK_sm_loo :
      ∀ K : Finset ℕ, K ⊆ range n →
        StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo]
          (fun ω ↦ ∑ j ∈ K, workerBase j ω) := by
    intro K hK_sub
    refine Finset.stronglyMeasurable_fun_sum
      (m := TauCeti.Probability.blockSigma W S_loo) K fun j hj ↦ ?_
    by_cases hjj0 : j = j₀
    · simp only [workerBase, hjj0, ↓reduceIte]
      have hne_l1 : (u - 1, (j₀ + pgcSlot 2 u 1) % n, pgcSlot 2 u 1) ≠ (u, i, r) := by
        intro heq
        exact hr1_ne_r (Prod.mk.inj (Prod.mk.inj heq).2).2
      exact (hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm_loo).add
        (hgu_sm_loo (u - 1) _ (pgcSlot 2 u 1) (Nat.sub_le u 1) hne_l1)
    · simp only [workerBase, hjj0, ↓reduceIte, pgcCrWorkerGradByHolder_def]
      refine Finset.stronglyMeasurable_fun_sum
        (m := TauCeti.Probability.blockSigma W S_loo) (range 2) fun l hl ↦ ?_
      have hl_lt : l < 2 := mem_range.1 hl
      have hne_l : (u - l, (j + pgcSlot 2 u l) % n, pgcSlot 2 u l) ≠ (u, i, r) := by
        intro heq
        have hslot_eq : pgcSlot 2 u l = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        have hl0 : l = 0 := by
          rw [hr_eq_slot0] at hslot_eq
          exact pgcSlot_inj (by norm_num) u hl_lt (by norm_num) hslot_eq
        have hj_mem : j ∈ range n := hK_sub hj
        have hmod_eq : (j + r) % n = i := by
          have ha_eq : (j + pgcSlot 2 u l) % n = i := (Prod.mk.inj (Prod.mk.inj heq).2).1
          rwa [hl0, ← hr_eq_slot0] at ha_eq
        exact hjj0 (pgcCrWorkerFor_unique hn hi_lt r (mem_range.1 hj_mem) hmod_eq)
      exact hgu_sm_loo (u - l) _ (pgcSlot 2 u l) (Nat.sub_le u l) hne_l
  have hx_base_sm_loo :
      StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] x_base := by
    let fK : Finset ℕ → Ω → E := fun K ω ↦
      if K ⊆ range n then ∑ j ∈ K, workerBase j ω else 0
    have hfK_sm :
        ∀ K, StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (fK K) := fun K ↦ by
      by_cases hK : K ⊆ range n
      · simpa only [fK, hK, ↓reduceIte] using hK_sm_loo K hK
      · simpa only [fK, hK, ↓reduceIte] using
          (stronglyMeasurable_const :
            StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (fun _ : Ω ↦ (0 : E)))
    have hcomp :
        StronglyMeasurable[TauCeti.Probability.blockSigma W S_loo] (fun ω ↦ fK (J_clean ω) ω) :=
      stronglyMeasurable_comp_finset (TauCeti.Probability.blockSigma W S_loo)
        hJ_clean_meas hfK_sm
    have hrew_sum :
        (fun ω ↦ ∑ j ∈ J_clean ω, workerBase j ω) = fun ω ↦ fK (J_clean ω) ω := by
      ext ω
      simp [fK, hJ_clean_sub ω]
    have hrew_x : x_base = fun ω ↦ β u ω - (η * c_dec) • fK (J_clean ω) ω :=
      funext fun ω ↦ by
        dsimp only [x_base]
        rw [congrFun hrew_sum ω]
    rw [hrew_x]
    exact hβu_sm_loo.sub (hcomp.const_smul (η * c_dec))
  have hx_base_sm : StronglyMeasurable x_base :=
    hx_base_sm_loo.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hβu_sm : StronglyMeasurable (β u) :=
    hβu_sm_loo.mono (TauCeti.Probability.blockSigma_le _ fun idx _ ↦ hW_meas idx)
  have hw_meas : Measurable w := by
    have hJ_clean_meas_glob : Measurable J_clean :=
      Measurable.ite ((hJ_meas u) (Set.to_countable {K : Finset ℕ | K ⊆ range n}).measurableSet)
        (hJ_meas u) measurable_const
    exact Measurable.ite
      (hJ_clean_meas_glob (Set.to_countable {K : Finset ℕ | j₀ ∈ K}).measurableSet)
      measurable_const measurable_const
  have hδ_sm : StronglyMeasurable δ :=
    ((hG_sm i).comp_measurable (hβu_sm.measurable.prodMk (hZ_meas u i r))).sub
      (hsmooth.continuous_grad.comp_stronglyMeasurable hβu_sm)
  have hwδ_sm : StronglyMeasurable (fun ω ↦ w ω • δ ω) :=
    hw_meas.stronglyMeasurable.smul hδ_sm
  have hwδ_L2 : MemLp (fun ω ↦ w ω • δ ω) 2 P := by
    refine (hδ_L2.const_smul (η * c_dec)).mono hwδ_sm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · simp
  have hx_base_L2 : MemLp x_base 2 P := by
    have hL2 : MemLp (fun ω ↦ β (u + 1) ω + w ω • δ ω) 2 P := hβ1_L2.add hwδ_L2
    refine hL2.ae_eq ?_
    filter_upwards [hx_ae_eq] with ω hω
    rw [← hω]
    abel
  have hind_Z : IndepFun (fun ω ↦ (x_base ω, β u ω)) (Z u i r) P :=
    indepFun_Z_of_not_mem_blockSigma hZ_meas hJ_meas hJoint_indep hnot_uir
      (sm_prodMk_sm hx_base_sm_loo hβu_sm_loo)
  have hind_w : IndepFun w (fun ω ↦ ‖δ ω‖ ^ 2) P := by
    let S_w : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := {Sum.inr u}
    let S_δ : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := crPrefix u ∪ {Sum.inl (u, i, r)}
    have hdisj : Disjoint S_w S_δ := by
      rw [Set.disjoint_singleton_left]
      rintro (h1 | h2)
      · exact inr_not_mem_crPrefix u h1
      · simp at h2
    have hJ_clean_Sw : Measurable[TauCeti.Probability.blockSigma W S_w] J_clean := by
      have hJu : Measurable[TauCeti.Probability.blockSigma W S_w] (J u) :=
        measurable_J_blockSigma (Set.mem_singleton (Sum.inr u))
      have hset : MeasurableSet[TauCeti.Probability.blockSigma W S_w] {ω | J u ω ⊆ range n} :=
        hJu (Set.to_countable {K : Finset ℕ | K ⊆ range n}).measurableSet
      exact measurable_ite_m hset hJu measurable_const
    have hw_Sw : Measurable[TauCeti.Probability.blockSigma W S_w] w :=
      have hset : MeasurableSet[TauCeti.Probability.blockSigma W S_w] {ω | j₀ ∈ J_clean ω} :=
        hJ_clean_Sw (Set.to_countable {K : Finset ℕ | j₀ ∈ K}).measurableSet
      measurable_ite_m hset measurable_const measurable_const
    have hβu_Sδ : StronglyMeasurable[TauCeti.Probability.blockSigma W S_δ] (β u) :=
      (pgcCrTraj_stronglyMeasurable_factor n s 2 η β₀ hG_sm Z J u).mono
        (TauCeti.Probability.blockSigma_mono Set.subset_union_left)
    have hZu_Sδ : Measurable[TauCeti.Probability.blockSigma W S_δ] (Z u i r) :=
      measurable_Z_blockSigma (Set.mem_union_right _ (Set.mem_singleton _))
    have hδ_Sδ : StronglyMeasurable[TauCeti.Probability.blockSigma W S_δ] δ :=
      ((hG_sm i).comp_measurable (sm_prodMk_meas hβu_Sδ hZu_Sδ)).sub
        (hsmooth.continuous_grad.comp_stronglyMeasurable hβu_Sδ)
    have hnorm_Sδ :
        Measurable[TauCeti.Probability.blockSigma W S_δ] (fun ω ↦ ‖δ ω‖ ^ 2) :=
      norm_sq_measurable_m hδ_Sδ
    exact indepFun_of_disjoint_blockSigma hJoint_indep hW_meas hdisj hw_Sw hnorm_Sδ
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ by
    dsimp only [w, c_dec]
    split_ifs <;> positivity
  have hw_int : Integrable w P := by
    have hconst : Integrable (fun _ : Ω ↦ η * c_dec) P := integrable_const _
    refine Integrable.mono' hconst hw_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [w]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · simp only [norm_zero]
      positivity
  have hconv_weak : ConvexOn ℝ univ F :=
    UniformConvexOn.convexOn hconv (fun _ ↦ by positivity)
  have hbounds := integral_inner_grad_oracle_noise_bounds_of_loo hconv_weak hsmooth
    (hG_sm i) (hG_memLp i) (hG_mean i) hx_base_sm hx_base_L2 hβu_sm hw_nn hw_int hwδ_L2 hδ_L2
    (hZ_meas u i r) (hZ_map u i r) hind_Z hind_w
  dsimp only at hbounds
  have hrew_int :
      (∫ ω, ⟪gradF (x_base ω - w ω • δ ω), δ ω⟫ ∂P) =
        ∫ ω, ⟪gradF (β (u + 1) ω), δ ω⟫ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx_ae_eq] with ω hω
    rw [hω]
  have hw_int_val : ∫ ω, w ω ∂P = η / (2 * (n : ℝ)) := by
    have hprob := prob_mem_uniformPowerset hs hj₀_mem (hJ_meas u) (hJ_map u) (η * c_dec)
    have hae_w : (fun ω ↦ w ω) =ᵐ[P] fun ω ↦ if j₀ ∈ J u ω then η * c_dec else 0 := by
      filter_upwards [hJ_ae] with ω hω
      simp [w, hω]
    rw [integral_congr_ae hae_w, hprob.2]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hns_ne : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.sub_pos_of_lt hs).ne'
    dsimp only [c_dec]
    push_cast
    field_simp
  rw [hrew_int, hw_int_val] at hbounds
  exact ⟨hint_main, hbounds.1, hbounds.2⟩

end PGCCRStochastic

end Papers.arxiv_2607_20739
