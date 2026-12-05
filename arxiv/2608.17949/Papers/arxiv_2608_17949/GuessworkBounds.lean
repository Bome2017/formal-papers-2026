module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.MethodOfTypes
public import Papers.arxiv_2608_17949.TiltedCalculus
public import Papers.arxiv_2608_17949.CondTiltedCalculus

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Optimal Guesswork, Support-Filtered Sandwich Bounds, Tail Decompositions, and Uniform Cutoffs

Finite-blocklength foundations for the guesswork tail exponent theorems of Girish–Motter–Telatar
(`arXiv:2608.17949v1`, Sections 2.3 and 3), proved under sharp support-containment hypotheses
(`SuppLe`, `CondSuppLe`) without full-support restrictions and using only standard Lean axioms:

1. **Optimal unconditional guesswork and support-filtered sandwich bounds** (`IsOptimalGuesswork`,
   `optimalGuesswork`, `guessworkTypeLower`, `guessworkTypeUpper`): bijection characterization onto
   $\{1, \dots, |\alpha|^n\}$, support-filtered type-counting sandwich inequalities
   $\ell(Q_{\boldsymbol{x}}) \le G(\boldsymbol{x}) \le u(Q_{\boldsymbol{x}})$
   (`guessworkTypeLower_lt_of_isOptimalGuesswork`, `le_guessworkTypeUpper_of_isOptimalGuesswork`),
   and exponential upper bound `guessworkTypeUpper_le_mul_rpow_sSup`.
2. **Optimal conditional guesswork and support-filtered sandwich bounds** (`IsOptimalCondGuesswork`,
   `optimalCondGuesswork`, `condGuessworkTypeLower`, `condGuessworkTypeUpper`): fiberwise optimal
   ranking given $\boldsymbol{y}$, support-filtered conditional sandwich inequalities
   $\ell(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y}) \le G(\boldsymbol{x} \mid
   \boldsymbol{y}) \le u(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y})$, and exponential
   upper bound `condGuessworkTypeUpper_le_mul_rpow_sSup`.
3. **Finite-$n$ tail probabilities and type-class decompositions** (`uncondGuessworkTailGt`,
   `uncondGuessworkTailLt`, `singleCondGuessworkTailGt`, `singleCondGuessworkTailLt`,
   `condGuessworkTailGt`, `condGuessworkTailLt`): `[0, 1]` bounds, conditional averaging
   identities (`condGuessworkTailGt_eq_sum`, `condGuessworkTailLt_eq_sum`), single-type lower
   bounds, and polynomial-factor type-sum upper bounds.
4. **Remark 1 finite-$n$ Arikan moment and Markov tail bounds** (`arikan_guesswork_moment_le`,
   `guesswork_tail_le_markov`, `guesswork_tail_le_arikan`).

## Source correspondence

In `main.tex` (`arXiv:2608.17949v1`):
- Section 2.3 (`\label{sec: guess_order}`, lines 338–386): optimal guesswork $G(\boldsymbol{x})$
  and conditional guesswork $G(\boldsymbol{x} \mid \boldsymbol{y})$.
- Section 3 (`\label{prop: exponent}`, lines 452–468; Remark 1, lines 582–595;
  `\label{thm: single_cond_exponent}`, lines 629–643; `\label{thm: cond_exponent}`, lines 694–716;
  Remark 3, lines 735–743): type-counting sandwich bounds, Arikan–Markov bounds, and finite-$n$
  tail probability decompositions.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter InformationTheory

namespace Papers.arxiv_2608_17949

/-! ### 1. Optimal Unconditional Guesswork and Support-Filtered Sandwich Bounds -/

section UnconditionalGuesswork

variable {γ : Type*} [Fintype γ]

private def optimalScoreRank (s : γ → ℝ) (x : γ) : ℕ :=
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let σ : Equiv.Perm (Fin (Fintype.card γ)) := Tuple.sort (fun i ↦ -s (e.symm i))
  (σ.symm (e x)).val + 1

private lemma optimalScoreRank_spec (s : γ → ℝ) :
    Function.Injective (optimalScoreRank s) ∧
      (∀ x : γ, 1 ≤ optimalScoreRank s x ∧ optimalScoreRank s x ≤ Fintype.card γ) ∧
      ∀ x x' : γ, s x' < s x → optimalScoreRank s x < optimalScoreRank s x' := by
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let f : Fin (Fintype.card γ) → ℝ := fun i ↦ -s (e.symm i)
  let σ : Equiv.Perm (Fin (Fintype.card γ)) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  refine ⟨fun x₁ x₂ h ↦ e.injective (σ.symm.injective (Fin.ext (Nat.add_right_cancel h))),
    fun x ↦ ⟨Nat.le_add_left 1 _, (σ.symm (e x)).isLt⟩, fun x x' hlt ↦ ?_⟩
  by_contra! hle
  have hf := hmono (Nat.le_of_add_le_add_right hle)
  have hfx : (f ∘ σ) (σ.symm (e x)) = -s x := by simp [f]
  have hfx' : (f ∘ σ) (σ.symm (e x')) = -s x' := by simp [f]
  linarith

private lemma image_univ_eq_Icc_of_injective_of_bounds {G : γ → ℕ} (hinj : Function.Injective G)
    (hb : ∀ x : γ, 1 ≤ G x ∧ G x ≤ Fintype.card γ) :
    Finset.univ.image G = Finset.Icc 1 (Fintype.card γ) := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr (hb x)
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_univ]

private lemma card_filter_le_eq_of_injective_of_bounds {G : γ → ℕ} (hinj : Function.Injective G)
    (hb : ∀ x : γ, 1 ≤ G x ∧ G x ≤ Fintype.card γ) (x : γ) :
    (Finset.univ.filter (fun x' : γ ↦ G x' ≤ G x)).card = G x := by
  have himg : (Finset.univ.filter (fun x' : γ ↦ G x' ≤ G x)).image G = Finset.Icc 1 (G x) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨fun ⟨x', hle, hGx'⟩ ↦ hGx' ▸ ⟨(hb x').1, hle⟩, fun ⟨h1, hle⟩ ↦ ?_⟩
    have hk : k ∈ Finset.univ.image G := by
      rw [image_univ_eq_Icc_of_injective_of_bounds hinj hb]
      exact Finset.mem_Icc.mpr ⟨h1, hle.trans (hb x).2⟩
    obtain ⟨x', _, hGx'⟩ := Finset.mem_image.mp hk
    exact ⟨x', hGx'.symm ▸ hle, hGx'⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_filter_lt_lt_of_injective_of_bounds {G : γ → ℕ} (hinj : Function.Injective G)
    (hb : ∀ x : γ, 1 ≤ G x ∧ G x ≤ Fintype.card γ) (x : γ) :
    (Finset.univ.filter (fun x' : γ ↦ G x' < G x)).card < G x := by
  have hsub :
      (Finset.univ.filter (fun x' : γ ↦ G x' < G x)).image G ⊆ Finset.Ico 1 (G x) := by
    intro k hk
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr ⟨(hb x').1, (Finset.mem_filter.mp hx').2⟩
  have hle : (Finset.univ.filter (fun x' : γ ↦ G x' < G x)).card ≤ G x - 1 := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 (G x))
  have h1 : 1 ≤ G x := (hb x).1
  omega

/-- Predicate expressing that `G : γ → ℕ` is an optimal guesswork ranking for `P : PMF γ`: `G`
ranks elements bijectively onto `{1, ..., |γ|}` in nonincreasing order of probability (`P x' < P x`
implies `G x < G x'`), with arbitrary tie-breaking. -/
def IsOptimalGuesswork (P : PMF γ) (G : γ → ℕ) : Prop :=
  (∀ x, 1 ≤ G x ∧ G x ≤ Fintype.card γ) ∧ Function.Injective G ∧
    ∀ x x', P x' < P x → G x < G x'

/-- Definitional unfolding of `IsOptimalGuesswork`. -/
lemma isOptimalGuesswork_def (P : PMF γ) (G : γ → ℕ) :
    IsOptimalGuesswork P G =
      ((∀ x, 1 ≤ G x ∧ G x ≤ Fintype.card γ) ∧ Function.Injective G ∧
        ∀ x x', P x' < P x → G x < G x') := by rfl

/-- Equivalence characterization of `IsOptimalGuesswork`. -/
@[simp, grind =] lemma isOptimalGuesswork_iff {P : PMF γ} {G : γ → ℕ} :
    IsOptimalGuesswork P G ↔
      (∀ x, 1 ≤ G x ∧ G x ≤ Fintype.card γ) ∧ Function.Injective G ∧
        ∀ x x', P x' < P x → G x < G x' := Iff.rfl

/-- For every finite distribution `P : PMF γ`, there exists an optimal guesswork ranking. -/
theorem exists_isOptimalGuesswork (P : PMF γ) : ∃ G : γ → ℕ, IsOptimalGuesswork P G := by
  obtain ⟨hinj, hb, hord⟩ := optimalScoreRank_spec (fun x : γ ↦ (P x).toReal)
  refine ⟨optimalScoreRank (fun x : γ ↦ (P x).toReal), hb, hinj, fun x x' hlt ↦ hord x x' ?_⟩
  exact (ENNReal.toReal_lt_toReal (P.apply_ne_top x') (P.apply_ne_top x)).mpr hlt

/-- Canonical optimal guesswork ranking for a finite distribution `P : PMF γ`. -/
def optimalGuesswork (P : PMF γ) : γ → ℕ := (exists_isOptimalGuesswork P).choose

/-- Definitional unfolding of `optimalGuesswork`. -/
lemma optimalGuesswork_def (P : PMF γ) :
    optimalGuesswork P = (exists_isOptimalGuesswork P).choose := by rfl

/-- `optimalGuesswork P` satisfies `IsOptimalGuesswork P`. -/
theorem isOptimalGuesswork_optimalGuesswork (P : PMF γ) :
    IsOptimalGuesswork P (optimalGuesswork P) :=
  (exists_isOptimalGuesswork P).choose_spec

/-- Every optimal guesswork ranking `G` ranks `x` strictly after all `x'` with `P x < P x'`. -/
theorem card_filter_lt_le_of_isOptimalGuesswork {P : PMF γ} {G : γ → ℕ}
    (hG : IsOptimalGuesswork P G) (x : γ) :
    (Finset.univ.filter (fun x' : γ ↦ P x < P x')).card < G x := by
  refine (Finset.card_le_card fun x' hx' ↦ ?_).trans_lt
    (card_filter_lt_lt_of_injective_of_bounds hG.2.1 hG.1 x)
  rw [Finset.mem_filter] at hx' ⊢
  exact ⟨Finset.mem_univ x', hG.2.2 x' x hx'.2⟩

/-- Every optimal guesswork ranking `G` ranks `x` at or before the number of `x'` with
`P x ≤ P x'`. -/
theorem le_card_filter_le_of_isOptimalGuesswork {P : PMF γ} {G : γ → ℕ}
    (hG : IsOptimalGuesswork P G) (x : γ) :
    G x ≤ (Finset.univ.filter (fun x' : γ ↦ P x ≤ P x')).card := by
  rw [← card_filter_le_eq_of_injective_of_bounds hG.2.1 hG.1 x]
  refine Finset.card_le_card fun x' hx' ↦ ?_
  rw [Finset.mem_filter] at hx' ⊢
  refine ⟨Finset.mem_univ x', ?_⟩
  by_contra! hlt
  exact not_lt_of_ge hx'.2 (hG.2.2 x x' hlt)

section UnconditionalSandwich

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Support-filtered unconditional type-counting lower bound
$\ell(Q) = \sum_{Q' \in \mathcal{P}_n(\alpha) : Q' \ll P,\, Q' \succ_P Q} |T_n(Q')|$. -/
def guessworkTypeLower (n : ℕ) [NeZero n] (P Q : PMF α) : ℕ := by
  classical
  exact ∑ Q' ∈ (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLt P Q' Q),
    (typeClass (n := n) Q').card

/-- Definitional unfolding of `guessworkTypeLower`. -/
lemma guessworkTypeLower_def (n : ℕ) [NeZero n] (P Q : PMF α) :
    guessworkTypeLower n P Q = by
      classical
      exact ∑ Q' ∈ (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLt P Q' Q),
        (typeClass (n := n) Q').card := by rfl

/-- Support-filtered unconditional type-counting upper bound
$u(Q) = \sum_{Q' \in \mathcal{P}_n(\alpha) : Q' \ll P,\, Q' \succeq_P Q} |T_n(Q')|$. -/
def guessworkTypeUpper (n : ℕ) [NeZero n] (P Q : PMF α) : ℕ := by
  classical
  exact ∑ Q' ∈ (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLe P Q' Q),
    (typeClass (n := n) Q').card

/-- Definitional unfolding of `guessworkTypeUpper`. -/
lemma guessworkTypeUpper_def (n : ℕ) [NeZero n] (P Q : PMF α) :
    guessworkTypeUpper n P Q = by
      classical
      exact ∑ Q' ∈ (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLe P Q' Q),
        (typeClass (n := n) Q').card := by rfl

variable {n : ℕ} [NeZero n]

/-- `guessworkTypeLower n P Q` equals the number of sequences `x'` with
`SuppLe (empiricalType x') P` and `guessTypeLt P (empiricalType x') Q`. -/
theorem guessworkTypeLower_eq_card_filter (P Q : PMF α) :
    guessworkTypeLower n P Q =
      (by
        classical
        exact (Finset.univ.filter (fun x' : Fin n → α ↦
          SuppLe (empiricalType x') P ∧ guessTypeLt P (empiricalType x') Q)).card) := by
  classical
  rw [guessworkTypeLower_def]
  simp only [typeClass_def]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter
      (fun x' : Fin n → α ↦ SuppLe (empiricalType x') P ∧ guessTypeLt P (empiricalType x') Q))
    (t := (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLt P Q' Q))
    (f := empiricalType)
    (fun x' hx' ↦ Finset.mem_filter.mpr
      ⟨empiricalType_mem_nTypes x', (Finset.mem_filter.mp hx').2⟩)]
  refine Finset.sum_congr rfl fun Q' hQ' ↦ congrArg Finset.card ?_
  have hcond : SuppLe Q' P ∧ guessTypeLt P Q' Q := (Finset.mem_filter.mp hQ').2
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hcond, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

/-- `guessworkTypeUpper n P Q` equals the number of sequences `x'` with
`SuppLe (empiricalType x') P` and `guessTypeLe P (empiricalType x') Q`. -/
theorem guessworkTypeUpper_eq_card_filter (P Q : PMF α) :
    guessworkTypeUpper n P Q =
      (by
        classical
        exact (Finset.univ.filter (fun x' : Fin n → α ↦
          SuppLe (empiricalType x') P ∧ guessTypeLe P (empiricalType x') Q)).card) := by
  classical
  rw [guessworkTypeUpper_def]
  simp only [typeClass_def]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter
      (fun x' : Fin n → α ↦ SuppLe (empiricalType x') P ∧ guessTypeLe P (empiricalType x') Q))
    (t := (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLe P Q' Q))
    (f := empiricalType)
    (fun x' hx' ↦ Finset.mem_filter.mpr
      ⟨empiricalType_mem_nTypes x', (Finset.mem_filter.mp hx').2⟩)]
  refine Finset.sum_congr rfl fun Q' hQ' ↦ congrArg Finset.card ?_
  have hcond : SuppLe Q' P ∧ guessTypeLe P Q' Q := (Finset.mem_filter.mp hQ').2
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hcond, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

private lemma pi_const_lt_of_suppLe_of_guessTypeLt {P : PMF α} {x x' : Fin n → α}
    (hx : SuppLe (empiricalType x) P) (hx' : SuppLe (empiricalType x') P)
    (hlt : guessTypeLt P (empiricalType x') (empiricalType x)) :
    PMF.pi (fun _ : Fin n ↦ P) x < PMF.pi (fun _ : Fin n ↦ P) x' := by
  have hne_top : PMF.pi (fun _ : Fin n ↦ P) x' ≠ ⊤ := PMF.apply_ne_top _ x'
  rw [← ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ x) hne_top,
    toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support hx,
    toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support hx']
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [guessTypeLt_iff] at hlt
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)

private lemma pi_const_pos_of_suppLe {P : PMF α} {x : Fin n → α}
    (hx : SuppLe (empiricalType x) P) : 0 < PMF.pi (fun _ : Fin n ↦ P) x := by
  refine pos_iff_ne_zero.mpr (ENNReal.toReal_ne_zero.mp ?_).1
  rw [toReal_pi_const_eq_rpow_pmfCrossEntropy2_of_support hx]
  exact (Real.rpow_pos_of_pos zero_lt_two _).ne'

/-- **Strict support-filtered type-counting lower bound on optimal guesswork**
($\ell(Q_{\boldsymbol{x}}) < G(\boldsymbol{x})$), valid without full support on `P`. -/
theorem guessworkTypeLower_lt_of_isOptimalGuesswork {P : PMF α}
    {G : (Fin n → α) → ℕ} (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G)
    {x : Fin n → α} (hx : SuppLe (empiricalType x) P) :
    guessworkTypeLower n P (empiricalType x) < G x := by
  classical
  rw [guessworkTypeLower_eq_card_filter]
  refine (Finset.card_le_card fun x' hx' ↦ ?_).trans_lt
    (card_filter_lt_le_of_isOptimalGuesswork hG x)
  rw [Finset.mem_filter] at hx' ⊢
  exact ⟨Finset.mem_univ x', pi_const_lt_of_suppLe_of_guessTypeLt hx hx'.2.1 hx'.2.2⟩

/-- **Support-filtered type-counting lower bound on optimal guesswork**
($\ell(Q_{\boldsymbol{x}}) \le G(\boldsymbol{x})$), valid without full support on `P`. -/
theorem guessworkTypeLower_le_of_isOptimalGuesswork {P : PMF α}
    {G : (Fin n → α) → ℕ} (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G)
    {x : Fin n → α} (hx : SuppLe (empiricalType x) P) :
    guessworkTypeLower n P (empiricalType x) ≤ G x :=
  (guessworkTypeLower_lt_of_isOptimalGuesswork hG hx).le

/-- **Support-filtered type-counting upper bound on optimal guesswork**
($G(\boldsymbol{x}) \le u(Q_{\boldsymbol{x}})$), valid without full support on `P`. -/
theorem le_guessworkTypeUpper_of_isOptimalGuesswork {P : PMF α}
    {G : (Fin n → α) → ℕ} (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G)
    {x : Fin n → α} (hx : SuppLe (empiricalType x) P) :
    G x ≤ guessworkTypeUpper n P (empiricalType x) := by
  classical
  rw [guessworkTypeUpper_eq_card_filter]
  refine (le_card_filter_le_of_isOptimalGuesswork hG x).trans (Finset.card_le_card fun x' hx' ↦ ?_)
  rw [Finset.mem_filter] at hx' ⊢
  have hx'_supp : SuppLe (empiricalType x') P := by
    by_contra hnot
    have h0 : PMF.pi (fun _ : Fin n ↦ P) x' = 0 := pi_const_eq_zero_of_not_suppLe hnot
    have hle := hx'.2
    rw [h0] at hle
    exact not_lt_of_ge hle (pi_const_pos_of_suppLe hx)
  refine ⟨Finset.mem_univ x', hx'_supp, ?_⟩
  rw [guessTypeLe_iff]
  by_contra! hlt
  exact not_lt_of_ge hx'.2
    (pi_const_lt_of_suppLe_of_guessTypeLt hx'_supp hx ((guessTypeLt_iff _ _ _).mpr hlt))

/-- **Exponential upper bound on `guessworkTypeUpper`**:
$u(Q) \le (n + 1)^{|\alpha|} \, 2^{n \sup_{Q' \ll P,\, Q' \succeq_P Q} H(Q')}$. -/
theorem guessworkTypeUpper_le_mul_rpow_sSup (P Q : PMF α) :
    (guessworkTypeUpper n P Q : ℝ) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) *
        (2 : ℝ) ^ ((n : ℝ) *
          sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q})) := by
  classical
  have hbdd : BddAbove (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}) :=
    ⟨Real.logb 2 (Fintype.card α), by
      rintro _ ⟨Q', _, rfl⟩
      exact pmfEntropy2_le_logb_card Q'⟩
  rw [guessworkTypeUpper_def, Nat.cast_sum]
  let S := (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLe P Q' Q)
  let M := (2 : ℝ) ^ ((n : ℝ) *
    sSup (pmfEntropy2 '' {Q' : PMF α | SuppLe Q' P ∧ guessTypeLe P Q' Q}))
  have hterm : ∀ Q' ∈ S, ((typeClass (n := n) Q').card : ℝ) ≤ M := fun Q' hQ' ↦
    (card_typeClass_le_rpow_pmfEntropy2 Q').trans <| Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left
        (le_csSup hbdd ⟨Q', (Finset.mem_filter.mp hQ').2, rfl⟩) (Nat.cast_nonneg n))
  have hcard : (S.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nTypes_le n α)
  calc
    ∑ Q' ∈ S, ((typeClass (n := n) Q').card : ℝ) ≤ ∑ _Q' ∈ S, M := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ Fintype.card α) * M :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos zero_lt_two _).le

/-- Each individual type class `typeClass Q'` with `Q' ∈ nTypes n α`, `SuppLe Q' P`, and
`guessTypeLt P Q' Q` has cardinality at most `guessworkTypeLower n P Q`. -/
theorem card_typeClass_le_guessworkTypeLower {P Q Q' : PMF α} (hQ' : Q' ∈ nTypes n α)
    (hsupp : SuppLe Q' P) (hlt : guessTypeLt P Q' Q) :
    (typeClass (n := n) Q').card ≤ guessworkTypeLower n P Q := by
  classical
  rw [guessworkTypeLower_def]
  have hmem : Q' ∈ (nTypes n α).filter (fun Q' ↦ SuppLe Q' P ∧ guessTypeLt P Q' Q) :=
    Finset.mem_filter.mpr ⟨hQ', hsupp, hlt⟩
  exact Finset.single_le_sum (f := fun Q' ↦ (typeClass (n := n) Q').card)
    (fun _ _ ↦ Nat.zero_le _) hmem

end UnconditionalSandwich

end UnconditionalGuesswork

/-! ### 2. Optimal Conditional Guesswork and Support-Filtered Sandwich Bounds -/

section ConditionalGuesswork

variable {α β : Type*} [Fintype α]

/-- Predicate expressing that `G : (Fin n → α) → (Fin n → β) → ℕ` is an optimal conditional
guesswork ranking under conditional channel `W : β → PMF α`: for each side-information sequence
`y : Fin n → β`, `fun x ↦ G x y` is an optimal guesswork ranking for `PMF.pi (fun i ↦ W (y i))`. -/
def IsOptimalCondGuesswork (n : ℕ) (W : β → PMF α)
    (G : (Fin n → α) → (Fin n → β) → ℕ) : Prop :=
  ∀ y : Fin n → β, IsOptimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i))) (fun x ↦ G x y)

/-- Definitional unfolding of `IsOptimalCondGuesswork`. -/
lemma isOptimalCondGuesswork_def (n : ℕ) (W : β → PMF α)
    (G : (Fin n → α) → (Fin n → β) → ℕ) :
    IsOptimalCondGuesswork n W G =
      (∀ y : Fin n → β, IsOptimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i))) (fun x ↦ G x y)) :=
  by rfl

/-- Equivalence characterization of `IsOptimalCondGuesswork`. -/
@[simp, grind =] lemma isOptimalCondGuesswork_iff {n : ℕ} {W : β → PMF α}
    {G : (Fin n → α) → (Fin n → β) → ℕ} :
    IsOptimalCondGuesswork n W G ↔
      ∀ y : Fin n → β, IsOptimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i))) (fun x ↦ G x y) :=
  Iff.rfl

/-- Canonical optimal conditional guesswork ranking under conditional channel `W : β → PMF α`. -/
def optimalCondGuesswork (n : ℕ) (W : β → PMF α) (x : Fin n → α) (y : Fin n → β) : ℕ :=
  optimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i))) x

/-- Definitional unfolding of `optimalCondGuesswork`. -/
lemma optimalCondGuesswork_def (n : ℕ) (W : β → PMF α) (x : Fin n → α) (y : Fin n → β) :
    optimalCondGuesswork n W x y = optimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i))) x := by rfl

/-- `optimalCondGuesswork n W` satisfies `IsOptimalCondGuesswork n W`. -/
theorem isOptimalCondGuesswork_optimalCondGuesswork (n : ℕ) (W : β → PMF α) :
    IsOptimalCondGuesswork n W (optimalCondGuesswork n W) :=
  fun y ↦ isOptimalGuesswork_optimalGuesswork (PMF.pi (fun i : Fin n ↦ W (y i)))

section ConditionalSandwich

variable {n : ℕ} [NeZero n] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]

/-- Support-filtered conditional type-counting lower bound
$\ell(V, \boldsymbol{y}) =
\sum_{V' \ll_{Q_{\boldsymbol{y}}} W,\, V' \succ_{W, Q_{\boldsymbol{y}}} V}
|T_n(V')(\boldsymbol{y})|$. -/
def condGuessworkTypeLower (W : β → PMF α) (V : β → PMF α) (y : Fin n → β) : ℕ := by
  classical
  exact ∑ V' ∈ (nCondTypes (α := α) y).filter
      (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLt W (empiricalType y) V' V),
    (condTypeClass V' y).card

/-- Definitional unfolding of `condGuessworkTypeLower`. -/
lemma condGuessworkTypeLower_def (W : β → PMF α) (V : β → PMF α) (y : Fin n → β) :
    condGuessworkTypeLower W V y = by
      classical
      exact ∑ V' ∈ (nCondTypes (α := α) y).filter
          (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLt W (empiricalType y) V' V),
        (condTypeClass V' y).card := by rfl

/-- Support-filtered conditional type-counting upper bound
$u(V, \boldsymbol{y}) = \sum_{V' \ll_{Q_{\boldsymbol{y}}} W,\, V' \succeq_{W, Q_{\boldsymbol{y}}} V}
|T_n(V')(\boldsymbol{y})|$. -/
def condGuessworkTypeUpper (W : β → PMF α) (V : β → PMF α) (y : Fin n → β) : ℕ := by
  classical
  exact ∑ V' ∈ (nCondTypes (α := α) y).filter
      (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLe W (empiricalType y) V' V),
    (condTypeClass V' y).card

/-- Definitional unfolding of `condGuessworkTypeUpper`. -/
lemma condGuessworkTypeUpper_def (W : β → PMF α) (V : β → PMF α) (y : Fin n → β) :
    condGuessworkTypeUpper W V y = by
      classical
      exact ∑ V' ∈ (nCondTypes (α := α) y).filter
          (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLe W (empiricalType y) V' V),
        (condTypeClass V' y).card := by rfl

/-- `condGuessworkTypeLower W V y` equals the number of sequences `x' : Fin n → α` satisfying
`CondSuppLe (condEmpiricalType x' y) W (empiricalType y)` and
`condGuessTypeLt W (empiricalType y) (condEmpiricalType x' y) V`. -/
theorem condGuessworkTypeLower_eq_card_filter (W V : β → PMF α) (y : Fin n → β) :
    condGuessworkTypeLower W V y =
      (by
        classical
        exact (Finset.univ.filter (fun x' : Fin n → α ↦
          CondSuppLe (condEmpiricalType x' y) W (empiricalType y) ∧
            condGuessTypeLt W (empiricalType y) (condEmpiricalType x' y) V)).card) := by
  classical
  rw [condGuessworkTypeLower_def, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun x' : Fin n → α ↦
      CondSuppLe (condEmpiricalType x' y) W (empiricalType y) ∧
        condGuessTypeLt W (empiricalType y) (condEmpiricalType x' y) V))
    (t := (nCondTypes (α := α) y).filter (fun V' ↦
      CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLt W (empiricalType y) V' V))
    (f := fun x' ↦ condEmpiricalType x' y)
    (fun x' hx' ↦ Finset.mem_filter.mpr
      ⟨condEmpiricalType_mem_nCondTypes x' y, (Finset.mem_filter.mp hx').2⟩)]
  refine Finset.sum_congr rfl fun V' hV' ↦ congrArg Finset.card ?_
  have hV'_mem : V' ∈ nCondTypes (α := α) y := (Finset.mem_filter.mp hV').1
  have hcond : CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLt W (empiricalType y) V' V :=
    (Finset.mem_filter.mp hV').2
  ext x'
  rw [mem_condTypeClass_iff_condEmpiricalType_eq hV'_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hcond, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

/-- `condGuessworkTypeUpper W V y` equals the number of sequences `x' : Fin n → α` satisfying
`CondSuppLe (condEmpiricalType x' y) W (empiricalType y)` and
`condGuessTypeLe W (empiricalType y) (condEmpiricalType x' y) V`. -/
theorem condGuessworkTypeUpper_eq_card_filter (W V : β → PMF α) (y : Fin n → β) :
    condGuessworkTypeUpper W V y =
      (by
        classical
        exact (Finset.univ.filter (fun x' : Fin n → α ↦
          CondSuppLe (condEmpiricalType x' y) W (empiricalType y) ∧
            condGuessTypeLe W (empiricalType y) (condEmpiricalType x' y) V)).card) := by
  classical
  rw [condGuessworkTypeUpper_def, Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun x' : Fin n → α ↦
      CondSuppLe (condEmpiricalType x' y) W (empiricalType y) ∧
        condGuessTypeLe W (empiricalType y) (condEmpiricalType x' y) V))
    (t := (nCondTypes (α := α) y).filter (fun V' ↦
      CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLe W (empiricalType y) V' V))
    (f := fun x' ↦ condEmpiricalType x' y)
    (fun x' hx' ↦ Finset.mem_filter.mpr
      ⟨condEmpiricalType_mem_nCondTypes x' y, (Finset.mem_filter.mp hx').2⟩)]
  refine Finset.sum_congr rfl fun V' hV' ↦ congrArg Finset.card ?_
  have hV'_mem : V' ∈ nCondTypes (α := α) y := (Finset.mem_filter.mp hV').1
  have hcond : CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLe W (empiricalType y) V' V :=
    (Finset.mem_filter.mp hV').2
  ext x'
  rw [mem_condTypeClass_iff_condEmpiricalType_eq hV'_mem]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ hcond, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

private lemma pi_cond_lt_of_condSuppLe_of_condGuessTypeLt {W : β → PMF α}
    {x x' : Fin n → α} {y : Fin n → β}
    (hx : CondSuppLe (condEmpiricalType x y) W (empiricalType y))
    (hx' : CondSuppLe (condEmpiricalType x' y) W (empiricalType y))
    (hlt : condGuessTypeLt W (empiricalType y) (condEmpiricalType x' y) (condEmpiricalType x y)) :
    PMF.pi (fun i : Fin n ↦ W (y i)) x < PMF.pi (fun i : Fin n ↦ W (y i)) x' := by
  rw [← ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ x) (PMF.apply_ne_top _ x'),
    toReal_pi_cond_eq_rpow_condCrossEntropy2_of_support hx,
    toReal_pi_cond_eq_rpow_condCrossEntropy2_of_support hx']
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [condGuessTypeLt_iff] at hlt
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)

private lemma pi_cond_pos_of_condSuppLe {W : β → PMF α} {x : Fin n → α} {y : Fin n → β}
    (hx : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    0 < PMF.pi (fun i : Fin n ↦ W (y i)) x := by
  refine pos_iff_ne_zero.mpr (ENNReal.toReal_ne_zero.mp ?_).1
  rw [toReal_pi_cond_eq_rpow_condCrossEntropy2_of_support hx]
  exact (Real.rpow_pos_of_pos zero_lt_two _).ne'

/-- **Strict support-filtered conditional type-counting lower bound on optimal conditional
guesswork** ($\ell(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y}) <
G(\boldsymbol{x} \mid \boldsymbol{y})$), valid without full support on `W`. -/
theorem condGuessworkTypeLower_lt_of_isOptimalCondGuesswork {W : β → PMF α}
    {G : (Fin n → α) → (Fin n → β) → ℕ} (hG : IsOptimalCondGuesswork n W G)
    {x : Fin n → α} {y : Fin n → β}
    (hx : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    condGuessworkTypeLower W (condEmpiricalType x y) y < G x y := by
  classical
  rw [condGuessworkTypeLower_eq_card_filter]
  refine (Finset.card_le_card fun x' hx' ↦ ?_).trans_lt
    (card_filter_lt_le_of_isOptimalGuesswork (hG y) x)
  rw [Finset.mem_filter] at hx' ⊢
  exact ⟨Finset.mem_univ x', pi_cond_lt_of_condSuppLe_of_condGuessTypeLt hx hx'.2.1 hx'.2.2⟩

/-- **Support-filtered conditional type-counting lower bound on optimal conditional guesswork**
($\ell(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y}) \le
G(\boldsymbol{x} \mid \boldsymbol{y})$), valid without full support on `W`. -/
theorem condGuessworkTypeLower_le_of_isOptimalCondGuesswork {W : β → PMF α}
    {G : (Fin n → α) → (Fin n → β) → ℕ} (hG : IsOptimalCondGuesswork n W G)
    {x : Fin n → α} {y : Fin n → β}
    (hx : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    condGuessworkTypeLower W (condEmpiricalType x y) y ≤ G x y :=
  (condGuessworkTypeLower_lt_of_isOptimalCondGuesswork hG hx).le

/-- **Support-filtered conditional type-counting upper bound on optimal conditional guesswork**
($G(\boldsymbol{x} \mid \boldsymbol{y}) \le
u(Q_{\boldsymbol{x} \mid \boldsymbol{y}}, \boldsymbol{y})$), valid without full support on
`W`. -/
theorem le_condGuessworkTypeUpper_of_isOptimalCondGuesswork {W : β → PMF α}
    {G : (Fin n → α) → (Fin n → β) → ℕ} (hG : IsOptimalCondGuesswork n W G)
    {x : Fin n → α} {y : Fin n → β}
    (hx : CondSuppLe (condEmpiricalType x y) W (empiricalType y)) :
    G x y ≤ condGuessworkTypeUpper W (condEmpiricalType x y) y := by
  classical
  rw [condGuessworkTypeUpper_eq_card_filter]
  refine (le_card_filter_le_of_isOptimalGuesswork (hG y) x).trans
    (Finset.card_le_card fun x' hx' ↦ ?_)
  rw [Finset.mem_filter] at hx' ⊢
  have hx'_supp : CondSuppLe (condEmpiricalType x' y) W (empiricalType y) := by
    by_contra hnot
    have h0 : PMF.pi (fun i : Fin n ↦ W (y i)) x' = 0 := pi_cond_eq_zero_of_not_condSuppLe hnot
    have hle := hx'.2
    rw [h0] at hle
    exact not_lt_of_ge hle (pi_cond_pos_of_condSuppLe hx)
  refine ⟨Finset.mem_univ x', hx'_supp, ?_⟩
  rw [condGuessTypeLe_iff]
  by_contra! hlt
  exact not_lt_of_ge hx'.2
    (pi_cond_lt_of_condSuppLe_of_condGuessTypeLt hx'_supp hx ((condGuessTypeLt_iff ..).mpr hlt))

/-- **Exponential upper bound on `condGuessworkTypeUpper`**:
$u(V, \boldsymbol{y}) \le (n + 1)^{|\alpha||\beta|} \,
2^{n \sup_{V' \ll_{Q_{\boldsymbol{y}}} W,\, V' \succeq_{W, Q_{\boldsymbol{y}}} V}
H_{Q_{\boldsymbol{y}} V'}(X \mid Y)}$. -/
theorem condGuessworkTypeUpper_le_mul_rpow_sSup (W V : β → PMF α) (y : Fin n → β) :
    (condGuessworkTypeUpper W V y : ℝ) ≤
      ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) *
        (2 : ℝ) ^ ((n : ℝ) *
          sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
            {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
              condGuessTypeLe W (empiricalType y) V' V})) := by
  classical
  have hbdd : BddAbove ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
      {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
        condGuessTypeLe W (empiricalType y) V' V}) :=
    ⟨Real.logb 2 (Fintype.card α), by
      rintro _ ⟨V', _, rfl⟩
      exact condEntropy2_le_logb_card _⟩
  rw [condGuessworkTypeUpper_def, Nat.cast_sum]
  let S := (nCondTypes (α := α) y).filter
    (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLe W (empiricalType y) V' V)
  let M := (2 : ℝ) ^ ((n : ℝ) *
    sSup ((fun V' ↦ condEntropy2 (jointOfCondPMF (empiricalType y) V')) ''
      {V' : β → PMF α | CondSuppLe V' W (empiricalType y) ∧
        condGuessTypeLe W (empiricalType y) V' V}))
  have hterm : ∀ V' ∈ S, ((condTypeClass V' y).card : ℝ) ≤ M := fun V' hV' ↦
    (card_condTypeClass_le_rpow_condEntropy2 V' y).trans <|
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_left
          (le_csSup hbdd ⟨V', (Finset.mem_filter.mp hV').2, rfl⟩) (Nat.cast_nonneg n))
  have hcard : (S.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nCondTypes_le y)
  calc
    ∑ V' ∈ S, ((condTypeClass V' y).card : ℝ) ≤ ∑ _V' ∈ S, M := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) * M :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_pos_of_pos zero_lt_two _).le

/-- Each individual conditional type class `condTypeClass V' y` with `V' ∈ nCondTypes y`,
`CondSuppLe V' W (empiricalType y)`, and `condGuessTypeLt W (empiricalType y) V' V` has
cardinality at most `condGuessworkTypeLower W V y`. -/
theorem card_condTypeClass_le_condGuessworkTypeLower {W V V' : β → PMF α} {y : Fin n → β}
    (hV' : V' ∈ nCondTypes (α := α) y) (hsupp : CondSuppLe V' W (empiricalType y))
    (hlt : condGuessTypeLt W (empiricalType y) V' V) :
    (condTypeClass V' y).card ≤ condGuessworkTypeLower W V y := by
  classical
  rw [condGuessworkTypeLower_def]
  have hmem : V' ∈ (nCondTypes (α := α) y).filter
      (fun V' ↦ CondSuppLe V' W (empiricalType y) ∧ condGuessTypeLt W (empiricalType y) V' V) :=
    Finset.mem_filter.mpr ⟨hV', hsupp, hlt⟩
  exact Finset.single_le_sum (f := fun V' ↦ (condTypeClass V' y).card)
    (fun _ _ ↦ Nat.zero_le _) hmem

end ConditionalSandwich

end ConditionalGuesswork

/-! ### 3. Finite-n Tail Probabilities and Decompositions -/

section TailProbabilities

variable {α β : Type*} [Fintype α]

/-- Finite-$n$ unconditional upper-tail probability $\Pr\{G(\boldsymbol{X}) > 2^{n h}\}$. -/
def uncondGuessworkTailGt {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)),
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal

/-- Definitional unfolding of `uncondGuessworkTailGt`. -/
lemma uncondGuessworkTailGt_def {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    uncondGuessworkTailGt P G h = by
      classical
      exact ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)),
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by rfl

/-- Finite-$n$ unconditional lower-tail probability $\Pr\{G(\boldsymbol{X}) < 2^{n h}\}$. -/
def uncondGuessworkTailLt {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
    (PMF.pi (fun _ : Fin n ↦ P) x).toReal

/-- Definitional unfolding of `uncondGuessworkTailLt`. -/
lemma uncondGuessworkTailLt_def {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    uncondGuessworkTailLt P G h = by
      classical
      exact ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by rfl

/-- Finite-$n$ single-observation conditional upper-tail probability
$\Pr\{G(\boldsymbol{X}) > 2^{n h} \mid \boldsymbol{Y} = \boldsymbol{y}\}$. -/
def singleCondGuessworkTailGt {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)),
    (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal

/-- Definitional unfolding of `singleCondGuessworkTailGt`. -/
lemma singleCondGuessworkTailGt_def {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    singleCondGuessworkTailGt W y G h = by
      classical
      exact ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)),
        (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by rfl

/-- Finite-$n$ single-observation conditional lower-tail probability
$\Pr\{G(\boldsymbol{X}) < 2^{n h} \mid \boldsymbol{Y} = \boldsymbol{y}\}$. -/
def singleCondGuessworkTailLt {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
    (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal

/-- Definitional unfolding of `singleCondGuessworkTailLt`. -/
lemma singleCondGuessworkTailLt_def {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    singleCondGuessworkTailLt W y G h = by
      classical
      exact ∑ x ∈ Finset.univ.filter
          (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
        (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by rfl

/-- Finite-$n$ averaged conditional upper-tail probability
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) > 2^{n h}\}$. -/
def condGuessworkTailGt {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter
      (fun z : Fin n → α × β ↦
        (2 : ℝ) ^ ((n : ℝ) * h) < (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ)),
    (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal

/-- Definitional unfolding of `condGuessworkTailGt`. -/
lemma condGuessworkTailGt_def {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailGt P_XY G h = by
      classical
      exact ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → α × β ↦
            (2 : ℝ) ^ ((n : ℝ) * h) < (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ)),
        (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal := by rfl

/-- Finite-$n$ averaged conditional lower-tail probability
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < 2^{n h}\}$. -/
def condGuessworkTailLt {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter
      (fun z : Fin n → α × β ↦
        (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
    (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal

/-- Definitional unfolding of `condGuessworkTailLt`. -/
lemma condGuessworkTailLt_def {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailLt P_XY G h = by
      classical
      exact ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → α × β ↦
            (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)),
        (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal := by rfl

private lemma filter_pi_toReal_nonneg {ι : Type*} (Q : PMF ι)
    (s : Finset ι) : 0 ≤ ∑ x ∈ s, (Q x).toReal :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma filter_pi_toReal_le_one {ι : Type*} [Finite ι] (Q : PMF ι)
    (s : Finset ι) : ∑ x ∈ s, (Q x).toReal ≤ 1 := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
    Q.sum_toReal_eq_one

/-- Nonnegativity of `uncondGuessworkTailGt`. -/
theorem uncondGuessworkTailGt_nonneg {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    0 ≤ uncondGuessworkTailGt P G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `uncondGuessworkTailGt P G h ≤ 1`. -/
theorem uncondGuessworkTailGt_le_one {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    uncondGuessworkTailGt P G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

/-- Nonnegativity of `uncondGuessworkTailLt`. -/
theorem uncondGuessworkTailLt_nonneg {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    0 ≤ uncondGuessworkTailLt P G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `uncondGuessworkTailLt P G h ≤ 1`. -/
theorem uncondGuessworkTailLt_le_one {n : ℕ} (P : PMF α) (G : (Fin n → α) → ℕ) (h : ℝ) :
    uncondGuessworkTailLt P G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

/-- Nonnegativity of `singleCondGuessworkTailGt`. -/
theorem singleCondGuessworkTailGt_nonneg {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    0 ≤ singleCondGuessworkTailGt W y G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `singleCondGuessworkTailGt W y G h ≤ 1`. -/
theorem singleCondGuessworkTailGt_le_one {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    singleCondGuessworkTailGt W y G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

/-- Nonnegativity of `singleCondGuessworkTailLt`. -/
theorem singleCondGuessworkTailLt_nonneg {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    0 ≤ singleCondGuessworkTailLt W y G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `singleCondGuessworkTailLt W y G h ≤ 1`. -/
theorem singleCondGuessworkTailLt_le_one {n : ℕ} (W : β → PMF α) (y : Fin n → β)
    (G : (Fin n → α) → ℕ) (h : ℝ) :
    singleCondGuessworkTailLt W y G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

/-- Nonnegativity of `condGuessworkTailGt`. -/
theorem condGuessworkTailGt_nonneg {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    0 ≤ condGuessworkTailGt P_XY G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `condGuessworkTailGt P_XY G h ≤ 1`. -/
theorem condGuessworkTailGt_le_one {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailGt P_XY G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

/-- Nonnegativity of `condGuessworkTailLt`. -/
theorem condGuessworkTailLt_nonneg {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    0 ≤ condGuessworkTailLt P_XY G h :=
  filter_pi_toReal_nonneg _ _

/-- Upper bound `condGuessworkTailLt P_XY G h ≤ 1`. -/
theorem condGuessworkTailLt_le_one {n : ℕ} [Fintype β] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailLt P_XY G h ≤ 1 :=
  filter_pi_toReal_le_one _ _

private lemma toReal_pi_prod_eq_mul {n : ℕ} [Nonempty α] (P_XY : PMF (α × β))
    (x : Fin n → α) (y : Fin n → β) :
    (PMF.pi (fun _ : Fin n ↦ P_XY) (fun i ↦ (x i, y i))).toReal =
      (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal *
        (PMF.pi (fun i : Fin n ↦ condXGivenYPMF P_XY (y i)) x).toReal := by
  have hfac : ∀ i : Fin n,
      P_XY (x i, y i) = (P_XY.map Prod.snd) (y i) * condXGivenYPMF P_XY (y i) (x i) := fun i ↦ by
    conv_lhs => rw [← jointOfCondPMF_snd_condXGivenYPMF P_XY, jointOfCondPMF_apply]
  simp only [PMF.pi_apply, hfac, Finset.prod_mul_distrib, ENNReal.toReal_mul]

private lemma condGuessworkTail_eq_sum_aux {n : ℕ} [Fintype β] [Nonempty α]
    (P_XY : PMF (α × β)) (pred : (Fin n → α) → (Fin n → β) → Prop) :
    (by
      classical
      exact ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → α × β ↦ pred (fun i ↦ (z i).1) (fun i ↦ (z i).2)),
        (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal) =
      ∑ y : Fin n → β,
        (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal *
          (by
            classical
            exact ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ pred x y),
              (PMF.pi (fun i : Fin n ↦ condXGivenYPMF P_XY (y i)) x).toReal) := by
  classical
  let e : (Fin n → α × β) ≃ (Fin n → α) × (Fin n → β) :=
    Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ α) (fun _ ↦ β)
  have hsum_e :
      ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → α × β ↦ pred (fun i ↦ (z i).1) (fun i ↦ (z i).2)),
          (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal =
        ∑ p ∈ Finset.univ.filter (fun p : (Fin n → α) × (Fin n → β) ↦ pred p.1 p.2),
          (PMF.pi (fun _ : Fin n ↦ P_XY) (e.symm p)).toReal := by
    refine Finset.sum_bij (fun z _ ↦ e z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      (fun z₁ _ z₂ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
      (fun z _ ↦ by rw [e.symm_apply_apply])
  rw [hsum_e, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : e.symm (x, y) = fun i ↦ (x i, y i) := rfl
  rw [he, toReal_pi_prod_eq_mul]
  split_ifs <;> ring

/-- **Averaging identity for `condGuessworkTailGt`** (Remark 3, line 738):
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) > 2^{n h}\} =
\sum_{\boldsymbol{y}} P_Y^n(\boldsymbol{y})
\Pr\{G(\boldsymbol{X} \mid \boldsymbol{y}) > 2^{n h} \mid \boldsymbol{Y} = \boldsymbol{y}\}$. -/
theorem condGuessworkTailGt_eq_sum {n : ℕ} [Fintype β] [Nonempty α] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailGt P_XY G h =
      ∑ y : Fin n → β,
        (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal *
          singleCondGuessworkTailGt (condXGivenYPMF P_XY) y (fun x ↦ G x y) h := by
  classical
  rw [condGuessworkTailGt_def]
  simp_rw [singleCondGuessworkTailGt_def]
  exact condGuessworkTail_eq_sum_aux P_XY
    (fun x y ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x y : ℝ))

/-- **Averaging identity for `condGuessworkTailLt`** (Remark 3, line 738):
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < 2^{n h}\} =
\sum_{\boldsymbol{y}} P_Y^n(\boldsymbol{y})
\Pr\{G(\boldsymbol{X} \mid \boldsymbol{y}) < 2^{n h} \mid \boldsymbol{Y} = \boldsymbol{y}\}$. -/
theorem condGuessworkTailLt_eq_sum {n : ℕ} [Fintype β] [Nonempty α] (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (h : ℝ) :
    condGuessworkTailLt P_XY G h =
      ∑ y : Fin n → β,
        (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal *
          singleCondGuessworkTailLt (condXGivenYPMF P_XY) y (fun x ↦ G x y) h := by
  classical
  rw [condGuessworkTailLt_def]
  simp_rw [singleCondGuessworkTailLt_def]
  exact condGuessworkTail_eq_sum_aux P_XY
    (fun x y ↦ (G x y : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h))

section TailTypeBounds

variable {n : ℕ} [NeZero n] [DecidableEq α]

/-- Single-type lower bound on `uncondGuessworkTailGt`: if `(2 : ℝ) ^ (n * h) < G x` on
`typeClass Q`, then $P^n(T_n(Q)) \le \Pr\{G(\boldsymbol{X}) > 2^{n h}\}$. -/
theorem sum_toReal_pi_typeClass_le_uncondGuessworkTailGt {P Q : PMF α}
    {G : (Fin n → α) → ℕ} {h : ℝ}
    (hgt : ∀ x ∈ typeClass (n := n) Q, (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)) :
    ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      uncondGuessworkTailGt P G h := by
  classical
  rw [uncondGuessworkTailGt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt x hx⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Single-type lower bound on `uncondGuessworkTailLt`: if `G x < (2 : ℝ) ^ (n * h)` on
`typeClass Q`, then $P^n(T_n(Q)) \le \Pr\{G(\boldsymbol{X}) < 2^{n h}\}$. -/
theorem sum_toReal_pi_typeClass_le_uncondGuessworkTailLt {P Q : PMF α}
    {G : (Fin n → α) → ℕ} {h : ℝ}
    (hlt : ∀ x ∈ typeClass (n := n) Q, (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)) :
    ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      uncondGuessworkTailLt P G h := by
  classical
  rw [uncondGuessworkTailLt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt x hx⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Type-sum upper bound on `uncondGuessworkTailGt`: if every `x` with `SuppLe (empiricalType x) P`
and `(2 : ℝ) ^ (n * h) < G x` satisfies `c ≤ pmfKLDiv2 (empiricalType x) P`, then
$\Pr\{G(\boldsymbol{X}) > 2^{n h}\} \le (n + 1)^{|\alpha|} 2^{-n c}$. -/
theorem uncondGuessworkTailGt_le_mul_rpow {P : PMF α} {G : (Fin n → α) → ℕ} {h c : ℝ}
    (hc : ∀ x : Fin n → α, SuppLe (empiricalType x) P →
      (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ) → c ≤ pmfKLDiv2 (empiricalType x) P) :
    uncondGuessworkTailGt P G h ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [uncondGuessworkTailGt_def]
  let A := Finset.univ.filter (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ))
  let A' := A.filter (fun x : Fin n → α ↦ SuppLe (empiricalType x) P)
  let T := (nTypes n α).filter (fun Q : PMF α ↦ SuppLe Q P ∧ c ≤ pmfKLDiv2 Q P)
  have hAA' : ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      ∑ x ∈ A', (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ A) ?_ fun _ _ ↦ rfl).symm
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hnot : ¬ SuppLe (empiricalType x) P := fun hsupp ↦
      hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hsupp⟩)
    rw [pi_const_eq_zero_of_not_suppLe hnot, ENNReal.toReal_zero]
  have hA_le : ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
    rw [hAA', ← Finset.sum_fiberwise_of_maps_to (s := A') (t := T) (g := empiricalType)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨empiricalType_mem_nTypes x, (Finset.mem_filter.mp hx).2,
          hc x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)]
    refine Finset.sum_le_sum fun Q _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun x' hx' ↦ mem_typeClass_iff.mpr (Finset.mem_filter.mp hx').2)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hT_le : ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
    calc
      ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal
        ≤ ∑ _Q ∈ T, (2 : ℝ) ^ (-(n : ℝ) * c) := Finset.sum_le_sum fun Q hQ ↦ by
          have hQ_mem := (Finset.mem_filter.mp hQ).2
          exact (sum_toReal_pi_typeClass_le_rpow_pmfKLDiv2 hQ_mem.1).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonpos_left hQ_mem.2 (neg_nonpos.mpr (Nat.cast_nonneg n))))
      _ = (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hT_card : (T.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nTypes_le n α)
  exact hA_le.trans (hT_le.trans (mul_le_mul_of_nonneg_right hT_card
    (Real.rpow_pos_of_pos zero_lt_two _).le))

/-- Type-sum upper bound on `uncondGuessworkTailLt`: if every `x` with `SuppLe (empiricalType x) P`
and `G x < (2 : ℝ) ^ (n * h)` satisfies `c ≤ pmfKLDiv2 (empiricalType x) P`, then
$\Pr\{G(\boldsymbol{X}) < 2^{n h}\} \le (n + 1)^{|\alpha|} 2^{-n c}$. -/
theorem uncondGuessworkTailLt_le_mul_rpow {P : PMF α} {G : (Fin n → α) → ℕ} {h c : ℝ}
    (hc : ∀ x : Fin n → α, SuppLe (empiricalType x) P →
      (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h) → c ≤ pmfKLDiv2 (empiricalType x) P) :
    uncondGuessworkTailLt P G h ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [uncondGuessworkTailLt_def]
  let A := Finset.univ.filter (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h))
  let A' := A.filter (fun x : Fin n → α ↦ SuppLe (empiricalType x) P)
  let T := (nTypes n α).filter (fun Q : PMF α ↦ SuppLe Q P ∧ c ≤ pmfKLDiv2 Q P)
  have hAA' : ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ P) x).toReal =
      ∑ x ∈ A', (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ A) ?_ fun _ _ ↦ rfl).symm
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hnot : ¬ SuppLe (empiricalType x) P := fun hsupp ↦
      hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hsupp⟩)
    rw [pi_const_eq_zero_of_not_suppLe hnot, ENNReal.toReal_zero]
  have hA_le : ∑ x ∈ A, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
    rw [hAA', ← Finset.sum_fiberwise_of_maps_to (s := A') (t := T) (g := empiricalType)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨empiricalType_mem_nTypes x, (Finset.mem_filter.mp hx).2,
          hc x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)]
    refine Finset.sum_le_sum fun Q _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun x' hx' ↦ mem_typeClass_iff.mpr (Finset.mem_filter.mp hx').2)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hT_le : ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
      (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
    calc
      ∑ Q ∈ T, ∑ x ∈ typeClass (n := n) Q, (PMF.pi (fun _ : Fin n ↦ P) x).toReal
        ≤ ∑ _Q ∈ T, (2 : ℝ) ^ (-(n : ℝ) * c) := Finset.sum_le_sum fun Q hQ ↦ by
          have hQ_mem := (Finset.mem_filter.mp hQ).2
          exact (sum_toReal_pi_typeClass_le_rpow_pmfKLDiv2 hQ_mem.1).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonpos_left hQ_mem.2 (neg_nonpos.mpr (Nat.cast_nonneg n))))
      _ = (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hT_card : (T.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nTypes_le n α)
  exact hA_le.trans (hT_le.trans (mul_le_mul_of_nonneg_right hT_card
    (Real.rpow_pos_of_pos zero_lt_two _).le))

section ConditionalTailTypeBounds

variable [Fintype β] [DecidableEq β]

/-- Conditional single-type lower bound on `singleCondGuessworkTailGt`. -/
theorem sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailGt {W : β → PMF α}
    {V : β → PMF α} {y : Fin n → β} {G : (Fin n → α) → ℕ} {h : ℝ}
    (hgt : ∀ x ∈ condTypeClass V y, (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)) :
    ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      singleCondGuessworkTailGt W y G h := by
  classical
  rw [singleCondGuessworkTailGt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt x hx⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Conditional single-type lower bound on `singleCondGuessworkTailLt`. -/
theorem sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailLt {W : β → PMF α}
    {V : β → PMF α} {y : Fin n → β} {G : (Fin n → α) → ℕ} {h : ℝ}
    (hlt : ∀ x ∈ condTypeClass V y, (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)) :
    ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      singleCondGuessworkTailLt W y G h := by
  classical
  rw [singleCondGuessworkTailLt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt x hx⟩)
    (fun _ _ _ ↦ ENNReal.toReal_nonneg)

section WithNonempty

variable [Nonempty α]

/-- Joint type-pair lower bound on `condGuessworkTailGt`: for any `Q_y : PMF β`, `V : β → PMF α`,
and `m : ℝ` such that `∀ y ∈ typeClass Q_y, m ≤ ∑ x ∈ condTypeClass V y, W^n(x | y)` and
`∀ y ∈ typeClass Q_y, ∀ x ∈ condTypeClass V y, 2^(n * h) < G x y`, we have
`P_Y^n(T_n(Q_y)) * m ≤ condGuessworkTailGt P_XY G h`. -/
theorem sum_typeClass_mul_le_condGuessworkTailGt (P_XY : PMF (α × β))
    {Q_y : PMF β} {V : β → PMF α} {G : (Fin n → α) → (Fin n → β) → ℕ} {h m : ℝ}
    (hm : ∀ y ∈ typeClass (n := n) Q_y,
      m ≤ ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ condXGivenYPMF P_XY (y i)) x).toReal)
    (hgt : ∀ y ∈ typeClass (n := n) Q_y, ∀ x ∈ condTypeClass V y,
      (2 : ℝ) ^ ((n : ℝ) * h) < (G x y : ℝ)) :
    (∑ y ∈ typeClass (n := n) Q_y, (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal) * m ≤
      condGuessworkTailGt P_XY G h := by
  rw [condGuessworkTailGt_eq_sum, Finset.sum_mul]
  refine (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
    ((hm y hy).trans (sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailGt (hgt y hy)))
    ENNReal.toReal_nonneg).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun y ↦
    mul_nonneg ENNReal.toReal_nonneg (singleCondGuessworkTailGt_nonneg _ _ _ _)

/-- Joint single-type lower bound on `condGuessworkTailGt`: if `(2 : ℝ) ^ (n * h) < G x y` for
all `y ∈ typeClass Q_y` and `x ∈ condTypeClass V y`, then
$P_Y^n(T_n(Q_y)) \cdot \min_{y \in T_n(Q_y)} W^n(T_n(V)(y) \mid y) \le
\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) > 2^{n h}\}$. -/
theorem mul_sum_toReal_pi_condTypeClass_le_condGuessworkTailGt (P_XY : PMF (α × β))
    {Q_y : PMF β} (hQy : (typeClass (n := n) Q_y).Nonempty) {V : β → PMF α}
    {G : (Fin n → α) → (Fin n → β) → ℕ} {h : ℝ}
    (hgt : ∀ y ∈ typeClass (n := n) Q_y, ∀ x ∈ condTypeClass V y,
      (2 : ℝ) ^ ((n : ℝ) * h) < (G x y : ℝ)) :
    (∑ y ∈ typeClass (n := n) Q_y, (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal) *
        ((typeClass (n := n) Q_y).inf' hQy fun y ↦
          ∑ x ∈ condTypeClass V y,
            (PMF.pi (fun i : Fin n ↦ condXGivenYPMF P_XY (y i)) x).toReal) ≤
      condGuessworkTailGt P_XY G h :=
  sum_typeClass_mul_le_condGuessworkTailGt P_XY (fun _ hy ↦ Finset.inf'_le _ hy) hgt

/-- Joint type-pair lower bound on `condGuessworkTailLt`: for any `Q_y : PMF β`, `V : β → PMF α`,
and `m : ℝ` such that `∀ y ∈ typeClass Q_y, m ≤ ∑ x ∈ condTypeClass V y, W^n(x | y)` and
`∀ y ∈ typeClass Q_y, ∀ x ∈ condTypeClass V y, G x y < 2^(n * h)`, we have
`P_Y^n(T_n(Q_y)) * m ≤ condGuessworkTailLt P_XY G h`. -/
theorem sum_typeClass_mul_le_condGuessworkTailLt (P_XY : PMF (α × β))
    {Q_y : PMF β} {V : β → PMF α} {G : (Fin n → α) → (Fin n → β) → ℕ} {h m : ℝ}
    (hm : ∀ y ∈ typeClass (n := n) Q_y,
      m ≤ ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ condXGivenYPMF P_XY (y i)) x).toReal)
    (hlt : ∀ y ∈ typeClass (n := n) Q_y, ∀ x ∈ condTypeClass V y,
      (G x y : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h)) :
    (∑ y ∈ typeClass (n := n) Q_y, (PMF.pi (fun _ : Fin n ↦ P_XY.map Prod.snd) y).toReal) * m ≤
      condGuessworkTailLt P_XY G h := by
  rw [condGuessworkTailLt_eq_sum, Finset.sum_mul]
  refine (Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
    ((hm y hy).trans (sum_toReal_pi_condTypeClass_le_singleCondGuessworkTailLt (hlt y hy)))
    ENNReal.toReal_nonneg).trans ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun y ↦
    mul_nonneg ENNReal.toReal_nonneg (singleCondGuessworkTailLt_nonneg _ _ _ _)

/-- Conditional type-sum upper bound on `singleCondGuessworkTailGt`. -/
theorem singleCondGuessworkTailGt_le_mul_rpow {W : β → PMF α} {y : Fin n → β}
    {G : (Fin n → α) → ℕ} {h c : ℝ}
    (hc : ∀ x : Fin n → α, CondSuppLe (condEmpiricalType x y) W (empiricalType y) →
      (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ) →
      c ≤ condKLDiv2 (condEmpiricalType x y) W (empiricalType y)) :
    singleCondGuessworkTailGt W y G h ≤
      ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [singleCondGuessworkTailGt_def]
  let A := Finset.univ.filter (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ))
  let A' := A.filter (fun x : Fin n → α ↦ CondSuppLe (condEmpiricalType x y) W (empiricalType y))
  let T := (nCondTypes (α := α) y).filter
    (fun V : β → PMF α ↦ CondSuppLe V W (empiricalType y) ∧ c ≤ condKLDiv2 V W (empiricalType y))
  have hAA' : ∑ x ∈ A, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal =
      ∑ x ∈ A', (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ A) ?_ fun _ _ ↦ rfl).symm
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hnot : ¬ CondSuppLe (condEmpiricalType x y) W (empiricalType y) := fun hsupp ↦
      hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hsupp⟩)
    rw [pi_cond_eq_zero_of_not_condSuppLe hnot, ENNReal.toReal_zero]
  have hA_le : ∑ x ∈ A, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by
    rw [hAA', ← Finset.sum_fiberwise_of_maps_to (s := A') (t := T)
      (g := fun x ↦ condEmpiricalType x y)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨condEmpiricalType_mem_nCondTypes x y, (Finset.mem_filter.mp hx).2,
          hc x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)]
    refine Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun x' hx' ↦ (mem_condTypeClass_iff_condEmpiricalType_eq
        (Finset.mem_filter.mp hV).1).mpr (Finset.mem_filter.mp hx').2)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hT_le : ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
    calc
      ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal
        ≤ ∑ _V ∈ T, (2 : ℝ) ^ (-(n : ℝ) * c) := Finset.sum_le_sum fun V hV ↦ by
          have hV_mem := (Finset.mem_filter.mp hV).2
          exact (sum_toReal_pi_condTypeClass_le_rpow_condKLDiv2 hV_mem.1).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonpos_left hV_mem.2 (neg_nonpos.mpr (Nat.cast_nonneg n))))
      _ = (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hT_card : (T.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nCondTypes_le y)
  exact hA_le.trans (hT_le.trans (mul_le_mul_of_nonneg_right hT_card
    (Real.rpow_pos_of_pos zero_lt_two _).le))

/-- Conditional type-sum upper bound on `singleCondGuessworkTailLt`. -/
theorem singleCondGuessworkTailLt_le_mul_rpow {W : β → PMF α} {y : Fin n → β}
    {G : (Fin n → α) → ℕ} {h c : ℝ}
    (hc : ∀ x : Fin n → α, CondSuppLe (condEmpiricalType x y) W (empiricalType y) →
      (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h) →
      c ≤ condKLDiv2 (condEmpiricalType x y) W (empiricalType y)) :
    singleCondGuessworkTailLt W y G h ≤
      ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [singleCondGuessworkTailLt_def]
  let A := Finset.univ.filter (fun x : Fin n → α ↦ (G x : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h))
  let A' := A.filter (fun x : Fin n → α ↦ CondSuppLe (condEmpiricalType x y) W (empiricalType y))
  let T := (nCondTypes (α := α) y).filter
    (fun V : β → PMF α ↦ CondSuppLe V W (empiricalType y) ∧ c ≤ condKLDiv2 V W (empiricalType y))
  have hAA' : ∑ x ∈ A, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal =
      ∑ x ∈ A', (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by
    refine (Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ A) ?_ fun _ _ ↦ rfl).symm
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    have hnot : ¬ CondSuppLe (condEmpiricalType x y) W (empiricalType y) := fun hsupp ↦
      hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, hsupp⟩)
    rw [pi_cond_eq_zero_of_not_condSuppLe hnot, ENNReal.toReal_zero]
  have hA_le : ∑ x ∈ A, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal := by
    rw [hAA', ← Finset.sum_fiberwise_of_maps_to (s := A') (t := T)
      (g := fun x ↦ condEmpiricalType x y)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨condEmpiricalType_mem_nCondTypes x y, (Finset.mem_filter.mp hx).2,
          hc x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩)]
    refine Finset.sum_le_sum fun V hV ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (fun x' hx' ↦ (mem_condTypeClass_iff_condEmpiricalType_eq
        (Finset.mem_filter.mp hV).1).mpr (Finset.mem_filter.mp hx').2)
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)
  have hT_le : ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal ≤
      (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
    calc
      ∑ V ∈ T, ∑ x ∈ condTypeClass V y, (PMF.pi (fun i : Fin n ↦ W (y i)) x).toReal
        ≤ ∑ _V ∈ T, (2 : ℝ) ^ (-(n : ℝ) * c) := Finset.sum_le_sum fun V hV ↦ by
          have hV_mem := (Finset.mem_filter.mp hV).2
          exact (sum_toReal_pi_condTypeClass_le_rpow_condKLDiv2 hV_mem.1).trans
            (Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonpos_left hV_mem.2 (neg_nonpos.mpr (Nat.cast_nonneg n))))
      _ = (T.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * c) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hT_card : (T.card : ℝ) ≤ (n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_nCondTypes_le y)
  exact hA_le.trans (hT_le.trans (mul_le_mul_of_nonneg_right hT_card
    (Real.rpow_pos_of_pos zero_lt_two _).le))

end WithNonempty

/-- Joint type-sum upper bound on `condGuessworkTailGt`: if every pair `(x, y)` with
`SuppLe (empiricalJointType x y) P_XY` and `(2 : ℝ) ^ (n * h) < G x y` satisfies
`c ≤ pmfKLDiv2 (empiricalJointType x y) P_XY`, then
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) > 2^{n h}\} \le
(n + 1)^{|\alpha| |\beta|} 2^{-n c}$. -/
theorem condGuessworkTailGt_le_mul_rpow {P_XY : PMF (α × β)}
    {G : (Fin n → α) → (Fin n → β) → ℕ} {h c : ℝ}
    (hc : ∀ (x : Fin n → α) (y : Fin n → β), SuppLe (empiricalJointType x y) P_XY →
      (2 : ℝ) ^ ((n : ℝ) * h) < (G x y : ℝ) → c ≤ pmfKLDiv2 (empiricalJointType x y) P_XY) :
    condGuessworkTailGt P_XY G h ≤
      ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [condGuessworkTailGt_def, ← uncondGuessworkTailGt_def, ← Fintype.card_prod]
  refine uncondGuessworkTailGt_le_mul_rpow (P := P_XY)
    (G := fun z : Fin n → α × β ↦ G (fun i ↦ (z i).1) (fun i ↦ (z i).2)) (h := h)
    fun z hsupp hgt ↦ ?_
  rw [← empiricalJointType_def] at hsupp ⊢
  exact hc (fun i ↦ (z i).1) (fun i ↦ (z i).2) hsupp hgt

/-- Joint type-sum upper bound on `condGuessworkTailLt`: if every pair `(x, y)` with
`SuppLe (empiricalJointType x y) P_XY` and `G x y < (2 : ℝ) ^ (n * h)` satisfies
`c ≤ pmfKLDiv2 (empiricalJointType x y) P_XY`, then
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < 2^{n h}\} \le
(n + 1)^{|\alpha| |\beta|} 2^{-n c}$. -/
theorem condGuessworkTailLt_le_mul_rpow {P_XY : PMF (α × β)}
    {G : (Fin n → α) → (Fin n → β) → ℕ} {h c : ℝ}
    (hc : ∀ (x : Fin n → α) (y : Fin n → β), SuppLe (empiricalJointType x y) P_XY →
      (G x y : ℝ) < (2 : ℝ) ^ ((n : ℝ) * h) → c ≤ pmfKLDiv2 (empiricalJointType x y) P_XY) :
    condGuessworkTailLt P_XY G h ≤
      ((n + 1 : ℝ) ^ (Fintype.card α * Fintype.card β)) * (2 : ℝ) ^ (-(n : ℝ) * c) := by
  classical
  rw [condGuessworkTailLt_def, ← uncondGuessworkTailLt_def, ← Fintype.card_prod]
  refine uncondGuessworkTailLt_le_mul_rpow (P := P_XY)
    (G := fun z : Fin n → α × β ↦ G (fun i ↦ (z i).1) (fun i ↦ (z i).2)) (h := h)
    fun z hsupp hlt ↦ ?_
  rw [← empiricalJointType_def] at hsupp ⊢
  exact hc (fun i ↦ (z i).1) (fun i ↦ (z i).2) hsupp hlt

end ConditionalTailTypeBounds

end TailTypeBounds

end TailProbabilities

/-! ### 4. Remark 1 Finite-n Arikan Moment Bound and Markov Tail Bound -/

section ArikanAndMarkov

variable {n : ℕ} {α : Type*} [Fintype α]

private lemma mul_rpow_toReal_pi_le_sum_of_isOptimalGuesswork {P : PMF α}
    {G : (Fin n → α) → ℕ} (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G)
    {s : ℝ} (hs : 0 ≤ s) (x : Fin n → α) :
    (G x : ℝ) * (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ s ≤
      ∑ x' : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x').toReal ^ s := by
  have hcard : (G x : ℝ) =
      ((Finset.univ.filter (fun x' : Fin n → α ↦ G x' ≤ G x)).card : ℝ) :=
    congrArg Nat.cast (card_filter_le_eq_of_injective_of_bounds hG.2.1 hG.1 x).symm
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun x' hx' ↦ Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hs).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg s)
  by_contra! hlt
  have hlt_enn : PMF.pi (fun _ : Fin n ↦ P) x' < PMF.pi (fun _ : Fin n ↦ P) x :=
    (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ x') (PMF.apply_ne_top _ x)).mp hlt
  exact not_lt_of_ge (Finset.mem_filter.mp hx').2 (hG.2.2 x x' hlt_enn)

/-- **Arikan's pointwise guesswork bound**: for any optimal guesswork ranking `G`, parameter
$\rho > 0$, and sequence `x : Fin n → α` with $P^n(x) \ne 0$,
$G(x) \le P^n(x)^{-1/(1+\rho)} \sum_{x' \in \alpha^n} P^n(x')^{1/(1+\rho)}$. -/
theorem le_rpow_neg_mul_sum_of_isOptimalGuesswork {P : PMF α} {G : (Fin n → α) → ℕ}
    (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin n → α} (hx : (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≠ 0) :
    (G x : ℝ) ≤
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ (-(1 / (1 + ρ))) *
        ∑ x' : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x').toReal ^ (1 / (1 + ρ)) := by
  have hs : 0 ≤ 1 / (1 + ρ) := by positivity
  have hx_pos : 0 < (PMF.pi (fun _ : Fin n ↦ P) x).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
  have hmul := mul_le_mul_of_nonneg_left
    (mul_rpow_toReal_pi_le_sum_of_isOptimalGuesswork hG hs x)
    (Real.rpow_pos_of_pos hx_pos (-(1 / (1 + ρ)))).le
  rwa [mul_left_comm, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (t : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ t, 0 ≤ f i) (s : ℝ) : (∏ i ∈ t, f i) ^ s = ∏ i ∈ t, f i ^ s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_toReal_pi_rpow (P : PMF α) (s : ℝ) :
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ s =
      (∑ a : α, (P a).toReal ^ s) ^ n := by
  have hprod : ∀ x : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ s =
        ∏ i : Fin n, (P (x i)).toReal ^ s := fun x ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod,
      finset_prod_rpow_of_nonneg _ (fun i _ ↦ ENNReal.toReal_nonneg)]
  simp_rw [hprod]
  exact (Fintype.sum_pow (fun a : α ↦ (P a).toReal ^ s) n).symm

/-- **Arikan's guesswork moment bound** (Remark 1, line 585): for any optimal guesswork ranking `G`
and $\rho > 0$,
$\mathbb{E}[G(X)^\rho] = \sum_{x \in \alpha^n} P^n(x) G(x)^\rho \le
\left(\sum_{a \in \alpha} P(a)^{1/(1+\rho)}\right)^{n(1+\rho)}$. -/
theorem arikan_guesswork_moment_le {P : PMF α} {G : (Fin n → α) → ℕ}
    (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (G x : ℝ) ^ ρ ≤
      (∑ a : α, (P a).toReal ^ (1 / (1 + ρ))) ^ ((n : ℝ) * (1 + ρ)) := by
  let s : ℝ := 1 / (1 + ρ)
  have hs : 0 ≤ s := by positivity
  let S : ℝ := ∑ x' : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x').toReal ^ s
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg s
  have hterm : ∀ x : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (G x : ℝ) ^ ρ ≤
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ s * S ^ ρ := fun x ↦ by
    by_cases hx : (PMF.pi (fun _ : Fin n ↦ P) x).toReal = 0
    · rw [hx, zero_mul]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) s) (Real.rpow_nonneg hS_nn ρ)
    · have hx_pos : 0 < (PMF.pi (fun _ : Fin n ↦ P) x).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      have hpow := Real.rpow_le_rpow
        (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx_pos.le s))
        (mul_rpow_toReal_pi_le_sum_of_isOptimalGuesswork hG hs x) hρ.le
      rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hx_pos.le s),
        ← Real.rpow_mul hx_pos.le] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx_pos.le s)
      have hexp : s + s * ρ = 1 := by dsimp [s]; field_simp
      rwa [mul_left_comm, ← Real.rpow_add hx_pos, hexp, Real.rpow_one,
        mul_comm ((G x : ℝ) ^ ρ)] at hmul
  have hA_nn : 0 ≤ ∑ a : α, (P a).toReal ^ s :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg s
  calc
    ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (G x : ℝ) ^ ρ
      ≤ ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal ^ s * S ^ ρ :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = S ^ (1 + ρ) := by
        rw [← Finset.sum_mul, add_comm 1 ρ, Real.rpow_add_one' hS_nn (by linarith), mul_comm]
    _ = (∑ a : α, (P a).toReal ^ s) ^ ((n : ℝ) * (1 + ρ)) := by
        rw [show S = (∑ a : α, (P a).toReal ^ s) ^ n from sum_toReal_pi_rpow P s,
          ← Real.rpow_natCast, ← Real.rpow_mul hA_nn]

/-- **Markov's inequality tail bound for guesswork** (Remark 1, line 589): for any ranking
`G : (Fin n → α) → ℕ`, parameter $\rho > 0$, and threshold $h \in \mathbb{R}$,
$\Pr\{G(X) > 2^{n h}\} \le 2^{-n h \rho} \mathbb{E}[G(X)^\rho]$. -/
theorem guesswork_tail_le_markov (P : PMF α) (G : (Fin n → α) → ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ℝ) :
    uncondGuessworkTailGt P G h ≤
      (2 : ℝ) ^ (-(n : ℝ) * h * ρ) *
        ∑ x : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) x).toReal * (G x : ℝ) ^ ρ := by
  classical
  rw [uncondGuessworkTailGt_def]
  have hterm : ∀ x ∈ Finset.univ.filter
      (fun x : Fin n → α ↦ (2 : ℝ) ^ ((n : ℝ) * h) < (G x : ℝ)),
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * h * ρ) *
          ((PMF.pi (fun _ : Fin n ↦ P) x).toReal * (G x : ℝ) ^ ρ) := fun x hx ↦ by
    have hpow : (2 : ℝ) ^ ((n : ℝ) * h * ρ) ≤ (G x : ℝ) ^ ρ := by
      rw [Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos zero_lt_two _).le
        (Finset.mem_filter.mp hx).2.le hρ.le
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * h * ρ) * (G x : ℝ) ^ ρ := by
      have hid : (1 : ℝ) = (2 : ℝ) ^ (-(n : ℝ) * h * ρ) * (2 : ℝ) ^ ((n : ℝ) * h * ρ) := by
        rw [← Real.rpow_add zero_lt_two]; ring_nf; simp
      exact hid.trans_le (mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos zero_lt_two _).le)
    have hpx_nn : 0 ≤ (PMF.pi (fun _ : Fin n ↦ P) x).toReal := ENNReal.toReal_nonneg
    linarith [mul_le_mul_of_nonneg_left h1 hpx_nn]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_univ_sum_of_nonneg fun x ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) ρ))
    (Real.rpow_pos_of_pos zero_lt_two _).le

/-- **Combined Arikan–Markov tail bound for optimal guesswork** (Remark 1, lines 585–590): for any
optimal guesswork ranking `G`, parameter $\rho > 0$, and threshold $h \in \mathbb{R}$,
$\Pr\{G(X) > 2^{n h}\} \le 2^{-n \, \mathrm{arikanMarkovExp}(P, h, \rho)}$. -/
theorem guesswork_tail_le_arikan {P : PMF α} {G : (Fin n → α) → ℕ}
    (hG : IsOptimalGuesswork (PMF.pi (fun _ : Fin n ↦ P)) G) {ρ : ℝ} (hρ : 0 < ρ) (h : ℝ) :
    uncondGuessworkTailGt P G h ≤ (2 : ℝ) ^ (-(n : ℝ) * arikanMarkovExp P h ρ) := by
  have hsum_pos : 0 < ∑ a : α, (P a).toReal ^ (1 / (1 + ρ)) :=
    tiltPartitionPMF_pos P (1 / (1 + ρ))
  have hpow_eq : (∑ a : α, (P a).toReal ^ (1 / (1 + ρ))) ^ ((n : ℝ) * (1 + ρ)) =
      (2 : ℝ) ^ ((n : ℝ) * ((1 + ρ) *
        Real.logb 2 (∑ a : α, (P a).toReal ^ (1 / (1 + ρ))))) := by
    rw [show (n : ℝ) * ((1 + ρ) * Real.logb 2 (∑ a : α, (P a).toReal ^ (1 / (1 + ρ)))) =
        Real.logb 2 (∑ a : α, (P a).toReal ^ (1 / (1 + ρ))) * ((n : ℝ) * (1 + ρ)) by ring,
      Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hsum_pos]
  refine (guesswork_tail_le_markov P G hρ h).trans ?_
  refine (mul_le_mul_of_nonneg_left (arikan_guesswork_moment_le hG hρ)
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq ?_
  rw [hpow_eq, ← Real.rpow_add zero_lt_two, arikanMarkovExp_def]
  ring_nf

end ArikanAndMarkov

end Papers.arxiv_2608_17949

end
