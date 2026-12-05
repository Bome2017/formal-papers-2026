module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Liardi, Fernando E. Rosas, Daniele
   Marinazzo, Thomas F. Varley, Michael Gastpar, Pedro A. M. Mediano, "Statistical Dark Matter:
   Synergy is everywhere but is hard to capture", arXiv:2610.03764 (v1),
   https://arxiv.org/abs/2610.03764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Multivariate Information Measures: Total Correlation, Dual Total Correlation, and O-Information

This module defines the discrete multivariate information-theoretic quantities studied in
Liardi et al. (`arXiv:2610.03764v1`): Total Correlation ($\mathrm{TC}$), Dual Total Correlation
($\mathrm{DTC}$), Conditional Dual Total Correlation ($\mathrm{DTC}(\mathbf{X}^n \mid Y)$,
Methods Eq. 47), O-information ($\Omega$), S-information ($\Sigma$), and three-way co-information,
together with their algebraic identities, assembly-path decompositions, nonnegativity bounds, and
the three-spin zero-field Ising family of Appendix A (Eq. A1).

## Main declarations

- `Papers.arxiv_2610_03764.deleteAt`, `Papers.arxiv_2610_03764.prefixVec`,
  `Papers.arxiv_2610_03764.suffixVec`: coordinate deletion, prefix, and suffix projections.
- `Papers.arxiv_2610_03764.jointEntropyRV`, `Papers.arxiv_2610_03764.totalCorrelationRV`,
  `Papers.arxiv_2610_03764.dualTotalCorrelationRV`,
  `Papers.arxiv_2610_03764.condDualTotalCorrelationRV`, `Papers.arxiv_2610_03764.oInfoRV`,
  `Papers.arxiv_2610_03764.sInfoRV`, `Papers.arxiv_2610_03764.coInfoRV`: discrete multivariate
  information measures for finite-alphabet random variable families.
- `Papers.arxiv_2610_03764.oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation`,
  `Papers.arxiv_2610_03764.sInfoRV_eq_totalCorrelation_add_dualTotalCorrelation`,
  `Papers.arxiv_2610_03764.oInfoRV_eq_sub_totalCorrelation`: fundamental relations between
  $\Omega$, $\Sigma$, and $\mathrm{TC}$ (Eqs. 1–2 and Methods).
- `Papers.arxiv_2610_03764.totalCorrelationRV_eq_sum_prefix`,
  `Papers.arxiv_2610_03764.dualTotalCorrelationRV_eq_sum_cond`,
  `Papers.arxiv_2610_03764.oInfoRV_eq_sum_coInfo`: assembly-path decompositions and
  nonnegativity of $\mathrm{TC}$ and $\mathrm{DTC}$ (Methods Eqs. 26–28).
- `Papers.arxiv_2610_03764.oInfoRV_eq_totalCorrelation_init_sub_condDTC`,
  `Papers.arxiv_2610_03764.condDualTotalCorrelationRV_nonneg`: conditional $\mathrm{DTC}$
  decomposition of $\Omega$ (Methods Eqs. 47–48).
- `Papers.arxiv_2610_03764.totalCorrelationPMF`, `Papers.arxiv_2610_03764.oInfoPMF`,
  `Papers.arxiv_2610_03764.isingThreePMF`: PMF wrappers and the three-spin zero-field Ising
  distribution (Appendix A, Eq. A1).

## Source correspondence

- `main.tex` (`arXiv:2610.03764v1`):
  - `\label{eq:def_o}` (Eq. 1): `oInfoRV`, `oInfoPMF`.
  - `\label{eq:def_o2}` (Eq. 2): `oInfoRV_eq_sub_totalCorrelation`.
  - `\label{bound_TC}`, `\label{bound_DTC}`, `\label{bound_o-info}` (Methods Eqs. 26–28):
    `totalCorrelationRV_eq_sum_prefix`, `dualTotalCorrelationRV_eq_sum_cond`,
    `oInfoRV_eq_sum_coInfo`.
  - Methods Eq. 47 & `\label{eq:omega_condDTC}` (Methods Eq. 48):
    `condDualTotalCorrelationRV`, `oInfoRV_eq_totalCorrelation_init_sub_condDTC`.
  - Appendix A (Eq. A1): `isingThreePMF`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03764

section TupleProjections

/-- Leave-one-out subtuple $\mathbf{x}_{-j}$ obtained by removing coordinate `j : ι`. -/
def deleteAt {ι α : Type*} (x : ι → α) (j : ι) : {k : ι // k ≠ j} → α :=
  fun k ↦ x k.1

/-- Definitional unfolding of `deleteAt`. -/
lemma deleteAt_def {ι α : Type*} (x : ι → α) (j : ι) :
    deleteAt x j = fun k : {k : ι // k ≠ j} ↦ x k.1 := rfl

/-- Pointwise evaluation of `deleteAt`. -/
@[simp, grind =]
lemma deleteAt_apply {ι α : Type*} (x : ι → α) (j : ι) (k : {k : ι // k ≠ j}) :
    deleteAt x j k = x k.1 := rfl

/-- Prefix subtuple $\mathbf{x}^{k} = (x_0, \dots, x_{k-1})$ of length `k ≤ n`. -/
def prefixVec {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) : Fin k → α :=
  fun i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Definitional unfolding of `prefixVec`. -/
lemma prefixVec_def {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    prefixVec x k hk = fun i : Fin k ↦ x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := rfl

/-- Pointwise evaluation of `prefixVec`. -/
@[simp, grind =]
lemma prefixVec_apply {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    prefixVec x k hk i = x ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := rfl

/-- Suffix subtuple $\mathbf{x}_{k+1}^n = (x_k, \dots, x_{n-1})$ of length `n - k`. -/
def suffixVec {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) : Fin (n - k) → α :=
  fun i ↦ x ⟨k + i.1, by omega⟩

/-- Definitional unfolding of `suffixVec`. -/
lemma suffixVec_def {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    suffixVec x k hk = fun i : Fin (n - k) ↦ x ⟨k + i.1, by omega⟩ := rfl

/-- Pointwise evaluation of `suffixVec`. -/
@[simp, grind =]
lemma suffixVec_apply {n : ℕ} {α : Type*} (x : Fin n → α) (k : ℕ) (hk : k ≤ n) (i : Fin (n - k)) :
    suffixVec x k hk i = x ⟨k + i.1, by omega⟩ := rfl

/-- Measurable splitting equivalence isolating coordinate `j` from `deleteAt x j`. -/
def piSplitAtMeasurableEquiv {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (j : ι) :
    (ι → α) ≃ᵐ α × ({k : ι // k ≠ j} → α) where
  toEquiv := Equiv.piSplitAt j (fun _ : ι ↦ α)
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_apply j) ?_
    exact measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hij : i = j
    · subst hij
      simpa [Equiv.piSplitAt_symm_apply] using measurable_fst
    · have hfn : (fun p : α × ({k : ι // k ≠ j} → α) ↦
          (Equiv.piSplitAt j (fun _ : ι ↦ α)).symm p i) = fun p ↦ p.2 ⟨i, hij⟩ := by
        funext p
        simp [Equiv.piSplitAt, hij]
      rw [hfn]
      exact (measurable_pi_apply (⟨i, hij⟩ : {k : ι // k ≠ j})).comp measurable_snd

/-- Forward evaluation of `piSplitAtMeasurableEquiv`. -/
@[simp, grind =]
lemma piSplitAtMeasurableEquiv_apply {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (j : ι)
    (x : ι → α) :
    piSplitAtMeasurableEquiv j x = (x j, deleteAt x j) := rfl

/-- Inverse evaluation of `piSplitAtMeasurableEquiv` at coordinate `j`. -/
@[simp, grind =]
lemma piSplitAtMeasurableEquiv_symm_apply_self {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (j : ι) (p : α × ({k : ι // k ≠ j} → α)) :
    (piSplitAtMeasurableEquiv j).symm p j = p.1 := by
  simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt_symm_apply]

/-- Inverse evaluation of `piSplitAtMeasurableEquiv` at coordinates `i ≠ j`. -/
@[simp, grind =]
lemma piSplitAtMeasurableEquiv_symm_apply_ne {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (j : ι) (p : α × ({k : ι // k ≠ j} → α)) {i : ι} (hij : i ≠ j) :
    (piSplitAtMeasurableEquiv j).symm p i = p.2 ⟨i, hij⟩ := by
  simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt, hij]

private def prodUnitMeasurableEquiv (γ : Type*) [MeasurableSpace γ] : γ × Unit ≃ᵐ γ where
  toFun := Prod.fst
  invFun := fun g ↦ (g, ())
  left_inv := fun ⟨_, ()⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const

private def deleteAtLastMeasurableEquiv (m : ℕ) (α : Type*) [MeasurableSpace α] :
    (Fin m → α) ≃ᵐ ({i : Fin (m + 1) // i ≠ Fin.last m} → α) where
  toFun := fun f k ↦ f ⟨k.1.1, lt_of_le_of_ne (Nat.lt_succ_iff.1 k.1.2)
    (fun h0 ↦ k.2 (Fin.ext h0))⟩
  invFun := fun g i ↦ g ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

private def deleteAtCastSuccProdEquiv {m : ℕ} (j : Fin m) (α β : Type*)
    [MeasurableSpace α] [MeasurableSpace β] :
    ({i : Fin m // i ≠ j} → α) × (α × β) ≃ᵐ
      ({i : Fin (m + 1) // i ≠ j.castSucc} → α) × β where
  toFun := fun p ↦
    (fun k ↦ if hk : k.1.1 < m then
        p.1 ⟨⟨k.1.1, hk⟩, fun h0 ↦ k.2 (Fin.ext
          (congrArg (fun x : Fin m ↦ x.1) h0))⟩
      else p.2.1, p.2.2)
  invFun := fun q ↦
    (fun k ↦ q.1 ⟨k.1.castSucc, fun h0 ↦ k.2 (Fin.ext
        (congrArg (fun x : Fin (m + 1) ↦ x.1) h0))⟩,
     (q.1 ⟨Fin.last m, Fin.ne_of_gt (Fin.castSucc_lt_last j)⟩, q.2))
  left_inv := fun ⟨g, a, b⟩ ↦ by
    ext1
    · funext k; simp [k.1.2]
    · simp
  right_inv := fun ⟨g, b⟩ ↦ by
    ext1
    · funext k
      have hklt := k.1.2
      by_cases hk : k.1.1 < m
      · simp [hk]
      · have hlastk : k = ⟨Fin.last m, Fin.ne_of_gt (Fin.castSucc_lt_last j)⟩ :=
          Subtype.ext (Fin.ext (by dsimp [Fin.last]; omega))
        simp [hlastk]
    · rfl
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun k ↦ ?_) measurable_snd.snd
    by_cases hk : k.1.1 < m
    · simp only [ne_eq, dite_eq_left, hk]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [ne_eq, hk]
      exact measurable_fst.comp measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun k ↦ ?_)
      (Measurable.prodMk ((measurable_pi_apply _).comp measurable_fst) measurable_snd)
    exact (measurable_pi_apply _).comp measurable_fst

private def emptySuffixProdEquiv (m : ℕ) (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    (Fin ((m + 1) - (m + 1)) → α) × β ≃ᵐ β where
  toFun := fun p ↦ p.2
  invFun := fun b ↦ (fun i ↦ Fin.elim0 (by simpa using i), b)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · funext i; exact Fin.elim0 (by simpa using i)
    · rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_snd
  measurable_invFun := (measurable_pi_iff.2 fun i ↦ Fin.elim0 (by simpa using i)).prodMk
    measurable_id

private def suffixCastSuccProdEquiv {m : ℕ} (j : Fin m) (α β : Type*)
    [MeasurableSpace α] [MeasurableSpace β] :
    (Fin (m - (j.1 + 1)) → α) × (α × β) ≃ᵐ
      (Fin ((m + 1) - (j.1 + 1)) → α) × β where
  toFun := fun p ↦
    (fun i ↦ if hi : i.1 < m - (j.1 + 1) then p.1 ⟨i.1, hi⟩ else p.2.1, p.2.2)
  invFun := fun q ↦
    (fun i ↦ q.1 ⟨i.1, by omega⟩, (q.1 ⟨m - (j.1 + 1), by omega⟩, q.2))
  left_inv := fun ⟨g, a, b⟩ ↦ by
    ext1
    · funext i; simp [i.2]
    · simp
  right_inv := fun ⟨g, b⟩ ↦ by
    have hjlt := j.2
    ext1
    · funext i
      have hilt := i.2
      by_cases hi : i.1 < m - (j.1 + 1)
      · simp [hi]
      · have heq_i : i = ⟨m - (j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        simp [heq_i]
    · rfl
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) measurable_snd.snd
    by_cases hi : i.1 < m - (j.1 + 1)
    · simp only [dite_eq_left, hi]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [hi]
      exact measurable_fst.comp measurable_snd
  measurable_invFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_)
      (Measurable.prodMk ((measurable_pi_apply _).comp measurable_fst) measurable_snd)
    exact (measurable_pi_apply _).comp measurable_fst

private def suffixCastSuccEquiv {m : ℕ} (j : Fin m) (α : Type*) [MeasurableSpace α] :
    (Fin (m - (j.1 + 1)) → α) × α ≃ᵐ (Fin ((m + 1) - (j.1 + 1)) → α) where
  toFun := fun p i ↦ if hi : i.1 < m - (j.1 + 1) then p.1 ⟨i.1, hi⟩ else p.2
  invFun := fun q ↦ (fun i ↦ q ⟨i.1, by omega⟩, q ⟨m - (j.1 + 1), by omega⟩)
  left_inv := fun ⟨g, a⟩ ↦ by
    ext1
    · funext i; simp [i.2]
    · simp
  right_inv := fun q ↦ by
    have hjlt := j.2
    funext i
    have hilt := i.2
    by_cases hi : i.1 < m - (j.1 + 1)
    · simp [hi]
    · have heq_i : i = ⟨m - (j.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      simp [heq_i]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases hi : i.1 < m - (j.1 + 1)
    · simp only [Equiv.coe_fn_mk, dite_eq_left, hi]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [Equiv.coe_fn_mk, hi]
      exact measurable_snd
  measurable_invFun := Measurable.prodMk
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)

end TupleProjections

section InformationDefinitions

variable {Ω ι α β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [Fintype α] [MeasurableSpace α]
  [Fintype β] [MeasurableSpace β]

/-- Joint Shannon entropy $H(\mathbf{X})$ of a finite family of discrete random variables. -/
def jointEntropyRV (X : ι → Ω → α) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal (fun ω (j : ι) ↦ X j ω) P

/-- Definitional unfolding of `jointEntropyRV`. -/
lemma jointEntropyRV_def (X : ι → Ω → α) (P : Measure Ω) :
    jointEntropyRV X P = shannonEntropyRVReal (fun ω (j : ι) ↦ X j ω) P := rfl

/-- Total correlation $\mathrm{TC}(\mathbf{X}) = \sum_{j} H(X_j) - H(\mathbf{X})$. -/
def totalCorrelationRV (X : ι → Ω → α) (P : Measure Ω) : ℝ :=
  (∑ j : ι, shannonEntropyRVReal (X j) P) - jointEntropyRV X P

/-- Definitional unfolding of `totalCorrelationRV`. -/
lemma totalCorrelationRV_def (X : ι → Ω → α) (P : Measure Ω) :
    totalCorrelationRV X P = (∑ j : ι, shannonEntropyRVReal (X j) P) - jointEntropyRV X P := rfl

/-- Dual total correlation
$\mathrm{DTC}(\mathbf{X}) = H(\mathbf{X}) - \sum_{j} H(X_j \mid \mathbf{X}_{-j})$. -/
def dualTotalCorrelationRV (X : ι → Ω → α) (P : Measure Ω) : ℝ :=
  jointEntropyRV X P -
    ∑ j : ι, condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P

/-- Definitional unfolding of `dualTotalCorrelationRV`. -/
lemma dualTotalCorrelationRV_def (X : ι → Ω → α) (P : Measure Ω) :
    dualTotalCorrelationRV X P = jointEntropyRV X P -
      ∑ j : ι, condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P := rfl

/-- Conditional dual total correlation (Methods Eq. 47):
$\mathrm{DTC}(\mathbf{X} \mid Y) =
  H(\mathbf{X} \mid Y) - \sum_{j} H(X_j \mid \mathbf{X}_{-j}, Y)$. -/
def condDualTotalCorrelationRV (X : ι → Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal (fun ω (j : ι) ↦ X j ω) Y P -
    ∑ j : ι, condEntropyRVReal (X j) (fun ω ↦ (deleteAt (fun i ↦ X i ω) j, Y ω)) P

/-- Definitional unfolding of `condDualTotalCorrelationRV`. -/
lemma condDualTotalCorrelationRV_def (X : ι → Ω → α) (Y : Ω → β) (P : Measure Ω) :
    condDualTotalCorrelationRV X Y P = condEntropyRVReal (fun ω (j : ι) ↦ X j ω) Y P -
      ∑ j : ι, condEntropyRVReal (X j) (fun ω ↦ (deleteAt (fun i ↦ X i ω) j, Y ω)) P := rfl

/-- O-information
$\Omega(\mathbf{X}) =
  (|\iota| - 2) H(\mathbf{X}) + \sum_{j} [H(X_j) - H(\mathbf{X}_{-j})]$ (Eq. 1). -/
def oInfoRV (X : ι → Ω → α) (P : Measure Ω) : ℝ :=
  ((Fintype.card ι : ℝ) - 2) * jointEntropyRV X P +
    ∑ j : ι, (shannonEntropyRVReal (X j) P -
      shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P)

/-- Definitional unfolding of `oInfoRV`. -/
lemma oInfoRV_def (X : ι → Ω → α) (P : Measure Ω) :
    oInfoRV X P = ((Fintype.card ι : ℝ) - 2) * jointEntropyRV X P +
      ∑ j : ι, (shannonEntropyRVReal (X j) P -
        shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P) := rfl

/-- S-information
$\Sigma(\mathbf{X}) = -|\iota| H(\mathbf{X}) + \sum_{j} [H(X_j) + H(\mathbf{X}_{-j})]$. -/
def sInfoRV (X : ι → Ω → α) (P : Measure Ω) : ℝ :=
  -((Fintype.card ι : ℝ)) * jointEntropyRV X P +
    ∑ j : ι, (shannonEntropyRVReal (X j) P +
      shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P)

/-- Definitional unfolding of `sInfoRV`. -/
lemma sInfoRV_def (X : ι → Ω → α) (P : Measure Ω) :
    sInfoRV X P = -((Fintype.card ι : ℝ)) * jointEntropyRV X P +
      ∑ j : ι, (shannonEntropyRVReal (X j) P +
        shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P) := rfl

/-- Three-way co-information (interaction information) $I(U; V; W) = I(U; V) - I(U; V \mid W)$. -/
def coInfoRV {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal - condMutualInfoRVReal U V W P

/-- Definitional unfolding of `coInfoRV`. -/
lemma coInfoRV_def {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    coInfoRV U V W P = (mutualInfoRV U V P).toReal - condMutualInfoRVReal U V W P := rfl

end InformationDefinitions

section CoreIdentities

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Chain rule isolating coordinate `j` from the leave-one-out subtuple $\mathbf{X}_{-j}$. -/
theorem jointEntropyRV_eq_deleteAt_add_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → α} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (j : ι) :
    jointEntropyRV X P =
      shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P +
        condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P := by
  have hdel : AEMeasurable (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P :=
    AEMeasurable.of_eval fun k ↦ hX k.1
  have heq : (fun ω (i : ι) ↦ X i ω) =
      (piSplitAtMeasurableEquiv j).symm ∘
        fun ω ↦ (X j ω, deleteAt (fun i ↦ X i ω) j) := by
    funext ω i
    by_cases hij : i = j
    · subst hij
      simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt]
    · simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt, hij, deleteAt]
  rw [jointEntropyRV_def, heq,
    shannonEntropyRVReal_comp_equiv (piSplitAtMeasurableEquiv j).symm ((hX j).prodMk hdel),
    shannonEntropyRVReal_prod_eq_right (hX j) hdel]

/-- O-information equals Total Correlation minus Dual Total Correlation:
$\Omega(\mathbf{X}) = \mathrm{TC}(\mathbf{X}) - \mathrm{DTC}(\mathbf{X})$. -/
theorem oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Ω → α} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    oInfoRV X P = totalCorrelationRV X P - dualTotalCorrelationRV X P := by
  rw [oInfoRV_def, totalCorrelationRV_def, dualTotalCorrelationRV_def]
  have hterm : ∀ j : ι,
      shannonEntropyRVReal (X j) P -
        shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P =
      shannonEntropyRVReal (X j) P -
        (jointEntropyRV X P -
          condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P) := fun j ↦ by
    linarith [jointEntropyRV_eq_deleteAt_add_cond hX j]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const (jointEntropyRV X P),
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- S-information equals Total Correlation plus Dual Total Correlation:
$\Sigma(\mathbf{X}) = \mathrm{TC}(\mathbf{X}) + \mathrm{DTC}(\mathbf{X})$. -/
theorem sInfoRV_eq_totalCorrelation_add_dualTotalCorrelation {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Ω → α} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) :
    sInfoRV X P = totalCorrelationRV X P + dualTotalCorrelationRV X P := by
  rw [sInfoRV_def, totalCorrelationRV_def, dualTotalCorrelationRV_def]
  have hterm : ∀ j : ι,
      shannonEntropyRVReal (X j) P +
        shannonEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P =
      shannonEntropyRVReal (X j) P +
        (jointEntropyRV X P -
          condEntropyRVReal (X j) (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P) := fun j ↦ by
    linarith [jointEntropyRV_eq_deleteAt_add_cond hX j]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const (jointEntropyRV X P), Finset.card_univ, nsmul_eq_mul]
  ring

omit [MeasurableSingletonClass α] in
/-- Whole-minus-sum Total Correlation representation of O-information (Eq. 2):
$\Omega(\mathbf{X}) =
  -(|\iota| - 2)\mathrm{TC}(\mathbf{X}) + \sum_{j} \mathrm{TC}(\mathbf{X}_{-j})$. -/
theorem oInfoRV_eq_sub_totalCorrelation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → α) (P : Measure Ω) :
    oInfoRV X P = -((Fintype.card ι : ℝ) - 2) * totalCorrelationRV X P +
      ∑ j : ι, totalCorrelationRV (fun (k : {i : ι // i ≠ j}) ω ↦ X k.1 ω) P := by
  rw [oInfoRV_def, totalCorrelationRV_def]
  simp_rw [totalCorrelationRV_def, jointEntropyRV_def, deleteAt_def]
  have hdouble : (∑ j : ι, ∑ k : {i : ι // i ≠ j}, shannonEntropyRVReal (X k.1) P) =
      ((Fintype.card ι : ℝ) - 1) * ∑ j : ι, shannonEntropyRVReal (X j) P := by
    have h1 : ∀ j : ι, (∑ k : {i : ι // i ≠ j}, shannonEntropyRVReal (X k.1) P) =
        (∑ i : ι, shannonEntropyRVReal (X i) P) - shannonEntropyRVReal (X j) P := by
      intro j
      rw [← Finset.sum_erase_add Finset.univ (fun i ↦ shannonEntropyRVReal (X i) P)
        (Finset.mem_univ j), add_sub_cancel_right]
      exact (Finset.sum_subtype (Finset.univ.erase j) (fun i ↦ by simp)
        (fun i ↦ shannonEntropyRVReal (X i) P)).symm
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ j : ι, ∑ k : {i : ι // i ≠ j}, shannonEntropyRVReal (X k.1) P) =
      ((Fintype.card ι : ℝ) - 1) * ∑ j : ι, shannonEntropyRVReal (X j) P := hdouble
  linarith

/-- Sequential / assembly-path decomposition of Total Correlation (Methods Eq. 26):
$\mathrm{TC}(\mathbf{X}^n) = \sum_{k=1}^{n-1} I(X_k; \mathbf{X}^{<k})$. -/
theorem totalCorrelationRV_eq_sum_prefix {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    totalCorrelationRV X P = ∑ k : Fin n,
      (mutualInfoRV (X k) (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω) P).toReal := by
  rw [totalCorrelationRV_def, jointEntropyRV_def, shannonEntropyRVReal_pi_fin hX,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpref : AEMeasurable (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω) P :=
    AEMeasurable.of_eval fun j ↦ hX _
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX k) hpref]

/-- Total correlation is always nonnegative: $\mathrm{TC}(\mathbf{X}^n) \ge 0$. -/
theorem totalCorrelationRV_nonneg {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    0 ≤ totalCorrelationRV X P := by
  rw [totalCorrelationRV_eq_sum_prefix hX]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Total correlation vanishes when $X_0, \dots, X_{n-1}$ are mutually independent. -/
theorem totalCorrelationRV_eq_zero_of_iIndepFun {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P) :
    totalCorrelationRV X P = 0 := by
  rw [totalCorrelationRV_eq_sum_prefix hX]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hpref : AEMeasurable (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω) P :=
    AEMeasurable.of_eval fun j ↦ hX _
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k.1
  have hdisj : Disjoint ({k} : Finset (Fin n)) S := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    omega
  have hind_set := hindep.indepFun_finset₀ ({k} : Finset (Fin n)) S hdisj hX
  let f1 : (({k} : Finset (Fin n)) → α) → α := fun g ↦ g ⟨k, Finset.mem_singleton_self k⟩
  let f2 : (S → α) → (Fin k.1 → α) := fun g j ↦
    g ⟨⟨j.1, j.isLt.trans k.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩⟩
  have hindk : IndepFun (X k) (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω) P :=
    hind_set.comp (Measurable.of_discrete (f := f1)) (Measurable.of_discrete (f := f2))
  rw [(mutualInfoRV_eq_zero_iff_indepFun (hX k) hpref).2 hindk, ENNReal.toReal_zero]

/-- Conditional entropy drop for a tuple conditioned on `Y` when isolating coordinate `j`. -/
theorem condEntropyRVReal_pi_eq_deleteAt_add_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → α} {Y : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : AEMeasurable Y P) (j : ι) :
    condEntropyRVReal (fun ω (i : ι) ↦ X i ω) Y P =
      condEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) j) Y P +
        condEntropyRVReal (X j) (fun ω ↦ (deleteAt (fun i ↦ X i ω) j, Y ω)) P := by
  have hdel : AEMeasurable (fun ω ↦ deleteAt (fun i ↦ X i ω) j) P :=
    AEMeasurable.of_eval fun k ↦ hX k.1
  have heq : (fun ω (i : ι) ↦ X i ω) =
      (piSplitAtMeasurableEquiv j).symm ∘
        fun ω ↦ (X j ω, deleteAt (fun i ↦ X i ω) j) := by
    funext ω i
    by_cases hij : i = j
    · subst hij
      simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt]
    · simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt, hij, deleteAt]
  rw [heq,
    condEntropyRVReal_comp_equiv_left (piSplitAtMeasurableEquiv j).symm ((hX j).prodMk hdel) hY,
    condEntropyRVReal_prod_left (hX j) hdel hY]

private lemma condMutualInfoRVReal_comp_equiv_third {γ δ : Type*}
    {U : Ω → α} {V : Ω → β}
    {W : Ω → γ} [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {Z : Ω → δ} [Fintype δ] [MeasurableSpace δ]
    {P : Measure Ω} (e : δ ≃ᵐ γ) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hZ : AEMeasurable Z P) (hW : W = e ∘ Z) :
    condMutualInfoRVReal U V W P = condMutualInfoRVReal U V Z P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, hW,
    condEntropyRVReal_comp_equiv_right e hU hZ,
    condEntropyRVReal_comp_equiv_right e hV hZ,
    condEntropyRVReal_comp_equiv_right e (hU.prodMk hV) hZ]

private lemma condEntropyRVReal_pair_eq_cond_add_cmi {γ : Type*}
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → γ} {W : Ω → β} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal V W P =
      condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P + condMutualInfoRVReal U V W P := by
  have h1 := condEntropyRVReal_prod_left hU hV hW
  have h2 := condEntropyRVReal_prod_left hV hU hW
  have hswap : condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVReal (fun ω ↦ (V ω, U ω)) W P :=
    (condEntropyRVReal_comp_equiv_left
      (@MeasurableEquiv.prodComm α γ _ _) (hU.prodMk hV) hW).symm
  rw [condMutualInfoRVReal_def]
  linarith

private def finZeroProdMeasurableEquiv (γ δ : Type*) [MeasurableSpace γ] [MeasurableSpace δ] :
    (Fin 0 → γ) × δ ≃ᵐ δ where
  toFun := fun p ↦ p.2
  invFun := fun b ↦ (fun i ↦ i.elim0, b)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · funext i; exact i.elim0
    · rfl
  right_inv := fun _ ↦ rfl
  measurable_toFun := measurable_snd
  measurable_invFun := (measurable_pi_iff.2 fun i ↦ i.elim0).prodMk measurable_id

private def finSuccConsProdMeasurableEquiv (r : ℕ) (γ δ : Type*)
    [MeasurableSpace γ] [MeasurableSpace δ] :
    γ × ((Fin r → γ) × δ) ≃ᵐ (Fin (r + 1) → γ) × δ where
  toFun := fun p ↦ (Fin.cons p.1 p.2.1, p.2.2)
  invFun := fun q ↦ (q.1 0, (fun i ↦ q.1 i.succ, q.2))
  left_inv := fun ⟨a, g, b⟩ ↦ by
    ext1
    · rfl
    · ext1
      · funext i; rfl
      · rfl
  right_inv := fun ⟨g, b⟩ ↦ by
    ext1
    · funext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    · rfl
  measurable_toFun := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) measurable_snd.snd
    refine Fin.cases ?_ ?_ i
    · exact measurable_fst
    · intro j; exact (measurable_pi_apply j).comp measurable_snd.fst
  measurable_invFun := Measurable.prodMk ((measurable_pi_apply 0).comp measurable_fst)
    (Measurable.prodMk
      (measurable_pi_iff.2 fun j ↦ (measurable_pi_apply j.succ).comp measurable_fst)
      measurable_snd)

private theorem condDualTotalCorrelationRV_eq_sum_cond_aux {n r : ℕ}
    {X : Fin n → Ω → α} {Z : Ω → (Fin r → α) × β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : AEMeasurable Z P) :
    condDualTotalCorrelationRV X Z P = ∑ k : Fin n,
      condMutualInfoRVReal (X k)
        (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω)
        (fun ω ↦ (suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt, Z ω)) P := by
  induction n generalizing r Z with
  | zero =>
    have hconst : (fun ω (j : Fin 0) ↦ X j ω) = fun _ : Ω ↦ (fun j : Fin 0 ↦ j.elim0) := by
      funext ω j; exact j.elim0
    rw [condDualTotalCorrelationRV_def, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      hconst, condEntropyRVReal_const_left _ hZ, Finset.sum_empty]
  | succ m ih =>
    let Z' : Ω → (Fin (r + 1) → α) × β :=
      fun ω ↦ finSuccConsProdMeasurableEquiv r α β (X (Fin.last m) ω, Z ω)
    have hZ' : AEMeasurable Z' P :=
      (finSuccConsProdMeasurableEquiv r α β).measurable.comp_aemeasurable
        ((hX (Fin.last m)).prodMk hZ)
    have hinit_meas : AEMeasurable (fun ω (i : Fin m) ↦ X i.castSucc ω) P :=
      AEMeasurable.of_eval fun i ↦ hX i.castSucc
    have hc2 : condEntropyRVReal (X (Fin.last m))
          (fun ω ↦ (deleteAt (fun i ↦ X i ω) (Fin.last m), Z ω)) P =
        condEntropyRVReal (X (Fin.last m))
          (fun ω ↦ (fun i : Fin m ↦ X i.castSucc ω, Z ω)) P := by
      have hpair : (fun ω ↦ (deleteAt (fun i ↦ X i ω) (Fin.last m), Z ω)) =
          ((deleteAtLastMeasurableEquiv m α).prodCongr
            (MeasurableEquiv.refl ((Fin r → α) × β))) ∘
              fun ω ↦ (fun i : Fin m ↦ X i.castSucc ω, Z ω) := by
        funext ω; rfl
      rw [hpair]
      exact condEntropyRVReal_comp_equiv_right
        ((deleteAtLastMeasurableEquiv m α).prodCongr (MeasurableEquiv.refl ((Fin r → α) × β)))
        (hX (Fin.last m)) (hinit_meas.prodMk hZ)
    have hlast : condEntropyRVReal (fun ω (i : Fin (m + 1)) ↦ X i ω) Z P =
        condEntropyRVReal (fun ω (i : Fin m) ↦ X i.castSucc ω) Z P +
          condEntropyRVReal (X (Fin.last m))
            (fun ω ↦ (fun i : Fin m ↦ X i.castSucc ω, Z ω)) P := by
      have heq : (fun ω (i : Fin (m + 1)) ↦ X i ω) =
          (piSplitAtMeasurableEquiv (Fin.last m)).symm ∘
            fun ω ↦ (X (Fin.last m) ω, deleteAt (fun i ↦ X i ω) (Fin.last m)) := by
        funext ω i
        by_cases hij : i = Fin.last m
        · subst hij; simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt]
        · simp [piSplitAtMeasurableEquiv, Equiv.piSplitAt, hij, deleteAt]
      have hdel_equiv : (fun ω ↦ deleteAt (fun i ↦ X i ω) (Fin.last m)) =
          (deleteAtLastMeasurableEquiv m α) ∘
            (fun ω (i : Fin m) ↦ X i.castSucc ω) := by
        funext ω k; rfl
      have hdel_meas : AEMeasurable (fun ω ↦ deleteAt (fun i ↦ X i ω) (Fin.last m)) P :=
        AEMeasurable.of_eval fun k ↦ hX k.1
      have hc1 : condEntropyRVReal (fun ω ↦ deleteAt (fun i ↦ X i ω) (Fin.last m)) Z P =
          condEntropyRVReal (fun ω (i : Fin m) ↦ X i.castSucc ω) Z P := by
        rw [hdel_equiv]
        exact condEntropyRVReal_comp_equiv_left
          (deleteAtLastMeasurableEquiv m α) hinit_meas hZ
      rw [heq, condEntropyRVReal_comp_equiv_left (piSplitAtMeasurableEquiv (Fin.last m)).symm
        ((hX (Fin.last m)).prodMk hdel_meas) hZ,
        condEntropyRVReal_prod_left (hX (Fin.last m)) hdel_meas hZ, hc1, hc2]
    let X' : Fin m → Ω → α := fun i ↦ X i.castSucc
    have hX' : ∀ i, AEMeasurable (X' i) P := fun i ↦ hX i.castSucc
    have hih := ih (X := X') (Z := Z') hX' hZ'
    rw [condDualTotalCorrelationRV_def, Fin.sum_univ_castSucc, hlast, hc2]
    have hterm : ∀ j : Fin m,
        condEntropyRVReal (X j.castSucc) (fun ω ↦ (deleteAt (fun i ↦ X i ω) j.castSucc, Z ω)) P =
          condEntropyRVReal (X' j) (fun ω ↦ (deleteAt (fun i ↦ X' i ω) j, Z' ω)) P := by
      intro j
      let eStep := ((MeasurableEquiv.refl ({i : Fin m // i ≠ j} → α)).prodCongr
        (finSuccConsProdMeasurableEquiv r α β).symm).trans
        (deleteAtCastSuccProdEquiv j α ((Fin r → α) × β))
      have harg : (fun ω ↦ (deleteAt (fun i ↦ X i ω) j.castSucc, Z ω)) =
          eStep ∘ fun ω ↦ (deleteAt (fun i ↦ X' i ω) j, Z' ω) := by
        funext ω
        have hinv : (finSuccConsProdMeasurableEquiv r α β).symm (Z' ω) =
            (X (Fin.last m) ω, Z ω) :=
          (finSuccConsProdMeasurableEquiv r α β).left_inv (X (Fin.last m) ω, Z ω)
        change (deleteAt (fun i ↦ X i ω) j.castSucc, Z ω) =
          deleteAtCastSuccProdEquiv j α ((Fin r → α) × β)
            (deleteAt (fun i ↦ X' i ω) j, (finSuccConsProdMeasurableEquiv r α β).symm (Z' ω))
        rw [hinv]
        ext1
        · funext k
          have hklt := k.1.2
          by_cases hk : k.1.1 < m
          · simp [deleteAtCastSuccProdEquiv, deleteAt, X', hk]
          · have hlastk : k = ⟨Fin.last m, Fin.ne_of_gt (Fin.castSucc_lt_last j)⟩ :=
              Subtype.ext (Fin.ext (by dsimp [Fin.last]; omega))
            simp [deleteAtCastSuccProdEquiv, deleteAt, hlastk]
        · rfl
      have hdom : AEMeasurable (fun ω ↦ (deleteAt (fun i ↦ X' i ω) j, Z' ω)) P :=
        (AEMeasurable.of_eval fun k : {i : Fin m // i ≠ j} ↦ hX' k.1).prodMk hZ'
      rw [harg]
      exact condEntropyRVReal_comp_equiv_right eStep (hX' j) hdom
    simp_rw [hterm]
    have hcond_z : condEntropyRVReal (fun ω (i : Fin m) ↦ X' i ω) Z' P =
        condEntropyRVReal (fun ω (i : Fin m) ↦ X' i ω) (fun ω ↦ (X (Fin.last m) ω, Z ω)) P := by
      have harg : (fun ω ↦ (X (Fin.last m) ω, Z ω)) =
          (finSuccConsProdMeasurableEquiv r α β).symm ∘ Z' := by
        funext ω
        exact (finSuccConsProdMeasurableEquiv r α β).left_inv (X (Fin.last m) ω, Z ω)
      rw [harg]
      exact (condEntropyRVReal_comp_equiv_right
        (finSuccConsProdMeasurableEquiv r α β).symm (AEMeasurable.of_eval hX') hZ').symm
    have hsub : condEntropyRVReal (fun ω (i : Fin m) ↦ X' i ω) Z P =
        condEntropyRVReal (fun ω (i : Fin m) ↦ X' i ω) Z' P +
          condMutualInfoRVReal (X (Fin.last m)) (fun ω (i : Fin m) ↦ X' i ω) Z P := by
      rw [hcond_z]
      exact condEntropyRVReal_pair_eq_cond_add_cmi (hX (Fin.last m)) (AEMeasurable.of_eval hX') hZ
    rw [Fin.sum_univ_castSucc]
    have hlast_cmi : condMutualInfoRVReal (X (Fin.last m))
        (fun ω (j : Fin m) ↦ X ⟨j.1, j.isLt.trans (Fin.last m).isLt⟩ ω)
        (fun ω ↦ (suffixVec (fun i ↦ X i ω) (m + 1) (le_rfl), Z ω)) P =
        condMutualInfoRVReal (X (Fin.last m)) (fun ω (i : Fin m) ↦ X' i ω) Z P :=
      condMutualInfoRVReal_comp_equiv_third (emptySuffixProdEquiv m α ((Fin r → α) × β)).symm
        (hX (Fin.last m)) (AEMeasurable.of_eval fun j : Fin m ↦ hX _) hZ (by
          funext ω
          ext1
          · funext i; exact Fin.elim0 (by simpa using i)
          · rfl)
    have hcast_cmi : ∀ j : Fin m,
        condMutualInfoRVReal (X j.castSucc)
          (fun ω (i : Fin j.1) ↦ X ⟨i.1, i.isLt.trans j.castSucc.isLt⟩ ω)
          (fun ω ↦ (suffixVec (fun i ↦ X i ω) (j.1 + 1) j.castSucc.isLt, Z ω)) P =
        condMutualInfoRVReal (X' j)
          (fun ω (i : Fin j.1) ↦ X ⟨i.1, Nat.lt_succ_of_lt (i.isLt.trans j.isLt)⟩ ω)
          (fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, Z' ω)) P := by
      intro j
      have hjlt := j.2
      let eSuf := ((MeasurableEquiv.refl (Fin (m - (j.1 + 1)) → α)).prodCongr
        (finSuccConsProdMeasurableEquiv r α β).symm).trans
        (suffixCastSuccProdEquiv j α ((Fin r → α) × β))
      have hsuf : (fun ω ↦ (suffixVec (fun i ↦ X i ω) (j.1 + 1) j.castSucc.isLt, Z ω)) =
          eSuf ∘ fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, Z' ω) := by
        funext ω
        have hinv : (finSuccConsProdMeasurableEquiv r α β).symm (Z' ω) =
            (X (Fin.last m) ω, Z ω) :=
          (finSuccConsProdMeasurableEquiv r α β).left_inv (X (Fin.last m) ω, Z ω)
        change (suffixVec (fun i ↦ X i ω) (j.1 + 1) j.castSucc.isLt, Z ω) =
          suffixCastSuccProdEquiv j α ((Fin r → α) × β)
            (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt,
              (finSuccConsProdMeasurableEquiv r α β).symm (Z' ω))
        rw [hinv]
        ext1
        · funext i
          have hilt := i.2
          by_cases hi : i.1 < m - (j.1 + 1)
          · simp [suffixCastSuccProdEquiv, suffixVec, X', hi]
          · have heq_i : j.1 + 1 + i.1 = m := by omega
            simp [suffixCastSuccProdEquiv, suffixVec, hi, heq_i, Fin.last]
        · rfl
      have hdomS : AEMeasurable
          (fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, Z' ω)) P :=
        (AEMeasurable.of_eval fun i ↦ hX' _).prodMk hZ'
      exact condMutualInfoRVReal_comp_equiv_third eSuf
        (hX' j) (AEMeasurable.of_eval fun i : Fin j.1 ↦ hX _) hdomS hsuf
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Finset.sum_congr rfl fun j _ ↦ hcast_cmi j, hlast_cmi]
    rw [condDualTotalCorrelationRV_def] at hih
    have hih' :
        condEntropyRVReal (fun ω (j : Fin m) ↦ X' j ω) Z' P -
          ∑ j : Fin m,
            condEntropyRVReal (X' j) (fun ω ↦ (deleteAt (fun i ↦ X' i ω) j, Z' ω)) P =
        ∑ j : Fin m, condMutualInfoRVReal (X' j)
          (fun ω (i : Fin j.1) ↦
            X ⟨i.1, Nat.lt_succ_of_lt (i.isLt.trans j.isLt)⟩ ω)
          (fun ω ↦
            (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, Z' ω)) P := hih
    linarith

/-- Sequential decomposition of Conditional Dual Total Correlation:
$\mathrm{DTC}(\mathbf{X}^n \mid Y) =
  \sum_{k=0}^{n-1} I(X_k; \mathbf{X}^{<k} \mid \mathbf{X}_{>k}, Y)$. -/
theorem condDualTotalCorrelationRV_eq_sum_cond {n : ℕ} {X : Fin n → Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hY : AEMeasurable Y P) :
    condDualTotalCorrelationRV X Y P = ∑ k : Fin n,
      condMutualInfoRVReal (X k)
        (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω)
        (fun ω ↦ (suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt, Y ω)) P := by
  let Z0 : Ω → (Fin 0 → α) × β := fun ω ↦ (fun i ↦ i.elim0, Y ω)
  have hZ0 : AEMeasurable Z0 P :=
    (measurable_pi_iff.2 fun i ↦ i.elim0).aemeasurable.prodMk hY
  have haux := condDualTotalCorrelationRV_eq_sum_cond_aux hX hZ0
  have hleft : condDualTotalCorrelationRV X Z0 P = condDualTotalCorrelationRV X Y P := by
    rw [condDualTotalCorrelationRV_def, condDualTotalCorrelationRV_def]
    have hY_eq : Y = (finZeroProdMeasurableEquiv α β) ∘ Z0 := rfl
    rw [hY_eq, condEntropyRVReal_comp_equiv_right (finZeroProdMeasurableEquiv α β)
      (AEMeasurable.of_eval hX) hZ0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let eDel := (MeasurableEquiv.refl ({k : Fin n // k ≠ j} → α)).prodCongr
      (finZeroProdMeasurableEquiv α β)
    have harg : (fun ω ↦ (deleteAt (fun i ↦ X i ω) j,
          (⇑(finZeroProdMeasurableEquiv α β) ∘ Z0) ω)) =
        eDel ∘ fun ω ↦ (deleteAt (fun i ↦ X i ω) j, Z0 ω) := rfl
    rw [harg]
    exact (condEntropyRVReal_comp_equiv_right eDel (hX j)
      ((AEMeasurable.of_eval fun k : {k : Fin n // k ≠ j} ↦ hX k.1).prodMk hZ0)).symm
  rw [← hleft, haux]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let eSuf := (MeasurableEquiv.refl (Fin (n - (k.1 + 1)) → α)).prodCongr
    (finZeroProdMeasurableEquiv α β).symm
  have harg : (fun ω ↦ (suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt, Z0 ω)) =
      eSuf ∘ fun ω ↦ (suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt, Y ω) := rfl
  exact condMutualInfoRVReal_comp_equiv_third eSuf (hX k)
    (AEMeasurable.of_eval fun j : Fin k.1 ↦ hX _)
    ((AEMeasurable.of_eval fun i ↦ hX _).prodMk hY) harg

/-- Conditional dual total correlation is nonnegative: $\mathrm{DTC}(\mathbf{X}^n \mid Y) \ge 0$. -/
theorem condDualTotalCorrelationRV_nonneg {n : ℕ} {X : Fin n → Ω → α} {Y : Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (hY : AEMeasurable Y P) :
    0 ≤ condDualTotalCorrelationRV X Y P := by
  rw [condDualTotalCorrelationRV_eq_sum_cond hX hY]
  refine Finset.sum_nonneg fun k _ ↦ condMutualInfoRVReal_nonneg (hX k)
    (AEMeasurable.of_eval fun j ↦ hX _)
    ((AEMeasurable.of_eval fun i ↦ hX _).prodMk hY)

/-- Sequential decomposition of Dual Total Correlation (Methods Eq. 27):
$\mathrm{DTC}(\mathbf{X}^n) = \sum_{k=0}^{n-1} I(X_k; \mathbf{X}^{<k} \mid \mathbf{X}_{>k})$. -/
theorem dualTotalCorrelationRV_eq_sum_cond {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    dualTotalCorrelationRV X P = ∑ k : Fin n,
      condMutualInfoRVReal (X k)
        (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω)
        (fun ω ↦ suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt) P := by
  have hunit : dualTotalCorrelationRV X P = condDualTotalCorrelationRV X (fun _ : Ω ↦ ()) P := by
    rw [dualTotalCorrelationRV_def, condDualTotalCorrelationRV_def,
      condEntropyRVReal_const_right () (AEMeasurable.of_eval hX)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have harg : (fun ω ↦ deleteAt (fun i ↦ X i ω) j) =
        (prodUnitMeasurableEquiv ({k : Fin n // k ≠ j} → α)) ∘
          fun ω ↦ (deleteAt (fun i ↦ X i ω) j, ()) := by funext ω; rfl
    rw [harg]
    exact condEntropyRVReal_comp_equiv_right
      (prodUnitMeasurableEquiv ({k : Fin n // k ≠ j} → α)) (hX j)
      ((AEMeasurable.of_eval fun k : {k : Fin n // k ≠ j} ↦ hX k.1).prodMk aemeasurable_const)
  rw [hunit, condDualTotalCorrelationRV_eq_sum_cond hX aemeasurable_const]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (fun ω ↦ (suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt, ())) =
      (prodUnitMeasurableEquiv (Fin (n - (k.1 + 1)) → α)).symm ∘
        fun ω ↦ suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt := by funext ω; rfl
  have hdom : AEMeasurable (fun ω ↦ suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt) P :=
    AEMeasurable.of_eval fun i ↦ hX _
  exact condMutualInfoRVReal_comp_equiv_third
    (prodUnitMeasurableEquiv (Fin (n - (k.1 + 1)) → α)).symm
    (hX k) (AEMeasurable.of_eval fun j : Fin k.1 ↦ hX _) hdom harg

/-- Dual total correlation is nonnegative: $\mathrm{DTC}(\mathbf{X}^n) \ge 0$. -/
theorem dualTotalCorrelationRV_nonneg {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    0 ≤ dualTotalCorrelationRV X P := by
  rw [dualTotalCorrelationRV_eq_sum_cond hX]
  refine Finset.sum_nonneg fun k _ ↦ condMutualInfoRVReal_nonneg (hX k)
    (AEMeasurable.of_eval fun j ↦ hX _)
    (AEMeasurable.of_eval fun i ↦ hX _)

/-- Co-information assembly-path decomposition of O-information (Methods Eq. 28):
$\Omega(\mathbf{X}^n) = \sum_{k=0}^{n-1} I(X_k; \mathbf{X}^{<k}; \mathbf{X}_{>k})$
(note the boundary terms $k = 0$ and $k = n-1$ vanish identically). -/
theorem oInfoRV_eq_sum_coInfo {n : ℕ} {X : Fin n → Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    oInfoRV X P = ∑ k : Fin n, coInfoRV (X k)
      (fun ω (j : Fin k.1) ↦ X ⟨j.1, j.isLt.trans k.isLt⟩ ω)
      (fun ω ↦ suffixVec (fun i ↦ X i ω) (k.1 + 1) k.isLt) P := by
  rw [oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX,
    totalCorrelationRV_eq_sum_prefix hX, dualTotalCorrelationRV_eq_sum_cond hX,
    ← Finset.sum_sub_distrib]
  rfl

/-- Conditional DTC decomposition of O-information (Methods Eq. 48): for $n = m + 1$,
$\Omega(\mathbf{X}^{m+1}) = \mathrm{TC}(\mathbf{X}^m) - \mathrm{DTC}(\mathbf{X}^m \mid X_m)$. -/
theorem oInfoRV_eq_totalCorrelation_init_sub_condDTC {m : ℕ} {X : Fin (m + 1) → Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    oInfoRV X P =
      totalCorrelationRV (fun (i : Fin m) ω ↦ X i.castSucc ω) P -
        condDualTotalCorrelationRV (fun (i : Fin m) ω ↦ X i.castSucc ω) (X (Fin.last m)) P := by
  let X' : Fin m → Ω → α := fun i ↦ X i.castSucc
  have hX' : ∀ i, AEMeasurable (X' i) P := fun i ↦ hX i.castSucc
  have htc : totalCorrelationRV X P = totalCorrelationRV X' P +
      (mutualInfoRV (X (Fin.last m)) (fun ω (j : Fin m) ↦ X' j ω) P).toReal := by
    rw [totalCorrelationRV_eq_sum_prefix hX, Fin.sum_univ_castSucc,
      totalCorrelationRV_eq_sum_prefix hX']
    rfl
  have hdtc : dualTotalCorrelationRV X P = condDualTotalCorrelationRV X' (X (Fin.last m)) P +
      (mutualInfoRV (X (Fin.last m)) (fun ω (j : Fin m) ↦ X' j ω) P).toReal := by
    rw [dualTotalCorrelationRV_eq_sum_cond hX, Fin.sum_univ_castSucc,
      condDualTotalCorrelationRV_eq_sum_cond hX' (hX (Fin.last m))]
    have hlast : condMutualInfoRVReal (X (Fin.last m))
        (fun ω (j : Fin m) ↦ X ⟨j.1, j.isLt.trans (Fin.last m).isLt⟩ ω)
        (fun ω ↦ suffixVec (fun i ↦ X i ω) (m + 1) (le_rfl)) P =
        (mutualInfoRV (X (Fin.last m)) (fun ω (j : Fin m) ↦ X' j ω) P).toReal := by
      have hconst : (fun ω ↦ suffixVec (fun i ↦ X i ω) (m + 1) (le_rfl)) =
          fun _ : Ω ↦ (fun i : Fin ((m + 1) - (m + 1)) ↦ Fin.elim0 (by simpa using i)) := by
        funext ω i; exact Fin.elim0 (by simpa using i)
      rw [condMutualInfoRVReal_def, hconst,
        condEntropyRVReal_const_right _ (hX (Fin.last m)),
        condEntropyRVReal_const_right _ (AEMeasurable.of_eval fun j : Fin m ↦ hX _),
        condEntropyRVReal_const_right _
          ((hX (Fin.last m)).prodMk (AEMeasurable.of_eval fun j : Fin m ↦ hX _)),
        toReal_mutualInfoRV_eq_add_sub_joint (hX (Fin.last m))
          (AEMeasurable.of_eval fun j : Fin m ↦ hX _)]
      rfl
    have hcast : ∀ j : Fin m,
        condMutualInfoRVReal (X j.castSucc)
          (fun ω (i : Fin j.1) ↦ X ⟨i.1, i.isLt.trans j.castSucc.isLt⟩ ω)
          (fun ω ↦ suffixVec (fun i ↦ X i ω) (j.1 + 1) j.castSucc.isLt) P =
        condMutualInfoRVReal (X' j)
          (fun ω (i : Fin j.1) ↦ X ⟨i.1, Nat.lt_succ_of_lt (i.isLt.trans j.isLt)⟩ ω)
          (fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, X (Fin.last m) ω)) P := by
      intro j
      have hjlt := j.2
      have hsuf_eq : (fun ω ↦ suffixVec (fun i ↦ X i ω) (j.1 + 1) j.castSucc.isLt) =
          (suffixCastSuccEquiv j α) ∘
            fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, X (Fin.last m) ω) := by
        funext ω i
        have hilt := i.2
        by_cases hi : i.1 < m - (j.1 + 1)
        · simp [suffixCastSuccEquiv, suffixVec, X', hi]
        · have heq_i : j.1 + 1 + i.1 = m := by omega
          simp only [Function.comp_apply, suffixCastSuccEquiv, MeasurableEquiv.coe_mk,
            Equiv.coe_fn_mk, suffixVec_apply, hi, ↓reduceDIte, Fin.last]
          congr 1
          exact Fin.ext heq_i
      have hdomS : AEMeasurable
          (fun ω ↦ (suffixVec (fun i ↦ X' i ω) (j.1 + 1) j.isLt, X (Fin.last m) ω)) P :=
        (AEMeasurable.of_eval fun i ↦ hX' _).prodMk (hX (Fin.last m))
      exact condMutualInfoRVReal_comp_equiv_third (suffixCastSuccEquiv j α)
        (hX' j) (AEMeasurable.of_eval fun i : Fin j.1 ↦ hX _) hdomS hsuf_eq
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Finset.sum_congr rfl fun j _ ↦ hcast j, hlast]
    rfl
  rw [oInfoRV_eq_totalCorrelation_sub_dualTotalCorrelation hX, htc, hdtc]
  ring

end CoreIdentities

section PMFModels

variable {n : ℕ} {α : Type*} [Fintype α]

/-- Total correlation $\mathrm{TC}(p)$ of a joint probability mass function on `Fin n → α`. -/
def totalCorrelationPMF (p : PMF (Fin n → α)) : ℝ :=
  (∑ j : Fin n, pmfShannonEntropyReal (p.map fun x ↦ x j)) - pmfShannonEntropyReal p

/-- Definitional unfolding of `totalCorrelationPMF`. -/
lemma totalCorrelationPMF_def (p : PMF (Fin n → α)) :
    totalCorrelationPMF p =
      (∑ j : Fin n, pmfShannonEntropyReal (p.map fun x ↦ x j)) - pmfShannonEntropyReal p := rfl

/-- O-information $\Omega(p)$ of a joint probability mass function on `Fin n → α` (Eq. 1). -/
def oInfoPMF (p : PMF (Fin n → α)) : ℝ :=
  ((n : ℝ) - 2) * pmfShannonEntropyReal p +
    ∑ j : Fin n, (pmfShannonEntropyReal (p.map fun x ↦ x j) -
      pmfShannonEntropyReal (p.map fun x ↦ deleteAt x j))

/-- Definitional unfolding of `oInfoPMF`. -/
lemma oInfoPMF_def (p : PMF (Fin n → α)) :
    oInfoPMF p = ((n : ℝ) - 2) * pmfShannonEntropyReal p +
      ∑ j : Fin n, (pmfShannonEntropyReal (p.map fun x ↦ x j) -
        pmfShannonEntropyReal (p.map fun x ↦ deleteAt x j)) := rfl

/-- On discrete measurable singleton alphabets, `oInfoRV` under `p.toMeasure` equals
`oInfoPMF p`. -/
theorem oInfoRV_toMeasure_eq_oInfoPMF [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF (Fin n → α)) :
    oInfoRV (fun (j : Fin n) (x : Fin n → α) ↦ x j) p.toMeasure = oInfoPMF p := by
  rw [oInfoRV_def, oInfoPMF_def, jointEntropyRV_def, shannonEntropyRVReal_def, Fintype.card_fin,
    show p.toMeasure.map (fun (x : Fin n → α) (j : Fin n) ↦ x j) = p.toMeasure by simp,
    shannonEntropyReal_toMeasure]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [shannonEntropyRVReal_def,
    PMF.toMeasure_map (f := fun x : Fin n → α ↦ x j) p Measurable.of_discrete,
    shannonEntropyReal_toMeasure,
    shannonEntropyRVReal_def,
    PMF.toMeasure_map (f := fun x : Fin n → α ↦ deleteAt x j) p Measurable.of_discrete,
    shannonEntropyReal_toMeasure]

/-- Spin value `±1` associated with a Boolean spin `b : Bool`. -/
def spinSign (b : Bool) : ℝ := if b then 1 else -1

/-- Unnormalized Gibbs weight $\exp(J_{12} x_1 x_2 + J_{13} x_1 x_3 + J_{23} x_2 x_3)$ of the
three-spin zero-field Ising model (Appendix A, Eq. A1). -/
def isingThreeWeight (J12 J13 J23 : ℝ) (x : Fin 3 → Bool) : ℝ :=
  Real.exp (J12 * spinSign (x 0) * spinSign (x 1) +
    J13 * spinSign (x 0) * spinSign (x 2) +
    J23 * spinSign (x 1) * spinSign (x 2))

/-- Three-spin zero-field pairwise Ising distribution
$p(\mathbf{x}) \propto \exp(\sum_{i < j} J_{ij} x_i x_j)$ (Appendix A, Eq. A1). -/
def isingThreePMF (J12 J13 J23 : ℝ) : PMF (Fin 3 → Bool) :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal (isingThreeWeight J12 J13 J23 x /
      ∑ y : Fin 3 → Bool, isingThreeWeight J12 J13 J23 y))
    (by
      have hpos : ∀ y : Fin 3 → Bool, 0 < isingThreeWeight J12 J13 J23 y :=
        fun y ↦ Real.exp_pos _
      have hsum_pos : 0 < ∑ y : Fin 3 → Bool, isingThreeWeight J12 J13 J23 y :=
        Finset.sum_pos (fun y _ ↦ hpos y) Finset.univ_nonempty
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (hpos x).le hsum_pos.le),
        ← Finset.sum_div, div_self hsum_pos.ne', ENNReal.ofReal_one])

end PMFModels

end Papers.arxiv_2610_03764
