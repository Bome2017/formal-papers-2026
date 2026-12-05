module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Soft GRAND under Channel
   Switching and Drift", arXiv:2608.22685 (v2), https://arxiv.org/abs/2608.22685. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs

/-!
# Soft GRAND Model, Query Rank Control, and Random-Subset Collision Probabilities

Formalizes Section I and Section II of Behrooz Razeghi,
*Soft GRAND under Channel Switching and Drift* (`arXiv:2608.22685v2`):

1. **Positive part and finite Abelian group correction model**:
   - `posPart` ($[x]^+ = \max(x, 0)$) and subadditivity / absolute-value bounds.
   - Componentwise group subtraction bijection `correctionEquiv` ($x \mapsto e = x \ominus h_n(r)$)
     and inverse `candidateWord` ($e \mapsto h_n(r) \oplus e$) on
     $\mathcal{A}^n = \mathrm{Fin}\,n \to A$.
   - Matched correction posterior `correctionPosterior` under uniform
     auxiliary prior $X \sim \mathrm{Unif}(\mathcal{A}^n)$, its normalization, and the equivalence
     between ordering candidate corrections by nonincreasing posterior and ordering candidate
     codewords by nonincreasing likelihood.
2. **Deterministic tie-broken query rank and rank–mass / rank–mismatch bounds**:
   - Canonical nonincreasing query rank `queryRank` ($G_Q(e \mid r)$) with deterministic tie
     breaking via `Fintype.equivFin`, its bijectivity onto $\{1, \dots, |\mathcal{A}^n|\}$, and the
     rank–mass inequality `queryRank_mul_le_one`.
   - Matched posterior self-information `selfInfo` ($J_{b,n} = -\log_a p_{b,n}(e \mid r)$) and
     positive log-posterior mismatch `posLogMismatch`
     ($\Delta_{b,n}^+ = [\log_a(p_{b,n}(e \mid r) / Q_{b,n}(e \mid r))]^+$).
   - Log-rank interface inequality `logb_queryRank_le_selfInfo_add_posLogMismatch`.
3. **Random-subset codebook ensemble and exact collision / false-acceptance probabilities**:
   - Exact conditional random-subset GRANDAB decoding-error probability `subEnsembleErrProb`
     ($P_{\mathrm{e}}^{\mathrm{sub}}(d; \tau)$).
   - Number of queried non-transmitted corrections `queriedBefore`
     ($s(d, \tau) = \min(d - 1, \tau)$)
     and exact conditional false-acceptance probability `subEnsembleFalseProb`
     ($P_{\mathrm{false}}^{\mathrm{sub}}(d; \tau)$).
   - Exact combinatorial identification of `subEnsembleErrProb` and `subEnsembleFalseProb` with
     uniform averages over $M_n$-subset codebooks $\mathcal{C}_n \subset \mathcal{A}^n$ containing
     the transmitted word, together with the upper bound
     $P_{\mathrm{false}}^{\mathrm{sub}}(d; \tau) \le \min\{1, (M_n - 1)s(d, \tau)/(N - 1)\}$.

## Main declarations

- `Papers.arxiv_2608_22685.posPart`
- `Papers.arxiv_2608_22685.correctionWord`, `Papers.arxiv_2608_22685.candidateWord`,
  `Papers.arxiv_2608_22685.correctionEquiv`
- `Papers.arxiv_2608_22685.correctionPosterior`,
  `Papers.arxiv_2608_22685.sum_correctionPosterior_eq_one`,
  `Papers.arxiv_2608_22685.correctionPosterior_le_iff_likelihood_le`
- `Papers.arxiv_2608_22685.queryRank`, `Papers.arxiv_2608_22685.queryRank_mul_le_one`,
  `Papers.arxiv_2608_22685.selfInfo`, `Papers.arxiv_2608_22685.posLogMismatch`,
  `Papers.arxiv_2608_22685.logb_queryRank_le_selfInfo_add_posLogMismatch`
- `Papers.arxiv_2608_22685.subEnsembleErrProb`, `Papers.arxiv_2608_22685.queriedBefore`,
  `Papers.arxiv_2608_22685.subEnsembleFalseProb`,
  `Papers.arxiv_2608_22685.subEnsembleFalseProb_le_min`,
  `Papers.arxiv_2608_22685.card_codebooksContaining_noFalseAccept`,
  `Papers.arxiv_2608_22685.subEnsembleFalseProb_eq_card_ratio`,
  `Papers.arxiv_2608_22685.subEnsembleErrProb_eq_card_ratio`

## Source correspondence

- `\label{eq:intro-interface}` (`main_arXiv_v2.tex:75`):
  `logb_queryRank_le_selfInfo_add_posLogMismatch`.
- `\label{eq:posterior}` (`main_arXiv_v2.tex:110`):
  `correctionPosterior`, `sum_correctionPosterior_eq_one`,
  `correctionPosterior_le_iff_likelihood_le`.
- `\label{eq:rankmass}` (`main_arXiv_v2.tex:119`):
  `queryRank`, `queryRank_mul_le_one`, `rank_mul_le_one_of_le_card_ge`.
- `\label{eq:exactcollision}` (`main_arXiv_v2.tex:132`):
  `subEnsembleErrProb`, `subEnsembleErrProb_eq_card_ratio`.
- `\label{eq:falseexact}` (`main_arXiv_v2.tex:141`):
  `queriedBefore`, `subEnsembleFalseProb`, `subEnsembleFalseProb_eq_card_ratio`,
  `subEnsembleFalseProb_le_min`.
- `\label{eq:mismatch}` (`main_arXiv_v2.tex:158`):
  `selfInfo`, `posLogMismatch`.
- `\label{eq:rank-mismatch}` (`main_arXiv_v2.tex:165`):
  `logb_queryRank_le_selfInfo_add_posLogMismatch`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2608_22685

/-! ### 1. Positive part operator $[x]^+$ -/

section PosPart

/-- Positive part $[x]^+ = \max(x, 0)$ of a real number. -/
@[expose] def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := rfl

/-- The positive part `[x]^+` is always nonnegative. -/
@[simp] theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

/-- Every real number `x` is bounded above by its positive part `[x]^+`. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

/-- At zero, `[0]^+ = 0`. -/
@[simp, grind =] theorem posPart_zero : posPart 0 = 0 := max_self 0

/-- When `0 ≤ x`, `[x]^+ = x`. -/
theorem posPart_eq_self {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

/-- When `x ≤ 0`, `[x]^+ = 0`. -/
theorem posPart_eq_zero {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

/-- The positive part is bounded above by the absolute value: `[x]^+ ≤ |x|`. -/
theorem posPart_le_abs (x : ℝ) : posPart x ≤ |x| := max_le (le_abs_self x) (abs_nonneg x)

/-- Subadditivity of `posPart`: `[x + y]^+ ≤ [x]^+ + [y]^+`. -/
theorem posPart_add_le (x y : ℝ) : posPart (x + y) ≤ posPart x + posPart y :=
  max_le (add_le_add (le_posPart x) (le_posPart y))
    (add_nonneg (posPart_nonneg x) (posPart_nonneg y))

/-- Finite-sum subadditivity of `posPart`: `[\sum_{i \in s} f(i)]^+ ≤ \sum_{i \in s} [f(i)]^+`. -/
theorem posPart_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    posPart (∑ i ∈ s, f i) ≤ ∑ i ∈ s, posPart (f i) :=
  max_le (Finset.sum_le_sum fun i _ ↦ le_posPart (f i))
    (Finset.sum_nonneg fun i _ ↦ posPart_nonneg (f i))

/-- Finite-sum absolute-value bound `[∑_{i ∈ s} f(i)]^+ ≤ ∑_{i ∈ s} |f(i)|`. -/
theorem posPart_sum_le_sum_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    posPart (∑ i ∈ s, f i) ≤ ∑ i ∈ s, |f i| :=
  (posPart_sum_le s f).trans (Finset.sum_le_sum fun i _ ↦ posPart_le_abs (f i))

end PosPart

/-! ### 2. Finite Abelian group correction bijection and matched correction posterior -/

section CorrectionPosterior

variable {A R : Type*} [AddCommGroup A] {n : ℕ}

/-- Correction word $e = x \ominus h_n(r)$ induced by transmitted word `x : Fin n → A` and
deterministic reference decision `h r : Fin n → A`. -/
def correctionWord (h : R → (Fin n → A)) (r : R) (x : Fin n → A) : Fin n → A := x - h r

/-- Definitional unfolding of `correctionWord`. -/
lemma correctionWord_def (h : R → (Fin n → A)) (r : R) (x : Fin n → A) :
    correctionWord h r x = x - h r := by rfl

/-- Candidate codeword $x = h_n(r) \oplus e$ reconstructed from reference decision `h r` and
candidate correction `e : Fin n → A`. -/
def candidateWord (h : R → (Fin n → A)) (r : R) (e : Fin n → A) : Fin n → A := h r + e

/-- Definitional unfolding of `candidateWord`. -/
lemma candidateWord_def (h : R → (Fin n → A)) (r : R) (e : Fin n → A) :
    candidateWord h r e = h r + e := by rfl

/-- For each observation `r`, the mapping $x \mapsto e = x \ominus h_n(r)$ is a bijection on
$\mathcal{A}^n = \mathrm{Fin}\,n \to A$ with inverse $e \mapsto h_n(r) \oplus e$. -/
def correctionEquiv (h : R → (Fin n → A)) (r : R) : (Fin n → A) ≃ (Fin n → A) where
  toFun := correctionWord h r
  invFun := candidateWord h r
  left_inv x := by simp [correctionWord, candidateWord]
  right_inv e := by simp [correctionWord, candidateWord]

@[simp, grind =] theorem correctionEquiv_apply (h : R → (Fin n → A)) (r : R) (x : Fin n → A) :
    correctionEquiv h r x = x - h r := by rfl

@[simp, grind =] theorem correctionEquiv_symm_apply (h : R → (Fin n → A)) (r : R) (e : Fin n → A) :
    (correctionEquiv h r).symm e = h r + e := by rfl

variable [Fintype A]

/-- Matched correction posterior under uniform auxiliary prior
$X \sim \mathrm{Unif}(\mathcal{A}^n)$:
$$p_{b,n}(e \mid r) = \frac{w_{b,n}(r \mid h_n(r) \oplus e)}
  {\sum_{u \in \mathcal{A}^n} w_{b,n}(r \mid h_n(r) \oplus u)}.$$ -/
def correctionPosterior (w : (Fin n → A) → R → ℝ) (h : R → (Fin n → A))
    (r : R) (e : Fin n → A) : ℝ :=
  w (h r + e) r / ∑ u : Fin n → A, w (h r + u) r

/-- Definitional unfolding of `correctionPosterior`. -/
lemma correctionPosterior_def (w : (Fin n → A) → R → ℝ) (h : R → (Fin n → A))
    (r : R) (e : Fin n → A) :
    correctionPosterior w h r e = w (h r + e) r / ∑ u : Fin n → A, w (h r + u) r := by rfl

/-- Because $u \mapsto h_n(r) \oplus u$ is a bijection on $\mathcal{A}^n$, the normalization
denominator $\sum_{u \in \mathcal{A}^n} w(h_n(r) \oplus u, r)$ equals
$\sum_{x \in \mathcal{A}^n} w(x, r)$. -/
theorem sum_candidateWord_likelihood_eq (w : (Fin n → A) → R → ℝ) (h : R → (Fin n → A)) (r : R) :
    (∑ u : Fin n → A, w (h r + u) r) = ∑ x : Fin n → A, w x r :=
  Equiv.sum_comp (correctionEquiv h r).symm fun x ↦ w x r

/-- Nonnegativity of `correctionPosterior` when the channel density `w` is nonnegative. -/
theorem correctionPosterior_nonneg {w : (Fin n → A) → R → ℝ} (h : R → (Fin n → A)) {r : R}
    (hw : ∀ x, 0 ≤ w x r) (e : Fin n → A) :
    0 ≤ correctionPosterior w h r e :=
  div_nonneg (hw (h r + e)) (Finset.sum_nonneg fun u _ ↦ hw (h r + u))

/-- Normalization of `correctionPosterior`: when the marginal denominator is strictly positive,
$\sum_{e \in \mathcal{A}^n} p_{b,n}(e \mid r) = 1$. -/
theorem sum_correctionPosterior_eq_one {w : (Fin n → A) → R → ℝ} (h : R → (Fin n → A)) {r : R}
    (hpos : 0 < ∑ u : Fin n → A, w (h r + u) r) :
    (∑ e : Fin n → A, correctionPosterior w h r e) = 1 := by
  simp_rw [correctionPosterior_def, ← Finset.sum_div]; exact div_self hpos.ne'

/-- When the marginal denominator is strictly positive, `correctionPosterior w h r e` is strictly
positive if and only if the likelihood `w (h r + e) r` is strictly positive. -/
theorem correctionPosterior_pos_iff {w : (Fin n → A) → R → ℝ} (h : R → (Fin n → A)) {r : R}
    (hpos : 0 < ∑ u : Fin n → A, w (h r + u) r) (e : Fin n → A) :
    0 < correctionPosterior w h r e ↔ 0 < w (h r + e) r :=
  div_pos_iff_of_pos_right hpos

/-- Ordering candidate corrections by nonincreasing `correctionPosterior` is equivalent to
ordering the corresponding candidate codewords $h_n(r) \oplus e$ by nonincreasing likelihood
`w (h r + e) r`, because the denominator in `\eqref{eq:posterior}` is independent of `e`. -/
theorem correctionPosterior_le_iff_likelihood_le {w : (Fin n → A) → R → ℝ}
    (h : R → (Fin n → A)) {r : R}
    (hpos : 0 < ∑ u : Fin n → A, w (h r + u) r) (e₁ e₂ : Fin n → A) :
    correctionPosterior w h r e₁ ≤ correctionPosterior w h r e₂ ↔
      w (h r + e₁) r ≤ w (h r + e₂) r :=
  div_le_div_iff_of_pos_right hpos

end CorrectionPosterior

/-! ### 3. Deterministic tie-broken query rank and rank–mass / rank–mismatch inequalities -/

section QueryRank

variable {E : Type*} [Fintype E]

/-- Deterministic nonincreasing query-order precedence relation on a finite candidate space `E`
for query score `Q : E → ℝ`: candidate `u` is queried at or before `e` if `Q e < Q u`, or if
`Q e = Q u` and `u` precedes or equals `e` under `Fintype.equivFin E`. -/
def queryPrecedes (Q : E → ℝ) (u e : E) : Prop :=
  Q e < Q u ∨ (Q e = Q u ∧ Fintype.equivFin E u ≤ Fintype.equivFin E e)

/-- Definitional unfolding of `queryPrecedes`. -/
lemma queryPrecedes_def (Q : E → ℝ) (u e : E) :
    queryPrecedes Q u e =
      (Q e < Q u ∨ (Q e = Q u ∧ Fintype.equivFin E u ≤ Fintype.equivFin E e)) := by rfl

/-- Reflexivity of `queryPrecedes`. -/
theorem queryPrecedes_refl (Q : E → ℝ) (e : E) : queryPrecedes Q e e := Or.inr ⟨rfl, le_rfl⟩

/-- Every candidate `u` preceding or equal to `e` in the query order has score `Q e ≤ Q u`. -/
theorem le_of_queryPrecedes {Q : E → ℝ} {u e : E} (h : queryPrecedes Q u e) : Q e ≤ Q u := by
  rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-- Antisymmetry of `queryPrecedes`. -/
theorem queryPrecedes_antisymm {Q : E → ℝ} {u e : E}
    (h₁ : queryPrecedes Q u e) (h₂ : queryPrecedes Q e u) : u = e := by
  rcases h₁ with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases h₂ with hlt₂ | ⟨heq₂, hle₂⟩
  · exact False.elim ((lt_asymm hlt₁ hlt₂).elim)
  · exact False.elim ((ne_of_lt hlt₁ heq₂.symm).elim)
  · exact False.elim ((ne_of_lt hlt₂ heq₁.symm).elim)
  · exact (Fintype.equivFin E).injective (le_antisymm hle₁ hle₂)

/-- Transitivity of `queryPrecedes`. -/
theorem queryPrecedes_trans {Q : E → ℝ} {u v e : E}
    (h₁ : queryPrecedes Q u v) (h₂ : queryPrecedes Q v e) : queryPrecedes Q u e := by
  rcases h₁ with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases h₂ with hlt₂ | ⟨heq₂, hle₂⟩
  · exact Or.inl (lt_trans hlt₂ hlt₁)
  · exact Or.inl (heq₂ ▸ hlt₁)
  · exact Or.inl (heq₁.symm ▸ hlt₂)
  · exact Or.inr ⟨heq₂.trans heq₁, le_trans hle₁ hle₂⟩

/-- Totality of `queryPrecedes`. -/
theorem queryPrecedes_total (Q : E → ℝ) (u e : E) :
    queryPrecedes Q u e ∨ queryPrecedes Q e u := by
  rcases lt_trichotomy (Q e) (Q u) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (Fintype.equivFin E u) (Fintype.equivFin E e) with hle | hle
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
  · exact Or.inr (Or.inl hgt)

/-- The finite set of candidates queried at or before `e` under `Q`. -/
def queryPrefixFinset (Q : E → ℝ) (e : E) : Finset E :=
  have _ : DecidablePred (fun u ↦ queryPrecedes Q u e) := Classical.decPred _
  Finset.univ.filter fun u ↦ queryPrecedes Q u e

/-- Membership in `queryPrefixFinset Q e` is equivalent to `queryPrecedes Q u e`. -/
@[simp, grind =] theorem mem_queryPrefixFinset {Q : E → ℝ} {u e : E} :
    u ∈ queryPrefixFinset Q e ↔ queryPrecedes Q u e := by simp [queryPrefixFinset]

/-- Query rank $G_Q(e)$ assigned to candidate `e : E` when `E` is queried in nonincreasing order
of `Q` with deterministic tie breaking. -/
def queryRank (Q : E → ℝ) (e : E) : ℕ := (queryPrefixFinset Q e).card

/-- Definitional unfolding of `queryRank`. -/
lemma queryRank_def (Q : E → ℝ) (e : E) : queryRank Q e = (queryPrefixFinset Q e).card := by rfl

/-- Every candidate `e : E` has query rank `1 ≤ queryRank Q e`. -/
theorem one_le_queryRank (Q : E → ℝ) (e : E) : 1 ≤ queryRank Q e :=
  Finset.card_pos.mpr ⟨e, mem_queryPrefixFinset.mpr (queryPrecedes_refl Q e)⟩

/-- Every candidate `e : E` has query rank `queryRank Q e > 0`. -/
theorem queryRank_pos (Q : E → ℝ) (e : E) : 0 < queryRank Q e := one_le_queryRank Q e

/-- Every candidate `e : E` has query rank at most `Fintype.card E`. -/
theorem queryRank_le_card (Q : E → ℝ) (e : E) : queryRank Q e ≤ Fintype.card E :=
  Finset.card_le_univ _

/-- If `u` precedes or equals `e` in the query order, then `queryPrefixFinset Q u ⊆
queryPrefixFinset Q e`. -/
theorem queryPrefixFinset_subset_of_queryPrecedes {Q : E → ℝ} {u e : E}
    (h : queryPrecedes Q u e) : queryPrefixFinset Q u ⊆ queryPrefixFinset Q e := fun _ hw ↦
  mem_queryPrefixFinset.mpr (queryPrecedes_trans (mem_queryPrefixFinset.mp hw) h)

/-- Monotonicity of `queryRank` with respect to `queryPrecedes`. -/
theorem queryRank_le_of_queryPrecedes {Q : E → ℝ} {u e : E} (h : queryPrecedes Q u e) :
    queryRank Q u ≤ queryRank Q e :=
  Finset.card_le_card (queryPrefixFinset_subset_of_queryPrecedes h)

/-- Strict monotonicity of `queryRank`: if `queryPrecedes Q u e` and `u ≠ e`, then
`queryRank Q u < queryRank Q e`. -/
theorem queryRank_lt_of_queryPrecedes_of_ne {Q : E → ℝ} {u e : E}
    (h : queryPrecedes Q u e) (hne : u ≠ e) : queryRank Q u < queryRank Q e := by
  refine Finset.card_lt_card ⟨queryPrefixFinset_subset_of_queryPrecedes h, fun hsub ↦ ?_⟩
  exact hne (queryPrecedes_antisymm h
    (mem_queryPrefixFinset.mp (hsub (mem_queryPrefixFinset.mpr (queryPrecedes_refl Q e)))))

/-- If `Q e < Q u`, then `u` is queried strictly before `e`: `queryRank Q u < queryRank Q e`. -/
theorem queryRank_lt_of_lt {Q : E → ℝ} {u e : E} (h : Q e < Q u) :
    queryRank Q u < queryRank Q e :=
  queryRank_lt_of_queryPrecedes_of_ne (Or.inl h) (fun heq ↦ h.ne' (congrArg Q heq))

/-- Exact equivalence between `queryPrecedes` and `queryRank` order. -/
theorem queryRank_le_iff_queryPrecedes (Q : E → ℝ) (u e : E) :
    queryRank Q u ≤ queryRank Q e ↔ queryPrecedes Q u e := by
  refine ⟨fun hle ↦ ?_, queryRank_le_of_queryPrecedes⟩
  rcases queryPrecedes_total Q u e with h | h
  · exact h
  · by_cases hne : e = u
    · subst hne; exact queryPrecedes_refl Q e
    · exact False.elim ((not_lt_of_ge hle (queryRank_lt_of_queryPrecedes_of_ne h hne)).elim)

/-- Injectivity of `queryRank Q`: distinct candidates receive distinct query ranks. -/
theorem queryRank_injective (Q : E → ℝ) : Function.Injective (queryRank Q) := fun u e heq ↦
  queryPrecedes_antisymm ((queryRank_le_iff_queryPrecedes Q u e).mp heq.le)
    ((queryRank_le_iff_queryPrecedes Q e u).mp heq.ge)

/-- Strict rank comparison `queryRank Q u < queryRank Q e` holds if and only if `u ∈
queryPrefixFinset Q e` and `u ≠ e`. -/
theorem queryRank_lt_iff (Q : E → ℝ) (u e : E) :
    queryRank Q u < queryRank Q e ↔ queryPrecedes Q u e ∧ u ≠ e :=
  ⟨fun hlt ↦ ⟨(queryRank_le_iff_queryPrecedes Q u e).mp hlt.le,
    fun heq ↦ hlt.ne (congrArg (queryRank Q) heq)⟩,
    fun ⟨h, hne⟩ ↦ queryRank_lt_of_queryPrecedes_of_ne h hne⟩

/-- **Rank–mass inequality**: for any nonnegative distribution `Q : E → ℝ`
with total mass $\sum_{u \in E} Q(u) \le 1$, every candidate `e : E` satisfies
$$G_Q(e) \, Q(e) \le 1.$$ -/
theorem queryRank_mul_le_one {Q : E → ℝ} (hQ_nonneg : ∀ u, 0 ≤ Q u)
    (hQ_sum : (∑ u : E, Q u) ≤ 1) (e : E) :
    (queryRank Q e : ℝ) * Q e ≤ 1 := by
  calc
    (queryRank Q e : ℝ) * Q e
      = ∑ _u ∈ queryPrefixFinset Q e, Q e := by
          rw [Finset.sum_const, nsmul_eq_mul, queryRank_def]
    _ ≤ ∑ u ∈ queryPrefixFinset Q e, Q u :=
          Finset.sum_le_sum fun u hu ↦ le_of_queryPrecedes (mem_queryPrefixFinset.mp hu)
    _ ≤ ∑ u : E, Q u := Finset.sum_le_univ_sum_of_nonneg hQ_nonneg
    _ ≤ 1 := hQ_sum

/-- General rank–mass inequality for any integer rank `d : ℕ` satisfying
`d ≤ (Finset.univ.filter (fun u ↦ Q e ≤ Q u)).card` (covering any tie-breaking rule). -/
theorem rank_mul_le_one_of_le_card_ge {Q : E → ℝ} (hQ_nonneg : ∀ u, 0 ≤ Q u)
    (hQ_sum : (∑ u : E, Q u) ≤ 1) (e : E) {d : ℕ}
    (hd : d ≤ (Finset.univ.filter fun u : E ↦ Q e ≤ Q u).card) :
    (d : ℝ) * Q e ≤ 1 := by
  calc
    (d : ℝ) * Q e
      ≤ ((Finset.univ.filter fun u : E ↦ Q e ≤ Q u).card : ℝ) * Q e :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (hQ_nonneg e)
    _ = ∑ _u ∈ Finset.univ.filter (fun u : E ↦ Q e ≤ Q u), Q e := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ Finset.univ.filter (fun u : E ↦ Q e ≤ Q u), Q u :=
          Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u : E, Q u := Finset.sum_le_univ_sum_of_nonneg hQ_nonneg
    _ ≤ 1 := hQ_sum

end QueryRank

section SelfInfoAndMismatch

variable {E : Type*}

/-- Matched posterior self-information in base `a`:
$$J(e) = -\log_a p(e).$$ -/
def selfInfo (a : ℝ) (p : E → ℝ) (e : E) : ℝ := -Real.logb a (p e)

/-- Definitional unfolding of `selfInfo`. -/
lemma selfInfo_def (a : ℝ) (p : E → ℝ) (e : E) : selfInfo a p e = -Real.logb a (p e) := by rfl

/-- Positive log-posterior mismatch in base `a`:
$$\Delta^+(e) = \left[\log_a \frac{p(e)}{Q(e)}\right]^+.$$ -/
def posLogMismatch (a : ℝ) (p Q : E → ℝ) (e : E) : ℝ := posPart (Real.logb a (p e / Q e))

/-- Definitional unfolding of `posLogMismatch`. -/
lemma posLogMismatch_def (a : ℝ) (p Q : E → ℝ) (e : E) :
    posLogMismatch a p Q e = posPart (Real.logb a (p e / Q e)) := by rfl

/-- The positive log-posterior mismatch is always nonnegative. -/
@[simp] theorem posLogMismatch_nonneg (a : ℝ) (p Q : E → ℝ) (e : E) :
    0 ≤ posLogMismatch a p Q e := posPart_nonneg _

/-- When `Q = p`, the positive log-posterior mismatch vanishes. -/
@[simp, grind =] theorem posLogMismatch_self (a : ℝ) (p : E → ℝ) (e : E) :
    posLogMismatch a p p e = 0 := by
  rw [posLogMismatch_def]; by_cases hpe : p e = 0 <;> [simp [hpe]; simp [div_self hpe]]

variable [Fintype E]

/-- **Rank–mismatch interface inequality**:
for base `1 < a`, any nonnegative query distribution `Q` with $\sum_{u \in E} Q(u) \le 1$, and
any candidate `e` with `0 < p e` and `0 < Q e`,
$$\log_a G_Q(e) \le -\log_a p(e) + \left[\log_a \frac{p(e)}{Q(e)}\right]^+
  = J(e) + \Delta^+(e).$$ -/
theorem logb_queryRank_le_selfInfo_add_posLogMismatch {a : ℝ} (ha : 1 < a)
    {p Q : E → ℝ} (hQ_nonneg : ∀ u, 0 ≤ Q u) (hQ_sum : (∑ u : E, Q u) ≤ 1)
    {e : E} (hpe : 0 < p e) (hQe : 0 < Q e) :
    Real.logb a (queryRank Q e) ≤ selfInfo a p e + posLogMismatch a p Q e := by
  have hrank_pos : (0 : ℝ) < (queryRank Q e : ℝ) := Nat.cast_pos.mpr (queryRank_pos Q e)
  have hrm : (queryRank Q e : ℝ) ≤ (Q e)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hQe]; exact queryRank_mul_le_one hQ_nonneg hQ_sum e
  have hlog_le : Real.logb a (queryRank Q e) ≤ -Real.logb a (Q e) := by
    calc
      Real.logb a (queryRank Q e) ≤ Real.logb a (Q e)⁻¹ :=
        (Real.logb_le_logb ha hrank_pos (inv_pos.mpr hQe)).mpr hrm
      _ = -Real.logb a (Q e) := Real.logb_inv a (Q e)
  have hdecomp : -Real.logb a (Q e) = -Real.logb a (p e) + Real.logb a (p e / Q e) := by
    rw [Real.logb_div hpe.ne' hQe.ne']; ring
  rw [selfInfo_def, posLogMismatch_def]; linarith [le_posPart (Real.logb a (p e / Q e))]

end SelfInfoAndMismatch

/-! ### 4. Random-subset codebook ensemble and exact collision / false-acceptance probabilities -/

section RandomSubsetCollision

/-- Exact conditional ensemble-averaged GRANDAB decoding-error probability
(`P_{\mathrm{e}}^{\mathrm{sub}}(d; \tau)`) for ambient space size `N`,
codebook size `M`, realized correction rank `d`, and query budget `τ`:
$$P_{\mathrm{e}}^{\mathrm{sub}}(d; \tau) =
\begin{cases}
  1 - \dfrac{\binom{N - d}{M - 1}}{\binom{N - 1}{M - 1}}, & d \le \tau, \\[1mm]
  1, & d > \tau.
\end{cases}$$ -/
def subEnsembleErrProb (N M d τ : ℕ) : ℝ :=
  if d ≤ τ then 1 - ((N - d).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ) else 1

/-- Definitional unfolding of `subEnsembleErrProb`. -/
lemma subEnsembleErrProb_def (N M d τ : ℕ) :
    subEnsembleErrProb N M d τ =
      if d ≤ τ then 1 - ((N - d).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ) else 1 := by rfl

/-- When `d ≤ τ`, `subEnsembleErrProb N M d τ` evaluates to the collision probability
$1 - \binom{N - d}{M - 1} / \binom{N - 1}{M - 1}$. -/
theorem subEnsembleErrProb_of_le {N M d τ : ℕ} (hd : d ≤ τ) :
    subEnsembleErrProb N M d τ =
      1 - ((N - d).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ) := by
  simp [subEnsembleErrProb_def, hd]

/-- When `τ < d`, GRANDAB abandons before reaching the true correction and
`subEnsembleErrProb N M d τ = 1`. -/
theorem subEnsembleErrProb_of_gt {N M d τ : ℕ} (hd : τ < d) :
    subEnsembleErrProb N M d τ = 1 := by simp [subEnsembleErrProb_def, not_le.mpr hd]

/-- Number of queried non-transmitted candidate corrections preceding either the true correction
of rank `d` or abandonment after `τ` queries: $s(d, \tau) = \min(d - 1, \tau)$. -/
def queriedBefore (d τ : ℕ) : ℕ := min (d - 1) τ

/-- Definitional unfolding of `queriedBefore`. -/
lemma queriedBefore_def (d τ : ℕ) : queriedBefore d τ = min (d - 1) τ := by rfl

/-- When `d ≤ τ`, `s(d, τ) = d - 1`. -/
theorem queriedBefore_of_le {d τ : ℕ} (hd : d ≤ τ) : queriedBefore d τ = d - 1 :=
  Nat.min_eq_left (Nat.sub_le_of_le_add (hd.trans (Nat.le_add_right τ 1)))

/-- When `d ≤ τ`, `s(d, τ) = d - 1 ≤ τ - 1`. -/
theorem queriedBefore_le_sub_one_of_le {d τ : ℕ} (hd : d ≤ τ) :
    queriedBefore d τ ≤ τ - 1 := by
  rw [queriedBefore_of_le hd]; exact Nat.sub_le_sub_right hd 1

/-- Always `s(d, τ) ≤ d - 1`. -/
theorem queriedBefore_le_pred (d τ : ℕ) : queriedBefore d τ ≤ d - 1 := Nat.min_le_left (d - 1) τ

/-- Always `s(d, τ) ≤ τ`. -/
theorem queriedBefore_le_budget (d τ : ℕ) : queriedBefore d τ ≤ τ := Nat.min_le_right (d - 1) τ

/-- Exact conditional ensemble-averaged false-acceptance probability
(`P_{\mathrm{false}}^{\mathrm{sub}}(d; \tau)`):
$$P_{\mathrm{false}}^{\mathrm{sub}}(d; \tau)
  = 1 - \frac{\binom{N - 1 - s(d, \tau)}{M - 1}}{\binom{N - 1}{M - 1}}.$$ -/
def subEnsembleFalseProb (N M d τ : ℕ) : ℝ :=
  1 - ((N - 1 - queriedBefore d τ).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ)

/-- Definitional unfolding of `subEnsembleFalseProb`. -/
lemma subEnsembleFalseProb_def (N M d τ : ℕ) :
    subEnsembleFalseProb N M d τ =
      1 - ((N - 1 - queriedBefore d τ).choose (M - 1) : ℝ) / ((N - 1).choose (M - 1) : ℝ) := by rfl

/-- When `1 ≤ d` and `d ≤ τ`, the decoding-error probability `subEnsembleErrProb N M d τ` coincides
with the false-acceptance probability `subEnsembleFalseProb N M d τ`. -/
theorem subEnsembleErrProb_eq_subEnsembleFalseProb_of_le {N M d τ : ℕ}
    (hd1 : 1 ≤ d) (hdτ : d ≤ τ) :
    subEnsembleErrProb N M d τ = subEnsembleFalseProb N M d τ := by
  rw [subEnsembleErrProb_of_le hdτ, subEnsembleFalseProb_def, queriedBefore_of_le hdτ]
  have hsub : N - 1 - (d - 1) = N - d := by omega
  rw [hsub]

/-- Nonnegativity of `subEnsembleFalseProb N M d τ`. -/
theorem subEnsembleFalseProb_nonneg (N M d τ : ℕ) :
    0 ≤ subEnsembleFalseProb N M d τ := by
  rw [subEnsembleFalseProb_def, sub_nonneg]
  by_cases hdenom : (N - 1).choose (M - 1) = 0
  · simp [hdenom]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdenom))]
    exact Nat.cast_le.mpr (Nat.choose_le_choose (M - 1) (Nat.sub_le (N - 1) (queriedBefore d τ)))

/-- Upper bound `subEnsembleFalseProb N M d τ ≤ 1`. -/
theorem subEnsembleFalseProb_le_one (N M d τ : ℕ) :
    subEnsembleFalseProb N M d τ ≤ 1 := by
  rw [subEnsembleFalseProb_def, sub_le_self_iff]
  positivity

/-- Nonnegativity of `subEnsembleErrProb N M d τ` for any rank `1 ≤ d`. -/
theorem subEnsembleErrProb_nonneg (N M : ℕ) {d : ℕ} (hd1 : 1 ≤ d) (τ : ℕ) :
    0 ≤ subEnsembleErrProb N M d τ := by
  rw [subEnsembleErrProb_def]
  split_ifs with hd
  · rw [sub_nonneg]
    by_cases hdenom : (N - 1).choose (M - 1) = 0
    · simp [hdenom]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdenom))]
      exact Nat.cast_le.mpr (Nat.choose_le_choose (M - 1) (by omega))
  · exact zero_le_one

/-- Upper bound `subEnsembleErrProb N M d τ ≤ 1`. -/
theorem subEnsembleErrProb_le_one (N M d τ : ℕ) :
    subEnsembleErrProb N M d τ ≤ 1 := by
  rw [subEnsembleErrProb_def]
  split_ifs
  · rw [sub_le_self_iff]; positivity
  · exact le_rfl

/-- Absorption identity `(k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k`. -/
private lemma mul_choose_succ (n : ℕ) :
    ∀ k : ℕ, (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
        Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      calc
        (k + 2) * (n + 2).choose (k + 2)
          = (k + 2) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) := by
              rw [Nat.choose_succ_succ (n + 1) (k + 1)]
        _ = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
              (k + 2) * (n + 1).choose (k + 2) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) +
              (n + 1) * n.choose (k + 1) := by rw [ih k, ih (k + 1)]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by
              rw [← Nat.choose_succ_succ n k]
        _ = (n + 2) * (n + 1).choose (k + 1) := by ring

/-- Binomial-difference inequality via Pascal's identity: for all `m, k, s : ℕ`,
$$m.choose(k + 1) - (m - s).choose(k + 1) \le s \cdot (m - 1).choose k.$$ -/
private lemma choose_sub_choose_le (m k : ℕ) :
    ∀ s : ℕ, m.choose (k + 1) - (m - s).choose (k + 1) ≤ s * (m - 1).choose k
  | 0 => by simp
  | s + 1 => by
      by_cases hsm : s < m
      · have hstep : m - s = (m - (s + 1)) + 1 := by omega
        have hpascal : (m - s).choose (k + 1) =
            (m - (s + 1)).choose k + (m - (s + 1)).choose (k + 1) := by
          conv_lhs => rw [hstep, Nat.choose_succ_succ]
        have hmono : (m - (s + 1)).choose k ≤ (m - 1).choose k :=
          Nat.choose_le_choose k (by omega)
        have hind := choose_sub_choose_le m k s
        have hle : (m - (s + 1)).choose (k + 1) ≤ m.choose (k + 1) :=
          Nat.choose_le_choose (k + 1) (by omega)
        have hle' : (m - s).choose (k + 1) ≤ m.choose (k + 1) :=
          Nat.choose_le_choose (k + 1) (by omega)
        have hmul_succ : (s + 1) * (m - 1).choose k =
            s * (m - 1).choose k + (m - 1).choose k := by ring
        omega
      · have hms : m - s = 0 := by omega
        have hms1 : m - (s + 1) = 0 := by omega
        have hind := choose_sub_choose_le m k s
        rw [hms] at hind
        rw [hms1]
        exact hind.trans (Nat.mul_le_mul_right _ (Nat.le_succ s))

/-- **Hypergeometric false-acceptance inequality**: for `1 ≤ M ≤ N` and
`2 ≤ N`,
$$P_{\mathrm{false}}^{\mathrm{sub}}(d; \tau)
  \le \min\!\left\{1, \frac{(M - 1)\, s(d, \tau)}{N - 1}\right\}.$$ -/
theorem subEnsembleFalseProb_le_min {N M : ℕ} (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (d τ : ℕ) :
    subEnsembleFalseProb N M d τ ≤
      min 1 (((M - 1 : ℕ) : ℝ) * (queriedBefore d τ : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
  refine le_min (subEnsembleFalseProb_le_one N M d τ) ?_
  rcases eq_or_lt_of_le hM1 with rfl | hM2
  · simp [subEnsembleFalseProb_def]
  · obtain ⟨k, hk⟩ : ∃ k, M - 1 = k + 1 := ⟨M - 2, by omega⟩
    let m := N - 1
    have hm_pos : 0 < m := by omega
    have hkm : k + 1 ≤ m := by omega
    have hchoose_pos : 0 < m.choose (k + 1) := Nat.choose_pos hkm
    have habs : (k + 1) * m.choose (k + 1) = m * (m - 1).choose k := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have hid := mul_choose_succ (m - 1) k
      rwa [← hm_eq] at hid
    have hdiff := choose_sub_choose_le m k (queriedBefore d τ)
    have hmul : (m.choose (k + 1) - (m - queriedBefore d τ).choose (k + 1)) * m ≤
        (k + 1) * queriedBefore d τ * m.choose (k + 1) := by
      calc
        (m.choose (k + 1) - (m - queriedBefore d τ).choose (k + 1)) * m
          ≤ (queriedBefore d τ * (m - 1).choose k) * m := Nat.mul_le_mul_right m hdiff
        _ = queriedBefore d τ * (m * (m - 1).choose k) := by ring
        _ = queriedBefore d τ * ((k + 1) * m.choose (k + 1)) := by rw [← habs]
        _ = (k + 1) * queriedBefore d τ * m.choose (k + 1) := by ring
    have hle_sub : (m - queriedBefore d τ).choose (k + 1) ≤ m.choose (k + 1) :=
      Nat.choose_le_choose (k + 1) (Nat.sub_le m _)
    have hreal :
        (((m.choose (k + 1) : ℝ) - ((m - queriedBefore d τ).choose (k + 1) : ℝ))) * (m : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (queriedBefore d τ : ℝ) * (m.choose (k + 1) : ℝ) := by
      exact_mod_cast hmul
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hchoose_real_pos : (0 : ℝ) < (m.choose (k + 1) : ℝ) := Nat.cast_pos.mpr hchoose_pos
    rw [subEnsembleFalseProb_def, hk]
    change 1 - ((m - queriedBefore d τ).choose (k + 1) : ℝ) / (m.choose (k + 1) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (queriedBefore d τ : ℝ) / (m : ℝ)
    rw [← div_self hchoose_real_pos.ne', ← sub_div, div_le_div_iff₀ hchoose_real_pos hm_real_pos]
    linarith

/-- On the event `1 ≤ d ≤ τ` (no abandonment), the conditional random-subset decoding-error
probability is bounded by `(M - 1) * (τ - 1) / (N - 1)`. -/
theorem subEnsembleErrProb_le_of_le {N M d τ : ℕ} (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (hd1 : 1 ≤ d) (hdτ : d ≤ τ) :
    subEnsembleErrProb N M d τ ≤
      ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) := by
  rw [subEnsembleErrProb_eq_subEnsembleFalseProb_of_le hd1 hdτ]
  refine (subEnsembleFalseProb_le_min hN hM1 hMN d τ).trans ((min_le_right _ _).trans ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (queriedBefore_le_sub_one_of_le hdτ)) (Nat.cast_nonneg _)

/-- Pointwise bound valid for all `1 ≤ d`: the conditional random-subset decoding-error
probability is bounded by the abandonment indicator `(if τ < d then 1 else 0)` plus the
false-acceptance term `(M - 1) * (τ - 1) / (N - 1)`. -/
theorem subEnsembleErrProb_le_ite_add {N M d τ : ℕ} (hN : 2 ≤ N) (hM1 : 1 ≤ M) (hMN : M ≤ N)
    (hd1 : 1 ≤ d) :
    subEnsembleErrProb N M d τ ≤
      (if τ < d then (1 : ℝ) else 0) +
        ((M - 1 : ℕ) : ℝ) * ((τ - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) := by
  by_cases hdτ : d ≤ τ
  · simp only [not_lt.mpr hdτ, ↓reduceIte, zero_add]
    exact subEnsembleErrProb_le_of_le hN hM1 hMN hd1 hdτ
  · have hgt : τ < d := not_le.mp hdτ
    simp only [hgt, ↓reduceIte, subEnsembleErrProb_of_gt hgt, le_add_iff_nonneg_right]
    positivity

/-! ### 5. Exact combinatorial equivalence with the uniform $M$-subset codebook ensemble -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The family of all $M$-subset codebooks $C \subseteq W$ containing the transmitted word `x`. -/
def codebooksContaining (M : ℕ) (x : W) : Finset (Finset W) :=
  ((Finset.univ : Finset W).powersetCard M).filter fun C ↦ x ∈ C

/-- Definitional unfolding of `codebooksContaining`. -/
lemma codebooksContaining_def (M : ℕ) (x : W) :
    codebooksContaining M x =
      ((Finset.univ : Finset W).powersetCard M).filter fun C ↦ x ∈ C := by rfl

/-- When `1 ≤ M`, the $M$-subset codebooks containing `x` are in bijection with the
$(M - 1)$-subsets of `Finset.univ.erase x`, so there are exactly $\binom{|W| - 1}{M - 1}$ such
codebooks. -/
theorem card_codebooksContaining {M : ℕ} (hM : 1 ≤ M) (x : W) :
    (codebooksContaining M x).card = (Fintype.card W - 1).choose (M - 1) := by
  have hbij : (codebooksContaining M x).card =
      ((Finset.univ.erase x).powersetCard (M - 1)).card := by
    refine Finset.card_bij (fun C _ ↦ C.erase x) ?_ ?_ ?_
    · intro C hC
      simp only [codebooksContaining, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hC
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase x (Finset.subset_univ C),
        by rw [Finset.card_erase_of_mem hC.2, hC.1]⟩
    · intro C₁ hC₁ C₂ hC₂ hEq
      simp only [codebooksContaining, Finset.mem_filter] at hC₁ hC₂
      rw [← Finset.insert_erase hC₁.2, ← Finset.insert_erase hC₂.2, hEq]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hxS : x ∉ S := fun hx ↦ (Finset.notMem_erase x Finset.univ) (hS.1 hx)
      refine ⟨insert x S, ?_, Finset.erase_insert hxS⟩
      simp only [codebooksContaining, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_insert_self, and_true]
      rw [Finset.card_insert_of_notMem hxS, hS.2, Nat.sub_add_cancel hM]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ]

/-- Given a set `B ⊆ Finset.univ.erase x` of queried competing candidate words prior to the true
correction or abandonment, the subset of $M$-codebooks containing `x` that avoid false acceptance
(i.e. are disjoint from `B`). -/
def codebooksContainingNoFalseAccept (M : ℕ) (x : W) (B : Finset W) : Finset (Finset W) :=
  (codebooksContaining M x).filter fun C ↦ Disjoint (C.erase x) B

/-- Definitional unfolding of `codebooksContainingNoFalseAccept`. -/
lemma codebooksContainingNoFalseAccept_def (M : ℕ) (x : W) (B : Finset W) :
    codebooksContainingNoFalseAccept M x B =
      (codebooksContaining M x).filter fun C ↦ Disjoint (C.erase x) B := by rfl

/-- Membership characterization of `codebooksContainingNoFalseAccept`. -/
@[simp, grind =] theorem mem_codebooksContainingNoFalseAccept {M : ℕ} {x : W} {B C : Finset W} :
    C ∈ codebooksContainingNoFalseAccept M x B ↔
      C ∈ codebooksContaining M x ∧ Disjoint (C.erase x) B := by exact Finset.mem_filter

/-- Every codebook avoiding false acceptance belongs to `codebooksContaining M x`. -/
theorem codebooksContainingNoFalseAccept_subset (M : ℕ) (x : W) (B : Finset W) :
    codebooksContainingNoFalseAccept M x B ⊆ codebooksContaining M x := Finset.filter_subset _ _

/-- When `1 ≤ M` and `B ⊆ Finset.univ.erase x`, the number of $M$-subset codebooks containing `x`
whose remaining `M - 1` codewords avoid `B` equals $\binom{|W| - 1 - |B|}{M - 1}$. -/
theorem card_codebooksContaining_noFalseAccept {M : ℕ} (hM : 1 ≤ M) (x : W) {B : Finset W}
    (hB : B ⊆ Finset.univ.erase x) :
    (codebooksContainingNoFalseAccept M x B).card =
      (Fintype.card W - 1 - B.card).choose (M - 1) := by
  have hbij : (codebooksContainingNoFalseAccept M x B).card =
      (((Finset.univ.erase x) \ B).powersetCard (M - 1)).card := by
    refine Finset.card_bij (fun C _ ↦ C.erase x) ?_ ?_ ?_
    · intro C hC
      simp only [codebooksContainingNoFalseAccept, codebooksContaining, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hC
      rw [Finset.mem_powersetCard, Finset.subset_sdiff]
      exact ⟨⟨Finset.erase_subset_erase x (Finset.subset_univ C), hC.2⟩,
        by rw [Finset.card_erase_of_mem hC.1.2, hC.1.1]⟩
    · intro C₁ hC₁ C₂ hC₂ hEq
      simp only [codebooksContainingNoFalseAccept, codebooksContaining,
        Finset.mem_filter] at hC₁ hC₂
      rw [← Finset.insert_erase hC₁.1.2, ← Finset.insert_erase hC₂.1.2, hEq]
    · intro S hS
      rw [Finset.mem_powersetCard, Finset.subset_sdiff] at hS
      have hxS : x ∉ S := fun hx ↦ (Finset.notMem_erase x Finset.univ) (hS.1.1 hx)
      refine ⟨insert x S, ?_, Finset.erase_insert hxS⟩
      simp only [codebooksContainingNoFalseAccept, codebooksContaining, Finset.mem_filter,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_insert_self,
        Finset.erase_insert hxS]
      exact ⟨⟨by rw [Finset.card_insert_of_notMem hxS, hS.2, Nat.sub_add_cancel hM], trivial⟩,
        hS.1.2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- The combinatorial fraction of $M$-subset codebooks containing `x` that intersect a queried
competing set `B ⊆ Finset.univ.erase x` of size `s(d, τ)` equals
`subEnsembleFalseProb (Fintype.card W) M d τ`. -/
theorem subEnsembleFalseProb_eq_card_ratio {M d τ : ℕ} (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card W) (x : W) {B : Finset W}
    (hB : B ⊆ Finset.univ.erase x) (hBcard : B.card = queriedBefore d τ) :
    subEnsembleFalseProb (Fintype.card W) M d τ =
      (((codebooksContaining M x).card : ℝ) -
        ((codebooksContainingNoFalseAccept M x B).card : ℝ)) /
          ((codebooksContaining M x).card : ℝ) := by
  have hcard_pos : 0 < (codebooksContaining M x).card := by
    rw [card_codebooksContaining hM1 x]
    exact Nat.choose_pos (Nat.sub_le_sub_right hMN 1)
  rw [sub_div, div_self (Nat.cast_ne_zero.mpr hcard_pos.ne'),
    card_codebooksContaining hM1 x, card_codebooksContaining_noFalseAccept hM1 x hB,
    hBcard, subEnsembleFalseProb_def]

/-- When `1 ≤ d ≤ τ` and `B ⊆ Finset.univ.erase x` is the set of `d - 1` candidate words queried
before the true codeword `x`, the combinatorial fraction of $M$-subset codebooks containing `x`
on which GRANDAB makes a decoding error equals `subEnsembleErrProb (Fintype.card W) M d τ`. -/
theorem subEnsembleErrProb_eq_card_ratio {M d τ : ℕ} (hM1 : 1 ≤ M)
    (hMN : M ≤ Fintype.card W) (hd1 : 1 ≤ d) (hdτ : d ≤ τ) (x : W) {B : Finset W}
    (hB : B ⊆ Finset.univ.erase x) (hBcard : B.card = d - 1) :
    subEnsembleErrProb (Fintype.card W) M d τ =
      (((codebooksContaining M x).card : ℝ) -
        ((codebooksContainingNoFalseAccept M x B).card : ℝ)) /
          ((codebooksContaining M x).card : ℝ) := by
  rw [subEnsembleErrProb_eq_subEnsembleFalseProb_of_le hd1 hdτ]
  exact subEnsembleFalseProb_eq_card_ratio hM1 hMN x hB
    (hBcard.trans (queriedBefore_of_le hdτ).symm)

end RandomSubsetCollision

section NonVacuity

/-- Unconditional non-degenerate witness inhabiting the Section I–II Soft GRAND model (`A = ZMod 2`,
`n = 2`, non-constant matched posterior `p ≠ Q`, strictly positive mismatch, and exact collision
bound). -/
theorem rankCollision_nonvacuity_witness :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
      (w : (Fin 2 → A) → Unit → ℝ) (h : Unit → (Fin 2 → A)) (Q : (Fin 2 → A) → ℝ)
      (e : Fin 2 → A),
      2 ≤ Fintype.card A ∧
      (∀ x, 0 ≤ w x ()) ∧
      0 < (∑ u : Fin 2 → A, w (h () + u) ()) ∧
      (∑ u : Fin 2 → A, correctionPosterior w h () u) = 1 ∧
      (∀ u, 0 < Q u) ∧ (∑ u : Fin 2 → A, Q u) = 1 ∧
      0 < correctionPosterior w h () e ∧
      0 < posLogMismatch (Fintype.card A) (correctionPosterior w h ()) Q e ∧
      Real.logb (Fintype.card A) (queryRank Q e) ≤
        selfInfo (Fintype.card A) (correctionPosterior w h ()) e +
          posLogMismatch (Fintype.card A) (correctionPosterior w h ()) Q e ∧
      subEnsembleFalseProb (Fintype.card A ^ 2) 2 (queryRank Q e) 2 ≤
        min 1 (((2 - 1 : ℕ) : ℝ) * (queriedBefore (queryRank Q e) 2 : ℝ) /
          ((Fintype.card A ^ 2 - 1 : ℕ) : ℝ)) := by
  let A := ZMod 2
  let w : (Fin 2 → A) → Unit → ℝ := fun x _ ↦ if x = 0 then (1 / 2 : ℝ) else 1 / 6
  let h : Unit → (Fin 2 → A) := fun _ ↦ 0
  let Q : (Fin 2 → A) → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let e : Fin 2 → A := 0
  have hcardA : Fintype.card A = 2 := ZMod.card 2
  have hcardSpace : Fintype.card (Fin 2 → A) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardA]; norm_num
  have hw0 : ∀ x, 0 ≤ w x () := fun x ↦ by dsimp [w]; split_ifs <;> norm_num
  have hden : (∑ u : Fin 2 → A, w (h () + u) ()) = 1 := by
    have h0 : ∀ u : Fin 2 → A, w (h () + u) () =
        (if u = 0 then (1 / 3 : ℝ) else 0) + (1 / 6 : ℝ) := fun u ↦ by
      have hz : h () + u = u := zero_add u
      dsimp [w]; rw [hz]; split_ifs <;> norm_num
    simp_rw [h0, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, hcardSpace, nsmul_eq_mul]
    norm_num
  have hden_pos : 0 < ∑ u : Fin 2 → A, w (h () + u) () := by linarith
  have hQ_pos : ∀ u, 0 < Q u := fun _ ↦ by norm_num [Q]
  have hQ_sum : (∑ u : Fin 2 → A, Q u) = 1 := by
    simp [Q, Finset.sum_const, Finset.card_univ, hcardSpace]
  have hpe : correctionPosterior w h () e = 1 / 2 := by
    rw [correctionPosterior_def, hden, div_one]
    simp [w, h, e]
  have hp_pos : 0 < correctionPosterior w h () e := by linarith
  have hmis : posLogMismatch (Fintype.card A) (correctionPosterior w h ()) Q e = 1 := by
    rw [posLogMismatch_def, hpe, hcardA]
    norm_num [Q, posPart_def]
  have ha1 : (1 : ℝ) < (Fintype.card A : ℝ) := by rw [hcardA]; norm_num
  refine ⟨A, inferInstance, inferInstance, w, h, Q, e, by omega, hw0, hden_pos,
    sum_correctionPosterior_eq_one h hden_pos, hQ_pos, hQ_sum, hp_pos, by linarith,
    logb_queryRank_le_selfInfo_add_posLogMismatch ha1
      (fun u ↦ (hQ_pos u).le) hQ_sum.le hp_pos (hQ_pos e), ?_⟩
  have hN : 2 ≤ Fintype.card A ^ 2 := by rw [hcardA]; norm_num
  have hMN : 2 ≤ Fintype.card A ^ 2 := hN
  exact subEnsembleFalseProb_le_min (M := 2) hN (by omega) hMN (queryRank Q e) 2

end NonVacuity

end Papers.arxiv_2608_22685

end
