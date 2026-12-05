module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2603_11083.Basic
public import Papers.arxiv_2603_11083.Measure
public import TauCeti.Computability.DFAO

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Automata Arrays, Bayesian Fusion, Exponential Families, and Sample Complexity

Formalizes Section 5 and Appendix D of `arXiv:2603.11083v1`: the correspondence between
deterministic finite automata with ternary literal output (`TauCeti.DFAO`) and PDNF weight
families under equiprobable inputs or states, Bayesian fusion of ternary probability vectors,
the exponential (softmax) weight family and exact Bayesian composition of independent PDNF
observations, the converse Cauchy functional-equation characterization of the softmax family,
and the coupon-collector sample complexity bound for observing the full generated language of a
PDNF.

## Main declarations

- `Papers.arxiv_2603_11083.dfaoStateFiber`, `Papers.arxiv_2603_11083.dfaoStateProb`,
  `Papers.arxiv_2603_11083.dfaoInputProb`, `Papers.arxiv_2603_11083.dfaoArrayWeightFamily`:
  partition of the state and input spaces of a `TauCeti.DFAO` with `Literal` outputs into three
  literal fibers and the resulting probability weight family.
- `Papers.arxiv_2603_11083.bayesianFusion`: normalized componentwise product $(p \ast q)_\ell$
  of two ternary probability vectors under a uniform prior.
- `Papers.arxiv_2603_11083.softmaxWeightFamily` and
  `Papers.arxiv_2603_11083.softmax_add_eq_bayesianFusion`: the exponential softmax family
  $F_\ell^j(\xi) = \exp(\alpha_\ell^j \xi) / \sum_{\ell'} \exp(\alpha_{\ell'}^j \xi)$, its
  monotonicity properties, and exact Bayesian fusion under PDNF addition $Z_1 + Z_2$ both
  coordinatewise and on joint venjunction distributions.
- `Papers.arxiv_2603_11083.bayesianFusion_characterization`: converse characterization proving
  that every continuous, strictly positive, normalized ternary family converting weight addition
  into Bayesian fusion has the exponential softmax form.
- `Papers.arxiv_2603_11083.coupon_collector_venjunction_bound`: sample complexity bound showing
  that $N \ge p_{\min}^{-1} \log(3^{nm} / \delta)$ i.i.d. draws from $\mu_\Xi$ observe every
  venjunction in $L(Z)$ with failure probability at most $\delta$.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Section 5 (`\label{sec:automata}`, lines 324–339):
  `dfaoStateFiber`, `dfaoStateProb`, `sum_dfaoStateProb_eq_one`, `dfaoInputFiber`,
  `dfaoInputProb`, `dfaoInputProb_eq_dfaoStateProb_of_bijective`, `dfaoArrayWeightFamily`.
- Section 5, Definition 5 (`\label{def:fusion}`, lines 341–351):
  `bayesianFusion`, `bayesianFusion_nonneg`, `sum_bayesianFusion_eq_one`,
  `bayesianFusion_uniform_left`, `bayesianFusion_uniform_right`.
- Section 5, Theorem 1 (`\label{thm:composition}`, lines 353–410):
  `softmaxWeightFamily`, `softmaxWeightFamily_prob`, `softmaxWeightFamily_monotone_pos`,
  `softmaxWeightFamily_antitone_neg`, `softmax_add_eq_bayesianFusion`,
  `softmax_add_proportional`, `pdnfPMF_softmax_add_toReal`, `pdnfPMF_softmax_add_eq_div`.
- Appendix D, Theorem 3 (`\label{thm:characterization}`, lines 690–746):
  `bayesianFusion_characterization`, `bayesianFusion_iff_softmax`.
- Section 5, Proposition 2 (`\label{prop:regexp}`, lines 421–448):
  `iidVenjunctionPMF`, `unseenVenjunctionEvent`, `coupon_collector_language_card_bound`,
  `coupon_collector_venjunction_bound`, `coupon_collector_all_seen_prob_ge`.

## Formalization Notes

- As noted in `Basic.lean`, the exponential softmax family in Theorem 1
  satisfies $F_\ell^j(0) = 1/3$ (`softmaxWeightFamily_prob_zero`) rather than the zero-weight
  boundary condition $F_1^j(0) = F_{-1}^j(0) = 0$ of Definition 1; it is
  therefore modeled as a `ParametricWeightFamily`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_11083

/-! ### 1. Deterministic Finite Automata Arrays and Output Probabilities -/

section AutomataArrays

variable {α S : Type*}

/-- Subset $S^\ell = \{s \in S \mid \lambda(s) = \ell\}$ of states of a Moore automaton
`M : TauCeti.DFAO α S Literal` emitting literal $\ell \in \{-1, 0, 1\}$. -/
def dfaoStateFiber (M : TauCeti.DFAO α S Literal) [Fintype S] (ℓ : Literal) : Finset S :=
  Finset.univ.filter fun s ↦ M.output s = ℓ

/-- Definitional unfolding of `dfaoStateFiber`. -/
lemma dfaoStateFiber_def (M : TauCeti.DFAO α S Literal) [Fintype S] (ℓ : Literal) :
    dfaoStateFiber M ℓ = Finset.univ.filter fun s ↦ M.output s = ℓ := rfl

/-- Membership in `dfaoStateFiber M ℓ` holds iff `M.output s = ℓ`. -/
@[simp] theorem mem_dfaoStateFiber (M : TauCeti.DFAO α S Literal) [Fintype S]
    (ℓ : Literal) (s : S) :
    s ∈ dfaoStateFiber M ℓ ↔ M.output s = ℓ := by
  simp only [dfaoStateFiber_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct literal output fibers of `M` are disjoint. -/
theorem dfaoStateFiber_disjoint (M : TauCeti.DFAO α S Literal) [Fintype S]
    {ℓ₁ ℓ₂ : Literal} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (dfaoStateFiber M ℓ₁) (dfaoStateFiber M ℓ₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rw [mem_dfaoStateFiber] at hs₁ hs₂
  exact hne (hs₁.symm.trans hs₂)

/-- The cardinalities $|S^{-1}| + |S^0| + |S^{+1}|$ sum to $|S|$. -/
theorem sum_card_dfaoStateFiber (M : TauCeti.DFAO α S Literal) [Fintype S] :
    ∑ ℓ : Literal, (dfaoStateFiber M ℓ).card = Fintype.card S := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := M.output) (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset Literal))
    (fun s _ ↦ Finset.mem_univ (M.output s))
  simpa only [Finset.card_univ, dfaoStateFiber_def] using h.symm

/-- Output probability $\tilde{P}^\ell = |S^\ell| / |S|$ of literal $\ell$ under equiprobable
states of `M`. -/
noncomputable def dfaoStateProb (M : TauCeti.DFAO α S Literal) [Fintype S] (ℓ : Literal) : ℝ :=
  ((dfaoStateFiber M ℓ).card : ℝ) / (Fintype.card S : ℝ)

/-- Definitional unfolding of `dfaoStateProb`. -/
lemma dfaoStateProb_def (M : TauCeti.DFAO α S Literal) [Fintype S] (ℓ : Literal) :
    dfaoStateProb M ℓ = ((dfaoStateFiber M ℓ).card : ℝ) / (Fintype.card S : ℝ) := rfl

/-- Equiprobable-state output probabilities are nonnegative. -/
theorem dfaoStateProb_nonneg (M : TauCeti.DFAO α S Literal) [Fintype S] (ℓ : Literal) :
    0 ≤ dfaoStateProb M ℓ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite state space, the equiprobable-state probabilities sum to `1`. -/
@[simp] theorem sum_dfaoStateProb_eq_one (M : TauCeti.DFAO α S Literal)
    [Fintype S] [Nonempty S] :
    ∑ ℓ : Literal, dfaoStateProb M ℓ = 1 := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [dfaoStateProb_def, ← Finset.sum_div, ← Nat.cast_sum, sum_card_dfaoStateFiber]
  exact div_self hcard

/-- Subset $\mathcal{X}^\ell(s) = \{x \in \mathcal{X} \mid \lambda(\delta(s, x)) = \ell\}$ of
inputs driving state `s` of `M` to an output-$\ell$ state in one transition. -/
def dfaoInputFiber (M : TauCeti.DFAO α S Literal) [Fintype α] (s : S) (ℓ : Literal) :
    Finset α :=
  Finset.univ.filter fun x ↦ M.output (M.step s x) = ℓ

/-- Definitional unfolding of `dfaoInputFiber`. -/
lemma dfaoInputFiber_def (M : TauCeti.DFAO α S Literal) [Fintype α] (s : S) (ℓ : Literal) :
    dfaoInputFiber M s ℓ = Finset.univ.filter fun x ↦ M.output (M.step s x) = ℓ := rfl

/-- Membership in `dfaoInputFiber M s ℓ` holds iff `M.output (M.step s x) = ℓ`. -/
@[simp] theorem mem_dfaoInputFiber (M : TauCeti.DFAO α S Literal) [Fintype α]
    (s : S) (ℓ : Literal) (x : α) :
    x ∈ dfaoInputFiber M s ℓ ↔ M.output (M.step s x) = ℓ := by
  simp only [dfaoInputFiber_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The cardinalities $|\mathcal{X}^{-1}(s)| + |\mathcal{X}^0(s)| + |\mathcal{X}^{+1}(s)|$ sum
to $|\mathcal{X}|$. -/
theorem sum_card_dfaoInputFiber (M : TauCeti.DFAO α S Literal) [Fintype α] (s : S) :
    ∑ ℓ : Literal, (dfaoInputFiber M s ℓ).card = Fintype.card α := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun x ↦ M.output (M.step s x))
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset Literal))
    (fun x _ ↦ Finset.mem_univ _)
  simpa only [Finset.card_univ, dfaoInputFiber] using h.symm

/-- Output probability $P^\ell(s) = |\mathcal{X}^\ell(s)| / |\mathcal{X}|$ of literal $\ell$ from
state `s` under equiprobable inputs. -/
noncomputable def dfaoInputProb (M : TauCeti.DFAO α S Literal) [Fintype α]
    (s : S) (ℓ : Literal) : ℝ :=
  ((dfaoInputFiber M s ℓ).card : ℝ) / (Fintype.card α : ℝ)

/-- Definitional unfolding of `dfaoInputProb`. -/
lemma dfaoInputProb_def (M : TauCeti.DFAO α S Literal) [Fintype α] (s : S) (ℓ : Literal) :
    dfaoInputProb M s ℓ = ((dfaoInputFiber M s ℓ).card : ℝ) / (Fintype.card α : ℝ) := rfl

/-- Equiprobable-input output probabilities are nonnegative. -/
theorem dfaoInputProb_nonneg (M : TauCeti.DFAO α S Literal) [Fintype α] (s : S) (ℓ : Literal) :
    0 ≤ dfaoInputProb M s ℓ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- On a nonempty finite input alphabet, the equiprobable-input probabilities sum to `1`. -/
@[simp] theorem sum_dfaoInputProb_eq_one (M : TauCeti.DFAO α S Literal)
    [Fintype α] [Nonempty α] (s : S) :
    ∑ ℓ : Literal, dfaoInputProb M s ℓ = 1 := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [dfaoInputProb_def, ← Finset.sum_div, ← Nat.cast_sum, sum_card_dfaoInputFiber]
  exact div_self hcard

/-- When each input corresponds bijectively to one next state (`Function.Bijective (M.step s)`),
the equiprobable-input probability $P^\ell(s) = |\mathcal{X}^\ell| / |\mathcal{X}|$ equals the
equiprobable-state probability $\tilde{P}^\ell = |S^\ell| / |S|$. -/
theorem dfaoInputProb_eq_dfaoStateProb_of_bijective (M : TauCeti.DFAO α S Literal)
    [Fintype α] [Fintype S] {s : S} (hbij : Function.Bijective (M.step s)) (ℓ : Literal) :
    dfaoInputProb M s ℓ = dfaoStateProb M ℓ := by
  let e : α ≃ S := Equiv.ofBijective (M.step s) hbij
  have hcard_tot : Fintype.card α = Fintype.card S := Fintype.card_congr e
  have hcard_fib : (dfaoInputFiber M s ℓ).card = (dfaoStateFiber M ℓ).card := by
    refine Finset.card_bij (fun x _ ↦ M.step s x) ?_ ?_ ?_
    · intro x hx
      rw [mem_dfaoStateFiber]
      exact (mem_dfaoInputFiber M s ℓ x).mp hx
    · intro x₁ _ x₂ _ heq
      exact hbij.1 heq
    · intro s' hs'
      obtain ⟨x, rfl⟩ := hbij.2 s'
      exact ⟨x, (mem_dfaoInputFiber M s ℓ x).mpr ((mem_dfaoStateFiber M ℓ _).mp hs'), rfl⟩
  rw [dfaoInputProb_def, dfaoStateProb_def, hcard_tot, hcard_fib]

/-- Probability weight family associated with an array of $m$ Moore automata
`A : ∀ j : Fin m, TauCeti.DFAO (αf j) (Sf j) Literal` under equiprobable states, assigning
$\tilde{P}_j^\ell = |S_j^\ell| / |S_j|$ to coordinate $j$ and literal $\ell$. -/
noncomputable def dfaoArrayWeightFamily {m : ℕ} {αf Sf : Fin m → Type*}
    (A : ∀ j : Fin m, TauCeti.DFAO (αf j) (Sf j) Literal)
    [∀ j, Fintype (Sf j)] [∀ j, Nonempty (Sf j)] :
    ParametricWeightFamily m where
  prob ℓ j _ := dfaoStateProb (A j) ℓ
  nonneg ℓ j _ := dfaoStateProb_nonneg (A j) ℓ
  sum_eq_one j _ := by
    rw [← Literal.sum_literal]
    exact sum_dfaoStateProb_eq_one (A j)

/-- Pointwise evaluation of `dfaoArrayWeightFamily`. -/
@[simp] theorem dfaoArrayWeightFamily_prob {m : ℕ} {αf Sf : Fin m → Type*}
    (A : ∀ j : Fin m, TauCeti.DFAO (αf j) (Sf j) Literal)
    [∀ j, Fintype (Sf j)] [∀ j, Nonempty (Sf j)]
    (ℓ : Literal) (j : Fin m) (ξ : ℝ) :
    (dfaoArrayWeightFamily A).prob ℓ j ξ = dfaoStateProb (A j) ℓ := rfl

end AutomataArrays

/-! ### 2. Bayesian Fusion for Ternary Outcomes -/

section BayesianFusion

/-- Bayesian fusion $(p \ast q)_\ell = p_\ell q_\ell / \sum_{\ell'} p_{\ell'} q_{\ell'}$ of two
ternary evidence vectors $p, q : \mathrm{Literal} \to \mathbb{R}$ under a uniform prior. -/
noncomputable def bayesianFusion (p q : Literal → ℝ) (ℓ : Literal) : ℝ :=
  (p ℓ * q ℓ) / ∑ ℓ' : Literal, p ℓ' * q ℓ'

/-- Function-level definitional unfolding of `bayesianFusion`. -/
lemma bayesianFusion_def (p q : Literal → ℝ) :
    bayesianFusion p q = fun ℓ ↦ (p ℓ * q ℓ) / ∑ ℓ' : Literal, p ℓ' * q ℓ' := rfl

/-- Pointwise definitional unfolding of `bayesianFusion`. -/
lemma bayesianFusion_apply (p q : Literal → ℝ) (ℓ : Literal) :
    bayesianFusion p q ℓ = (p ℓ * q ℓ) / ∑ ℓ' : Literal, p ℓ' * q ℓ' := rfl

/-- Bayesian fusion is commutative. -/
theorem bayesianFusion_comm (p q : Literal → ℝ) :
    bayesianFusion p q = bayesianFusion q p := by
  ext ℓ
  simp only [bayesianFusion_apply, mul_comm (p _)]

/-- Bayesian fusion of nonnegative evidence vectors is nonnegative. -/
theorem bayesianFusion_nonneg {p q : Literal → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hq : ∀ ℓ, 0 ≤ q ℓ) (ℓ : Literal) :
    0 ≤ bayesianFusion p q ℓ :=
  div_nonneg (mul_nonneg (hp ℓ) (hq ℓ))
    (Finset.sum_nonneg fun ℓ' _ ↦ mul_nonneg (hp ℓ') (hq ℓ'))

/-- Bayesian fusion of strictly positive evidence vectors is strictly positive. -/
theorem bayesianFusion_pos {p q : Literal → ℝ}
    (hp : ∀ ℓ, 0 < p ℓ) (hq : ∀ ℓ, 0 < q ℓ) (ℓ : Literal) :
    0 < bayesianFusion p q ℓ :=
  div_pos (mul_pos (hp ℓ) (hq ℓ))
    (Finset.sum_pos (fun ℓ' _ ↦ mul_pos (hp ℓ') (hq ℓ')) Finset.univ_nonempty)

/-- Every coordinate of `bayesianFusion p q` for nonnegative `p, q` is at most `1`. -/
theorem bayesianFusion_le_one {p q : Literal → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hq : ∀ ℓ, 0 ≤ q ℓ) (ℓ : Literal) :
    bayesianFusion p q ℓ ≤ 1 := by
  rw [bayesianFusion_apply]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun ℓ' _ ↦ mul_nonneg (hp ℓ') (hq ℓ')) (Finset.mem_univ ℓ))
    (Finset.sum_nonneg fun ℓ' _ ↦ mul_nonneg (hp ℓ') (hq ℓ'))

/-- Normalization: when the inner product $\sum_{\ell'} p_{\ell'} q_{\ell'}$ is strictly positive,
the fused probabilities sum to `1`. -/
theorem sum_bayesianFusion_eq_one {p q : Literal → ℝ}
    (hpos : 0 < ∑ ℓ' : Literal, p ℓ' * q ℓ') :
    ∑ ℓ : Literal, bayesianFusion p q ℓ = 1 := by
  simp_rw [bayesianFusion_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Fusing a normalized probability vector `q` on the left with the uniform prior
`fun _ ↦ (1 / 3 : ℝ)` leaves `q` unchanged. -/
theorem bayesianFusion_uniform_left {q : Literal → ℝ} (hq : ∑ ℓ : Literal, q ℓ = 1)
    (ℓ : Literal) :
    bayesianFusion (fun _ ↦ (1 / 3 : ℝ)) q ℓ = q ℓ := by
  rw [bayesianFusion_apply, ← Finset.mul_sum, hq, mul_one,
    mul_div_cancel_left₀ _ (by norm_num)]

/-- Fusing a normalized probability vector `p` on the right with the uniform prior
`fun _ ↦ (1 / 3 : ℝ)` leaves `p` unchanged. -/
theorem bayesianFusion_uniform_right {p : Literal → ℝ} (hp : ∑ ℓ : Literal, p ℓ = 1)
    (ℓ : Literal) :
    bayesianFusion p (fun _ ↦ (1 / 3 : ℝ)) ℓ = p ℓ := by
  rw [bayesianFusion_comm, bayesianFusion_uniform_left hp]

end BayesianFusion

/-! ### 3. Exponential (Softmax) Weight Family and Composition of Observations -/

section SoftmaxComposition

variable {m n : ℕ}

/-- The exponential (softmax) probability weight family $F_\ell^j(\xi) = \exp(\alpha_\ell^j \xi)
/ \sum_{\ell'} \exp(\alpha_{\ell'}^j \xi)$ parameterized by sensitivities
$\alpha : \mathrm{Literal} \to \mathrm{Fin}\, m \to \mathbb{R}$, constructed via
`Finset.univ.softmax`. -/
noncomputable def softmaxWeightFamily (α : Literal → Fin m → ℝ) : ParametricWeightFamily m where
  prob ℓ j ξ := Finset.univ.softmax (fun ℓ' ↦ α ℓ' j * ξ) ℓ
  nonneg ℓ j ξ := Finset.univ.softmax_nonneg (fun ℓ' ↦ α ℓ' j * ξ) ℓ
  sum_eq_one j ξ := by
    rw [← Literal.sum_literal]
    exact Finset.sum_softmax Finset.univ_nonempty (fun ℓ' ↦ α ℓ' j * ξ)

/-- Agreement of `(softmaxWeightFamily α).prob` with `Finset.univ.softmax`. -/
lemma softmaxWeightFamily_prob_eq_softmax (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) (ξ : ℝ) :
    (softmaxWeightFamily α).prob ℓ j ξ = Finset.univ.softmax (fun ℓ' ↦ α ℓ' j * ξ) ℓ := rfl

/-- Explicit exponential-ratio formula for `(softmaxWeightFamily α).prob`. -/
theorem softmaxWeightFamily_prob (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) (ξ : ℝ) :
    (softmaxWeightFamily α).prob ℓ j ξ =
      Real.exp (α ℓ j * ξ) / ∑ ℓ' : Literal, Real.exp (α ℓ' j * ξ) :=
  Finset.univ.softmax_apply (fun ℓ' ↦ α ℓ' j * ξ) ℓ

/-- Every probability in `softmaxWeightFamily α` is strictly positive. -/
theorem softmaxWeightFamily_prob_pos (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) (ξ : ℝ) :
    0 < (softmaxWeightFamily α).prob ℓ j ξ :=
  Finset.softmax_pos Finset.univ_nonempty (fun ℓ' ↦ α ℓ' j * ξ) ℓ

/-- Every probability in `softmaxWeightFamily α` is strictly less than `1`. -/
theorem softmaxWeightFamily_prob_lt_one (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) (ξ : ℝ) :
    (softmaxWeightFamily α).prob ℓ j ξ < 1 := by
  have hs := (softmaxWeightFamily α).sum_eq_one j ξ
  have hneg := softmaxWeightFamily_prob_pos α .neg j ξ
  have habs := softmaxWeightFamily_prob_pos α .absent j ξ
  have hpos := softmaxWeightFamily_prob_pos α .pos j ξ
  cases ℓ <;> linarith

/-- At zero weight $\xi = 0$, `softmaxWeightFamily α` assigns the uniform probability $1/3$ to
every literal. -/
@[simp] theorem softmaxWeightFamily_prob_zero (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) :
    (softmaxWeightFamily α).prob ℓ j 0 = 1 / 3 := by
  rw [softmaxWeightFamily_prob]
  simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Literal.card_literal,
    nsmul_eq_mul]
  norm_num

/-- Each component function $\xi \mapsto F_\ell^j(\xi)$ of `softmaxWeightFamily α` is continuous. -/
theorem softmaxWeightFamily_continuous (α : Literal → Fin m → ℝ)
    (ℓ : Literal) (j : Fin m) :
    Continuous ((softmaxWeightFamily α).prob ℓ j) := by
  have hfun : (softmaxWeightFamily α).prob ℓ j =
      fun ξ ↦ Real.exp (α ℓ j * ξ) /
        (Real.exp (α .neg j * ξ) + Real.exp (α .absent j * ξ) + Real.exp (α .pos j * ξ)) := by
    ext ξ
    rw [softmaxWeightFamily_prob, Literal.sum_literal]
  rw [hfun]
  have hexp (ℓ' : Literal) : Continuous fun ξ : ℝ ↦ Real.exp (α ℓ' j * ξ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine Continuous.div (hexp ℓ) (((hexp .neg).add (hexp .absent)).add (hexp .pos)) fun ξ ↦ ?_
  positivity

/-- When $\alpha_{-1}^j \le \alpha_0^j \le \alpha_1^j$, the positive-literal probability
$\xi \mapsto F_1^j(\xi)$ of `softmaxWeightFamily α` is monotone increasing. -/
theorem softmaxWeightFamily_monotone_pos (α : Literal → Fin m → ℝ)
    (hα : ∀ j, α .neg j ≤ α .absent j ∧ α .absent j ≤ α .pos j) (j : Fin m) :
    Monotone ((softmaxWeightFamily α).prob .pos j) := by
  intro ξ₁ ξ₂ hξ
  rw [softmaxWeightFamily_prob, softmaxWeightFamily_prob,
    div_le_div_iff₀ (Finset.sum_exp_pos Finset.univ_nonempty _)
      (Finset.sum_exp_pos Finset.univ_nonempty _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hle : α ℓ j ≤ α .pos j := by
    obtain ⟨h1, h2⟩ := hα j
    cases ℓ
    · exact h1.trans h2
    · exact h2
    · exact le_rfl
  nlinarith

/-- When $\alpha_{-1}^j \le \alpha_0^j \le \alpha_1^j$, the negated-literal probability
$\xi \mapsto F_{-1}^j(\xi)$ of `softmaxWeightFamily α` is antitone (monotone decreasing). -/
theorem softmaxWeightFamily_antitone_neg (α : Literal → Fin m → ℝ)
    (hα : ∀ j, α .neg j ≤ α .absent j ∧ α .absent j ≤ α .pos j) (j : Fin m) :
    Antitone ((softmaxWeightFamily α).prob .neg j) := by
  intro ξ₁ ξ₂ hξ
  rw [softmaxWeightFamily_prob, softmaxWeightFamily_prob,
    div_le_div_iff₀ (Finset.sum_exp_pos Finset.univ_nonempty _)
      (Finset.sum_exp_pos Finset.univ_nonempty _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hle : α .neg j ≤ α ℓ j := by
    obtain ⟨h1, h2⟩ := hα j
    cases ℓ
    · exact le_rfl
    · exact h1
    · exact h1.trans h2
  nlinarith

/-- Adding real weights $\xi_1 + \xi_2$ in `softmaxWeightFamily α` equals the Bayesian fusion of
the probability vectors at $\xi_1$ and $\xi_2$. -/
theorem softmax_add_weight_eq_bayesianFusion (α : Literal → Fin m → ℝ)
    (j : Fin m) (ξ₁ ξ₂ : ℝ) (ℓ : Literal) :
    (softmaxWeightFamily α).prob ℓ j (ξ₁ + ξ₂) =
      bayesianFusion
        (fun ℓ' ↦ (softmaxWeightFamily α).prob ℓ' j ξ₁)
        (fun ℓ' ↦ (softmaxWeightFamily α).prob ℓ' j ξ₂) ℓ := by
  let S₁ : ℝ := ∑ ℓ' : Literal, Real.exp (α ℓ' j * ξ₁)
  let S₂ : ℝ := ∑ ℓ' : Literal, Real.exp (α ℓ' j * ξ₂)
  have hS₁ : S₁ ≠ 0 := (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  have hS₂ : S₂ ≠ 0 := (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  have hS₁₂ : S₁ * S₂ ≠ 0 := mul_ne_zero hS₁ hS₂
  have hterm (ℓ' : Literal) :
      (softmaxWeightFamily α).prob ℓ' j ξ₁ * (softmaxWeightFamily α).prob ℓ' j ξ₂ =
        Real.exp (α ℓ' j * (ξ₁ + ξ₂)) / (S₁ * S₂) := by
    rw [softmaxWeightFamily_prob, softmaxWeightFamily_prob, div_mul_div_comm,
      ← Real.exp_add, ← mul_add]
  rw [bayesianFusion_apply, softmaxWeightFamily_prob]
  simp_rw [hterm, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hS₁₂]

/-- For two PDNFs $Z_1, Z_2$ evaluated under `softmaxWeightFamily α`, the realization probability
vector of the sum $Z_1 + Z_2$ at every time step $i$ and variable $j$ equals the Bayesian fusion
of the corresponding probability vectors of $Z_1$ and $Z_2$. -/
theorem softmax_add_eq_bayesianFusion (α : Literal → Fin m → ℝ)
    (Z₁ Z₂ : PDNF m n) (i : Fin n) (j : Fin m) (ℓ : Literal) :
    (softmaxWeightFamily α).prob ℓ j ((Z₁ + Z₂).weights i j) =
      bayesianFusion
        (fun ℓ' ↦ (softmaxWeightFamily α).prob ℓ' j (Z₁.weights i j))
        (fun ℓ' ↦ (softmaxWeightFamily α).prob ℓ' j (Z₂.weights i j)) ℓ := by
  rw [PDNF.add_weights]
  exact softmax_add_weight_eq_bayesianFusion α j (Z₁.weights i j) (Z₂.weights i j) ℓ

/-- Coordinatewise proportionality under `softmaxWeightFamily α`: at each $(i, j)$ there exists a
strictly positive constant $c > 0$ independent of $\ell$ such that
$F_\ell^j((Z_1 + Z_2)_{ij}) = c \cdot F_\ell^j((Z_1)_{ij}) F_\ell^j((Z_2)_{ij})$. -/
theorem softmax_add_proportional (α : Literal → Fin m → ℝ)
    (Z₁ Z₂ : PDNF m n) (i : Fin n) (j : Fin m) :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : Literal,
      (softmaxWeightFamily α).prob ℓ j ((Z₁ + Z₂).weights i j) =
        c * ((softmaxWeightFamily α).prob ℓ j (Z₁.weights i j) *
          (softmaxWeightFamily α).prob ℓ j (Z₂.weights i j)) := by
  let denom : ℝ := ∑ ℓ' : Literal,
    (softmaxWeightFamily α).prob ℓ' j (Z₁.weights i j) *
      (softmaxWeightFamily α).prob ℓ' j (Z₂.weights i j)
  have hdenom : 0 < denom := Finset.sum_pos
    (fun ℓ' _ ↦ mul_pos (softmaxWeightFamily_prob_pos α ℓ' j _)
      (softmaxWeightFamily_prob_pos α ℓ' j _))
    Finset.univ_nonempty
  refine ⟨denom⁻¹, inv_pos.mpr hdenom, fun ℓ ↦ ?_⟩
  rw [softmax_add_eq_bayesianFusion, bayesianFusion_apply, div_eq_inv_mul]

private lemma sum_venjunction_prod_eq_prod_sum (f : Fin n → Fin m → Literal → ℝ) :
    (∑ v : Venjunction m n, ∏ i : Fin n, ∏ j : Fin m, f i j (v i j)) =
      ∏ i : Fin n, ∏ j : Fin m, ∑ ℓ : Literal, f i j ℓ := by
  have h1 := Finset.prod_univ_sum
    (fun _ : Fin n ↦ (Finset.univ : Finset (Fin m → Literal)))
    (fun i w ↦ ∏ j : Fin m, f i j (w j))
  rw [Fintype.piFinset_univ] at h1
  change (∑ v : Fin n → Fin m → Literal, _) = _
  rw [← h1]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h2 := Finset.prod_univ_sum
    (fun _ : Fin m ↦ (Finset.univ : Finset Literal))
    (fun j ℓ ↦ f i j ℓ)
  rw [Fintype.piFinset_univ] at h2
  exact h2.symm

/-- Joint venjunction Bayesian fusion (real-valued): under `softmaxWeightFamily α`, the joint
venjunction distribution $\mu_{Z_1 + Z_2}$ is the normalized pointwise product of $\mu_{Z_1}$ and
$\mu_{Z_2}$ over $\mathcal{V}(m, n)$. -/
theorem pdnfPMF_softmax_add_toReal (α : Literal → Fin m → ℝ)
    (Z₁ Z₂ : PDNF m n) (v : Venjunction m n) :
    (pdnfPMF (softmaxWeightFamily α) (Z₁ + Z₂) v).toReal =
      ((pdnfPMF (softmaxWeightFamily α) Z₁ v).toReal *
        (pdnfPMF (softmaxWeightFamily α) Z₂ v).toReal) /
      ∑ v' : Venjunction m n,
        (pdnfPMF (softmaxWeightFamily α) Z₁ v').toReal *
          (pdnfPMF (softmaxWeightFamily α) Z₂ v').toReal := by
  have hprod_mul (v' : Venjunction m n) :
      (pdnfPMF (softmaxWeightFamily α) Z₁ v').toReal *
          (pdnfPMF (softmaxWeightFamily α) Z₂ v').toReal =
        ∏ i : Fin n, ∏ j : Fin m,
          (softmaxWeightFamily α).prob (v' i j) j (Z₁.weights i j) *
            (softmaxWeightFamily α).prob (v' i j) j (Z₂.weights i j) := by
    rw [pdnfPMF_apply_toReal, pdnfPMF_apply_toReal, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib.symm
  rw [pdnfPMF_apply_toReal]
  simp_rw [hprod_mul]
  rw [sum_venjunction_prod_eq_prod_sum fun i j ℓ ↦
    (softmaxWeightFamily α).prob ℓ j (Z₁.weights i j) *
      (softmaxWeightFamily α).prob ℓ j (Z₂.weights i j)]
  simp_rw [softmax_add_eq_bayesianFusion, bayesianFusion_apply, Finset.prod_div_distrib]

/-- Joint venjunction Bayesian fusion in `ℝ≥0∞`: `pdnfPMF (softmaxWeightFamily α) (Z₁ + Z₂) v`
equals the normalized product of `pdnfPMF (softmaxWeightFamily α) Z₁ v` and
`pdnfPMF (softmaxWeightFamily α) Z₂ v`. -/
theorem pdnfPMF_softmax_add_eq_div (α : Literal → Fin m → ℝ)
    (Z₁ Z₂ : PDNF m n) (v : Venjunction m n) :
    pdnfPMF (softmaxWeightFamily α) (Z₁ + Z₂) v =
      (pdnfPMF (softmaxWeightFamily α) Z₁ v * pdnfPMF (softmaxWeightFamily α) Z₂ v) /
      ∑ v' : Venjunction m n,
        pdnfPMF (softmaxWeightFamily α) Z₁ v' * pdnfPMF (softmaxWeightFamily α) Z₂ v' := by
  set F := softmaxWeightFamily α
  have hfin_lhs : pdnfPMF F (Z₁ + Z₂) v ≠ ⊤ := PMF.apply_ne_top _ _
  have hnum_toReal (v' : Venjunction m n) :
      (pdnfPMF F Z₁ v' * pdnfPMF F Z₂ v') =
        ENNReal.ofReal ((pdnfPMF F Z₁ v').toReal * (pdnfPMF F Z₂ v').toReal) := by
    rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  have hden_pos : 0 < ∑ v' : Venjunction m n,
      (pdnfPMF F Z₁ v').toReal * (pdnfPMF F Z₂ v').toReal := by
    refine Finset.sum_pos (fun v' _ ↦ ?_) Finset.univ_nonempty
    rw [pdnfPMF_apply_toReal, pdnfPMF_apply_toReal]
    exact mul_pos
      (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ softmaxWeightFamily_prob_pos α _ _ _)
      (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ softmaxWeightFamily_prob_pos α _ _ _)
  rw [← ENNReal.ofReal_toReal hfin_lhs, pdnfPMF_softmax_add_toReal]
  simp_rw [hnum_toReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_div_of_pos hden_pos]

/-- Joint venjunction proportionality: there exists a finite nonzero constant $c \in \mathbb{R}_{
\ge 0}^\infty$ independent of $v$ such that `pdnfPMF (softmaxWeightFamily α) (Z₁ + Z₂) v = c *
(pdnfPMF (softmaxWeightFamily α) Z₁ v * pdnfPMF (softmaxWeightFamily α) Z₂ v)`. -/
theorem pdnfPMF_softmax_add_proportional (α : Literal → Fin m → ℝ) (Z₁ Z₂ : PDNF m n) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ v : Venjunction m n,
      pdnfPMF (softmaxWeightFamily α) (Z₁ + Z₂) v =
        c * (pdnfPMF (softmaxWeightFamily α) Z₁ v * pdnfPMF (softmaxWeightFamily α) Z₂ v) := by
  set F := softmaxWeightFamily α
  set S : ℝ≥0∞ := ∑ v' : Venjunction m n, pdnfPMF F Z₁ v' * pdnfPMF F Z₂ v'
  have hS_ne_top : S ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun v' _ ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hS_ne_zero : S ≠ 0 := by
    have hv₀ : pdnfPMF F Z₁ default * pdnfPMF F Z₂ default ≠ 0 := by
      rw [pdnfPMF_apply, pdnfPMF_apply]
      exact mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
          ENNReal.ofReal_ne_zero_iff.mpr (softmaxWeightFamily_prob_pos α _ _ _))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
          ENNReal.ofReal_ne_zero_iff.mpr (softmaxWeightFamily_prob_pos α _ _ _))
    have hle : pdnfPMF F Z₁ default * pdnfPMF F Z₂ default ≤ S :=
      Finset.single_le_sum (f := fun v' ↦ pdnfPMF F Z₁ v' * pdnfPMF F Z₂ v')
        (fun _ _ ↦ bot_le) (Finset.mem_univ default)
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hv₀) hle)
  refine ⟨S⁻¹, ENNReal.inv_ne_zero.mpr hS_ne_top, ENNReal.inv_ne_top.mpr hS_ne_zero, fun v ↦ ?_⟩
  rw [pdnfPMF_softmax_add_eq_div, div_eq_mul_inv, mul_comm]

end SoftmaxComposition

/-! ### 4. Characterization of the Exponential Family -/

section Characterization

/-- Characterization of the exponential softmax family: if $F_\ell : \mathbb{R} \to (0, 1)$ are
continuous functions summing to `1` such that $F_\ell(\xi + \eta)$ equals the Bayesian fusion of
$F(\xi)$ and $F(\eta)$ for all $\xi, \eta \in \mathbb{R}$, then there exist constants
$\alpha_\ell \in \mathbb{R}$ such that $F_\ell(\xi) = \exp(\alpha_\ell \xi) / \sum_{\ell'}
\exp(\alpha_{\ell'} \xi)$ for all $\ell$ and $\xi$. -/
theorem bayesianFusion_characterization (F : Literal → ℝ → ℝ)
    (hcont : ∀ ℓ, Continuous (F ℓ))
    (hpos : ∀ ℓ ξ, 0 < F ℓ ξ)
    (hsum : ∀ ξ, ∑ ℓ : Literal, F ℓ ξ = 1)
    (hfus : ∀ ξ η ℓ, F ℓ (ξ + η) = bayesianFusion (fun ℓ' ↦ F ℓ' ξ) (fun ℓ' ↦ F ℓ' η) ℓ) :
    ∃ α : Literal → ℝ, ∀ ℓ ξ,
      F ℓ ξ = Real.exp (α ℓ * ξ) / ∑ ℓ' : Literal, Real.exp (α ℓ' * ξ) := by
  let g : Literal → ℝ → ℝ := fun ℓ ξ ↦ Real.log (F ℓ ξ)
  have hg_cont (ℓ : Literal) : Continuous (g ℓ) :=
    Continuous.log (hcont ℓ) fun ξ ↦ (hpos ℓ ξ).ne'
  have hg_exp (ℓ : Literal) (ξ : ℝ) : Real.exp (g ℓ ξ) = F ℓ ξ :=
    Real.exp_log (hpos ℓ ξ)
  have hS_pos (ξ η : ℝ) : 0 < ∑ ℓ' : Literal, F ℓ' ξ * F ℓ' η :=
    Finset.sum_pos (fun ℓ' _ ↦ mul_pos (hpos ℓ' ξ) (hpos ℓ' η)) Finset.univ_nonempty
  have hg_feq (ℓ : Literal) (ξ η : ℝ) :
      g ℓ (ξ + η) - g ℓ ξ - g ℓ η = -Real.log (∑ ℓ' : Literal, F ℓ' ξ * F ℓ' η) := by
    have hlog : g ℓ (ξ + η) =
        Real.log ((F ℓ ξ * F ℓ η) / ∑ ℓ' : Literal, F ℓ' ξ * F ℓ' η) := by
      simp only [g]
      rw [hfus ξ η ℓ, bayesianFusion_apply]
    rw [hlog, Real.log_div (mul_pos (hpos ℓ ξ) (hpos ℓ η)).ne' (hS_pos ξ η).ne',
      Real.log_mul (hpos ℓ ξ).ne' (hpos ℓ η).ne']
    simp only [g]
    ring
  have hdiff_add (ℓ : Literal) (ξ η : ℝ) :
      (g ℓ (ξ + η) - g .absent (ξ + η)) =
        (g ℓ ξ - g .absent ξ) + (g ℓ η - g .absent η) := by
    have h1 := hg_feq ℓ ξ η
    have h2 := hg_feq .absent ξ η
    linarith
  have hdiff_zero (ℓ : Literal) : g ℓ 0 - g .absent 0 = 0 := by
    have h0 := hdiff_add ℓ 0 0
    rw [add_zero] at h0
    linarith
  let φ : Literal → (ℝ →+ ℝ) := fun ℓ ↦
    { toFun := fun ξ ↦ g ℓ ξ - g .absent ξ
      map_zero' := hdiff_zero ℓ
      map_add' := hdiff_add ℓ }
  have hφ_cont (ℓ : Literal) : Continuous (φ ℓ) :=
    (hg_cont ℓ).sub (hg_cont .absent)
  let L : Literal → (ℝ →L[ℝ] ℝ) := fun ℓ ↦ (φ ℓ).toRealLinearMap (hφ_cont ℓ)
  let α : Literal → ℝ := fun ℓ ↦ L ℓ 1
  have hφ_eq (ℓ : Literal) (ξ : ℝ) : g ℓ ξ - g .absent ξ = α ℓ * ξ := by
    have hlin : L ℓ ξ = α ℓ * ξ := by
      calc L ℓ ξ = L ℓ (ξ • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
        _ = ξ • L ℓ 1 := (L ℓ).map_smul ξ 1
        _ = α ℓ * ξ := by rw [smul_eq_mul, mul_comm]
    simpa only [L, AddMonoidHom.coe_toRealLinearMap, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      using hlin
  refine ⟨α, fun ℓ ξ ↦ ?_⟩
  have hg_rel (ℓ' : Literal) : F ℓ' ξ = Real.exp (g .absent ξ) * Real.exp (α ℓ' * ξ) := by
    rw [← hg_exp ℓ' ξ, ← Real.exp_add]
    congr 1
    linarith [hφ_eq ℓ' ξ]
  have hnorm : Real.exp (g .absent ξ) * ∑ ℓ' : Literal, Real.exp (α ℓ' * ξ) = 1 := by
    rw [Finset.mul_sum]
    simpa only [← hg_rel] using hsum ξ
  have hsum_exp_ne : (∑ ℓ' : Literal, Real.exp (α ℓ' * ξ)) ≠ 0 :=
    (Finset.sum_exp_pos Finset.univ_nonempty (fun ℓ' ↦ α ℓ' * ξ)).ne'
  rw [eq_div_iff hsum_exp_ne, hg_rel ℓ]
  calc Real.exp (g .absent ξ) * Real.exp (α ℓ * ξ) * ∑ ℓ' : Literal, Real.exp (α ℓ' * ξ)
      = (Real.exp (g .absent ξ) * ∑ ℓ' : Literal, Real.exp (α ℓ' * ξ)) *
          Real.exp (α ℓ * ξ) := by ring
    _ = Real.exp (α ℓ * ξ) := by rw [hnorm, one_mul]

/-- Complete equivalence for ternary probability families: for a continuous, strictly positive,
normalized family $F : \mathrm{Literal} \to \mathbb{R} \to \mathbb{R}$, weight addition
corresponds to Bayesian fusion if and only if $F$ has the exponential softmax form. -/
theorem bayesianFusion_iff_softmax (F : Literal → ℝ → ℝ)
    (hcont : ∀ ℓ, Continuous (F ℓ))
    (hpos : ∀ ℓ ξ, 0 < F ℓ ξ)
    (hsum : ∀ ξ, ∑ ℓ : Literal, F ℓ ξ = 1) :
    (∀ ξ η ℓ, F ℓ (ξ + η) = bayesianFusion (fun ℓ' ↦ F ℓ' ξ) (fun ℓ' ↦ F ℓ' η) ℓ) ↔
      ∃ α : Literal → ℝ, ∀ ℓ ξ,
        F ℓ ξ = Real.exp (α ℓ * ξ) / ∑ ℓ' : Literal, Real.exp (α ℓ' * ξ) := by
  refine ⟨bayesianFusion_characterization F hcont hpos hsum, ?_⟩
  rintro ⟨α, hF⟩ ξ η ℓ
  let α' : Literal → Fin 1 → ℝ := fun ℓ' _ ↦ α ℓ'
  have hconv (ℓ' : Literal) (ζ : ℝ) : F ℓ' ζ = (softmaxWeightFamily α').prob ℓ' 0 ζ := by
    rw [hF ℓ' ζ, softmaxWeightFamily_prob]
  simp_rw [hconv]
  exact softmax_add_weight_eq_bayesianFusion α' 0 ξ η ℓ

end Characterization

/-! ### 5. Coupon-Collector Sample Complexity Bound for PDNF Languages -/

section SampleComplexity

variable {m n : ℕ}

/-- Joint probability mass function of $N$ independent identically distributed venjunction draws
from `pdnfPMF F Z`. -/
noncomputable def iidVenjunctionPMF (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    PMF (Fin N → Venjunction m n) :=
  PMF.pi fun _ : Fin N ↦ pdnfPMF F Z

/-- Definitional unfolding of `iidVenjunctionPMF`. -/
lemma iidVenjunctionPMF_def (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    iidVenjunctionPMF F Z N = PMF.pi fun _ : Fin N ↦ pdnfPMF F Z := rfl

/-- Pointwise mass of an $N$-sample trajectory under `iidVenjunctionPMF`. -/
@[simp] theorem iidVenjunctionPMF_apply (F : ParametricWeightFamily m) (Z : PDNF m n)
    (N : ℕ) (ω : Fin N → Venjunction m n) :
    iidVenjunctionPMF F Z N ω = ∏ k : Fin N, pdnfPMF F Z (ω k) := rfl

/-- Failure event in which at least one venjunction in the generated language $L(Z)$ is missed
across all $N$ observations. -/
def unseenVenjunctionEvent (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    Set (Fin N → Venjunction m n) :=
  {ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v}

/-- Definitional unfolding of `unseenVenjunctionEvent`. -/
lemma unseenVenjunctionEvent_def (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    unseenVenjunctionEvent F Z N =
      {ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v} := rfl

/-- Membership in `unseenVenjunctionEvent F Z N`. -/
@[simp] theorem mem_unseenVenjunctionEvent_iff (F : ParametricWeightFamily m)
    (Z : PDNF m n) (N : ℕ) (ω : Fin N → Venjunction m n) :
    ω ∈ unseenVenjunctionEvent F Z N ↔ ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v := Iff.rfl

/-- Success event in which every venjunction in $L(Z)$ appears at least once among $N$
observations. -/
def allSeenVenjunctionEvent (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    Set (Fin N → Venjunction m n) :=
  {ω : Fin N → Venjunction m n | ∀ v ∈ pdnfLanguage F Z, ∃ k : Fin N, ω k = v}

/-- Definitional unfolding of `allSeenVenjunctionEvent`. -/
lemma allSeenVenjunctionEvent_def (F : ParametricWeightFamily m) (Z : PDNF m n) (N : ℕ) :
    allSeenVenjunctionEvent F Z N =
      {ω : Fin N → Venjunction m n | ∀ v ∈ pdnfLanguage F Z, ∃ k : Fin N, ω k = v} := rfl

/-- Membership in `allSeenVenjunctionEvent F Z N`. -/
@[simp] theorem mem_allSeenVenjunctionEvent_iff (F : ParametricWeightFamily m)
    (Z : PDNF m n) (N : ℕ) (ω : Fin N → Venjunction m n) :
    ω ∈ allSeenVenjunctionEvent F Z N ↔ ∀ v ∈ pdnfLanguage F Z, ∃ k : Fin N, ω k = v := Iff.rfl

private lemma single_miss_measure_le (F : ParametricWeightFamily m) (Z : PDNF m n)
    (N : ℕ) (v : Venjunction m n) {p_min : ℝ}
    (hv : p_min ≤ (pdnfPMF F Z v).toReal) :
    (PMF.pi fun _ : Fin N ↦ pdnfPMF F Z).toMeasure
        {ω : Fin N → Venjunction m n | ∀ k : Fin N, ω k ≠ v} ≤
      ENNReal.ofReal (Real.exp (-p_min * (N : ℝ))) := by
  let p := pdnfPMF F Z
  let Sv : Finset (Venjunction m n) := Finset.univ.erase v
  let Av : Finset (Fin N → Venjunction m n) := Fintype.piFinset fun _ : Fin N ↦ Sv
  have hset : ({ω : Fin N → Venjunction m n | ∀ k : Fin N, ω k ≠ v} :
      Set (Fin N → Venjunction m n)) = (Av : Set (Fin N → Venjunction m n)) := by
    ext ω
    simp only [Av, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Sv, Finset.mem_erase,
      Finset.mem_univ, and_true]
  have hp_le_one : (p v).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p v)
  have hp_min_le_one : p_min ≤ 1 := hv.trans hp_le_one
  have hsum_all : ∑ u : Venjunction m n, (p u).toReal = 1 := by
    have htsum : ∑' u : Venjunction m n, p u = 1 := p.tsum_coe
    rw [tsum_fintype] at htsum
    have htr := congr_arg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top p u), ENNReal.toReal_one] at htr
    exact htr
  have hsum_erase_real : ∑ u ∈ Sv, (p u).toReal = 1 - (p v).toReal := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Venjunction m n))
      (fun u ↦ (p u).toReal) (Finset.mem_univ v)
    rw [hsum_all] at hadd
    linarith
  have hsum_erase : ∑ u ∈ Sv, p u = ENNReal.ofReal (1 - (p v).toReal) := by
    have hconv : ∀ u ∈ Sv, p u = ENNReal.ofReal (p u).toReal := fun u _ ↦
      (ENNReal.ofReal_toReal (PMF.apply_ne_top p u)).symm
    rw [Finset.sum_congr rfl hconv, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg,
      hsum_erase_real]
  rw [hset, PMF.toMeasure_apply_finset]
  simp_rw [PMF.pi_apply]
  rw [← Finset.prod_univ_sum (fun _ : Fin N ↦ Sv) (fun _ u ↦ p u)]
  simp only [hsum_erase, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - (p v).toReal) ^ N
      ≤ (1 - p_min) ^ N :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp_le_one) (sub_le_sub_left hv 1) N
    _ ≤ (Real.exp (-p_min)) ^ N :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp_min_le_one) (Real.one_sub_le_exp_neg p_min) N
    _ = Real.exp (-p_min * (N : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- Sharp language-cardinality coupon-collector bound: if every occurring venjunction in $L(Z)$
has probability at least $p_{\min} > 0$ and $N \ge p_{\min}^{-1} \log(|L(Z)| / \delta)$, then the
probability that some venjunction in $L(Z)$ is missed in $N$ i.i.d. draws is at most $\delta$. -/
theorem coupon_collector_language_card_bound (F : ParametricWeightFamily m) (Z : PDNF m n)
    {N : ℕ} {p_min δ : ℝ} (hp_min : 0 < p_min) (hδ : 0 < δ)
    (hmin : ∀ v ∈ pdnfLanguage F Z, p_min ≤ (pdnfPMF F Z v).toReal)
    (hN : (1 / p_min) * Real.log (((pdnfLanguageFinset F Z).card : ℝ) / δ) ≤ (N : ℝ)) :
    (PMF.pi fun _ : Fin N ↦ pdnfPMF F Z).toMeasure
        {ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v} ≤
      ENNReal.ofReal δ := by
  let μ := (PMF.pi fun _ : Fin N ↦ pdnfPMF F Z).toMeasure
  let L := pdnfLanguageFinset F Z
  have hcard_pos : 0 < (L.card : ℝ) := by
    exact_mod_cast (card_pdnfLanguage_bounds F Z).1
  have hunion : ({ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v} :
      Set (Fin N → Venjunction m n)) =
      ⋃ v ∈ L, {ω : Fin N → Venjunction m n | ∀ k : Fin N, ω k ≠ v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine exists_congr fun v ↦ and_congr_left fun _ ↦ ?_
    rw [← coe_pdnfLanguageFinset F Z, Finset.mem_coe]
  have hlog_le : Real.log ((L.card : ℝ) / δ) ≤ p_min * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN hp_min.le
    rwa [← mul_assoc, mul_one_div_cancel hp_min.ne', one_mul] at hmul
  have hexp_le : (L.card : ℝ) * Real.exp (-p_min * (N : ℝ)) ≤ δ := by
    have hneg : -p_min * (N : ℝ) ≤ -Real.log ((L.card : ℝ) / δ) := by linarith
    have hexp1 : Real.exp (-p_min * (N : ℝ)) ≤ Real.exp (-Real.log ((L.card : ℝ) / δ)) :=
      Real.exp_le_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (div_pos hcard_pos hδ), inv_div] at hexp1
    calc (L.card : ℝ) * Real.exp (-p_min * (N : ℝ))
        ≤ (L.card : ℝ) * (δ / (L.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp1 hcard_pos.le
      _ = δ := mul_div_cancel₀ δ hcard_pos.ne'
  calc μ {ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v}
      = μ (⋃ v ∈ L, {ω : Fin N → Venjunction m n | ∀ k : Fin N, ω k ≠ v}) := by rw [hunion]
    _ ≤ ∑ v ∈ L, μ {ω : Fin N → Venjunction m n | ∀ k : Fin N, ω k ≠ v} :=
        measure_biUnion_finset_le L _
    _ ≤ ∑ _ ∈ L, ENNReal.ofReal (Real.exp (-p_min * (N : ℝ))) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hv_mem : v ∈ pdnfLanguage F Z := by
          rwa [← coe_pdnfLanguageFinset F Z, Finset.mem_coe]
        exact single_miss_measure_le F Z N v (hmin v hv_mem)
    _ = ENNReal.ofReal ((L.card : ℝ) * Real.exp (-p_min * (N : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hexp_le

/-- Uniform $3^{nm}$ coupon-collector sample complexity bound: if every occurring venjunction in
$L(Z)$ has probability at least $p_{\min} > 0$, then $N \ge p_{\min}^{-1} \log(3^{nm} / \delta)$
independent draws from `pdnfPMF F Z` miss any venjunction in $L(Z)$ with probability at most
$\delta$. -/
theorem coupon_collector_venjunction_bound (F : ParametricWeightFamily m) (Z : PDNF m n)
    {N : ℕ} {p_min δ : ℝ} (hp_min : 0 < p_min) (hδ : 0 < δ)
    (hmin : ∀ v ∈ pdnfLanguage F Z, p_min ≤ (pdnfPMF F Z v).toReal)
    (hN : (1 / p_min) * Real.log ((3 : ℝ) ^ (n * m) / δ) ≤ (N : ℝ)) :
    (PMF.pi fun _ : Fin N ↦ pdnfPMF F Z).toMeasure
        {ω : Fin N → Venjunction m n | ∃ v ∈ pdnfLanguage F Z, ∀ k : Fin N, ω k ≠ v} ≤
      ENNReal.ofReal δ := by
  refine coupon_collector_language_card_bound F Z hp_min hδ hmin ?_
  have hcard_pos : 0 < ((pdnfLanguageFinset F Z).card : ℝ) := by
    exact_mod_cast (card_pdnfLanguage_bounds F Z).1
  have hcard_le : ((pdnfLanguageFinset F Z).card : ℝ) ≤ (3 : ℝ) ^ (n * m) := by
    exact_mod_cast (card_pdnfLanguage_bounds F Z).2
  have hlog : Real.log (((pdnfLanguageFinset F Z).card : ℝ) / δ) ≤
      Real.log ((3 : ℝ) ^ (n * m) / δ) :=
    Real.log_le_log (div_pos hcard_pos hδ) (div_le_div_of_nonneg_right hcard_le hδ.le)
  exact (mul_le_mul_of_nonneg_left hlog (one_div_nonneg.mpr hp_min.le)).trans hN

/-- Complementary confidence bound: under the hypotheses of `coupon_collector_venjunction_bound`,
the probability of observing every venjunction in $L(Z)$ at least once in $N$ independent draws is
at least $1 - \delta$. -/
theorem coupon_collector_all_seen_prob_ge (F : ParametricWeightFamily m) (Z : PDNF m n)
    {N : ℕ} {p_min δ : ℝ} (hp_min : 0 < p_min) (hδ : 0 < δ)
    (hmin : ∀ v ∈ pdnfLanguage F Z, p_min ≤ (pdnfPMF F Z v).toReal)
    (hN : (1 / p_min) * Real.log ((3 : ℝ) ^ (n * m) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ ((iidVenjunctionPMF F Z N).toMeasure (allSeenVenjunctionEvent F Z N)).toReal := by
  let μ := (iidVenjunctionPMF F Z N).toMeasure
  have hcompl : allSeenVenjunctionEvent F Z N = (unseenVenjunctionEvent F Z N)ᶜ := by
    ext ω
    simp only [mem_allSeenVenjunctionEvent_iff, Set.mem_compl_iff, mem_unseenVenjunctionEvent_iff]
    push Not
    rfl
  have hmeas : MeasurableSet (unseenVenjunctionEvent F Z N) :=
    (Set.toFinite _).measurableSet
  have hprob_compl : μ (allSeenVenjunctionEvent F Z N) = 1 - μ (unseenVenjunctionEvent F Z N) := by
    rw [hcompl, prob_compl_eq_one_sub hmeas]
  have hbound : μ (unseenVenjunctionEvent F Z N) ≤ ENNReal.ofReal δ :=
    coupon_collector_venjunction_bound F Z hp_min hδ hmin hN
  have htr_le : (μ (unseenVenjunctionEvent F Z N)).toReal ≤ δ := by
    calc (μ (unseenVenjunctionEvent F Z N)).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      _ = δ := ENNReal.toReal_ofReal hδ.le
  have htr_compl : (μ (allSeenVenjunctionEvent F Z N)).toReal =
      1 - (μ (unseenVenjunctionEvent F Z N)).toReal := by
    rw [hprob_compl, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

end SampleComplexity

end Papers.arxiv_2603_11083
