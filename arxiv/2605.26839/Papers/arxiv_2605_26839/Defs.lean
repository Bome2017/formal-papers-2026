module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maiken Gravgaard, Simon Kristensen,
   Jaroslav Hančl, "Lower bounds for the Hausdorff dimension of expressible sets",
   arXiv:2605.26839, https://arxiv.org/abs/2605.26839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Expressible Sets, Generalized Cantor Sets, and the Digit-Tree Construction

Core definitions and Cantor-tree representation for $1$-indexed expressible sets of real numbers
$$
  \mathcal{K}(A, (\mathbb{D}_n)_{n = 1}^\infty)
    = \left\{ \sum_{n = 1}^\infty \frac{1}{d_n a_n} : d_n \in \mathbb{D}_n \cap \mathbb{N}_{\ge 1}
      \right\}
$$
and nested closed-interval generalized Cantor sets in $\mathbb{R}$.

## Main declarations

- `ExpressibleSet.expressibleSet`, `ExpressibleSet.fullExpressibleSet`: $1$-indexed digit-restricted
  and unrestricted expressible sets in $\mathbb{R}$, together with membership, digit-monotonicity,
  and integer-scaling inclusion lemmas (`ExpressibleSet.expressibleSet_mono_digits`,
  `ExpressibleSet.expressibleSet_subset_fullExpressibleSet`,
  `ExpressibleSet.expressibleSet_mul_subset_fullExpressibleSet`).
- `ExpressibleSet.IsGeneralizedCantorSet`: nested closed-interval Cantor tree predicate on
  $\mathbb{R}$ indexed by paths $\omega \in \prod_{j : \mathbb{N}} \mathrm{Fin}(m_{j + 1})$.
- `ExpressibleSet.expressibleDigit`, `ExpressibleSet.expressibleCantorLeft`,
  `ExpressibleSet.expressibleCantorRight`: explicit level-$k$ interval endpoints
  $a_k(\omega) = \sum_{j = 1}^k \frac{1}{d_j(\omega) a_j}
    + \sum_{j = k + 1}^\infty \frac{1}{d_{\max}(j) a_j}$ and
  $b_k(\omega) = \sum_{j = 1}^k \frac{1}{d_j(\omega) a_j}
    + \sum_{j = k + 1}^\infty \frac{1}{d_{\min}(j) a_j}$ for finite digit sets.
- `ExpressibleSet.isGeneralizedCantorSet_expressibleSet`: every expressible set with positive base
  sequence $a_n > 0$, $\sum_{n = 1}^\infty 1 / a_n < \infty$, and finite nonempty positive digit
  sets $\mathbb{D}_n$ of cardinality $m_n$ forms a generalized Cantor set.
- `ExpressibleSet.exists_lt_digits_gap_le_abs_sub_expressibleCantor`,
  `ExpressibleSet.le_abs_sub_of_mem_expressibleCantor_Icc`: sibling interval gap lower bounds in the
  digit Cantor tree.

## Source correspondence

- Section 1 (Equation (1), `eq:expressible`):
  `ExpressibleSet.expressibleSet`, `ExpressibleSet.fullExpressibleSet`,
  `ExpressibleSet.expressibleSet_mono_digits`,
  `ExpressibleSet.expressibleSet_subset_fullExpressibleSet`,
  `ExpressibleSet.expressibleSet_mul_subset_fullExpressibleSet`.
- Section 2 (Figure 1, `fig: dim`): `ExpressibleSet.IsGeneralizedCantorSet`.
- Section 3 (Figure 2, `fig: cantor`): `ExpressibleSet.expressibleDigit`,
  `ExpressibleSet.expressibleCantorLeft`, `ExpressibleSet.expressibleCantorRight`,
  `ExpressibleSet.isGeneralizedCantorSet_expressibleSet`,
  `ExpressibleSet.exists_lt_digits_gap_le_abs_sub_expressibleCantor`,
  `ExpressibleSet.le_abs_sub_of_mem_expressibleCantor_Icc`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26839

namespace ExpressibleSet

open Filter Set
open scoped Topology

section ExpressibleSetBasic

/-- The $1$-indexed expressible set $\mathcal{K}(A, (\mathbb{D}_n)_{n = 1}^\infty)$ associated to a
real sequence $a : \mathbb{N} \to \mathbb{R}$ and positive-integer digit sets
$D : \mathbb{N} \to \mathrm{Set}\,\mathbb{N}$, consisting of all convergent series sums
$\sum_{n = 1}^\infty \frac{1}{d_n a_n}$ with $1 \le d_n$ and $d_n \in D_n$ for every $n \ge 1$. -/
def expressibleSet (a : ℕ → ℝ) (D : ℕ → Set ℕ) : Set ℝ :=
  {x : ℝ | ∃ d : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ∈ D n) ∧
    HasSum (fun k : ℕ ↦ 1 / ((d (k + 1) : ℝ) * a (k + 1))) x}

/-- Explicit unfolding equation for `ExpressibleSet.expressibleSet`. -/
lemma expressibleSet_def (a : ℕ → ℝ) (D : ℕ → Set ℕ) :
    expressibleSet a D =
      {x : ℝ | ∃ d : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ∈ D n) ∧
        HasSum (fun k : ℕ ↦ 1 / ((d (k + 1) : ℝ) * a (k + 1))) x} := rfl

@[simp, grind =]
lemma mem_expressibleSet_iff {a : ℕ → ℝ} {D : ℕ → Set ℕ} {x : ℝ} :
    x ∈ expressibleSet a D ↔
      ∃ d : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ∈ D n) ∧
        HasSum (fun k : ℕ ↦ 1 / ((d (k + 1) : ℝ) * a (k + 1))) x := Iff.rfl

/-- The unrestricted $1$-indexed expressible set
$\mathcal{K}(A) = \left\{\sum_{n = 1}^\infty \frac{1}{d_n a_n} : d_n \in \mathbb{N}_{\ge 1}\right\}$
allowing arbitrary positive integer digits at every index $n \ge 1$. -/
def fullExpressibleSet (a : ℕ → ℝ) : Set ℝ :=
  expressibleSet a (fun _ ↦ {d : ℕ | 1 ≤ d})

/-- Explicit unfolding equation for `ExpressibleSet.fullExpressibleSet`. -/
lemma fullExpressibleSet_def (a : ℕ → ℝ) :
    fullExpressibleSet a = expressibleSet a (fun _ ↦ {d : ℕ | 1 ≤ d}) := rfl

@[simp, grind =]
lemma mem_fullExpressibleSet_iff {a : ℕ → ℝ} {x : ℝ} :
    x ∈ fullExpressibleSet a ↔
      ∃ d : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ d n) ∧
        HasSum (fun k : ℕ ↦ 1 / ((d (k + 1) : ℝ) * a (k + 1))) x := by
  simp only [fullExpressibleSet_def, mem_expressibleSet_iff, Set.mem_ofPred_eq, and_self]

/-- Enlarging the allowed digit sets at indices $n \ge 1$ enlarges the expressible set. -/
theorem expressibleSet_mono_digits {a : ℕ → ℝ} {D D' : ℕ → Set ℕ}
    (hsub : ∀ n, 1 ≤ n → D n ⊆ D' n) :
    expressibleSet a D ⊆ expressibleSet a D' := by
  rintro x ⟨d, hd, hsum⟩
  exact ⟨d, fun n hn ↦ ⟨(hd n hn).1, hsub n hn (hd n hn).2⟩, hsum⟩

/-- Every digit-restricted expressible set is contained in the full expressible set of the same
sequence. -/
theorem expressibleSet_subset_fullExpressibleSet (a : ℕ → ℝ) (D : ℕ → Set ℕ) :
    expressibleSet a D ⊆ fullExpressibleSet a := by
  intro x hx
  rw [mem_fullExpressibleSet_iff]
  rcases mem_expressibleSet_iff.mp hx with ⟨d, hd, hsum⟩
  exact ⟨d, fun n hn ↦ (hd n hn).1, hsum⟩

/-- Scaling a sequence $a_n$ by positive integers $c_n \ge 1$ ($n \ge 1$) maps any expressible set
of $(c_n a_n)_{n \ge 1}$ into the full expressible set of $(a_n)_{n \ge 1}$, by absorbing $c_n$ into
the positive integer digit $d_n c_n \ge 1$. -/
theorem expressibleSet_mul_subset_fullExpressibleSet {a : ℕ → ℝ} {c : ℕ → ℕ} {D : ℕ → Set ℕ}
    (hc : ∀ n, 1 ≤ n → 1 ≤ c n) :
    expressibleSet (fun n ↦ (c n : ℝ) * a n) D ⊆ fullExpressibleSet a := by
  intro x hx
  rw [mem_fullExpressibleSet_iff]
  rcases mem_expressibleSet_iff.mp hx with ⟨d, hd, hsum⟩
  refine ⟨fun n ↦ d n * c n, fun n hn ↦ Nat.mul_pos (hd n hn).1 (hc n hn), ?_⟩
  refine hsum.congr_fun fun k ↦ ?_
  push_cast
  ring

end ExpressibleSetBasic

section GeneralizedCantorSet

/-- A subset $C \subseteq \mathbb{R}$ is a generalized Cantor set with $1$-indexed branching counts
$m : \mathbb{N} \to \mathbb{N}$ and level-$k$ interval endpoints
$a_{\mathrm{End}}, b_{\mathrm{End}} : \mathbb{N} \to
\bigl(\prod_{j : \mathbb{N}} \mathrm{Fin}(m_{j + 1})\bigr) \to \mathbb{R}$ if $m_n \ge 1$ for all
$n \ge 1$, the intervals $[a_{\mathrm{End}}(k, \omega), b_{\mathrm{End}}(k, \omega)]$ are nonempty
and nested along every path $\omega$, the level-$k$ endpoints depend only on coordinates $j < k$,
and $C = \bigcap_{k = 0}^\infty \bigcup_\omega
[a_{\mathrm{End}}(k, \omega), b_{\mathrm{End}}(k, \omega)]$. -/
def IsGeneralizedCantorSet (C : Set ℝ) (m : ℕ → ℕ)
    (aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ) : Prop :=
  (∀ n, 1 ≤ n → 1 ≤ m n) ∧
  (∀ k ω, aEnd k ω ≤ bEnd k ω) ∧
  (∀ k ω, aEnd k ω ≤ aEnd (k + 1) ω) ∧
  (∀ k ω, bEnd (k + 1) ω ≤ bEnd k ω) ∧
  (∀ k ω ω', (∀ j < k, ω j = ω' j) → aEnd k ω = aEnd k ω') ∧
  (∀ k ω ω', (∀ j < k, ω j = ω' j) → bEnd k ω = bEnd k ω') ∧
  C = ⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))), Set.Icc (aEnd k ω) (bEnd k ω)

/-- Explicit unfolding equation for `ExpressibleSet.IsGeneralizedCantorSet`. -/
lemma isGeneralizedCantorSet_def (C : Set ℝ) (m : ℕ → ℕ)
    (aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ) :
    IsGeneralizedCantorSet C m aEnd bEnd =
      ((∀ n, 1 ≤ n → 1 ≤ m n) ∧
      (∀ k ω, aEnd k ω ≤ bEnd k ω) ∧
      (∀ k ω, aEnd k ω ≤ aEnd (k + 1) ω) ∧
      (∀ k ω, bEnd (k + 1) ω ≤ bEnd k ω) ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → aEnd k ω = aEnd k ω') ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → bEnd k ω = bEnd k ω') ∧
      C = ⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))), Set.Icc (aEnd k ω) (bEnd k ω)) := rfl

@[simp, grind =]
lemma isGeneralizedCantorSet_iff {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ} :
    IsGeneralizedCantorSet C m aEnd bEnd ↔
      (∀ n, 1 ≤ n → 1 ≤ m n) ∧
      (∀ k ω, aEnd k ω ≤ bEnd k ω) ∧
      (∀ k ω, aEnd k ω ≤ aEnd (k + 1) ω) ∧
      (∀ k ω, bEnd (k + 1) ω ≤ bEnd k ω) ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → aEnd k ω = aEnd k ω') ∧
      (∀ k ω ω', (∀ j < k, ω j = ω' j) → bEnd k ω = bEnd k ω') ∧
      C = ⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))), Set.Icc (aEnd k ω) (bEnd k ω) := Iff.rfl

lemma IsGeneralizedCantorSet.hm_pos {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) : ∀ n, 1 ≤ n → 1 ≤ m n := h.1

lemma IsGeneralizedCantorSet.hle {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) : ∀ k ω, aEnd k ω ≤ bEnd k ω := h.2.1

lemma IsGeneralizedCantorSet.ha_mono {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) : ∀ k ω, aEnd k ω ≤ aEnd (k + 1) ω := h.2.2.1

lemma IsGeneralizedCantorSet.hb_anti {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) : ∀ k ω, bEnd (k + 1) ω ≤ bEnd k ω := h.2.2.2.1

lemma IsGeneralizedCantorSet.ha_dep {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) :
    ∀ k ω ω', (∀ j < k, ω j = ω' j) → aEnd k ω = aEnd k ω' := h.2.2.2.2.1

lemma IsGeneralizedCantorSet.hb_dep {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) :
    ∀ k ω ω', (∀ j < k, ω j = ω' j) → bEnd k ω = bEnd k ω' := h.2.2.2.2.2.1

lemma IsGeneralizedCantorSet.eq_iInter {C : Set ℝ} {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (h : IsGeneralizedCantorSet C m aEnd bEnd) :
    C = ⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))), Set.Icc (aEnd k ω) (bEnd k ω) :=
  h.2.2.2.2.2.2

end GeneralizedCantorSet

section ExpressibleCantorTree

/-- Order-preserving enumeration of the $(j + 1)$-st finite digit set $D(j + 1)$ by
$\mathrm{Fin}(m(j + 1))$ when $D(j + 1)$ is finite of cardinality $m(j + 1)$ (defaulting to $0$
outside that domain). -/
noncomputable def expressibleDigit (D : ℕ → Set ℕ) (m : ℕ → ℕ) (j : ℕ)
    (i : Fin (m (j + 1))) : ℕ := by
  classical
  exact if h : (D (j + 1)).Finite ∧ (D (j + 1)).ncard = m (j + 1) then
    h.1.toFinset.orderEmbOfFin (by rw [← Set.ncard_eq_toFinset_card (D (j + 1)) h.1, h.2]) i
  else
    0

/-- Explicit unfolding equation for `ExpressibleSet.expressibleDigit`. -/
lemma expressibleDigit_def (D : ℕ → Set ℕ) (m : ℕ → ℕ) (j : ℕ) (i : Fin (m (j + 1))) :
    expressibleDigit D m j i = by
      classical
      exact if h : (D (j + 1)).Finite ∧ (D (j + 1)).ncard = m (j + 1) then
        h.1.toFinset.orderEmbOfFin (by rw [← Set.ncard_eq_toFinset_card (D (j + 1)) h.1, h.2]) i
      else
        0 := rfl

lemma expressibleDigit_mem {D : ℕ → Set ℕ} {m : ℕ → ℕ} {j : ℕ}
    (hfin : (D (j + 1)).Finite) (hcard : (D (j + 1)).ncard = m (j + 1))
    (i : Fin (m (j + 1))) :
    expressibleDigit D m j i ∈ D (j + 1) := by
  rw [expressibleDigit_def]
  split_ifs with h
  · exact h.1.mem_toFinset.mp (Finset.orderEmbOfFin_mem h.1.toFinset _ i)
  · exact absurd ⟨hfin, hcard⟩ h

lemma expressibleDigit_strictMono {D : ℕ → Set ℕ} {m : ℕ → ℕ} {j : ℕ}
    (hfin : (D (j + 1)).Finite) (hcard : (D (j + 1)).ncard = m (j + 1)) :
    StrictMono (expressibleDigit D m j) := by
  intro i₁ i₂ hi
  rw [expressibleDigit_def, expressibleDigit_def]
  split_ifs with h
  · exact (h.1.toFinset.orderEmbOfFin _).strictMono hi
  · exact absurd ⟨hfin, hcard⟩ h

lemma exists_expressibleDigit_eq {D : ℕ → Set ℕ} {m : ℕ → ℕ} {j : ℕ}
    (hfin : (D (j + 1)).Finite) (hcard : (D (j + 1)).ncard = m (j + 1))
    {d : ℕ} (hd : d ∈ D (j + 1)) :
    ∃ i : Fin (m (j + 1)), expressibleDigit D m j i = d := by
  have hmem : d ∈ Set.range (hfin.toFinset.orderEmbOfFin
      (by rw [← Set.ncard_eq_toFinset_card (D (j + 1)) hfin, hcard])) := by
    rw [Finset.range_orderEmbOfFin]
    exact hfin.mem_toFinset.mpr hd
  rcases hmem with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [expressibleDigit_def]
  split_ifs with h
  · exact hi
  · exact absurd ⟨hfin, hcard⟩ h

/-- Level-$k$ left endpoint map of the expressible-set Cantor tree:
$$
  a_k(\omega) = \sum_{j = 0}^{k - 1} \frac{1}{d_{j + 1}(\omega) a_{j + 1}}
    + \sum_{i = 0}^\infty \frac{1}{\sup D(i + k + 1) \cdot a_{i + k + 1}}.
$$ -/
noncomputable def expressibleCantorLeft (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) : ℝ :=
  (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) +
    ∑' i : ℕ, 1 / (↑(sSup (D (i + k + 1))) * a (i + k + 1))

/-- Explicit unfolding equation for `ExpressibleSet.expressibleCantorLeft`. -/
lemma expressibleCantorLeft_def (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) :
    expressibleCantorLeft a D m k ω =
      (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) +
        ∑' i : ℕ, 1 / (↑(sSup (D (i + k + 1))) * a (i + k + 1)) := rfl

/-- Level-$k$ right endpoint map of the expressible-set Cantor tree:
$$
  b_k(\omega) = \sum_{j = 0}^{k - 1} \frac{1}{d_{j + 1}(\omega) a_{j + 1}}
    + \sum_{i = 0}^\infty \frac{1}{\inf D(i + k + 1) \cdot a_{i + k + 1}}.
$$ -/
noncomputable def expressibleCantorRight (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) : ℝ :=
  (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) +
    ∑' i : ℕ, 1 / (↑(sInf (D (i + k + 1))) * a (i + k + 1))

/-- Explicit unfolding equation for `ExpressibleSet.expressibleCantorRight`. -/
lemma expressibleCantorRight_def (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) :
    expressibleCantorRight a D m k ω =
      (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) +
        ∑' i : ℕ, 1 / (↑(sInf (D (i + k + 1))) * a (i + k + 1)) := rfl

private lemma summable_one_div_digit_mul {a : ℕ → ℝ} {d : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n) (hd : ∀ n, 1 ≤ n → 1 ≤ d n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    Summable (fun k : ℕ ↦ 1 / ((d (k + 1) : ℝ) * a (k + 1))) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsumm
  · have ha := ha_pos (k + 1) (Nat.le_add_left 1 k)
    positivity
  · have ha := ha_pos (k + 1) (Nat.le_add_left 1 k)
    have hd1 : (1 : ℝ) ≤ (d (k + 1) : ℝ) := by exact_mod_cast hd (k + 1) (Nat.le_add_left 1 k)
    exact one_div_le_one_div_of_le ha (le_mul_of_one_le_left ha.le hd1)

private lemma one_div_digit_le_of_le {a : ℝ} {u v : ℕ} (ha : 0 < a) (hu : 1 ≤ u) (huv : u ≤ v) :
    1 / ((v : ℝ) * a) ≤ 1 / ((u : ℝ) * a) := by
  have hu' : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have huv' : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  exact one_div_le_one_div_of_le (mul_pos hu' ha) (mul_le_mul_of_nonneg_right huv' ha.le)

private lemma summable_one_div_sInf_mul {a : ℕ → ℝ} {D : ℕ → Set ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    Summable (fun r : ℕ ↦ 1 / (↑(sInf (D (r + 1))) * a (r + 1))) :=
  summable_one_div_digit_mul (d := fun n ↦ sInf (D n)) ha_pos
    (fun n hn ↦ hD_pos n hn (Nat.sInf_mem (hne n hn))) hsumm

private lemma summable_one_div_sSup_mul {a : ℕ → ℝ} {D : ℕ → Set ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    Summable (fun r : ℕ ↦ 1 / (↑(sSup (D (r + 1))) * a (r + 1))) :=
  summable_one_div_digit_mul (d := fun n ↦ sSup (D n)) ha_pos
    (fun n hn ↦ hD_pos n hn (Nat.sSup_mem (hne n hn) (hfin n hn).bddAbove)) hsumm

private lemma expressibleCantorLeft_le_right {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) :
    expressibleCantorLeft a D m k ω ≤ expressibleCantorRight a D m k ω := by
  rw [expressibleCantorLeft_def, expressibleCantorRight_def]
  refine add_le_add_right (Summable.tsum_le_tsum (fun i ↦ ?_)
    ((summable_nat_add_iff k).mpr (summable_one_div_sSup_mul ha_pos hfin hne hD_pos hsumm))
    ((summable_nat_add_iff k).mpr (summable_one_div_sInf_mul ha_pos hne hD_pos hsumm))) _
  have hn : 1 ≤ i + k + 1 := Nat.le_add_left 1 (i + k)
  exact one_div_digit_le_of_le (ha_pos _ hn) (hD_pos _ hn (Nat.sInf_mem (hne _ hn)))
    (le_csSup (hfin _ hn).bddAbove (Nat.sInf_mem (hne _ hn)))

private lemma expressibleCantorLeft_mono {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) :
    expressibleCantorLeft a D m k ω ≤ expressibleCantorLeft a D m (k + 1) ω := by
  have hsumm_max := summable_one_div_sSup_mul ha_pos hfin hne hD_pos hsumm
  rw [expressibleCantorLeft_def, expressibleCantorLeft_def, Finset.sum_range_succ]
  have hts : (∑' i : ℕ, 1 / (↑(sSup (D (i + k + 1))) * a (i + k + 1))) =
      1 / (↑(sSup (D (k + 1))) * a (k + 1)) +
        ∑' i : ℕ, 1 / (↑(sSup (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1)) := by
    have h := Summable.tsum_eq_zero_add ((summable_nat_add_iff k).mpr hsumm_max)
    rw [zero_add] at h
    exact h.trans (congrArg _ (tsum_congr fun i ↦ by
      rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega]))
  rw [hts]
  have hn1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hd_mem := expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω k)
  have hterm : 1 / (↑(sSup (D (k + 1))) * a (k + 1)) ≤
      1 / ((expressibleDigit D m k (ω k) : ℝ) * a (k + 1)) :=
    one_div_digit_le_of_le (ha_pos _ hn1) (hD_pos _ hn1 hd_mem)
      (le_csSup (hfin _ hn1).bddAbove hd_mem)
  linarith

private lemma expressibleCantorRight_anti {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    (k : ℕ) (ω : ∀ j : ℕ, Fin (m (j + 1))) :
    expressibleCantorRight a D m (k + 1) ω ≤ expressibleCantorRight a D m k ω := by
  have hsumm_min := summable_one_div_sInf_mul ha_pos hne hD_pos hsumm
  rw [expressibleCantorRight_def, expressibleCantorRight_def, Finset.sum_range_succ]
  have hts : (∑' i : ℕ, 1 / (↑(sInf (D (i + k + 1))) * a (i + k + 1))) =
      1 / (↑(sInf (D (k + 1))) * a (k + 1)) +
        ∑' i : ℕ, 1 / (↑(sInf (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1)) := by
    have h := Summable.tsum_eq_zero_add ((summable_nat_add_iff k).mpr hsumm_min)
    rw [zero_add] at h
    exact h.trans (congrArg _ (tsum_congr fun i ↦ by
      rw [show i + 1 + k + 1 = i + (k + 1) + 1 by omega]))
  rw [hts]
  have hn1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hd_mem := expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω k)
  have hterm : 1 / ((expressibleDigit D m k (ω k) : ℝ) * a (k + 1)) ≤
      1 / (↑(sInf (D (k + 1))) * a (k + 1)) :=
    one_div_digit_le_of_le (ha_pos _ hn1) (hD_pos _ hn1 (Nat.sInf_mem (hne _ hn1)))
      (Nat.sInf_le hd_mem)
  linarith

private lemma expressibleCantorLeft_congr (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω ω' : ∀ j : ℕ, Fin (m (j + 1))) (h : ∀ j < k, ω j = ω' j) :
    expressibleCantorLeft a D m k ω = expressibleCantorLeft a D m k ω' := by
  rw [expressibleCantorLeft_def, expressibleCantorLeft_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

private lemma expressibleCantorRight_congr (a : ℕ → ℝ) (D : ℕ → Set ℕ) (m : ℕ → ℕ)
    (k : ℕ) (ω ω' : ∀ j : ℕ, Fin (m (j + 1))) (h : ∀ j < k, ω j = ω' j) :
    expressibleCantorRight a D m k ω = expressibleCantorRight a D m k ω' := by
  rw [expressibleCantorRight_def, expressibleCantorRight_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

private lemma expressibleSet_subset_iInter_cantor {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    expressibleSet a D ⊆
      ⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))),
        Set.Icc (expressibleCantorLeft a D m k ω) (expressibleCantorRight a D m k ω) := by
  rintro x ⟨d, hd, hsum⟩
  have hsumm_min := summable_one_div_sInf_mul ha_pos hne hD_pos hsumm
  have hsumm_max := summable_one_div_sSup_mul ha_pos hfin hne hD_pos hsumm
  have hex_i : ∀ j : ℕ, ∃ i : Fin (m (j + 1)), expressibleDigit D m j i = d (j + 1) :=
    fun j ↦ exists_expressibleDigit_eq (hfin _ (Nat.le_add_left 1 j))
      (hcard _ (Nat.le_add_left 1 j)) (hd _ (Nat.le_add_left 1 j)).2
  let ω : ∀ j : ℕ, Fin (m (j + 1)) := fun j ↦ (hex_i j).choose
  have hω : ∀ j : ℕ, expressibleDigit D m j (ω j) = d (j + 1) := fun j ↦ (hex_i j).choose_spec
  rw [Set.mem_iInter]
  intro k
  rw [Set.mem_iUnion]
  refine ⟨ω, ?_⟩
  have hx_eq : x = (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) +
      ∑' i : ℕ, 1 / ((d (i + k + 1) : ℝ) * a (i + k + 1)) := by
    have hsplit := Summable.sum_add_tsum_nat_add k hsum.summable
    rw [← hsum.tsum_eq, ← hsplit]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  have hsumm_d : Summable (fun i : ℕ ↦ 1 / ((d (i + k + 1) : ℝ) * a (i + k + 1))) :=
    (summable_nat_add_iff k).mpr hsum.summable
  rw [Set.mem_Icc, expressibleCantorLeft_def, expressibleCantorRight_def, hx_eq]
  constructor
  · refine add_le_add_right (Summable.tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff k).mpr hsumm_max) hsumm_d) _
    have hn : 1 ≤ i + k + 1 := Nat.le_add_left 1 (i + k)
    exact one_div_digit_le_of_le (ha_pos _ hn) (hd _ hn).1
      (le_csSup (hfin _ hn).bddAbove (hd _ hn).2)
  · refine add_le_add_right (Summable.tsum_le_tsum (fun i ↦ ?_)
      hsumm_d ((summable_nat_add_iff k).mpr hsumm_min)) _
    have hn : 1 ≤ i + k + 1 := Nat.le_add_left 1 (i + k)
    exact one_div_digit_le_of_le (ha_pos _ hn) (hD_pos _ hn (Nat.sInf_mem (hne _ hn)))
      (Nat.sInf_le (hd _ hn).2)

private lemma exists_common_path_of_forall_exists_Icc {m : ℕ → ℕ}
    {aEnd bEnd : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ}
    (ha_mono : ∀ k ω, aEnd k ω ≤ aEnd (k + 1) ω)
    (hb_anti : ∀ k ω, bEnd (k + 1) ω ≤ bEnd k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → aEnd k ω = aEnd k ω')
    (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → bEnd k ω = bEnd k ω')
    {x : ℝ} (hx : ∀ k, ∃ ω, x ∈ Set.Icc (aEnd k ω) (bEnd k ω)) :
    ∃ ω : (∀ j : ℕ, Fin (m (j + 1))), ∀ k, x ∈ Set.Icc (aEnd k ω) (bEnd k ω) := by
  let ωseq : ℕ → ∀ j : ℕ, Fin (m (j + 1)) := fun k ↦ (hx k).choose
  have hωseq : ∀ k, x ∈ Set.Icc (aEnd k (ωseq k)) (bEnd k (ωseq k)) := fun k ↦ (hx k).choose_spec
  obtain ⟨ω, -, hcl⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map ωseq atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
  refine ⟨ω, fun k ↦ ?_⟩
  have hnhds : ((Finset.range k : Set ℕ).pi fun j ↦ ({ω j} : Set (Fin (m (j + 1))))) ∈ 𝓝 ω :=
    set_pi_mem_nhds (Finset.finite_toSet _) fun j _ ↦ mem_nhds_discrete.mpr rfl
  have hfreq : ∃ᶠ N in atTop, ∀ j < k, ωseq N j = ω j := by
    have hf := mapClusterPt_iff_frequently.mp hcl _ hnhds
    exact hf.mono fun N hN j hj ↦ hN j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
  obtain ⟨N, hpre, hNk⟩ := (hfreq.and_eventually (eventually_ge_atTop k)).exists
  have hmono_a : Monotone (fun r ↦ aEnd r (ωseq N)) :=
    monotone_nat_of_le_succ fun r ↦ ha_mono r (ωseq N)
  have hanti_b : Antitone (fun r ↦ bEnd r (ωseq N)) :=
    antitone_nat_of_succ_le fun r ↦ hb_anti r (ωseq N)
  rw [← ha_dep k (ωseq N) ω hpre, ← hb_dep k (ωseq N) ω hpre]
  exact ⟨(hmono_a hNk).trans (hωseq N).1, (hωseq N).2.trans (hanti_b hNk)⟩

private lemma iInter_cantor_subset_expressibleSet {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    (⋂ k : ℕ, ⋃ ω : (∀ j : ℕ, Fin (m (j + 1))),
      Set.Icc (expressibleCantorLeft a D m k ω) (expressibleCantorRight a D m k ω)) ⊆
      expressibleSet a D := by
  intro x hx
  have hx' : ∀ k, ∃ ω, x ∈ Set.Icc (expressibleCantorLeft a D m k ω)
      (expressibleCantorRight a D m k ω) := fun k ↦ Set.mem_iUnion.mp (Set.mem_iInter.mp hx k)
  obtain ⟨ω, hx_all⟩ := exists_common_path_of_forall_exists_Icc
    (expressibleCantorLeft_mono ha_pos hfin hne hD_pos hcard hsumm)
    (expressibleCantorRight_anti ha_pos hfin hne hD_pos hcard hsumm)
    (expressibleCantorLeft_congr a D m) (expressibleCantorRight_congr a D m) hx'
  have hsumm_min := summable_one_div_sInf_mul ha_pos hne hD_pos hsumm
  have hsumm_max := summable_one_div_sSup_mul ha_pos hfin hne hD_pos hsumm
  let d : ℕ → ℕ := fun n ↦ match n with
    | 0 => 1
    | j + 1 => expressibleDigit D m j (ω j)
  have hd : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ∈ D n := fun n hn ↦ by
    rcases n with _ | j
    · omega
    · have hmem := expressibleDigit_mem (hfin (j + 1) hn) (hcard (j + 1) hn) (ω j)
      exact ⟨hD_pos (j + 1) hn hmem, hmem⟩
  have hsumm_d : Summable (fun j : ℕ ↦ 1 / ((d (j + 1) : ℝ) * a (j + 1))) :=
    summable_one_div_digit_mul ha_pos (fun n hn ↦ (hd n hn).1) hsumm
  refine ⟨d, hd, ?_⟩
  have htend_part : Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, 1 / ((d (j + 1) : ℝ) * a (j + 1)))
      atTop (𝓝 (∑' j : ℕ, 1 / ((d (j + 1) : ℝ) * a (j + 1)))) :=
    hsumm_d.hasSum.tendsto_sum_nat
  have htend_tail_max : Tendsto
      (fun k : ℕ ↦ ∑' i : ℕ, 1 / (↑(sSup (D (i + k + 1))) * a (i + k + 1))) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, (∑' i : ℕ, 1 / (↑(sSup (D (i + k + 1))) * a (i + k + 1))) =
        (∑' r : ℕ, 1 / (↑(sSup (D (r + 1))) * a (r + 1))) -
          ∑ r ∈ Finset.range k, 1 / (↑(sSup (D (r + 1))) * a (r + 1)) := fun k ↦ by
      linarith [Summable.sum_add_tsum_nat_add k hsumm_max]
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' r : ℕ, 1 / (↑(sSup (D (r + 1))) * a (r + 1)))).sub
      hsumm_max.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have htend_tail_min : Tendsto
      (fun k : ℕ ↦ ∑' i : ℕ, 1 / (↑(sInf (D (i + k + 1))) * a (i + k + 1))) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, (∑' i : ℕ, 1 / (↑(sInf (D (i + k + 1))) * a (i + k + 1))) =
        (∑' r : ℕ, 1 / (↑(sInf (D (r + 1))) * a (r + 1))) -
          ∑ r ∈ Finset.range k, 1 / (↑(sInf (D (r + 1))) * a (r + 1)) := fun k ↦ by
      linarith [Summable.sum_add_tsum_nat_add k hsumm_min]
    simp_rw [heq]
    have hsub := (tendsto_const_nhds (x := ∑' r : ℕ, 1 / (↑(sInf (D (r + 1))) * a (r + 1)))).sub
      hsumm_min.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  have htend_left : Tendsto (fun k ↦ expressibleCantorLeft a D m k ω) atTop
      (𝓝 (∑' j : ℕ, 1 / ((d (j + 1) : ℝ) * a (j + 1)))) := by
    simpa only [expressibleCantorLeft_def, add_zero] using htend_part.add htend_tail_max
  have htend_right : Tendsto (fun k ↦ expressibleCantorRight a D m k ω) atTop
      (𝓝 (∑' j : ℕ, 1 / ((d (j + 1) : ℝ) * a (j + 1)))) := by
    simpa only [expressibleCantorRight_def, add_zero] using htend_part.add htend_tail_min
  have hx_tend : Tendsto (fun _ : ℕ ↦ x) atTop
      (𝓝 (∑' j : ℕ, 1 / ((d (j + 1) : ℝ) * a (j + 1)))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_left htend_right
      (fun k ↦ (hx_all k).1) (fun k ↦ (hx_all k).2)
  rw [tendsto_nhds_unique tendsto_const_nhds hx_tend]
  exact hsumm_d.hasSum

/-- If $a_n > 0$ for all $n \ge 1$, $\sum_{n = 1}^\infty 1 / a_n$ converges, and each digit set
$D_n$ ($n \ge 1$) is a finite nonempty subset of $\mathbb{N}_{\ge 1}$ of cardinality $m_n$, then
$\mathcal{K}(A, (D_n)_{n = 1}^\infty)$ is a generalized Cantor set with level-$k$ interval endpoints
`ExpressibleSet.expressibleCantorLeft` and `ExpressibleSet.expressibleCantorRight`. -/
theorem isGeneralizedCantorSet_expressibleSet {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1))) :
    IsGeneralizedCantorSet (expressibleSet a D) m
      (expressibleCantorLeft a D m) (expressibleCantorRight a D m) :=
  ⟨fun n hn ↦ hcard n hn ▸ (hne n hn).ncard_pos (hfin n hn),
    expressibleCantorLeft_le_right ha_pos hfin hne hD_pos hsumm,
    expressibleCantorLeft_mono ha_pos hfin hne hD_pos hcard hsumm,
    expressibleCantorRight_anti ha_pos hfin hne hD_pos hcard hsumm,
    expressibleCantorLeft_congr a D m,
    expressibleCantorRight_congr a D m,
    Subset.antisymm
      (expressibleSet_subset_iInter_cantor ha_pos hfin hne hD_pos hcard hsumm)
      (iInter_cantor_subset_expressibleSet ha_pos hfin hne hD_pos hcard hsumm)⟩

private lemma ordered_sibling_gap_le_sub {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) :
    (1 / ((expressibleDigit D m k (ω k) : ℝ) * a (k + 1)) -
        1 / ((expressibleDigit D m k (ω' k) : ℝ) * a (k + 1))) -
      (∑' i : ℕ, (1 / (↑(sInf (D (k + 2 + i))) * a (k + 2 + i)) -
        1 / (↑(sSup (D (k + 2 + i))) * a (k + 2 + i)))) =
      expressibleCantorLeft a D m (k + 1) ω - expressibleCantorRight a D m (k + 1) ω' := by
  have hsumm_min : Summable (fun i : ℕ ↦
      1 / (↑(sInf (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr (summable_one_div_sInf_mul ha_pos hne hD_pos hsumm)
  have hsumm_max : Summable (fun i : ℕ ↦
      1 / (↑(sSup (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1))) :=
    (summable_nat_add_iff (k + 1)).mpr (summable_one_div_sSup_mul ha_pos hfin hne hD_pos hsumm)
  have hpre_sum : (∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω j) : ℝ) * a (j + 1))) =
      ∑ j ∈ Finset.range k, 1 / ((expressibleDigit D m j (ω' j) : ℝ) * a (j + 1)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]
  have hidx : ∀ i : ℕ, k + 2 + i = i + (k + 1) + 1 := fun i ↦ by omega
  have htsum_sub : (∑' i : ℕ, (1 / (↑(sInf (D (k + 2 + i))) * a (k + 2 + i)) -
        1 / (↑(sSup (D (k + 2 + i))) * a (k + 2 + i)))) =
      (∑' i : ℕ, 1 / (↑(sInf (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1))) -
        ∑' i : ℕ, 1 / (↑(sSup (D (i + (k + 1) + 1))) * a (i + (k + 1) + 1)) := by
    simp_rw [hidx]
    exact Summable.tsum_sub hsumm_min hsumm_max
  rw [expressibleCantorLeft_def, expressibleCantorRight_def, Finset.sum_range_succ,
    Finset.sum_range_succ, hpre_sum, htsum_sub]
  ring

/-- **Sibling interval gap lower bound** in the expressible-set Cantor tree: if $\omega$ and
$\omega'$ agree on coordinates $j < k$ and $\omega_k \ne \omega'_k$, then there exist distinct
digits $u, v \in D(k + 1)$ with $u < v$ such that every
$x \in [a_{k + 1}(\omega), b_{k + 1}(\omega)]$ and
$y \in [a_{k + 1}(\omega'), b_{k + 1}(\omega')]$ satisfy
$$
  \left(\frac{1}{u a_{k + 1}} - \frac{1}{v a_{k + 1}}\right)
    - \sum_{i = 0}^\infty \left(\frac{1}{\inf D(k + 2 + i) \cdot a_{k + 2 + i}}
      - \frac{1}{\sup D(k + 2 + i) \cdot a_{k + 2 + i}}\right)
    \le |x - y|.
$$ -/
theorem exists_lt_digits_gap_le_abs_sub_expressibleCantor {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) (hne_ω : ω k ≠ ω' k) :
    ∃ u ∈ D (k + 1), ∃ v ∈ D (k + 1), u < v ∧
      ∀ x ∈ Set.Icc (expressibleCantorLeft a D m (k + 1) ω)
          (expressibleCantorRight a D m (k + 1) ω),
      ∀ y ∈ Set.Icc (expressibleCantorLeft a D m (k + 1) ω')
          (expressibleCantorRight a D m (k + 1) ω'),
        (1 / ((u : ℝ) * a (k + 1)) - 1 / ((v : ℝ) * a (k + 1))) -
          (∑' i : ℕ, (1 / (↑(sInf (D (k + 2 + i))) * a (k + 2 + i)) -
            1 / (↑(sSup (D (k + 2 + i))) * a (k + 2 + i)))) ≤ |x - y| := by
  have hn1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
  rcases lt_or_gt_of_ne hne_ω with hlt | hgt
  · refine ⟨expressibleDigit D m k (ω k), expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω k),
      expressibleDigit D m k (ω' k), expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω' k),
      expressibleDigit_strictMono (hfin _ hn1) (hcard _ hn1) hlt, fun x hx y hy ↦ ?_⟩
    rw [ordered_sibling_gap_le_sub ha_pos hfin hne hD_pos hsumm hpre]
    exact (by linarith [hx.1, hy.2] :
      expressibleCantorLeft a D m (k + 1) ω - expressibleCantorRight a D m (k + 1) ω' ≤ x - y).trans
      (le_abs_self (x - y))
  · refine ⟨expressibleDigit D m k (ω' k), expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω' k),
      expressibleDigit D m k (ω k), expressibleDigit_mem (hfin _ hn1) (hcard _ hn1) (ω k),
      expressibleDigit_strictMono (hfin _ hn1) (hcard _ hn1) hgt, fun x hx y hy ↦ ?_⟩
    have hpre' : ∀ j < k, ω' j = ω j := fun j hj ↦ (hpre j hj).symm
    rw [ordered_sibling_gap_le_sub ha_pos hfin hne hD_pos hsumm hpre', abs_sub_comm]
    exact (by linarith [hy.1, hx.2] :
      expressibleCantorLeft a D m (k + 1) ω' - expressibleCantorRight a D m (k + 1) ω ≤ y - x).trans
      (le_abs_self (y - x))

/-- Uniform sibling separation at level $k + 1$ in the expressible-set Cantor tree from any lower
bound $\delta$ valid across all pairs of distinct ordered digits $u < v$ in $D(k + 1)$. -/
theorem le_abs_sub_of_mem_expressibleCantor_Icc {a : ℕ → ℝ} {D : ℕ → Set ℕ} {m : ℕ → ℕ} {δ : ℝ}
    (ha_pos : ∀ n, 1 ≤ n → 0 < a n)
    (hfin : ∀ n, 1 ≤ n → (D n).Finite)
    (hne : ∀ n, 1 ≤ n → (D n).Nonempty)
    (hD_pos : ∀ n, 1 ≤ n → D n ⊆ {d : ℕ | 1 ≤ d})
    (hcard : ∀ n, 1 ≤ n → (D n).ncard = m n)
    (hsumm : Summable (fun k : ℕ ↦ 1 / a (k + 1)))
    {k : ℕ}
    (hδ : ∀ u ∈ D (k + 1), ∀ v ∈ D (k + 1), u < v →
      δ ≤ (1 / ((u : ℝ) * a (k + 1)) - 1 / ((v : ℝ) * a (k + 1))) -
        ∑' i : ℕ, (1 / (↑(sInf (D (k + 2 + i))) * a (k + 2 + i)) -
          1 / (↑(sSup (D (k + 2 + i))) * a (k + 2 + i))))
    {ω ω' : ∀ j : ℕ, Fin (m (j + 1))}
    (hpre : ∀ j < k, ω j = ω' j) (hne_ω : ω k ≠ ω' k)
    {x y : ℝ}
    (hx : x ∈ Set.Icc (expressibleCantorLeft a D m (k + 1) ω)
      (expressibleCantorRight a D m (k + 1) ω))
    (hy : y ∈ Set.Icc (expressibleCantorLeft a D m (k + 1) ω')
      (expressibleCantorRight a D m (k + 1) ω')) :
    δ ≤ |x - y| := by
  obtain ⟨u, hu, v, hv, huv, hgap⟩ :=
    exists_lt_digits_gap_le_abs_sub_expressibleCantor ha_pos hfin hne hD_pos hcard hsumm hpre hne_ω
  exact (hδ u hu v hv huv).trans (hgap x hx y hy)

end ExpressibleCantorTree

end ExpressibleSet

end Papers.arxiv_2605_26839
