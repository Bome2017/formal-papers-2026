module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Positive Binary Distributions, Local Reweighting, and Dependence Nuclei

This module formalizes the foundational definitions for strictly positive $N$-partite binary
probability distributions on $\{-1, +1\}^N$ (`ℤˣ` for $\{-1, +1\}$ and `PMF (Fin N → ℤˣ)` for
joint probability tables), one-body marginals, marginal mean values, local positive reweightings,
and the dependence nucleus quotient.

## Main declarations

* `Papers.«arxiv-2610.12805».BinaryConfig`: the binary configuration space $\{-1, +1\}^N$
  modeled as `Fin N → ℤˣ`.
* `Papers.«arxiv-2610.12805».spinVal`: real spin value $\pm 1$ of a binary outcome in `ℤˣ`.
* `Papers.«arxiv-2610.12805».IsPositiveTable`: strict positivity $p(x) > 0$ on all
  configurations $x \in \{-1, +1\}^N$.
* `Papers.«arxiv-2610.12805».prob` and `Papers.«arxiv-2610.12805».mkPositiveTable`: real cell
  probabilities and construction of strictly positive binary `PMF`s from positive normalized
  weights.
* `Papers.«arxiv-2610.12805».marginalPlus` and `Papers.«arxiv-2610.12805».marginalMean`: one-body
  marginal probability $r_i = \Pr(X_i = +1)$ and mean value $m_i = \mathbb{E}[X_i] = 2 r_i - 1$.
* `Papers.«arxiv-2610.12805».reweightTable`, `Papers.«arxiv-2610.12805».LocalReweightRel`, and
  `Papers.«arxiv-2610.12805».DependenceNucleus`: local positive reweighting and the dependence
  nucleus equivalence class $[p]$.

## Source correspondence

* Section 2.2 (`subsec:setup`, `eq:positive-binary-table`): setup of strictly positive binary
  probability tables and one-body marginals $r_i$.
* Section 3.1 (`subsec:loglinear-review`, `eq:general-local-reweighting`): general $N$-partite
  local positive reweighting.
* Section 4.2 (`subsec:sklar-Npartite`, `eq:mi`): marginal mean values $m_i = 2 r_i - 1$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators ENNReal

/-- Binary configuration space $\{-1, +1\}^N$, where `1 : ℤˣ` represents $+1$ and `-1 : ℤˣ`
represents $-1$. -/
abbrev BinaryConfig (N : ℕ) : Type := Fin N → ℤˣ

/-- Real spin value $\pm 1$ associated to a unit $s \in \mathbb{Z}^\times$. -/
def spinVal (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

theorem spinVal_def (s : ℤˣ) : spinVal s = ((s : ℤ) : ℝ) := rfl

@[simp]
theorem spinVal_one : spinVal 1 = 1 := by simp [spinVal]

theorem spinVal_neg_one : spinVal (-1) = -1 := by simp [spinVal]

@[simp]
theorem spinVal_neg (s : ℤˣ) : spinVal (-s) = -spinVal s := by simp [spinVal]

@[simp]
theorem spinVal_mul (s t : ℤˣ) : spinVal (s * t) = spinVal s * spinVal t := by
  simp [spinVal]

@[simp]
theorem spinVal_sq (s : ℤˣ) : spinVal s ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

@[simp]
theorem spinVal_mul_self (s : ℤˣ) : spinVal s * spinVal s = 1 := by
  rw [← sq, spinVal_sq]

private theorem spin_cases (s : ℤˣ) : s = 1 ∨ s = -1 := Int.units_eq_one_or s

/-- Sum over $\mathbb{Z}^\times$ expands into the $+1$ and $-1$ terms. -/
theorem sum_units_int (f : ℤˣ → ℝ) : ∑ s : ℤˣ, f s = f 1 + f (-1) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact spin_cases s
  rw [huniv, Finset.sum_pair (by decide)]

/-- Every `f : ℤˣ → ℝ` is affine in `spinVal s`: `f s = a + b * spinVal s`. -/
theorem units_affine_decomp (f : ℤˣ → ℝ) (s : ℤˣ) :
    f s = (f 1 + f (-1)) / 2 + ((f 1 - f (-1)) / 2) * spinVal s := by
  rcases spin_cases s with rfl | rfl <;> simp <;> ring

/-- A binary probability mass function $p$ on $\{-1, +1\}^N$ is strictly positive if every cell
has positive probability $p(x) > 0$. -/
def IsPositiveTable {N : ℕ} (p : PMF (BinaryConfig N)) : Prop :=
  ∀ x : BinaryConfig N, 0 < p x

theorem isPositiveTable_def {N : ℕ} (p : PMF (BinaryConfig N)) :
    IsPositiveTable p ↔ ∀ x : BinaryConfig N, 0 < p x := Iff.rfl

/-- Real-valued probability mass $p(x) \in \mathbb{R}$ of a configuration $x$. -/
noncomputable def prob {N : ℕ} (p : PMF (BinaryConfig N)) (x : BinaryConfig N) : ℝ :=
  (p x).toReal

theorem prob_def {N : ℕ} (p : PMF (BinaryConfig N)) (x : BinaryConfig N) :
    prob p x = (p x).toReal := rfl

@[simp]
theorem prob_nonneg {N : ℕ} (p : PMF (BinaryConfig N)) (x : BinaryConfig N) :
    0 ≤ prob p x := ENNReal.toReal_nonneg

theorem prob_pos_iff {N : ℕ} (p : PMF (BinaryConfig N)) (x : BinaryConfig N) :
    0 < prob p x ↔ 0 < p x := by
  rw [prob_def, ENNReal.toReal_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, p.apply_lt_top x⟩⟩

theorem isPositiveTable_iff_prob_pos {N : ℕ} (p : PMF (BinaryConfig N)) :
    IsPositiveTable p ↔ ∀ x, 0 < prob p x :=
  forall_congr' fun x => (prob_pos_iff p x).symm

theorem IsPositiveTable.prob_pos {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    (x : BinaryConfig N) : 0 < prob p x :=
  (isPositiveTable_iff_prob_pos p).1 hp x

@[simp]
theorem sum_prob {N : ℕ} (p : PMF (BinaryConfig N)) :
    ∑ x : BinaryConfig N, prob p x = 1 := by
  have htsum : ∑' x : BinaryConfig N, p x = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hfin : ∑ x : BinaryConfig N, (p x).toReal = (∑ x : BinaryConfig N, p x).toReal :=
    (ENNReal.toReal_sum fun x _ => p.apply_ne_top x).symm
  simpa [prob, htsum] using hfin

/-- Construct a `PMF (BinaryConfig N)` from positive real weights summing to $1$. -/
noncomputable def mkPositiveTable {N : ℕ} (w : BinaryConfig N → ℝ)
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1) : PMF (BinaryConfig N) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hw_pos x).le), hw_sum, ENNReal.ofReal_one])

@[simp]
theorem prob_mkPositiveTable {N : ℕ} (w : BinaryConfig N → ℝ)
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1) (x : BinaryConfig N) :
    prob (mkPositiveTable w hw_pos hw_sum) x = w x := by
  simp [prob, mkPositiveTable, ENNReal.toReal_ofReal (hw_pos x).le]

theorem isPositiveTable_mkPositiveTable {N : ℕ} (w : BinaryConfig N → ℝ)
    (hw_pos : ∀ x, 0 < w x) (hw_sum : ∑ x, w x = 1) :
    IsPositiveTable (mkPositiveTable w hw_pos hw_sum) := by
  rw [isPositiveTable_iff_prob_pos]
  intro x
  rw [prob_mkPositiveTable]
  exact hw_pos x

/-- Extensionality of binary `PMF`s via their real cell probabilities. -/
theorem pmf_ext_prob {N : ℕ} {p q : PMF (BinaryConfig N)} (h : ∀ x, prob p x = prob q x) :
    p = q := by
  ext x
  have hx := congrArg ENNReal.ofReal (h x)
  simpa [prob, ENNReal.ofReal_toReal (p.apply_ne_top x),
    ENNReal.ofReal_toReal (q.apply_ne_top x)] using hx

/-- Real marginal probability $(p_i)(s) = \Pr(X_i = s)$ for site $i$ and spin
$s \in \mathbb{Z}^\times$. -/
noncomputable def marginalProb {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) (s : ℤˣ) : ℝ :=
  (p.map (fun x => x i) s).toReal

theorem marginalProb_def {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) (s : ℤˣ) :
    marginalProb p i s = (p.map (fun x => x i) s).toReal := rfl

theorem marginalProb_eq_sum {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) (s : ℤˣ) :
    marginalProb p i s = ∑ x : BinaryConfig N with x i = s, prob p x := by
  classical
  have hmap : p.map (fun x => x i) s = ∑ x : BinaryConfig N with x i = s, p x := by
    simp only [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxi : x i = s
    · subst hxi; simp
    · simp [hxi, Ne.symm hxi]
  rw [marginalProb, hmap, ENNReal.toReal_sum fun x _ => p.apply_ne_top x]
  rfl

@[simp]
theorem marginalProb_one_add_neg_one {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalProb p i 1 + marginalProb p i (-1) = 1 := by
  have htsum : ∑ s : ℤˣ, p.map (fun x => x i) s = 1 :=
    (tsum_fintype fun s : ℤˣ => p.map (fun x => x i) s).symm.trans
      (p.map (fun x => x i)).tsum_coe
  have hfin : ∑ s : ℤˣ, marginalProb p i s = (∑ s : ℤˣ, p.map (fun x => x i) s).toReal :=
    (ENNReal.toReal_sum fun s _ => (p.map (fun x => x i)).apply_ne_top s).symm
  rw [← sum_units_int (marginalProb p i), hfin, htsum, ENNReal.toReal_one]

/-- One-body positive-spin marginal probability $r_i = \Pr(X_i = +1)$. -/
noncomputable def marginalPlus {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) : ℝ :=
  marginalProb p i 1

theorem marginalPlus_def {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalPlus p i = marginalProb p i 1 := rfl

theorem marginalPlus_eq_sum {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalPlus p i = ∑ x : BinaryConfig N with x i = 1, prob p x :=
  marginalProb_eq_sum p i 1

theorem marginalProb_neg_one_eq_one_sub {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalProb p i (-1) = 1 - marginalPlus p i := by
  dsimp [marginalPlus]
  linarith [marginalProb_one_add_neg_one p i]

theorem marginalPlus_mem_Ioo {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    (i : Fin N) : marginalPlus p i ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have hpos1 : 0 < marginalProb p i 1 := by
    rw [marginalProb_eq_sum]
    refine Finset.sum_pos (fun x _ => hp.prob_pos x) ?_
    refine ⟨fun _ => 1, ?_⟩
    simp
  have hpos2 : 0 < marginalProb p i (-1) := by
    rw [marginalProb_eq_sum]
    refine Finset.sum_pos (fun x _ => hp.prob_pos x) ?_
    refine ⟨fun _ => -1, ?_⟩
    simp
  refine ⟨hpos1, ?_⟩
  dsimp [marginalPlus]
  linarith [marginalProb_one_add_neg_one p i]

/-- One-body marginal mean value $m_i = \mathbb{E}_p[X_i]$. -/
noncomputable def marginalMean {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) : ℝ :=
  ∑ x : BinaryConfig N, spinVal (x i) * prob p x

theorem marginalMean_def {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalMean p i = ∑ x : BinaryConfig N, spinVal (x i) * prob p x := rfl

theorem marginalMean_eq_marginalProb_sub {N : ℕ} (p : PMF (BinaryConfig N)) (i : Fin N) :
    marginalMean p i = marginalProb p i 1 - marginalProb p i (-1) := by
  classical
  rw [marginalMean_def, marginalProb_eq_sum, marginalProb_eq_sum]
  have hsplit : ∑ x : BinaryConfig N, spinVal (x i) * prob p x =
      (∑ x : BinaryConfig N with x i = 1, spinVal (x i) * prob p x) +
      (∑ x : BinaryConfig N with x i ≠ 1, spinVal (x i) * prob p x) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BinaryConfig N => x i = 1)
      (fun x => spinVal (x i) * prob p x)).symm
  rw [hsplit]
  have h1 : ∑ x : BinaryConfig N with x i = 1, spinVal (x i) * prob p x =
      ∑ x : BinaryConfig N with x i = 1, prob p x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    simp [hx.2]
  have h2 : ∑ x : BinaryConfig N with x i ≠ 1, spinVal (x i) * prob p x =
      -(∑ x : BinaryConfig N with x i = -1, prob p x) := by
    have hfilt : (Finset.univ.filter fun x : BinaryConfig N => x i ≠ 1) =
        Finset.univ.filter fun x : BinaryConfig N => x i = -1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases spin_cases (x i) with h | h <;> simp [h]
    rw [hfilt, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    simp [hx.2]
  rw [h1, h2]
  ring

/-- Identity $m_i = 2 r_i - 1$ relating marginal mean value and positive-spin probability. -/
theorem marginalMean_eq_two_mul_marginalPlus_sub_one {N : ℕ} (p : PMF (BinaryConfig N))
    (i : Fin N) : marginalMean p i = 2 * marginalPlus p i - 1 := by
  rw [marginalMean_eq_marginalProb_sub, marginalProb_neg_one_eq_one_sub]
  dsimp [marginalPlus]
  ring

theorem marginalMean_mem_Ioo {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    (i : Fin N) : marginalMean p i ∈ Set.Ioo (-1 : ℝ) 1 := by
  rcases marginalPlus_mem_Ioo hp i with ⟨h0, h1⟩
  rw [marginalMean_eq_two_mul_marginalPlus_sub_one]
  exact ⟨by linarith, by linarith⟩

/-- Normalization constant $Z = \sum_{x \in \{-1, +1\}^N} p(x) \prod_{i=1}^N f_i(x_i)$ for a
local positive reweighting. -/
noncomputable def reweightPartition {N : ℕ} (p : PMF (BinaryConfig N))
    (f : Fin N → ℤˣ → ℝ) : ℝ :=
  ∑ x : BinaryConfig N, prob p x * ∏ i : Fin N, f i (x i)

theorem reweightPartition_def {N : ℕ} (p : PMF (BinaryConfig N)) (f : Fin N → ℤˣ → ℝ) :
    reweightPartition p f = ∑ x : BinaryConfig N, prob p x * ∏ i : Fin N, f i (x i) := rfl

theorem reweightPartition_pos {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    {f : Fin N → ℤˣ → ℝ} (hf : ∀ i s, 0 < f i s) :
    0 < reweightPartition p f := by
  refine Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty
  exact mul_pos (hp.prob_pos x) (Finset.prod_pos fun i _ => hf i (x i))

/-- Local positive reweighting $q(x) = \frac{1}{Z} p(x) \prod_{i=1}^N f_i(x_i)$ of a strictly
positive binary probability table $p$. -/
noncomputable def reweightTable {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p)
    (f : Fin N → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s) : PMF (BinaryConfig N) :=
  mkPositiveTable
    (fun x => (prob p x * ∏ i : Fin N, f i (x i)) / reweightPartition p f)
    (fun x => div_pos (mul_pos (hp.prob_pos x) (Finset.prod_pos fun i _ => hf i (x i)))
      (reweightPartition_pos hp hf))
    (by
      rw [← Finset.sum_div]
      exact div_self (reweightPartition_pos hp hf).ne')

@[simp]
theorem prob_reweightTable {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p)
    (f : Fin N → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s) (x : BinaryConfig N) :
    prob (reweightTable p hp f hf) x =
      (prob p x * ∏ i : Fin N, f i (x i)) / reweightPartition p f :=
  prob_mkPositiveTable _ _ _ x

theorem isPositiveTable_reweightTable {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p)
    (f : Fin N → ℤˣ → ℝ) (hf : ∀ i s, 0 < f i s) :
    IsPositiveTable (reweightTable p hp f hf) :=
  isPositiveTable_mkPositiveTable _ _ _

/-- Two strictly positive binary probability tables $p$ and $q$ are locally reweighting-equivalent
($p \sim q$) if $q$ is obtained from $p$ by positive single-site reweightings $f_i(x_i) > 0$. -/
def LocalReweightRel {N : ℕ} (p q : PMF (BinaryConfig N)) : Prop :=
  ∃ (hp : IsPositiveTable p) (_ : IsPositiveTable q) (f : Fin N → ℤˣ → ℝ)
    (hf : ∀ i s, 0 < f i s), q = reweightTable p hp f hf

theorem localReweightRel_refl {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p) :
    LocalReweightRel p p := by
  refine ⟨hp, hp, fun _ _ => 1, fun _ _ => zero_lt_one, ?_⟩
  apply pmf_ext_prob
  intro x
  simp [reweightTable, reweightPartition]

theorem localReweightRel_symm {N : ℕ} {p q : PMF (BinaryConfig N)} (h : LocalReweightRel p q) :
    LocalReweightRel q p := by
  rcases h with ⟨hp, _, f, hf, rfl⟩
  let g : Fin N → ℤˣ → ℝ := fun i s => (f i s)⁻¹
  have hg : ∀ i s, 0 < g i s := fun i s => inv_pos.2 (hf i s)
  refine ⟨isPositiveTable_reweightTable p hp f hf, hp, g, hg, ?_⟩
  apply pmf_ext_prob
  intro x
  have hZ : 0 < reweightPartition p f := reweightPartition_pos hp hf
  have hprod : (∏ i : Fin N, f i (x i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => (hf i (x i)).ne'
  have hpart : reweightPartition (reweightTable p hp f hf) g = (reweightPartition p f)⁻¹ := by
    simp only [reweightPartition, prob_reweightTable, g, Finset.prod_inv_distrib,
      div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    have hsum : ∑ y : BinaryConfig N,
        (prob p y * ∏ i : Fin N, f i (y i)) * (∏ i : Fin N, f i (y i))⁻¹ = 1 := by
      have : ∀ y : BinaryConfig N,
          (prob p y * ∏ i : Fin N, f i (y i)) * (∏ i : Fin N, f i (y i))⁻¹ = prob p y := by
        intro y
        have hpy : (∏ i : Fin N, f i (y i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => (hf i (y i)).ne'
        exact mul_inv_cancel_right₀ hpy _
      simp_rw [this]
      exact sum_prob p
    rw [hsum, one_div]
  rw [prob_reweightTable, hpart]
  simp only [prob_reweightTable, g, Finset.prod_inv_distrib]
  field_simp [hZ.ne', hprod]

theorem localReweightRel_trans {N : ℕ} {p q r : PMF (BinaryConfig N)}
    (hpq : LocalReweightRel p q) (hqr : LocalReweightRel q r) :
    LocalReweightRel p r := by
  rcases hpq with ⟨hp, _, f, hf, rfl⟩
  rcases hqr with ⟨_, _, g, hg, rfl⟩
  let fg : Fin N → ℤˣ → ℝ := fun i s => f i s * g i s
  have hfg : ∀ i s, 0 < fg i s := fun i s => mul_pos (hf i s) (hg i s)
  refine ⟨hp, isPositiveTable_reweightTable _ _ g hg, fg, hfg, ?_⟩
  apply pmf_ext_prob
  intro x
  have hZf : 0 < reweightPartition p f := reweightPartition_pos hp hf
  have hZg : 0 < reweightPartition (reweightTable p hp f hf) g :=
    reweightPartition_pos (isPositiveTable_reweightTable p hp f hf) hg
  have hpart : reweightPartition (reweightTable p hp f hf) g =
      reweightPartition p fg / reweightPartition p f := by
    simp only [reweightPartition, prob_reweightTable, fg, Finset.prod_mul_distrib,
      div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [prob_reweightTable, prob_reweightTable, prob_reweightTable, hpart]
  simp only [fg, Finset.prod_mul_distrib]
  have hZfg : 0 < reweightPartition p fg := reweightPartition_pos hp hfg
  field_simp [hZf.ne', hZg.ne', hZfg.ne']

/-- Setoid of local positive reweighting equivalence on strictly positive binary probability
tables. -/
def localReweightSetoid (N : ℕ) : Setoid {p : PMF (BinaryConfig N) // IsPositiveTable p} where
  r p q := LocalReweightRel p.1 q.1
  iseqv :=
    { refl := fun p => localReweightRel_refl p.2
      symm := localReweightRel_symm
      trans := localReweightRel_trans }

/-- The dependence nucleus $[p]$ of a strictly positive $N$-partite binary distribution:
equivalence classes under local positive reweightings. -/
def DependenceNucleus (N : ℕ) : Type :=
  Quotient (localReweightSetoid N)

/-- Project a strictly positive binary probability table $p$ to its dependence nucleus $[p]$. -/
def nucleusOf {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p) :
    DependenceNucleus N :=
  Quotient.mk (localReweightSetoid N) ⟨p, hp⟩

theorem nucleusOf_def {N : ℕ} (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p) :
    nucleusOf p hp = Quotient.mk (localReweightSetoid N) ⟨p, hp⟩ := rfl

theorem nucleusOf_eq_iff {N : ℕ} {p q : PMF (BinaryConfig N)}
    (hp : IsPositiveTable p) (hq : IsPositiveTable q) :
    nucleusOf p hp = nucleusOf q hq ↔ LocalReweightRel p q :=
  Quotient.eq'

theorem nucleusOf_surjective {N : ℕ} (ν : DependenceNucleus N) :
    ∃ (p : PMF (BinaryConfig N)) (hp : IsPositiveTable p), nucleusOf p hp = ν := by
  induction ν using Quotient.inductionOn with
  | h q => exact ⟨q.1, q.2, rfl⟩

end Papers.arxiv_2610_12805
