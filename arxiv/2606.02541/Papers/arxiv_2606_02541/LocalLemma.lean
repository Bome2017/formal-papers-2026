module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Bertrand
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2606_02541.Basic

/-!
# Lovász Local Lemma Consequences for Set-Colorings and Arithmetic Progressions

This module formalizes the Lovász Local Lemma coloring results from Section 3 of
Jacob Fox and Zach Hunter, *Three-color van der Waerden numbers grow super-exponentially*
(`arXiv:2606.02541`), proved under standard Lean axioms on top of
`PaperLib.Probability.Combinatorics.LovaszLocalLemma`,
`PaperLib.Combinatorics.Hypergraph.Defs`, and `TauCeti.UniformHypergraph`:

1. **Hypergraph edge-intersection bounds**: `card_outNeighborFinsetIn_edges_le`, bounding the
   dependency degree in `Hypergraph.finsetInterDigraph` by $k (\Delta - 1)$ for
   $\Delta = H.\mathrm{toHypergraph}.\mathrm{maxDegree}$.
2. **Hypergraph discrepancy coloring via the symmetric Lovász Local Lemma**:
   `hypergraph_lll_coloring`, showing that every $k$-uniform hypergraph with maximum degree $\Delta$
   satisfying $\Delta \le \frac{1}{e k r} \left(\left(\frac{s\delta}{e r}\right)^\delta
   \frac{r}{s}\right)^k$ admits a vertex $s$-subset coloring from $r$ colors such that every
   color appears at most $(1 - \delta) k$ times in every edge.
3. **Abelian group $k$-AP colorings and specializations**: `apFinset`, `apHypergraph`,
   `abelianGroup_lll_coloring`, `abelianGroup_lll_singleColoring`,
   `abelianGroup_lll_monochromeFree`, `abelianGroup_lll_twoColor`,
   `abelianGroup_lll_twoColor_baseTwo`, `abelianGroup_lll_twoColor_small_delta`,
   `abelianGroup_lll_twoColor_dyadic`, and `abelianGroup_lll_twoColor_ninetyFive`.

## Main declarations

- `Papers.arxiv_2606_02541.card_outNeighborFinsetIn_edges_le`: edge-intersection degree bound in
  terms of `H.toHypergraph.maxDegree`.
- `Papers.arxiv_2606_02541.hypergraph_lll_coloring`: local-lemma $s$-subset coloring of a
  $k$-uniform hypergraph.
- `Papers.arxiv_2606_02541.apFinset`, `Papers.arxiv_2606_02541.apHypergraph`: $k$-term
  arithmetic progressions and their uniform hypergraph on finite abelian groups whose order has no
  prime factor below $k$.
- `Papers.arxiv_2606_02541.abelianGroup_lll_coloring`: $s$-subset coloring of a finite abelian
  group avoiding $(1 - \delta)$-dense colors on $k$-APs.
- `Papers.arxiv_2606_02541.abelianGroup_lll_singleColoring`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_monochromeFree`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_baseTwo`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_small_delta`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_dyadic`,
  `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_ninetyFive`: $s = 1$, monochromatic-free,
  and 2-color base-2 threshold specializations.
- `Papers.arxiv_2606_02541.exists_zmod_prime_counterexample_lllcor2`,
  `Papers.arxiv_2606_02541.not_lllcor2_of_gt_half`: counterexamples on `ZMod p` when
  $\delta \in (1/2, 1)$.

## Source correspondence

- `main_5_.tex` (`\label{sectionlll}`, L456–490):
  - `\label{lllconsequence}`: `Papers.arxiv_2606_02541.hypergraph_lll_coloring`.
  - `\label{lllcor}`: `Papers.arxiv_2606_02541.abelianGroup_lll_coloring`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_singleColoring`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_monochromeFree`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor`.
  - `\label{lllcor2}` and L489: `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_baseTwo`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_small_delta`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_dyadic`,
    `Papers.arxiv_2606_02541.abelianGroup_lll_twoColor_ninetyFive`,
    `Papers.arxiv_2606_02541.exists_zmod_prime_counterexample_lllcor2`,
    `Papers.arxiv_2606_02541.not_lllcor2_of_gt_half`.

## Formalization Notes

In `main_5_.tex` (`arXiv:2606.02541`, L485–490), `\label{lllcor2}`
states that for fixed $\delta > 0$ and $k \to \infty$, any finite abelian group $G$ of order
$N \le 2^{(1 - \delta - o(1)) k}$ with no prime factor below $k$ admits a 2-coloring with at most
$(1 - \delta) k$ elements of each color per $k$-AP, and L489 specializes to $N \le 2^{0.9 k + 1}$
with bound $0.95 k$ ($\delta = 0.05$). Substituting $r = 2, s = 1$ into `\label{lllcor}` actually
requires $\delta < 1 / 2$ and yields exponent $1 - \delta - \delta \log_2(e / \delta) - o_k(1)$
(which approaches $1 - \delta$ only as $\delta \to 0^+$); for $\delta \in (1/2, 1)$ no 2-coloring
of `ZMod p` ($k < p \le 2k$) can satisfy the bound by pigeonhole
(`exists_zmod_prime_counterexample_lllcor2`, `not_lllcor2_of_gt_half`). Neither `\label{lllcor2}`
nor L489 is invoked later in the paper (`\label{firstkey}` cites `\label{lllcor}` directly). See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat Topology

/-! ### 1. Hypergraph maximum degree and intersection bounds -/

section HypergraphDegree

variable {k : ℕ} {V : Type*}

private lemma bddAbove_toHypergraph_degree_image (H : TauCeti.UniformHypergraph k V) :
    BddAbove (H.toHypergraph.degree '' (Set.univ : Set V)) := by
  classical
  refine ⟨H.edges.card, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  exact Finset.card_filter_le H.edges _

private lemma card_filter_le_toHypergraph_maxDegree [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) (v : V) :
    (H.edges.filter (v ∈ ·)).card ≤ H.toHypergraph.maxDegree := by
  rw [← TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter, Hypergraph.maxDegree_def,
    TauCeti.UniformHypergraph.toHypergraph_vertexSet]
  exact le_csSup (bddAbove_toHypergraph_degree_image H) ⟨v, Set.mem_univ v, rfl⟩

private lemma toHypergraph_maxDegree_le_of_forall [DecidableEq V]
    (H : TauCeti.UniformHypergraph k V) {m : ℕ}
    (h : ∀ v : V, (H.edges.filter (v ∈ ·)).card ≤ m) :
    H.toHypergraph.maxDegree ≤ m := by
  rw [Hypergraph.maxDegree_def, TauCeti.UniformHypergraph.toHypergraph_vertexSet]
  rcases Set.eq_empty_or_nonempty (H.toHypergraph.degree '' (Set.univ : Set V)) with hemp | hne
  · rw [hemp]; simp
  · refine csSup_le hne ?_
    rintro _ ⟨v, -, rfl⟩
    rw [TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
    exact h v

private lemma toHypergraph_maxDegree_eq_zero_iff
    (H : TauCeti.UniformHypergraph k V) (hk : 1 ≤ k) :
    H.toHypergraph.maxDegree = 0 ↔ H.edges = ∅ := by
  classical
  constructor
  · intro h0
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : 0 < e.card := (H.edge_card e he).symm ▸ hk
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hdeg := card_filter_le_toHypergraph_maxDegree H v
    have hmem : e ∈ H.edges.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨he, hv⟩
    have hcard : 1 ≤ (H.edges.filter (v ∈ ·)).card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · intro he
    apply Nat.eq_zero_of_le_zero
    refine toHypergraph_maxDegree_le_of_forall H fun v ↦ ?_
    simp [he]

/-- Each edge $f$ of a $k$-uniform hypergraph intersects at most $k (\Delta - 1)$ other edges of
`H`, where $\Delta = H.\mathrm{toHypergraph}.\mathrm{maxDegree}$. -/
theorem card_outNeighborFinsetIn_edges_le (H : TauCeti.UniformHypergraph k V)
    {f : Finset V} (hf : f ∈ H.edges) :
    ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges f).card ≤
      k * (H.toHypergraph.maxDegree - 1) := by
  classical
  have hsub : (Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges f ⊆
      f.biUnion fun v ↦ (H.edges.filter (v ∈ ·)).erase f := by
    intro g hg
    rw [Hypergraph.mem_outNeighborFinsetIn_finsetInterDigraph] at hg
    obtain ⟨hg_mem, hne, hnd⟩ := hg
    obtain ⟨v, hvf, hvg⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr ⟨v, hvf, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr
      ⟨hg_mem, hvg⟩⟩⟩
  calc
    ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges f).card
      ≤ (f.biUnion fun v ↦ (H.edges.filter (v ∈ ·)).erase f).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ f, ((H.edges.filter (v ∈ ·)).erase f).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ f, (H.toHypergraph.maxDegree - 1) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hf_in : f ∈ H.edges.filter (v ∈ ·) := Finset.mem_filter.mpr ⟨hf, hv⟩
        rw [Finset.card_erase_of_mem hf_in]
        exact Nat.sub_le_sub_right (card_filter_le_toHypergraph_maxDegree H v) 1
    _ = f.card * (H.toHypergraph.maxDegree - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = k * (H.toHypergraph.maxDegree - 1) := by rw [H.edge_card f hf]

end HypergraphDegree

/-! ### 2. Elementary combinatorial and exponential bounds -/

private lemma choose_le_exp_div_pow {k t : ℕ} (ht : 1 ≤ t) :
    (k.choose t : ℝ) ≤ (Real.exp 1 * k / t) ^ t := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hfact_pos : (0 : ℝ) < t ! := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hdesc : (t ! * k.choose t : ℝ) ≤ (k : ℝ) ^ t := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k t).symm.le.trans
      (Nat.descFactorial_le_pow k t)
  have hchoose_le : (k.choose t : ℝ) ≤ (k : ℝ) ^ t / t ! :=
    (le_div_iff₀' hfact_pos).mpr hdesc
  have hexp_term : (t : ℝ) ^ t / t ! ≤ Real.exp (t : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg t) (t + 1)
    exact (Finset.single_le_sum
      (f := fun m ↦ (t : ℝ) ^ m / m !)
      (fun m _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg t) m) (Nat.cast_nonneg m !))
      (Finset.mem_range.mpr (Nat.lt_succ_self t))).trans hsum
  have hexp_pow : Real.exp (t : ℝ) = (Real.exp 1) ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  have hinv_fact : (t ! : ℝ)⁻¹ ≤ (Real.exp 1 / t) ^ t := by
    rw [div_pow, le_div_iff₀ (pow_pos ht_pos t)]
    calc
      (t ! : ℝ)⁻¹ * (t : ℝ) ^ t = (t : ℝ) ^ t / t ! := by ring
      _ ≤ (Real.exp 1) ^ t := hexp_pow ▸ hexp_term
  calc
    (k.choose t : ℝ) ≤ (k : ℝ) ^ t / t ! := hchoose_le
    _ = (k : ℝ) ^ t * (t ! : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (k : ℝ) ^ t * (Real.exp 1 / t) ^ t := mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = (Real.exp 1 * k / t) ^ t := by rw [← mul_pow]; ring_nf

private lemma ratio_rpow_le_of_le {A u δ : ℝ} (hAe : Real.exp 1 ≤ A / δ) (hu : 0 < u)
    (huδ : u ≤ δ) : (A / u) ^ u ≤ (A / δ) ^ δ := by
  have hδ : 0 < δ := hu.trans_le huδ
  have hAδ : 0 < A / δ := (Real.exp_pos 1).trans_le hAe
  have hA : 0 < A := by
    have h := mul_pos hAδ hδ
    rwa [div_mul_cancel₀ _ hδ.ne'] at h
  have hsplit : A / u = (A / δ) * (δ / u) := by field_simp
  have hlog : Real.log (δ / u) ≤ δ / u - 1 := Real.log_le_sub_one_of_pos (div_pos hδ hu)
  have hu_log : u * Real.log (δ / u) ≤ δ - u := by
    have h := mul_le_mul_of_nonneg_left hlog hu.le
    have heq : u * (δ / u - 1) = δ - u := by field_simp
    exact h.trans_eq heq
  have hpow1 : (δ / u) ^ u ≤ (Real.exp 1) ^ (δ - u) := by
    rw [Real.rpow_def_of_pos (div_pos hδ hu), Real.exp_one_rpow]
    exact Real.exp_le_exp.mpr (mul_comm _ u ▸ hu_log)
  have hpow2 : (Real.exp 1) ^ (δ - u) ≤ (A / δ) ^ (δ - u) :=
    Real.rpow_le_rpow (Real.exp_pos 1).le hAe (sub_nonneg.mpr huδ)
  calc
    (A / u) ^ u = (A / δ) ^ u * (δ / u) ^ u := by
      rw [hsplit, Real.mul_rpow hAδ.le (div_pos hδ hu).le]
    _ ≤ (A / δ) ^ u * (A / δ) ^ (δ - u) :=
      mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Real.rpow_nonneg hAδ.le u)
    _ = (A / δ) ^ (u + (δ - u)) := (Real.rpow_add hAδ u (δ - u)).symm
    _ = (A / δ) ^ δ := by ring_nf

private lemma choose_mul_ratio_pow_le {k r s : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsr : s < r) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (k.choose ⌊δ * k⌋₊ : ℝ) * ((s : ℝ) / r) ^ (k - ⌊δ * k⌋₊) ≤
      ((Real.exp 1 * r / (s * δ)) ^ δ * (s / r)) ^ k := by
  set t := ⌊δ * k⌋₊
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsr_real : (s : ℝ) < r := Nat.cast_lt.mpr hsr
  have ht_le_real : (t : ℝ) ≤ δ * k := Nat.floor_le (mul_nonneg hδ0.le hk_pos.le)
  have ht_le : t ≤ k := by
    have : (t : ℝ) < k := ht_le_real.trans_lt (mul_lt_of_lt_one_left hk_pos (by linarith))
    exact_mod_cast this.le
  have hbase_ge : Real.exp 1 ≤ Real.exp 1 * r / (s * δ) := by
    have hsδ : s * δ < r := (mul_lt_mul_of_pos_left (by linarith : δ < 1) hs_pos).trans
      (by simpa using hsr_real)
    rw [le_div_iff₀ (mul_pos hs_pos hδ0)]
    exact mul_le_mul_of_nonneg_left hsδ.le (Real.exp_pos 1).le
  have he_gt_one : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos_nat
  · rw [ht0, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul, mul_pow]
    have h1 : 1 ≤ ((Real.exp 1 * r / (s * δ)) ^ δ) ^ k :=
      one_le_pow₀ (Real.one_le_rpow (he_gt_one.trans hbase_ge) hδ0.le)
    calc
      ((s : ℝ) / r) ^ k = 1 * ((s : ℝ) / r) ^ k := (one_mul _).symm
      _ ≤ ((Real.exp 1 * r / (s * δ)) ^ δ) ^ k * ((s : ℝ) / r) ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos_nat
    have hchoose := choose_le_exp_div_pow (k := k) ht_pos_nat
    have hpow_split : ((s : ℝ) / r) ^ (k - t) = ((s : ℝ) / r) ^ k * ((r : ℝ) / s) ^ t := by
      have h1 : ((s : ℝ) / r) ^ (k - t) * ((s : ℝ) / r) ^ t = ((s : ℝ) / r) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel ht_le]
      have h2 : ((s : ℝ) / r) ^ t * ((r : ℝ) / s) ^ t = 1 := by
        rw [← mul_pow, show (s : ℝ) / r * (r / s) = 1 by field_simp, one_pow]
      calc
        ((s : ℝ) / r) ^ (k - t)
          = ((s : ℝ) / r) ^ (k - t) * (((s : ℝ) / r) ^ t * ((r : ℝ) / s) ^ t) := by
            rw [h2, mul_one]
        _ = (((s : ℝ) / r) ^ (k - t) * ((s : ℝ) / r) ^ t) * ((r : ℝ) / s) ^ t := by ring
        _ = ((s : ℝ) / r) ^ k * ((r : ℝ) / s) ^ t := by rw [h1]
    set A : ℝ := Real.exp 1 * r / s
    set u : ℝ := (t : ℝ) / k
    have hA_eq : A / δ = Real.exp 1 * r / (s * δ) := by simp only [A]; ring
    have hAu_eq : A / u = Real.exp 1 * k / t * (r / s) := by
      simp only [A, u]; field_simp
    have hu_pos : 0 < u := div_pos ht_pos hk_pos
    have hu_le : u ≤ δ := (div_le_iff₀ hk_pos).mpr ht_le_real
    have hrpow : (A / u) ^ u ≤ (A / δ) ^ δ :=
      ratio_rpow_le_of_le (hA_eq ▸ hbase_ge) hu_pos hu_le
    have hpow_k : ((A / u) ^ u) ^ k ≤ ((A / δ) ^ δ) ^ k :=
      pow_le_pow_left₀ (Real.rpow_nonneg (div_pos (by positivity) hu_pos).le u) hrpow k
    have hlhs_pow : ((A / u) ^ u) ^ k = (A / u) ^ t := by
      have hAu_nn : 0 ≤ A / u := by rw [hAu_eq]; positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hAu_nn,
        show u * (k : ℝ) = (t : ℝ) by simp only [u]; field_simp, Real.rpow_natCast]
    rw [hpow_split, mul_pow]
    calc
      (k.choose t : ℝ) * (((s : ℝ) / r) ^ k * ((r : ℝ) / s) ^ t)
        ≤ (Real.exp 1 * k / t) ^ t * (((s : ℝ) / r) ^ k * ((r : ℝ) / s) ^ t) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
      _ = (Real.exp 1 * k / t * (r / s)) ^ t * ((s : ℝ) / r) ^ k := by
          rw [mul_pow]; ring
      _ = ((A / u) ^ u) ^ k * ((s : ℝ) / r) ^ k := by rw [hlhs_pow, hAu_eq]
      _ ≤ ((A / δ) ^ δ) ^ k * ((s : ℝ) / r) ^ k :=
          mul_le_mul_of_nonneg_right hpow_k (by positivity)
      _ = ((Real.exp 1 * r / (s * δ)) ^ δ) ^ k * ((s : ℝ) / r) ^ k := by rw [hA_eq]

/-! ### 3. Uniform random `s`-subset coloring and hypergraph discrepancy -/

private def subsetFinset (r s : ℕ) : Finset (Finset (Fin r)) :=
  (Finset.univ : Finset (Fin r)).powersetCard s

private lemma card_subsetFinset (r s : ℕ) : (subsetFinset r s).card = r.choose s := by
  simp [subsetFinset]

private lemma card_subsetFinset_pos {r s : ℕ} (hsr : s < r) : 0 < (subsetFinset r s).card := by
  rw [card_subsetFinset]
  exact Nat.choose_pos hsr.le

private lemma card_filter_mem_subsetFinset {r s : ℕ} (hs : 1 ≤ s) (i : Fin r) :
    ((subsetFinset r s).filter (i ∈ ·)).card = (r - 1).choose (s - 1) := by
  have hbij : ((subsetFinset r s).filter (i ∈ ·)).card =
      ((Finset.univ.erase i).powersetCard (s - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, subsetFinset, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨hne, _⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩
      · rw [Finset.card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hni : i ∉ T := fun hi ↦ (Finset.mem_erase.mp (hT.1 hi)).1 rfl
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self i T⟩,
        Finset.erase_insert hni⟩
      rw [subsetFinset, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hni, hT.2, Nat.sub_add_cancel hs]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private lemma uniformSubsetPMF_sum {r s : ℕ} (hsr : s < r) :
    ∑ _x : Fin (subsetFinset r s).card, ((subsetFinset r s).card : ℝ≥0∞)⁻¹ = 1 := by
  have hpos : 0 < (subsetFinset r s).card := card_subsetFinset_pos hsr
  have hne : ((subsetFinset r s).card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have htop : ((subsetFinset r s).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel hne htop]

private noncomputable def uniformSubsetPMF (r s : ℕ) (hsr : s < r) :
    PMF (Fin (subsetFinset r s).card) :=
  PMF.ofFintype (fun _ ↦ ((subsetFinset r s).card : ℝ≥0∞)⁻¹) (uniformSubsetPMF_sum hsr)

private lemma real_uniformSubsetPMF_eval_mem {r s : ℕ} (hs : 1 ≤ s) (hsr : s < r)
    (e : subsetFinset r s ≃ Fin (subsetFinset r s).card) (i : Fin r) :
    (uniformSubsetPMF r s hsr).toMeasure.real
        {x : Fin (subsetFinset r s).card | i ∈ (e.symm x).1} =
      (s : ℝ) / r := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype]
  have hsum : (∑ x : Fin (subsetFinset r s).card,
      ({x : Fin (subsetFinset r s).card | i ∈ (e.symm x).1}.indicator
        (uniformSubsetPMF r s hsr) x)) =
      (((Finset.univ.filter fun x : Fin (subsetFinset r s).card ↦
          i ∈ (e.symm x).1).card : ℕ) : ℝ≥0∞) * ((subsetFinset r s).card : ℝ≥0∞)⁻¹ := by
    have hterm : ∀ x : Fin (subsetFinset r s).card,
        ({x : Fin (subsetFinset r s).card | i ∈ (e.symm x).1}.indicator
          (uniformSubsetPMF r s hsr) x) =
          if i ∈ (e.symm x).1 then ((subsetFinset r s).card : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
      by_cases hx : i ∈ (e.symm x).1
      · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem, ↓reduceIte,
          uniformSubsetPMF, PMF.ofFintype_apply]
      · simp only [Set.mem_ofPred_eq, hx, not_false_eq_true, Set.indicator_of_notMem, ↓reduceIte]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter fun x : Fin (subsetFinset r s).card ↦
      i ∈ (e.symm x).1).card = ((subsetFinset r s).filter (i ∈ ·)).card := by
    refine Finset.card_bij (fun x _ ↦ (e.symm x).1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(e.symm x).2, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact e.symm.injective (Subtype.ext h)
    · intro S hS
      rw [Finset.mem_filter] at hS
      refine ⟨e ⟨S, hS.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hS.2
      · simp only [Equiv.symm_apply_apply]
  rw [hsum, hcard_eq, card_filter_mem_subsetFinset hs i, card_subsetFinset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hchoose_pos : (0 : ℝ) < r.choose s := Nat.cast_pos.mpr (Nat.choose_pos hsr.le)
  rw [div_eq_div_iff hchoose_pos.ne' hr_pos.ne']
  have hnat : (r - 1).choose (s - 1) * r = s * r.choose s := by
    have h := Nat.add_one_mul_choose_eq (r - 1) (s - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel hs] at h
    linarith
  exact_mod_cast hnat

private lemma real_pi_eval_all_mem {r s : ℕ} {V : Type*} (hs : 1 ≤ s) (hsr : s < r)
    (e : subsetFinset r s ≃ Fin (subsetFinset r s).card) (T : Finset V) (i : Fin r) :
    (Measure.infinitePi (fun _ : V ↦ (uniformSubsetPMF r s hsr).toMeasure)).real
        {ω : V → Fin (subsetFinset r s).card | ∀ v ∈ T, i ∈ (e.symm (ω v)).1} =
      ((s : ℝ) / r) ^ T.card := by
  let μ0 : Measure (Fin (subsetFinset r s).card) := (uniformSubsetPMF r s hsr).toMeasure
  let P : Measure (V → Fin (subsetFinset r s).card) := Measure.infinitePi (fun _ : V ↦ μ0)
  let Ξ : V → (V → Fin (subsetFinset r s).card) → Fin (subsetFinset r s).card := fun v ω ↦ ω v
  have hind : iIndepFun Ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  let Si : Set (Fin (subsetFinset r s).card) := {x | i ∈ (e.symm x).1}
  have hSi : MeasurableSet Si := trivial
  have heq : {ω : V → Fin (subsetFinset r s).card | ∀ v ∈ T, i ∈ (e.symm (ω v)).1} =
      ⋂ v ∈ T, Ξ v ⁻¹' Si := by
    ext ω; simp [Ξ, Si]
  rw [measureReal_def, heq, hind.measure_inter_preimage_eq_mul T (fun _ _ ↦ hSi),
    ENNReal.toReal_prod]
  have hterm : ∀ v ∈ T, (P (Ξ v ⁻¹' Si)).toReal = (s : ℝ) / r := fun v _ ↦ by
    have hmap : P (Ξ v ⁻¹' Si) = μ0 Si := by
      rw [← Measure.map_apply (measurable_pi_apply v) hSi, Measure.infinitePi_map_eval]
    rw [hmap, ← measureReal_def]
    exact real_uniformSubsetPMF_eval_mem hs hsr e i
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- **Lovász Local Lemma hypergraph discrepancy coloring**: if $H$ is a $k$-uniform hypergraph with
maximum degree $\Delta = H.\mathrm{toHypergraph}.\mathrm{maxDegree}$, $1 \le s < r$,
$0 < \delta < 1/2$, and
$\Delta \le \frac{1}{e k r}\left(\left(\frac{s \delta}{e r}\right)^\delta \frac{r}{s}\right)^k$,
then there exists a vertex coloring assigning an $s$-element subset of `Fin r` to each vertex such
that every edge contains at most $(1 - \delta) k$ vertices whose color set contains any given
color $i \in \mathrm{Fin}\;r$. -/
theorem hypergraph_lll_coloring {k r s : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph k V) (hs : 1 ≤ s) (hsr : s < r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hΔ : (H.toHypergraph.maxDegree : ℝ) ≤
      1 / (Real.exp 1 * k * r) * (((s * δ / (Real.exp 1 * r)) ^ δ) * r / s) ^ k) :
    ∃ c : V → {S : Finset (Fin r) // S.card = s},
      ∀ f ∈ H.edges, ∀ i : Fin r,
        ((f.filter fun v ↦ i ∈ (c v).1).card : ℝ) ≤ (1 - δ) * k := by
  classical
  let e : subsetFinset r s ≃ Fin (subsetFinset r s).card := (subsetFinset r s).equivFin
  have hU_pos : 0 < (subsetFinset r s).card := card_subsetFinset_pos hsr
  let S0 : {S : Finset (Fin r) // S.card = s} :=
    let x := e.symm ⟨0, hU_pos⟩
    ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ ↦ S0, fun f hf i ↦ ?_⟩
    have hf0 : f = ∅ := Finset.card_eq_zero.mp (H.edge_card f hf)
    simp [hf0]
  · by_cases hE : H.edges = ∅
    · refine ⟨fun _ ↦ S0, fun f hf _ ↦ absurd (hE ▸ hf) (Finset.notMem_empty f)⟩
    · have hΔ_pos : 1 ≤ H.toHypergraph.maxDegree :=
        Nat.pos_of_ne_zero (mt (toHypergraph_maxDegree_eq_zero_iff H hk).mp hE)
      let μ0 : Measure (Fin (subsetFinset r s).card) := (uniformSubsetPMF r s hsr).toMeasure
      let Ω := V → Fin (subsetFinset r s).card
      let P : Measure Ω := Measure.infinitePi (fun _ : V ↦ μ0)
      let Ξ : V → Ω → Fin (subsetFinset r s).card := fun v ω ↦ ω v
      let colorSet : Ω → V → Finset (Fin r) := fun ω v ↦ (e.symm (ω v)).1
      let B : Finset V → Set Ω := fun f ↦
        {ω | ∃ i : Fin r, (1 - δ) * (k : ℝ) < ((f.filter fun v ↦ i ∈ colorSet ω v).card : ℝ)}
      have hB_supp : ∀ f : Finset V,
          MeasurableSet[TauCeti.Probability.blockSigma Ξ (f : Set V)] (B f) := fun f ↦ by
        let F : Finset (Finset V) := f.powerset.filter fun T ↦ (1 - δ) * (k : ℝ) < (T.card : ℝ)
        have hEq : B f = ⋃ i : Fin r, ⋃ T ∈ F,
            ⋂ v ∈ T, Ξ v ⁻¹' {x : Fin (subsetFinset r s).card | i ∈ (e.symm x).1} := by
          ext ω
          simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_iInter, F,
            Finset.mem_filter, Finset.mem_powerset, Ξ, colorSet]
          constructor
          · rintro ⟨i, hi⟩
            refine ⟨i, f.filter fun v ↦ i ∈ (e.symm (ω v)).1,
              ⟨Finset.filter_subset _ f, hi⟩, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩
          · rintro ⟨i, T, ⟨hTf, hTcard⟩, hT⟩
            refine ⟨i, lt_of_lt_of_le hTcard ?_⟩
            exact_mod_cast Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨hTf hv, hT v hv⟩
        rw [hEq]
        refine @MeasurableSet.iUnion _ _ (TauCeti.Probability.blockSigma Ξ (f : Set V)) _ _
          fun i ↦ @MeasurableSet.biUnion _ _ (TauCeti.Probability.blockSigma Ξ (f : Set V)) _ _
            F.countable_toSet fun T hT ↦
              @MeasurableSet.biInter _ _ (TauCeti.Probability.blockSigma Ξ (f : Set V)) _ _
                T.countable_toSet fun v hv ↦ ?_
        have hvf : v ∈ (f : Set V) :=
          Finset.mem_coe.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hv)
        have hset : MeasurableSet ( {x : Fin (subsetFinset r s).card | i ∈ (e.symm x).1} ) :=
          trivial
        exact MeasurableSet.preimage hset
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Ξ) hvf)
      have hD : IsEventDependencyDigraph (Hypergraph.finsetInterDigraph V) B P :=
        isEventDependencyDigraph_of_blockSigma (Ξ := Ξ) (fun v ↦ measurable_pi_apply v)
          (iIndepFun_infinitePi fun _ ↦ measurable_id) (fun f : Finset V ↦ (f : Set V))
          hB_supp (fun _ _ _ hnd ↦ Finset.disjoint_coe.not.mp hnd)
      let M : ℝ := ((s * δ / (Real.exp 1 * r)) ^ δ) * r / s
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hM_pos : 0 < M := by positivity
      have hMinv : M⁻¹ = (Real.exp 1 * r / (s * δ)) ^ δ * (s / r) := by
        simp only [M]
        have h1 : ((s * δ / (Real.exp 1 * r)) ^ δ)⁻¹ = (Real.exp 1 * r / (s * δ)) ^ δ := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [mul_div_assoc, mul_inv, h1, inv_div]
      let p : ℝ := r * (M⁻¹) ^ k
      let t := ⌊δ * k⌋₊
      have ht_le : t ≤ k := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have : (t : ℝ) ≤ δ * k := Nat.floor_le (mul_nonneg hδ0.le hk_pos.le)
        have : (t : ℝ) < k := this.trans_lt (mul_lt_of_lt_one_left hk_pos (by linarith))
        exact_mod_cast this.le
      have hp : ∀ f ∈ H.edges, P.real (B f) ≤ p := by
        intro f hf
        have hBf_sub : B f ⊆ ⋃ i : Fin r, ⋃ T ∈ f.powersetCard (k - t),
            {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v} := by
          intro ω hω
          obtain ⟨i, hi⟩ := hω
          set S := f.filter fun v ↦ i ∈ colorSet ω v
          have hSk : S.card ≤ k := (Finset.card_filter_le f _).trans_eq (H.edge_card f hf)
          have hsub_lt : ((k - S.card : ℕ) : ℝ) < δ * k := by
            rw [Nat.cast_sub hSk]
            linarith
          have hle_t : k - S.card ≤ t := by
            exact_mod_cast (Nat.le_floor_iff (mul_nonneg hδ0.le (Nat.cast_nonneg k))).mpr hsub_lt.le
          have hkt_le_S : k - t ≤ S.card := by omega
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hkt_le_S
          refine Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion
            (Finset.mem_powersetCard.mpr ⟨hTS.trans (Finset.filter_subset _ f), hTcard⟩)
            fun v hv ↦ (Finset.mem_filter.mp (hTS hv)).2⟩
        have hmeas_union : ∀ i : Fin r,
            P.real (⋃ T ∈ f.powersetCard (k - t), {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v}) ≤
              ∑ T ∈ f.powersetCard (k - t),
                P.real {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v} := fun i ↦
          measureReal_biUnion_finset_le _ _
        calc
          P.real (B f) ≤ P.real (⋃ i : Fin r, ⋃ T ∈ f.powersetCard (k - t),
              {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v}) := measureReal_mono hBf_sub
          _ ≤ ∑ i : Fin r, P.real (⋃ T ∈ f.powersetCard (k - t),
                {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v}) := measureReal_iUnion_fintype_le _
          _ ≤ ∑ i : Fin r, ∑ T ∈ f.powersetCard (k - t),
                P.real {ω : Ω | ∀ v ∈ T, i ∈ colorSet ω v} :=
              Finset.sum_le_sum fun i _ ↦ hmeas_union i
          _ = ∑ _i : Fin r, ∑ _T ∈ f.powersetCard (k - t), ((s : ℝ) / r) ^ (k - t) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
              have hP_eval := real_pi_eval_all_mem hs hsr e T i
              rw [(Finset.mem_powersetCard.mp hT).2] at hP_eval
              exact hP_eval
          _ = (r : ℝ) * ((k.choose t : ℝ) * ((s : ℝ) / r) ^ (k - t)) := by
              simp only [Finset.sum_const, Finset.card_powersetCard, H.edge_card f hf,
                Nat.choose_symm ht_le, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (r : ℝ) * ((Real.exp 1 * r / (s * δ)) ^ δ * (s / r)) ^ k :=
              mul_le_mul_of_nonneg_left (choose_mul_ratio_pow_le hk hs hsr hδ0 hδ1) hr_pos.le
          _ = p := by simp only [p, hMinv]
      let d : ℕ := k * (H.toHypergraph.maxDegree - 1)
      have hdeg : ∀ f ∈ H.edges,
          ((Hypergraph.finsetInterDigraph V).outNeighborFinsetIn H.edges f).card ≤ d :=
        fun f hf ↦ card_outNeighborFinsetIn_edges_le H hf
      have hcrit : Real.exp 1 * p * (d + 1 : ℝ) ≤ 1 := by
        have hd_le_nat : d + 1 ≤ k * H.toHypergraph.maxDegree := by
          have : k * (H.toHypergraph.maxDegree - 1) + 1 ≤
              k * (H.toHypergraph.maxDegree - 1) + k := by omega
          calc
            d + 1 = k * (H.toHypergraph.maxDegree - 1) + 1 := rfl
            _ ≤ k * (H.toHypergraph.maxDegree - 1) + k := this
            _ = k * (H.toHypergraph.maxDegree - 1 + 1) := by ring
            _ = k * H.toHypergraph.maxDegree := by rw [Nat.sub_add_cancel hΔ_pos]
        have hd_le : (d + 1 : ℝ) ≤ k * H.toHypergraph.maxDegree := by exact_mod_cast hd_le_nat
        have hM_mul : (Real.exp 1 * k * r * (H.toHypergraph.maxDegree : ℝ)) ≤ M ^ k := by
          have hpos_ekr : 0 < Real.exp 1 * k * r := by positivity
          calc
            Real.exp 1 * k * r * (H.toHypergraph.maxDegree : ℝ)
              ≤ (Real.exp 1 * k * r) * (1 / (Real.exp 1 * k * r) * M ^ k) :=
                mul_le_mul_of_nonneg_left hΔ hpos_ekr.le
            _ = M ^ k := by field_simp
        calc
          Real.exp 1 * p * (d + 1 : ℝ)
            ≤ Real.exp 1 * p * (k * H.toHypergraph.maxDegree : ℝ) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
          _ = (Real.exp 1 * k * r * (H.toHypergraph.maxDegree : ℝ)) * (M⁻¹) ^ k := by
              simp only [p]; ring
          _ ≤ M ^ k * (M⁻¹) ^ k := mul_le_mul_of_nonneg_right hM_mul (by positivity)
          _ = (M * M⁻¹) ^ k := (mul_pow M M⁻¹ k).symm
          _ = 1 := by rw [mul_inv_cancel₀ hM_pos.ne', one_pow]
      obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hD hp hdeg hcrit
      refine ⟨fun v ↦ ⟨colorSet ω v, (Finset.mem_powersetCard.mp (e.symm (ω v)).2).2⟩,
        fun f hf i ↦ ?_⟩
      have hnot := hω f hf
      simp only [B, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
      exact hnot i

/-! ### 4. Arithmetic progressions in finite abelian groups -/

section AbelianGroupAP

/-- The finite set of elements $\{a, a + d, \dots, a + (k - 1) d\}$ of a $k$-term arithmetic
progression in an additive commutative group $G$. -/
def apFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (a d : G) : Finset G :=
  Finset.univ.image fun j : Fin k ↦ a + j.1 • d

/-- Definitional formula for `apFinset`. -/
theorem apFinset_def {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (a d : G) :
    apFinset k a d = Finset.univ.image fun j : Fin k ↦ a + j.1 • d := rfl

/-- Membership characterization for `apFinset`. -/
@[simp, grind =]
theorem mem_apFinset_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ} {a d x : G} :
    x ∈ apFinset k a d ↔ ∃ j : Fin k, a + j.1 • d = x := by
  simp [apFinset_def]

/-- When `d ≠ 0` in a finite abelian group $G$ whose order has no prime factor below $k$,
`apFinset k a d` has cardinality $k$. -/
theorem card_apFinset_of_prime_dvd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hN : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) {a d : G} (hd : d ≠ 0) :
    (apFinset k a d).card = k := by
  rw [apFinset_def,
    Finset.card_image_of_injective _ (ap_injective_of_no_small_prime_factor hN a hd),
    Finset.card_fin]

/-- The $k$-uniform hypergraph on a finite abelian group $G$ (whose order has no prime factor below
$k$) whose edges are the vertex sets of $k$-term arithmetic progressions with nonzero common
difference. -/
def apHypergraph (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ)
    (hN : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) : TauCeti.UniformHypergraph k G where
  edges := (Finset.univ ×ˢ (Finset.univ.erase (0 : G))).image fun p ↦ apFinset k p.1 p.2
  edge_card e he := by
    obtain ⟨⟨a, d⟩, hp, rfl⟩ := Finset.mem_image.mp he
    exact card_apFinset_of_prime_dvd hN (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1

/-- Definitional formula for the edge set of `apHypergraph`. -/
theorem apHypergraph_edges_def (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (k : ℕ)
    (hN : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) :
    (apHypergraph G k hN).edges =
      (Finset.univ ×ˢ (Finset.univ.erase (0 : G))).image fun p ↦ apFinset k p.1 p.2 := rfl

/-- Characterization of the edges of `apHypergraph`. -/
@[simp, grind =]
theorem mem_apHypergraph_edges_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} {hN : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p} {e : Finset G} :
    e ∈ (apHypergraph G k hN).edges ↔ ∃ a d : G, d ≠ 0 ∧ apFinset k a d = e := by
  simp [apHypergraph_edges_def]

/-- Every vertex of `apHypergraph G k hN` lies in at most $k (|G| - 1)$ edges. -/
theorem maxDegree_apHypergraph_le (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hN : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) :
    (apHypergraph G k hN).toHypergraph.maxDegree ≤ k * (Fintype.card G - 1) := by
  refine toHypergraph_maxDegree_le_of_forall (apHypergraph G k hN) fun v ↦ ?_
  let S : Finset (G × Fin k) := Finset.univ.erase (0 : G) ×ˢ Finset.univ
  have hsub : (apHypergraph G k hN).edges.filter (v ∈ ·) ⊆
      S.image fun dj ↦ apFinset k (v - dj.2.1 • dj.1) dj.1 := by
    intro e he
    rw [Finset.mem_filter, mem_apHypergraph_edges_iff] at he
    obtain ⟨⟨a, d, hd, rfl⟩, hv⟩ := he
    obtain ⟨j, hj⟩ := mem_apFinset_iff.mp hv
    have ha : a = v - j.1 • d := eq_sub_of_add_eq hj
    refine Finset.mem_image.mpr ⟨(d, j), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩, Finset.mem_univ j⟩, ?_⟩
    rw [ha]
  calc
    ((apHypergraph G k hN).edges.filter (v ∈ ·)).card
      ≤ (S.image fun dj ↦ apFinset k (v - dj.2.1 • dj.1) dj.1).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (Fintype.card G - 1) * k := by
        simp [S, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ (0 : G))]
    _ = k * (Fintype.card G - 1) := mul_comm _ _

end AbelianGroupAP

/-! ### 5. Abelian-group discrepancy colorings and specializations -/

/-- **Lovász Local Lemma discrepancy coloring for finite abelian groups**: if $G$ is a finite
abelian group of order $N$ having no prime factor less than $k$, $1 \le s < r$, $0 < \delta < 1/2$,
and $N \le \frac{1}{e k^2 r} \left((\delta / e)^\delta (r / s)^{1 - \delta}\right)^k$, then there
exists an $s$-subset coloring $c$ of $G$ from $r$ colors such that for every $k$-AP in $G$ and
every color $i \in \mathrm{Fin}\;r$, at most $(1 - \delta) k$ elements of the progression contain
$i$ in their color set. -/
theorem abelianGroup_lll_coloring {k r s : ℕ} (G : Type*) [AddCommGroup G] [Fintype G]
    (hs : 1 ≤ s) (hsr : s < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hN_fac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (hN_bound : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * r) * ((δ / Real.exp 1) ^ δ * ((r : ℝ) / s) ^ (1 - δ)) ^ k) :
    ∃ c : G → {S : Finset (Fin r) // S.card = s},
      ∀ a d : G, d ≠ 0 → ∀ i : Fin r,
        ((Finset.univ.filter fun j : Fin k ↦ i ∈ (c (a + j.1 • d)).1).card : ℝ) ≤
          (1 - δ) * k := by
  classical
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk'] at hN_bound
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, div_zero, pow_zero, mul_one] at hN_bound
    have hcard : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    linarith
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hbase_eq : ((s * δ / (Real.exp 1 * r)) ^ δ) * r / s =
      (δ / Real.exp 1) ^ δ * ((r : ℝ) / s) ^ (1 - δ) := by
    have hsr_split : s * δ / (Real.exp 1 * r) = (δ / Real.exp 1) * ((s : ℝ) / r) := by ring
    have hrs_inv : ((s : ℝ) / r) ^ δ = ((r : ℝ) / s) ^ (-δ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hrs_one : ((r : ℝ) / s) = ((r : ℝ) / s) ^ (1 : ℝ) := (Real.rpow_one _).symm
    calc
      ((s * δ / (Real.exp 1 * r)) ^ δ) * r / s
        = ((δ / Real.exp 1) ^ δ * ((s : ℝ) / r) ^ δ) * ((r : ℝ) / s) := by
          rw [hsr_split, Real.mul_rpow (by positivity) (by positivity)]; ring
      _ = (δ / Real.exp 1) ^ δ * (((r : ℝ) / s) ^ (-δ) * ((r : ℝ) / s) ^ (1 : ℝ)) := by
          rw [hrs_inv]; nth_rw 2 [hrs_one]; ring
      _ = (δ / Real.exp 1) ^ δ * ((r : ℝ) / s) ^ (1 - δ) := by
          rw [← Real.rpow_add (by positivity), neg_add_eq_sub]
  let H := apHypergraph G k hN_fac
  have hΔ : (H.toHypergraph.maxDegree : ℝ) ≤
      1 / (Real.exp 1 * k * r) * (((s * δ / (Real.exp 1 * r)) ^ δ) * r / s) ^ k := by
    have hdeg_le : (H.toHypergraph.maxDegree : ℝ) ≤ k * (Fintype.card G : ℝ) := by
      have hnat : H.toHypergraph.maxDegree ≤ k * Fintype.card G :=
        (maxDegree_apHypergraph_le G k hN_fac).trans (Nat.mul_le_mul_left k (Nat.sub_le _ _))
      exact_mod_cast hnat
    have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    calc
      (H.toHypergraph.maxDegree : ℝ) ≤ k * (Fintype.card G : ℝ) := hdeg_le
      _ ≤ k * (1 / (Real.exp 1 * k ^ 2 * r) *
            ((δ / Real.exp 1) ^ δ * ((r : ℝ) / s) ^ (1 - δ)) ^ k) :=
          mul_le_mul_of_nonneg_left hN_bound hk_real.le
      _ = 1 / (Real.exp 1 * k * r) *
            (((s * δ / (Real.exp 1 * r)) ^ δ) * r / s) ^ k := by
          rw [hbase_eq]; field_simp
  obtain ⟨c, hc⟩ := hypergraph_lll_coloring H hs hsr hδ0 hδ1 hΔ
  refine ⟨c, fun a d hd i ↦ ?_⟩
  have hmem : apFinset k a d ∈ H.edges := mem_apHypergraph_edges_iff.mpr ⟨a, d, hd, rfl⟩
  have hcard_eq : (Finset.univ.filter fun j : Fin k ↦ i ∈ (c (a + j.1 • d)).1).card =
      ((apFinset k a d).filter fun v ↦ i ∈ (c v).1).card := by
    refine Finset.card_bij (fun j _ ↦ a + j.1 • d) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨mem_apFinset_iff.mpr ⟨j, rfl⟩, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact ap_injective_of_no_small_prime_factor hN_fac a hd heq
    · intro v hv
      rw [Finset.mem_filter, mem_apFinset_iff] at hv
      obtain ⟨⟨j, rfl⟩, hiv⟩ := hv
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiv⟩, rfl⟩
  rw [hcard_eq]
  exact hc (apFinset k a d) hmem i

/-- The $s = 1$ specialization of `abelianGroup_lll_coloring`, returning a point coloring
`c : G → Fin r`. -/
theorem abelianGroup_lll_singleColoring {k r : ℕ} (G : Type*) [AddCommGroup G] [Fintype G]
    (hr : 1 < r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hN_fac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (hN_bound : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * r) * ((δ / Real.exp 1) ^ δ * (r : ℝ) ^ (1 - δ)) ^ k) :
    ∃ c : G → Fin r, ∀ a d : G, d ≠ 0 → ∀ i : Fin r,
      ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤ (1 - δ) * k := by
  classical
  have hN_bound' : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * r) *
        ((δ / Real.exp 1) ^ δ * ((r : ℝ) / (1 : ℕ)) ^ (1 - δ)) ^ k := by
    simpa using hN_bound
  obtain ⟨c, hc⟩ := abelianGroup_lll_coloring G le_rfl hr hδ0 hδ1 hN_fac hN_bound'
  let pick : {S : Finset (Fin r) // S.card = 1} → Fin r := fun S ↦
    (Finset.card_eq_one.mp S.2).choose
  have hpick : ∀ S : {S : Finset (Fin r) // S.card = 1}, ∀ i : Fin r, i ∈ S.1 ↔ pick S = i := by
    intro S i
    have hspec : S.1 = {pick S} := (Finset.card_eq_one.mp S.2).choose_spec
    rw [hspec, Finset.mem_singleton, eq_comm]
  refine ⟨fun x ↦ pick (c x), fun a d hd i ↦ ?_⟩
  have hcongr : (Finset.univ.filter fun j : Fin k ↦ pick (c (a + j.1 • d)) = i) =
      Finset.univ.filter fun j : Fin k ↦ i ∈ (c (a + j.1 • d)).1 := by
    ext j
    simp [hpick]
  rw [hcongr]
  exact hc a d hd i

/-- Monochromatic-$k$-AP-free specialization of `abelianGroup_lll_singleColoring` with $s = 1$ and
$\delta = 1 / k$ (for $k \ge 3$). -/
theorem abelianGroup_lll_monochromeFree {k r : ℕ} (G : Type*) [AddCommGroup G] [Fintype G]
    (hk : 3 ≤ k) (hr : 1 < r)
    (hN_fac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (hN_bound : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * r) *
        (((1 : ℝ) / (k * Real.exp 1)) ^ ((1 : ℝ) / k) * (r : ℝ) ^ (1 - (1 : ℝ) / k)) ^ k) :
    ∃ c : G → Fin r, ∀ a d : G, d ≠ 0 → ∃ j : Fin k, c (a + j.1 • d) ≠ c a := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hδ0 : (0 : ℝ) < 1 / k := by positivity
  have hδ1 : (1 : ℝ) / k < 1 / 2 := by
    have hk2 : (2 : ℝ) < k := by exact_mod_cast (by omega : 2 < k)
    exact (one_div_lt_one_div hk_pos two_pos).mpr hk2
  have hN_bound' : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * r) *
        (((1 / k : ℝ) / Real.exp 1) ^ ((1 : ℝ) / k) * (r : ℝ) ^ (1 - (1 : ℝ) / k)) ^ k := by
    have hdiv : ((1 / k : ℝ) / Real.exp 1) = (1 : ℝ) / (k * Real.exp 1) := by ring
    rwa [hdiv]
  obtain ⟨c, hc⟩ := abelianGroup_lll_singleColoring G hr hδ0 hδ1 hN_fac hN_bound'
  refine ⟨c, fun a d hd ↦ ?_⟩
  by_contra hmono
  push Not at hmono
  have hle := hc a d hd (c a)
  have hfilter : (Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = c a) = Finset.univ := by
    ext j
    simp [hmono j]
  rw [hfilter, Finset.card_univ, Fintype.card_fin] at hle
  have hrhs : (1 - (1 : ℝ) / k) * k = k - 1 := by field_simp
  linarith

/-- Two-color ($r = 2, s = 1$) specialization of `abelianGroup_lll_coloring`. -/
theorem abelianGroup_lll_twoColor {k : ℕ} (G : Type*) [AddCommGroup G] [Fintype G]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hN_fac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p)
    (hN_bound : (Fintype.card G : ℝ) ≤
      1 / (2 * Real.exp 1 * k ^ 2) * ((δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ)) ^ k) :
    ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
      ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤ (1 - δ) * k := by
  have hN_bound' : (Fintype.card G : ℝ) ≤
      1 / (Real.exp 1 * k ^ 2 * (2 : ℕ)) *
        ((δ / Real.exp 1) ^ δ * ((2 : ℕ) : ℝ) ^ (1 - δ)) ^ k := by
    convert hN_bound using 2
    push_cast; ring
  exact abelianGroup_lll_singleColoring G (by decide) hδ0 hδ1 hN_fac hN_bound'

private lemma tendsto_log_div_id_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).inv_tendsto_atTop.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  simp [Real.exp_log (zero_lt_one.trans hx), inv_div]

/-- Base-2 threshold form of `abelianGroup_lll_twoColor`: for every fixed $\delta \in (0, 1/2)$,
there exists $f : \mathbb{N} \to \mathbb{R}$ with $f(k) \to 0$ as $k \to \infty$ such that any
finite abelian group $G$ of order $N \le 2^{(1 - \delta - \delta \log_2(e / \delta) - f(k)) k}$
with no prime factor less than $k$ admits a 2-coloring in which every $k$-AP has at most
$(1 - \delta) k$ elements of each color. -/
theorem abelianGroup_lll_twoColor_baseTwo (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (𝓝 0) ∧
      ∀ (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G], 1 ≤ k →
        (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) →
        (Fintype.card G : ℝ) ≤
          (2 : ℝ) ^ ((1 - δ - δ * Real.logb 2 (Real.exp 1 / δ) - f k) * k) →
        ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
          ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
            (1 - δ) * k := by
  let f : ℕ → ℝ := fun k ↦ Real.logb 2 (2 * Real.exp 1 * (k : ℝ) ^ 2) / k
  refine ⟨f, ?_, fun k G _ _ hk hN_fac hN_bound ↦ ?_⟩
  · have hlim1 : Filter.Tendsto (fun k : ℕ ↦ Real.logb 2 (2 * Real.exp 1) / k)
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim2 : Filter.Tendsto (fun k : ℕ ↦ (2 / Real.log 2) * (Real.log k / k))
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_id_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum := hlim1.add hlim2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog1 : Real.log (2 * Real.exp 1 * (k : ℝ) ^ 2) =
        Real.log (2 * Real.exp 1) + 2 * Real.log k := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      ring
    simp only [f, Real.logb, hlog1]
    ring
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
    have hbase : (δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ) =
        (2 : ℝ) ^ (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) := by
      have hlogb : (2 : ℝ) ^ Real.logb 2 (Real.exp 1 / δ) = Real.exp 1 / δ :=
        Real.rpow_logb h2pos h2ne1 (div_pos (Real.exp_pos 1) hδ0)
      have hrpow_neg : (2 : ℝ) ^ (-(δ * Real.logb 2 (Real.exp 1 / δ))) =
          (δ / Real.exp 1) ^ δ := by
        rw [Real.rpow_neg h2pos.le, mul_comm δ, Real.rpow_mul h2pos.le, hlogb,
          ← Real.inv_rpow (div_pos (Real.exp_pos 1) hδ0).le, inv_div]
      rw [show (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) =
            (1 - δ) + -(δ * Real.logb 2 (Real.exp 1 / δ)) by ring,
          Real.rpow_add h2pos, hrpow_neg, mul_comm]
    have hpref : (2 : ℝ) ^ (-(f k * k)) = 1 / (2 * Real.exp 1 * (k : ℝ) ^ 2) := by
      have hfk : f k * k = Real.logb 2 (2 * Real.exp 1 * (k : ℝ) ^ 2) := by
        simp only [f]; field_simp
      rw [hfk, Real.rpow_neg h2pos.le,
        Real.rpow_logb h2pos h2ne1 (by positivity), one_div]
    have hN_bound' : (Fintype.card G : ℝ) ≤
        1 / (2 * Real.exp 1 * k ^ 2) * ((δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ)) ^ k := by
      refine hN_bound.trans_eq ?_
      rw [show (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ) - f k) * k =
            -(f k * k) + (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) * k by ring,
          Real.rpow_add h2pos, hpref, Real.rpow_mul h2pos.le, Real.rpow_natCast, ← hbase]
    exact abelianGroup_lll_twoColor G hδ0 hδ1 hN_fac hN_bound'

/-- Small-$\delta$ base-2 threshold form of `abelianGroup_lll_twoColor`: because
$\delta \log_2(e / \delta) \to 0$ as $\delta \to 0^+$, for every $\eta > 0$ there exist
$\delta_0 \in (0, 1 / 2)$ and $k_0 : \mathbb{N}$ such that for all $\delta \in (0, \delta_0]$,
all $k \ge k_0$, and every finite abelian group $G$ of order $N \le 2^{(1 - \delta - \eta) k}$
having no prime factor less than $k$, there exists a 2-coloring of $G$ in which every $k$-AP has
at most $(1 - \delta) k$ elements of each color. -/
theorem abelianGroup_lll_twoColor_small_delta (η : ℝ) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∀ (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G],
        k₀ ≤ k → (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) →
        (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - η) * k) →
        ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
          ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
            (1 - δ) * k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ₀ : ℝ := min (1 / 4) (((η * Real.log 2 / 4) ^ 2) / Real.exp 1)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_half : δ₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let f : ℕ → ℝ := fun k ↦ Real.logb 2 (2 * Real.exp 1 * (k : ℝ) ^ 2) / k
  have hf_tend : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have hlim1 : Filter.Tendsto (fun k : ℕ ↦ Real.logb 2 (2 * Real.exp 1) / k)
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim2 : Filter.Tendsto (fun k : ℕ ↦ (2 / Real.log 2) * (Real.log k / k))
        Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_id_atTop.comp tendsto_natCast_atTop_atTop)
    have hsum := hlim1.add hlim2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog1 : Real.log (2 * Real.exp 1 * (k : ℝ) ^ 2) =
        Real.log (2 * Real.exp 1) + 2 * Real.log k := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    simp only [f, Real.logb, hlog1]; ring
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hf_tend) (η / 2) (by linarith)
  refine ⟨δ₀, hδ₀_pos, hδ₀_half, max 1 k₁, le_max_left _ _,
    fun δ hδ0 hδ_le k G _ _ hk hN_fac hN_bound ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hfk_lt : f k ≤ η / 2 := by
    have hd := hk₁ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have hδ_ent : δ * Real.logb 2 (Real.exp 1 / δ) ≤ η / 2 := by
    have h_ed_pos : 0 < Real.exp 1 / δ := div_pos (Real.exp_pos 1) hδ0
    have hsqrt_pos : 0 < Real.sqrt (Real.exp 1 / δ) := Real.sqrt_pos.mpr h_ed_pos
    have hlog_ed : Real.log (Real.exp 1 / δ) ≤ 2 * Real.sqrt (Real.exp 1 / δ) := by
      have hsq : (Real.sqrt (Real.exp 1 / δ)) ^ 2 = Real.exp 1 / δ := Real.sq_sqrt h_ed_pos.le
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log (Real.exp 1 / δ) = 2 * Real.log (Real.sqrt (Real.exp 1 / δ)) := by
        rw [← hsq, Real.log_pow]; norm_num
      linarith
    have hmul : δ * Real.sqrt (Real.exp 1 / δ) = Real.sqrt (δ * Real.exp 1) := by
      have hsq1 : Real.sqrt (δ ^ 2) = δ := Real.sqrt_sq hδ0.le
      calc δ * Real.sqrt (Real.exp 1 / δ) = Real.sqrt (δ ^ 2) * Real.sqrt (Real.exp 1 / δ) := by
            rw [hsq1]
        _ = Real.sqrt (δ ^ 2 * (Real.exp 1 / δ)) := (Real.sqrt_mul (sq_nonneg δ) _).symm
        _ = Real.sqrt (δ * Real.exp 1) := by congr 1; field_simp
    have hδe_le : δ * Real.exp 1 ≤ (η * Real.log 2 / 4) ^ 2 := by
      have hle2 : δ ≤ ((η * Real.log 2 / 4) ^ 2) / Real.exp 1 := hδ_le.trans (min_le_right _ _)
      exact (le_div_iff₀ (Real.exp_pos 1)).mp hle2
    have hsqrt_le : Real.sqrt (δ * Real.exp 1) ≤ η * Real.log 2 / 4 := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ η * Real.log 2 / 4)] using Real.sqrt_le_sqrt hδe_le
    have hprod_le : δ * Real.log (Real.exp 1 / δ) ≤ η * Real.log 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hlog_ed hδ0.le
      linarith
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2]
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne1 : (2 : ℝ) ≠ 1 := by norm_num
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt hδ_le hδ₀_half
  have hexp_le : (1 - δ - η) * k ≤ (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ) - f k) * k :=
    mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
  have hbound2 : (Fintype.card G : ℝ) ≤
      (2 : ℝ) ^ ((1 - δ - δ * Real.logb 2 (Real.exp 1 / δ) - f k) * k) :=
    hN_bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  have hbase : (δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ) =
      (2 : ℝ) ^ (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) := by
    have hlogb : (2 : ℝ) ^ Real.logb 2 (Real.exp 1 / δ) = Real.exp 1 / δ :=
      Real.rpow_logb h2pos h2ne1 (div_pos (Real.exp_pos 1) hδ0)
    have hrpow_neg : (2 : ℝ) ^ (-(δ * Real.logb 2 (Real.exp 1 / δ))) =
        (δ / Real.exp 1) ^ δ := by
      rw [Real.rpow_neg h2pos.le, mul_comm δ, Real.rpow_mul h2pos.le, hlogb,
        ← Real.inv_rpow (div_pos (Real.exp_pos 1) hδ0).le, inv_div]
    rw [show (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) =
          (1 - δ) + -(δ * Real.logb 2 (Real.exp 1 / δ)) by ring,
        Real.rpow_add h2pos, hrpow_neg, mul_comm]
  have hpref : (2 : ℝ) ^ (-(f k * k)) = 1 / (2 * Real.exp 1 * (k : ℝ) ^ 2) := by
    have hfk : f k * k = Real.logb 2 (2 * Real.exp 1 * (k : ℝ) ^ 2) := by
      simp only [f]; field_simp
    rw [hfk, Real.rpow_neg h2pos.le, Real.rpow_logb h2pos h2ne1 (by positivity), one_div]
  have hN_bound' : (Fintype.card G : ℝ) ≤
      1 / (2 * Real.exp 1 * k ^ 2) * ((δ / Real.exp 1) ^ δ * (2 : ℝ) ^ (1 - δ)) ^ k := by
    refine hbound2.trans_eq ?_
    rw [show (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ) - f k) * k =
          -(f k * k) + (1 - δ - δ * Real.logb 2 (Real.exp 1 / δ)) * k by ring,
        Real.rpow_add h2pos, hpref, Real.rpow_mul h2pos.le, Real.rpow_natCast, ← hbase]
  exact abelianGroup_lll_twoColor G hδ0 hδ1 hN_fac hN_bound'

/-- Dyadic specialization of `abelianGroup_lll_twoColor_baseTwo` at $\delta = 0.01$: for all
sufficiently large $k$, every finite abelian group $G$ of order $N \le 2^{0.9 k + 1}$ having no
prime factor less than $k$ admits a 2-coloring in which every $k$-AP has at most $0.99 k$ elements
of the same color. -/
theorem abelianGroup_lll_twoColor_dyadic :
    ∃ k₀ : ℕ, ∀ (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G], k₀ ≤ k →
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) →
      (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((0.9 : ℝ) * k + 1) →
      ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
        ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
          (0.99 : ℝ) * k := by
  obtain ⟨f, hf_tend, hf_col⟩ :=
    abelianGroup_lll_twoColor_baseTwo (0.01 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hf_tend) (0.002 : ℝ) (by norm_num)
  have hlogb_lt : Real.logb 2 (Real.exp 1 / (0.01 : ℝ)) < (17 : ℝ) / 2 := by
    have hsq : (Real.exp 1 / (0.01 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (17 : ℕ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hdiv : Real.exp 1 / (0.01 : ℝ) < 300 := by
        rw [div_lt_iff₀ (by norm_num)]; linarith
      calc (Real.exp 1 / (0.01 : ℝ)) ^ (2 : ℕ) < (300 : ℝ) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
        _ < (2 : ℝ) ^ (17 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hsq
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
    push_cast at hlog; linarith
  refine ⟨max 500 k₁, fun k G _ _ hk hN_fac hN_bound ↦ ?_⟩
  have hk500 : 500 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfk_le : f k ≤ 0.002 := by
    have hd := hk₁ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have h1k : 1 ≤ (0.002 : ℝ) * k := by
    have : (500 : ℝ) ≤ k := by exact_mod_cast hk500
    linarith
  have hexp_le : (0.9 : ℝ) * k + 1 ≤
      (1 - (0.01 : ℝ) - (0.01 : ℝ) * Real.logb 2 (Real.exp 1 / (0.01 : ℝ)) - f k) * k := by
    nlinarith
  obtain ⟨c, hc⟩ := hf_col k G (by omega) hN_fac
    (hN_bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))
  refine ⟨c, fun a d hd i ↦ ?_⟩
  have h99 : (1 - (0.01 : ℝ)) * k = (0.99 : ℝ) * k := by ring
  rw [← h99]; exact hc a d hd i

/-- Specialization of `abelianGroup_lll_twoColor_baseTwo` at $\delta = 0.05$: for all sufficiently
large $k$, every finite abelian group $G$ of order $N \le 2^{0.66 k + 1}$ having no prime factor
less than $k$ admits a 2-coloring in which every $k$-AP has at most $0.95 k$ elements of the same
color. -/
theorem abelianGroup_lll_twoColor_ninetyFive :
    ∃ k₀ : ℕ, ∀ (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G], k₀ ≤ k →
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → k ≤ p) →
      (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((0.66 : ℝ) * k + 1) →
      ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
        ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
          (0.95 : ℝ) * k := by
  obtain ⟨f, hf_tend, hf_col⟩ :=
    abelianGroup_lll_twoColor_baseTwo (0.05 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hf_tend) (0.0005 : ℝ) (by norm_num)
  have hlogb_lt : Real.logb 2 (Real.exp 1 / (0.05 : ℝ)) < (52 : ℝ) / 9 := by
    have hpow : (Real.exp 1 / (0.05 : ℝ)) ^ (9 : ℕ) < (2 : ℝ) ^ (52 : ℕ) := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hdiv : Real.exp 1 / (0.05 : ℝ) < 20 * 2.7182818286 := by
        rw [div_lt_iff₀ (by norm_num)]; linarith
      calc (Real.exp 1 / (0.05 : ℝ)) ^ (9 : ℕ) < (20 * 2.7182818286 : ℝ) ^ (9 : ℕ) :=
            pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
        _ < (2 : ℝ) ^ (52 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
    push_cast at hlog; linarith
  refine ⟨max 2000 k₁, fun k G _ _ hk hN_fac hN_bound ↦ ?_⟩
  have hk2000 : 2000 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfk_le : f k ≤ 0.0005 := by
    have hd := hk₁ k ((le_max_right _ _).trans hk)
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have h1k : 1 ≤ (0.0005 : ℝ) * k := by
    have : (2000 : ℝ) ≤ k := by exact_mod_cast hk2000
    linarith
  have hexp_le : (0.66 : ℝ) * k + 1 ≤
      (1 - (0.05 : ℝ) - (0.05 : ℝ) * Real.logb 2 (Real.exp 1 / (0.05 : ℝ)) - f k) * k := by
    nlinarith
  obtain ⟨c, hc⟩ := hf_col k G (by omega) hN_fac
    (hN_bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le))
  refine ⟨c, fun a d hd i ↦ ?_⟩
  have h95 : (1 - (0.05 : ℝ)) * k = (0.95 : ℝ) * k := by ring
  rw [← h95]; exact hc a d hd i

/-- Genuine-carrier counterexample on `ZMod p` for $\delta \in (1/2, 1)$: for every fixed
$\delta \in (1/2, 1)$, every function $f : \mathbb{N} \to \mathbb{R}$ with $f(k) \to 0$ as
$k \to \infty$, and every threshold $k_0 : \mathbb{N}$, there exist $k \ge k_0$ and a prime $p$
such that `ZMod p` has order $p \le 2^{(1 - \delta - f(k)) k}$ with no prime factor below $k$, yet
no 2-coloring of `ZMod p` has at most $(1 - \delta) k$ elements of each color on every $k$-AP. -/
theorem exists_zmod_prime_counterexample_lllcor2 (δ : ℝ) (hδ_half : 1 / 2 < δ) (hδ1 : δ < 1)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) (k₀ : ℕ) :
    ∃ (k p : ℕ), k₀ ≤ k ∧ p.Prime ∧
      (∀ q : ℕ, q.Prime → q ∣ p → k ≤ q) ∧
      (p : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - f k) * k) ∧
      ¬ ∃ c : ZMod p → Fin 2, ∀ a d : ZMod p, d ≠ 0 → ∀ i : Fin 2,
          ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
            (1 - δ) * k := by
  let η : ℝ := (1 - δ) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hf) η hη
  have hlog_tend : Filter.Tendsto (fun k : ℕ ↦ (Real.log 2 + Real.log k) / k)
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ Real.log 2 / (k : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_log_div_id_atTop.comp tendsto_natCast_atTop_atTop
    simpa [add_div] using h1.add h2
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hlog_tend) (η * Real.log 2) (by positivity)
  let k : ℕ := max (max k₀ 2) (max k₁ k₂)
  have hk_k₀ : k₀ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
  have hk2_le : 2 ≤ k := (le_max_right _ _).trans (le_max_left _ _)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfk_le : f k ≤ η := by
    have hd := hk₁ k ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans hd.le
  have h2k_le : (2 * k : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - f k) * k) := by
    have hd := hk₂ k ((le_max_right _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at hd
    have hlt : (Real.log 2 + Real.log k) / k < η * Real.log 2 := (le_abs_self _).trans_lt hd
    have hmul := (div_lt_iff₀ hk_pos).mp hlt
    have hlog2k : Real.log (2 * (k : ℝ)) < Real.log ((2 : ℝ) ^ (η * k)) := by
      rw [Real.log_mul (by norm_num) hk_pos.ne', Real.log_rpow (by norm_num)]
      linarith
    have h1 : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (η * k) :=
      ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog2k).le
    have hexp : η * k ≤ (1 - δ - f k) * k :=
      mul_le_mul_of_nonneg_right (by dsimp [η] at hfk_le ⊢; linarith) hk_pos.le
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  refine ⟨k, p, hk_k₀, hp, fun q hq hdvd ↦ ?_, ?_, ?_⟩
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd]; omega
  · exact (by exact_mod_cast hp2k : (p : ℝ) ≤ 2 * (k : ℝ)).trans h2k_le
  · rintro ⟨c, hc⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp_gt1 : 1 < p := by omega
    have hone_ne : (1 : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
      omega
    have hc0 := hc 0 1 hone_ne 0
    have hc1 := hc 0 1 hone_ne 1
    let A0 := Finset.univ.filter fun j : Fin k ↦ c (0 + j.1 • (1 : ZMod p)) = 0
    let A1 := Finset.univ.filter fun j : Fin k ↦ c (0 + j.1 • (1 : ZMod p)) = 1
    have hdisj : Disjoint A0 A1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
      rw [h0] at h1; exact Fin.zero_ne_one h1
    have hunion : A0 ∪ A1 = Finset.univ := by
      ext j
      simp only [A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Fin.exists_fin_two.mp ⟨c (0 + j.1 • (1 : ZMod p)), rfl⟩
    have hsum_nat : A0.card + A1.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum_r : (A0.card : ℝ) + (A1.card : ℝ) = k := by exact_mod_cast hsum_nat
    change (A0.card : ℝ) ≤ (1 - δ) * k at hc0
    change (A1.card : ℝ) ≤ (1 - δ) * k at hc1
    nlinarith

/-- Negation of the literal fixed-$\delta > 0$ base-2 statement when $\delta \in (1/2, 1)$: no
$o_k(1)$ error term makes $N \le 2^{(1 - \delta - o(1)) k}$ sufficient for 2-colorings with
discrepancy at most $(1 - \delta) k$ on every finite abelian group without prime factors below
$k$. -/
theorem not_lllcor2_of_gt_half (δ : ℝ) (hδ_half : 1 / 2 < δ) (hδ1 : δ < 1) :
    ¬ ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (𝓝 0) ∧ ∃ k₀ : ℕ,
        ∀ (k : ℕ) (G : Type) [AddCommGroup G] [Fintype G], k₀ ≤ k →
          (∀ q : ℕ, q.Prime → q ∣ Fintype.card G → k ≤ q) →
          (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - f k) * k) →
          ∃ c : G → Fin 2, ∀ a d : G, d ≠ 0 → ∀ i : Fin 2,
            ((Finset.univ.filter fun j : Fin k ↦ c (a + j.1 • d) = i).card : ℝ) ≤
              (1 - δ) * k := by
  rintro ⟨f, hf, k₀, hall⟩
  obtain ⟨k, p, hk₀, hp, hfac, hp_bound, hno⟩ :=
    exists_zmod_prime_counterexample_lllcor2 δ hδ_half hδ1 f hf k₀
  have : NeZero p := ⟨hp.ne_zero⟩
  refine hno (hall k (ZMod p) hk₀ ?_ ?_)
  · intro q hq hdvd; rw [ZMod.card] at hdvd; exact hfac q hq hdvd
  · rwa [ZMod.card]

end Papers.arxiv_2606_02541
