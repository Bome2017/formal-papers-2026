module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gnewuch, Peter Kritzer, Klaus
   Ritter, "Embeddings of Reproducing Kernel Hilbert Spaces with General Weights",
   arXiv:2604.27160 (v1), https://arxiv.org/abs/2604.27160v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.PSeries

/-!
# General Weights and Complete Monotonicity

Formalization of Sections 2.1–2.2 of Michael Gnewuch, Peter Kritzer, and Klaus Ritter,
*Embeddings of Reproducing Kernel Hilbert Spaces with General Weights* (`arXiv:2604.27160v1`),
establishing dimensions $d \in \mathbb{N}_+ \cup \{\infty\}$, finite coordinate subsets
$\mathcal{U}_d$, the directed filter on $\mathcal{U}_\infty$, weight decay, finite difference
operators $\Delta_v$, completely monotone weights $\mathcal{M}_d$, and null completely monotone
weights $\mathcal{N}_d$.

## Main declarations

* `Papers.arxiv_2604_27160.Dim`, `Papers.arxiv_2604_27160.Dim.inRange`,
  `Papers.arxiv_2604_27160.Coord`, `Papers.arxiv_2604_27160.Subset`: dimension parameter
  $d \in \mathbb{N}_+ \cup \{\infty\}$, coordinate index type $[d]$, and finite subsets
  $\mathcal{U}_d$.
* `Papers.arxiv_2604_27160.prefixSet`, `Papers.arxiv_2604_27160.maxIdx`,
  `Papers.arxiv_2604_27160.directedFilter`: initial segments $[s] = \{j \in [d] : j \le s\}$,
  maximum coordinate index (`maxIdx ∅ = 0`), and the directed-set filter on $\mathcal{U}_\infty$
  induced by `u ≤ v ↔ maxIdx u ≤ maxIdx v`.
* `Papers.arxiv_2604_27160.weightDecay`: decay exponent of a nonnegative family, with
  monotonicity, power, scaling, and the $v^{-\lambda}$ benchmark
  (`Papers.arxiv_2604_27160.weightDecay_pnat_rpow_neg`).
* `Papers.arxiv_2604_27160.IsWeight`, `Papers.arxiv_2604_27160.diffOp`: nonnegative weights
  $\mathcal{W}_d$ and difference operators $\Delta_v$ together with disjointness vanishing
  (`Papers.arxiv_2604_27160.diffOp_eq_zero_of_not_disjoint`), insertion recursion
  (`Papers.arxiv_2604_27160.diffOp_insert`), and composition
  (`Papers.arxiv_2604_27160.diffOp_comp`).
* `Papers.arxiv_2604_27160.IsCompletelyMonotone`,
  `Papers.arxiv_2604_27160.IsNullCompletelyMonotone`: classes $\mathcal{M}_d$ and
  $\mathcal{N}_d$, antimonotonicity (`IsCompletelyMonotone.antitone`,
  `IsCompletelyMonotone.diffOp_antitone`), invariance under $\Delta_v$
  (`IsCompletelyMonotone.diffOp`, `IsNullCompletelyMonotone.diffOp`), and positive/negative
  non-vacuity benchmarks.

## Source correspondence

`Gnewuch_Kritzer_Ritter_2026.tex` (`arXiv:2604.27160v1`):
* Section 2.1 (`\label{sec:notation}`, lines 415–458): `Dim`, `Coord`, `Subset`, `weightDecay`,
  `weightDecay_pnat_rpow_neg`, `IsWeight`.
* Section 2.2 (lines 460–665): `diffOp`, Lemma `\label{l1}` (`diffOp_eq_zero_of_not_disjoint`),
  Lemma `\label{l2}` (`diffOp_insert`), Lemma `\label{l2a}` (`diffOp_comp`), Definition
  `\label{def:comp_mon_dec}` (`IsCompletelyMonotone`), Lemma `\label{cmd:claim_i}`
  (`IsCompletelyMonotone.antitone`, `IsCompletelyMonotone.diffOp_antitone`), directed filter on
  $\mathcal{U}_\infty$ and `IsNullCompletelyMonotone`, and Lemma `\label{lem:diff_op}`
  (`IsCompletelyMonotone.diffOp`, `IsNullCompletelyMonotone.diffOp`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2604_27160

/-! ### Dimensions, Coordinates, Subsets, and the Directed Filter -/

/-- Dimension parameter $d \in \mathbb{N}_+ \cup \{\infty\}$ for weighted function spaces. -/
inductive Dim : Type
  | fin (d : ℕ+) : Dim
  | inf : Dim
  deriving DecidableEq

/-- Predicate expressing that a positive integer index `j` lies in $[d]$. -/
def Dim.inRange (d : Dim) (j : ℕ+) : Prop :=
  match d with
  | .fin n => j ≤ n
  | .inf => True

theorem Dim.inRange_def (d : Dim) (j : ℕ+) :
    d.inRange j ↔ match d with | .fin n => j ≤ n | .inf => True :=
  Iff.rfl

@[simp, grind =]
theorem Dim.inRange_fin (n j : ℕ+) : (Dim.fin n).inRange j ↔ j ≤ n := Iff.rfl

@[simp, grind =]
theorem Dim.inRange_inf (j : ℕ+) : Dim.inf.inRange j ↔ True := Iff.rfl

/-- Range membership is downward closed in `ℕ+`. -/
theorem Dim.inRange_mono {d : Dim} {j k : ℕ+} (hjk : j ≤ k) (hk : d.inRange k) :
    d.inRange j := by
  cases d with
  | fin n => exact hjk.trans hk
  | inf => trivial

/-- Every dimension contains coordinate `1`. -/
theorem Dim.inRange_one (d : Dim) : d.inRange 1 := by
  cases d with
  | fin _ => exact one_le
  | inf => trivial

/-- Decidability of coordinate range membership `d.inRange`. -/
instance Dim.instDecidablePredInRange (d : Dim) : DecidablePred d.inRange := fun j ↦
  match d with
  | .fin n => inferInstanceAs (Decidable (j ≤ n))
  | .inf => inferInstanceAs (Decidable True)

/-- Coordinate index type $[d]$: `{1, ..., d}` for `Dim.fin d` and `ℕ+` for `Dim.inf`. -/
abbrev Coord (d : Dim) : Type := { j : ℕ+ // d.inRange j }

namespace Coord

/-- Construct a coordinate in `Coord (.fin n)` from `j ≤ n`. -/
def mkFin {n : ℕ+} (j : ℕ+) (hj : j ≤ n) : Coord (.fin n) := ⟨j, hj⟩

/-- Construct a coordinate in `Coord .inf` from any `j : ℕ+`. -/
def mkInf (j : ℕ+) : Coord .inf := ⟨j, trivial⟩

@[simp] theorem val_mkFin {n : ℕ+} (j : ℕ+) (hj : j ≤ n) : (mkFin j hj).1 = j := rfl

@[simp] theorem val_mkInf (j : ℕ+) : (mkInf j).1 = j := rfl

/-- Every coordinate in `Coord (.fin n)` is bounded above by `n`. -/
theorem le_of_fin {n : ℕ+} (j : Coord (.fin n)) : j.1 ≤ n := j.2

/-- Order isomorphism between `Coord (.fin n)` and `Fin n`. -/
def finOrderIso (n : ℕ+) : Coord (.fin n) ≃o Fin n :=
  let e : Coord (.fin n) ≃ Fin n :=
    { toFun := fun j ↦ ⟨j.1.natPred, by
        have h1 : 1 ≤ (j.1 : ℕ) := (one_le : (1 : ℕ+) ≤ j.1)
        have h2 : (j.1 : ℕ) ≤ n := j.2
        change (j.1 : ℕ) - 1 < n; omega⟩
      invFun := fun i ↦ ⟨i.1.succPNat, by change (i.1.succPNat : ℕ) ≤ (n : ℕ); exact i.2⟩
      left_inv := fun j ↦ Subtype.ext (PNat.succPNat_natPred j.1)
      right_inv := fun i ↦ Fin.ext (Nat.natPred_succPNat i.1) }
  ⟨e, fun {_ _} ↦ PNat.natPred_le_natPred⟩

@[simp] theorem finOrderIso_apply_val {n : ℕ+} (j : Coord (.fin n)) :
    (finOrderIso n j : ℕ) = j.1.natPred := rfl

@[simp] theorem finOrderIso_symm_apply_val {n : ℕ+} (i : Fin n) :
    ((finOrderIso n).symm i).1 = i.1.succPNat := rfl

/-- Order isomorphism between `Coord .inf` and `ℕ+`. -/
def infOrderIso : Coord .inf ≃o ℕ+ where
  toFun j := j.1
  invFun j := mkInf j
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem infOrderIso_apply (j : Coord .inf) : infOrderIso j = j.1 := rfl

@[simp] theorem infOrderIso_symm_apply (j : ℕ+) : infOrderIso.symm j = mkInf j := rfl

/-- Coordinate `1` is the least element of `Coord d`. -/
instance instOrderBot (d : Dim) : OrderBot (Coord d) where
  bot := ⟨1, d.inRange_one⟩
  bot_le _ := (one_le : (1 : ℕ+) ≤ _)

@[simp] theorem bot_val (d : Dim) : (⊥ : Coord d).1 = 1 := rfl

/-- `Coord (.fin n)` is finite via `finOrderIso n`. -/
instance instFintypeFin (n : ℕ+) : Fintype (Coord (.fin n)) :=
  Fintype.ofEquiv (Fin n) (finOrderIso n).symm.toEquiv

@[simp] theorem fintype_card_fin (n : ℕ+) : Fintype.card (Coord (.fin n)) = n := by
  rw [Fintype.card_congr (finOrderIso n).toEquiv, Fintype.card_fin]

/-- `Coord .inf` is countably infinite. -/
instance instInfiniteInf : Infinite (Coord .inf) :=
  Infinite.of_injective mkInf fun _ _ h ↦ by simpa using congrArg Subtype.val h

end Coord

/-- The collection $\mathcal{U}_d$ of all finite subsets of $[d]$. -/
abbrev Subset (d : Dim) : Type := Finset (Coord d)

/-- The initial segment $[s] = \{j \in [d] : j \le s\}$ as a finite subset of $[d]$. -/
def prefixSet (d : Dim) (s : Coord d) : Subset d :=
  (Finset.Icc (1 : ℕ+) s.1).subtype d.inRange

theorem prefixSet_def (d : Dim) (s : Coord d) :
    prefixSet d s = (Finset.Icc (1 : ℕ+) s.1).subtype d.inRange := rfl

@[simp, grind =]
theorem mem_prefixSet_iff {d : Dim} {j s : Coord d} : j ∈ prefixSet d s ↔ j ≤ s := by
  simp [prefixSet, one_le, Subtype.coe_le_coe]

/-- `prefixSet d` is monotone in the upper endpoint. -/
theorem prefixSet_mono {d : Dim} : Monotone (prefixSet d) := fun _ _ hst _ hj ↦
  mem_prefixSet_iff.mpr ((mem_prefixSet_iff.mp hj).trans hst)

/-- `prefixSet d` is strictly monotone in the upper endpoint. -/
theorem prefixSet_strictMono {d : Dim} : StrictMono (prefixSet d) := fun s t hst ↦ by
  refine lt_of_le_of_ne (prefixSet_mono hst.le) fun heq ↦ ?_
  have ht : t ∈ prefixSet d s := heq ▸ mem_prefixSet_iff.mpr le_rfl
  exact hst.not_ge (mem_prefixSet_iff.mp ht)

/-- For finite dimension `n`, the prefix up to `n` equals `Finset.univ`. -/
theorem prefixSet_eq_univ (n : ℕ+) :
    prefixSet (.fin n) (Coord.mkFin n le_rfl) = Finset.univ := by
  ext j
  simp only [mem_prefixSet_iff, Finset.mem_univ, iff_true]
  exact j.le_of_fin

/-- Cardinality of `prefixSet d s` equals the underlying positive integer `s.1`. -/
@[simp]
theorem card_prefixSet {d : Dim} (s : Coord d) : (prefixSet d s).card = s.1 := by
  have hcard : (prefixSet d s).card = (Finset.Icc (1 : ℕ+) s.1).card := by
    rw [prefixSet]
    refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ Finset.mem_subtype.mp hj)
      (fun _ _ _ _ hab ↦ Subtype.ext hab) fun k hk ↦ ?_
    refine ⟨⟨k, Dim.inRange_mono (Finset.mem_Icc.mp hk).2 s.2⟩, ?_, rfl⟩
    simpa [Finset.mem_subtype] using hk
  rw [hcard, PNat.card_Icc, PNat.one_coe]
  have h1 : 1 ≤ (s.1 : ℕ) := (one_le : (1 : ℕ+) ≤ s.1)
  omega

/-- Every `prefixSet` is nonempty (it contains `⊥` and `s`). -/
theorem nonempty_prefixSet {d : Dim} (s : Coord d) : (prefixSet d s).Nonempty :=
  ⟨s, mem_prefixSet_iff.mpr le_rfl⟩

/-- Maximum coordinate index of `u : Subset d` as a natural number, with `maxIdx ∅ = 0`. -/
def maxIdx {d : Dim} (u : Subset d) : ℕ := u.sup (fun j ↦ (j.1 : ℕ))

theorem maxIdx_def {d : Dim} (u : Subset d) : maxIdx u = u.sup (fun j ↦ (j.1 : ℕ)) := rfl

@[simp] theorem maxIdx_empty {d : Dim} : maxIdx (∅ : Subset d) = 0 := Finset.sup_empty

@[simp] theorem maxIdx_singleton {d : Dim} (j : Coord d) : maxIdx ({j} : Subset d) = j.1 :=
  Finset.sup_singleton

/-- Every member of `u` has index at most `maxIdx u`. -/
theorem le_maxIdx_of_mem {d : Dim} {u : Subset d} {j : Coord d} (hj : j ∈ u) :
    (j.1 : ℕ) ≤ maxIdx u :=
  Finset.le_sup (f := fun k : Coord d ↦ (k.1 : ℕ)) hj

/-- `maxIdx u ≤ n` iff every coordinate in `u` has index at most `n`. -/
theorem maxIdx_le_iff {d : Dim} {u : Subset d} {n : ℕ} :
    maxIdx u ≤ n ↔ ∀ j ∈ u, (j.1 : ℕ) ≤ n := Finset.sup_le_iff

/-- `maxIdx` distributes over finite unions as `max`. -/
theorem maxIdx_union {d : Dim} (u v : Subset d) :
    maxIdx (u ∪ v) = max (maxIdx u) (maxIdx v) := Finset.sup_union

/-- `maxIdx` is monotone with respect to subset inclusion. -/
theorem maxIdx_mono {d : Dim} {u v : Subset d} (h : u ⊆ v) : maxIdx u ≤ maxIdx v :=
  Finset.sup_mono h

theorem maxIdx_eq_zero_iff {d : Dim} {u : Subset d} : maxIdx u = 0 ↔ u = ∅ := by
  rw [← Nat.le_zero, maxIdx_le_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h j hj ↦ (j.1.2).not_ge (h j hj), fun h j hj ↦ absurd hj (h j)⟩

theorem maxIdx_pos_iff {d : Dim} {u : Subset d} : 0 < maxIdx u ↔ u.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, maxIdx_eq_zero_iff, Finset.nonempty_iff_ne_empty]

theorem subset_prefixSet_iff_maxIdx_le {d : Dim} {u : Subset d} {s : Coord d} :
    u ⊆ prefixSet d s ↔ maxIdx u ≤ s.1 := by
  rw [Finset.subset_iff, maxIdx_le_iff]
  exact forall₂_congr fun j _ ↦ by rw [mem_prefixSet_iff]; rfl

@[simp] theorem maxIdx_prefixSet {d : Dim} (s : Coord d) : maxIdx (prefixSet d s) = s.1 :=
  le_antisymm (subset_prefixSet_iff_maxIdx_le.mp le_rfl)
    (le_maxIdx_of_mem (mem_prefixSet_iff.mpr le_rfl))

/-- Directed-set filter on $\mathcal{U}_\infty$ ordered by `u ≤ v ↔ maxIdx u ≤ maxIdx v`. -/
def directedFilter : Filter (Subset .inf) := Filter.comap maxIdx Filter.atTop

theorem directedFilter_def : directedFilter = Filter.comap maxIdx Filter.atTop := rfl

/-- `directedFilter` is nontrivial (`NeBot`). -/
instance directedFilter_neBot : Filter.NeBot directedFilter := by
  rw [directedFilter]
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  refine ⟨{Coord.mkInf N.succPNat}, ?_⟩
  apply hN
  simp only [maxIdx_singleton, Coord.val_mkInf, Nat.succPNat_coe]
  exact Nat.le_succ N

theorem eventually_directedFilter_iff {P : Subset .inf → Prop} :
    (∀ᶠ u in directedFilter, P u) ↔ ∃ N : ℕ, ∀ u : Subset .inf, N ≤ maxIdx u → P u := by
  rw [directedFilter, Filter.eventually_comap, Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun u hu ↦ hN (maxIdx u) hu u rfl⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, fun _ hb u hu ↦ hN u (hu ▸ hb)⟩⟩

theorem eventually_directedFilter_iff_subset {P : Subset .inf → Prop} :
    (∀ᶠ u in directedFilter, P u) ↔
      ∃ u₀ : Subset .inf, ∀ u : Subset .inf, maxIdx u₀ ≤ maxIdx u → P u := by
  rw [eventually_directedFilter_iff]
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨{Coord.mkInf N.succPNat}, fun u hu ↦ hN u ?_⟩,
    fun ⟨u₀, hu₀⟩ ↦ ⟨maxIdx u₀, hu₀⟩⟩
  simp only [maxIdx_singleton, Coord.val_mkInf, Nat.succPNat_coe] at hu
  omega

theorem tendsto_directedFilter_iff {α : Type*} {f : Subset .inf → α} {l : Filter α} :
    Filter.Tendsto f directedFilter l ↔
      ∀ s ∈ l, ∃ N : ℕ, ∀ u : Subset .inf, N ≤ maxIdx u → f u ∈ s :=
  Filter.tendsto_def.trans
    (forall₂_congr fun s _ ↦ eventually_directedFilter_iff (P := fun u ↦ f u ∈ s))

theorem tendsto_directedFilter_nhds_iff {α : Type*} [PseudoMetricSpace α]
    {f : Subset .inf → α} {a : α} :
    Filter.Tendsto f directedFilter (nhds a) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ u : Subset .inf, N ≤ maxIdx u → dist (f u) a < ε :=
  Metric.tendsto_nhds.trans (forall₂_congr fun _ _ ↦ eventually_directedFilter_iff)

/-- A sequence converging along `Filter.atTop` yields a net converging along `directedFilter`
via `maxIdx`. -/
theorem tendsto_directedFilter_comp_maxIdx {α : Type*} {g : ℕ → α} {l : Filter α}
    (hg : Filter.Tendsto g Filter.atTop l) :
    Filter.Tendsto (fun u ↦ g (maxIdx u)) directedFilter l :=
  hg.comp Filter.tendsto_comap

/-! ### Decay of Nonnegative Families -/

/-- Decay of a family `a : V → ℝ` of nonnegative real numbers:
`sup { τ > 0 : ∑ v, (a v) ^ (1 / τ) < ∞ }` in `ℝ≥0∞`, with `sSup ∅ = 0`. -/
noncomputable def weightDecay {V : Type*} (a : V → ℝ) : ℝ≥0∞ :=
  sSup { τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ Summable (fun v ↦ a v ^ (1 / τ.toReal)) }

theorem weightDecay_def {V : Type*} (a : V → ℝ) :
    weightDecay a =
      sSup { τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧ Summable (fun v ↦ a v ^ (1 / τ.toReal)) } :=
  rfl

/-- Pointwise equal families have the same decay. -/
theorem weightDecay_congr {V : Type*} {a b : V → ℝ} (h : ∀ v, a v = b v) :
    weightDecay a = weightDecay b := by
  simp only [weightDecay, funext h]

/-- Reindexing a family along an equivalence preserves its decay. -/
theorem weightDecay_equiv {V W : Type*} (e : V ≃ W) (a : W → ℝ) :
    weightDecay (a ∘ e) = weightDecay a := by
  simp only [weightDecay]
  congr 1
  ext τ
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    e.summable_iff (f := fun w ↦ a w ^ (1 / τ.toReal))

/-- If `a ^ (1 / τ.toReal)` is summable for `0 < τ < ⊤`, then `τ ≤ weightDecay a`. -/
theorem le_weightDecay_of_summable {V : Type*} {a : V → ℝ} {τ : ℝ≥0∞}
    (hτ_pos : 0 < τ) (hτ_top : τ ≠ ⊤) (hs : Summable (fun v ↦ a v ^ (1 / τ.toReal))) :
    τ ≤ weightDecay a :=
  le_sSup ⟨hτ_pos, hτ_top, hs⟩

/-- Real-parameter form of `le_weightDecay_of_summable`. -/
theorem ofReal_le_weightDecay_of_summable {V : Type*} {a : V → ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hs : Summable (fun v ↦ a v ^ (1 / τ))) :
    ENNReal.ofReal τ ≤ weightDecay a := by
  apply le_weightDecay_of_summable (ENNReal.ofReal_pos.mpr hτ) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hτ.le] using hs

private lemma summable_rpow_of_le_exp {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hs : Summable (fun v ↦ a v ^ p)) :
    Summable (fun v ↦ a v ^ q) := by
  have hle : ∀ᶠ v in Filter.cofinite, ‖a v ^ q‖ ≤ a v ^ p := by
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with v hv
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ha v) q)]
    rcases eq_or_lt_of_le (ha v) with hv0 | hvpos
    · simp [← hv0, hp.ne', (hp.trans_le hpq).ne']
    · have hav1 : a v ≤ 1 := by
        by_contra hgt
        exact hv.not_ge (Real.one_le_rpow (lt_of_not_ge hgt).le hp.le)
      exact Real.rpow_le_rpow_of_exponent_ge hvpos hav1 hpq
  exact Summable.of_norm_bounded_eventually hs hle

/-- If `0 < τ < weightDecay a` for a nonnegative family `a`, then `a ^ (1 / τ.toReal)` is
summable. -/
theorem summable_of_lt_weightDecay {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {τ : ℝ≥0∞} (hτ_pos : 0 < τ) (hτ : τ < weightDecay a) :
    Summable (fun v ↦ a v ^ (1 / τ.toReal)) := by
  rw [weightDecay_def] at hτ
  obtain ⟨σ, ⟨_, hσ_top, hsσ⟩, hτσ⟩ := lt_sSup_iff.mp hτ
  have hτ_top : τ ≠ ⊤ := hτ.ne_top
  have hτ_real : 0 < τ.toReal := ENNReal.toReal_pos hτ_pos.ne' hτ_top
  have hσ_real : 0 < σ.toReal := ENNReal.toReal_pos (hτ_pos.trans hτσ).ne' hσ_top
  have hle_real : τ.toReal ≤ σ.toReal := (ENNReal.toReal_le_toReal hτ_top hσ_top).mpr hτσ.le
  exact summable_rpow_of_le_exp ha (one_div_pos.mpr hσ_real)
    (one_div_le_one_div_of_le hτ_real hle_real) hsσ

/-- Real-parameter form of `summable_of_lt_weightDecay`. -/
theorem summable_of_ofReal_lt_weightDecay {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ : ENNReal.ofReal τ < weightDecay a) :
    Summable (fun v ↦ a v ^ (1 / τ)) := by
  have hs := summable_of_lt_weightDecay ha (ENNReal.ofReal_pos.mpr hτ_pos) hτ
  simpa [ENNReal.toReal_ofReal hτ_pos.le] using hs

/-- If `0 ≤ a` and `a ^ (1 / τ.toReal)` is not summable for `0 < τ`, then
`weightDecay a ≤ τ`. -/
theorem weightDecay_le_of_not_summable {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {τ : ℝ≥0∞} (hτ_pos : 0 < τ) (hns : ¬ Summable (fun v ↦ a v ^ (1 / τ.toReal))) :
    weightDecay a ≤ τ := by
  by_contra hlt
  exact hns (summable_of_lt_weightDecay ha hτ_pos (lt_of_not_ge hlt))

/-- Pointwise larger nonnegative families have smaller or equal decay. -/
theorem weightDecay_mono {V : Type*} {a b : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    (hab : ∀ v, a v ≤ b v) :
    weightDecay b ≤ weightDecay a := by
  refine sSup_le_sSup fun τ ⟨hτ_pos, hτ_top, hsb⟩ ↦ ⟨hτ_pos, hτ_top, ?_⟩
  have hp : 0 ≤ 1 / τ.toReal := (one_div_pos.mpr (ENNReal.toReal_pos hτ_pos.ne' hτ_top)).le
  exact Summable.of_nonneg_of_le (fun v ↦ Real.rpow_nonneg (ha v) _)
    (fun v ↦ Real.rpow_le_rpow (ha v) (hab v) hp) hsb

/-- Raising a nonnegative family to power `1 / τ` (`τ > 0`) divides its decay by `τ`. -/
theorem weightDecay_rpow {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {τ : ℝ} (hτ : 0 < τ) :
    weightDecay (fun v ↦ a v ^ (1 / τ)) = weightDecay a / ENNReal.ofReal τ := by
  set c : ℝ≥0∞ := ENNReal.ofReal τ
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hτ).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.eq_div_iff hc0 hctop, weightDecay_def, weightDecay_def, ENNReal.mul_sSup]
  apply le_antisymm
  · refine iSup₂_le fun σ ⟨hσ0, hσtop, hsσ⟩ ↦ le_sSup
      ⟨ENNReal.mul_pos hc0 hσ0.ne', ENNReal.mul_ne_top hctop hσtop, hsσ.congr fun v ↦ ?_⟩
    rw [← Real.rpow_mul (ha v), ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le,
      one_div_mul_one_div]
  · refine sSup_le fun ρ ⟨hρ0, hρtop, hsρ⟩ ↦ ?_
    have hmul_cancel : c * (ρ / c) = ρ := ENNReal.mul_div_cancel hc0 hctop
    refine le_iSup₂_of_le (ρ / c)
      ⟨ENNReal.div_pos hρ0.ne' hctop, ENNReal.div_ne_top hρtop hc0, hsρ.congr fun v ↦ ?_⟩
      (by rw [hmul_cancel])
    have hmul : τ * (ρ / c).toReal = ρ.toReal := by
      rw [← ENNReal.toReal_ofReal hτ.le, ← ENNReal.toReal_mul, hmul_cancel]
    rw [← Real.rpow_mul (ha v), one_div_mul_one_div, hmul]

/-- Scaling a nonnegative family by a positive constant preserves its decay. -/
theorem weightDecay_const_mul {V : Type*} {a : V → ℝ} (ha : ∀ v, 0 ≤ a v)
    {c : ℝ} (hc : 0 < c) :
    weightDecay (fun v ↦ c * a v) = weightDecay a := by
  simp only [weightDecay]
  congr 1
  ext τ
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [Real.mul_rpow hc.le (ha _)]
  exact summable_mul_left_iff (Real.rpow_pos_of_pos hc _).ne'

/-- The identically zero family has infinite decay (`⊤`). -/
theorem weightDecay_zero {V : Type*} : weightDecay (fun _ : V ↦ (0 : ℝ)) = ⊤ := by
  rw [eq_top_iff, weightDecay_def]
  refine le_of_forall_lt fun x hx ↦ ?_
  obtain ⟨τ, hxτ, hτtop⟩ := exists_between hx
  have hτ0 : 0 < τ := lt_of_le_of_lt zero_le hxτ
  refine lt_of_lt_of_le hxτ (le_sSup ⟨hτ0, hτtop.ne, ?_⟩)
  have hτ_real : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop.ne
  simp only [Real.zero_rpow (one_div_pos.mpr hτ_real).ne', summable_zero]

/-- On an infinite index set, a constant positive family has decay `0`. -/
theorem weightDecay_const_pos_of_infinite {V : Type*} [Infinite V] {c : ℝ} (hc : 0 < c) :
    weightDecay (fun _ : V ↦ c) = 0 := by
  rw [weightDecay_def, ← ENNReal.bot_eq_zero, sSup_eq_bot]
  intro τ ⟨_, _, hsum⟩
  exact False.elim (Finite.of_summable_const (Real.rpow_pos_of_pos hc _) hsum).false

/-- For `λ ≥ 0`, the polynomial family `v ↦ (v : ℝ) ^ (-λ)` on `ℕ+` has decay `ENNReal.ofReal λ`. -/
theorem weightDecay_pnat_rpow_neg (lam : ℝ) (hlam : 0 ≤ lam) :
    weightDecay (fun v : ℕ+ ↦ (v : ℝ) ^ (-lam)) = ENNReal.ofReal lam := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_zero, weightDecay_def,
      ← ENNReal.bot_eq_zero, sSup_eq_bot]
    intro τ ⟨_, _, hsum⟩
    exact False.elim (Finite.of_summable_const one_pos (by simpa using hsum)).false
  · rw [weightDecay_def]
    have hset : { τ : ℝ≥0∞ | 0 < τ ∧ τ ≠ ⊤ ∧
        Summable (fun v : ℕ+ ↦ ((v : ℝ) ^ (-lam)) ^ (1 / τ.toReal)) } =
        Set.Ioo 0 (ENNReal.ofReal lam) := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨hτ0, hτtop, hsum⟩
        have hτ_real : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop
        have hsum_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-lam / τ.toReal)) := by
          rw [← summable_nat_add_iff 1]
          have hcongr : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-lam / τ.toReal)) =
              fun n : ℕ ↦ (((Nat.succPNat n : ℕ+) : ℝ) ^ (-lam)) ^ (1 / τ.toReal) := by
            ext n; rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]; simp
          exact hcongr ▸ hsum.comp_injective Nat.succPNat_injective
        rw [Real.summable_nat_rpow, div_lt_iff₀ hτ_real] at hsum_nat
        refine ⟨hτ0, ?_⟩
        rw [← ENNReal.ofReal_toReal hτtop]
        exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr (by linarith)
      · rintro ⟨hτ0, hτlt⟩
        have hτtop : τ ≠ ⊤ := hτlt.ne_top
        have hτ_real : 0 < τ.toReal := ENNReal.toReal_pos hτ0.ne' hτtop
        have ht_lt : τ.toReal < lam := by
          rw [← ENNReal.ofReal_toReal hτtop] at hτlt
          exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mp hτlt
        refine ⟨hτ0, hτtop, ?_⟩
        have hsum_nat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-lam / τ.toReal)) := by
          rw [Real.summable_nat_rpow, div_lt_iff₀ hτ_real]; linarith
        refine (Equiv.pnatEquivNat.summable_iff.mpr
          ((summable_nat_add_iff 1).mpr hsum_nat)).congr fun v ↦ ?_
        have hv : ((v.natPred : ℝ) + 1) = (v : ℝ) := by exact_mod_cast PNat.natPred_add_one v
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
        simp [Equiv.pnatEquivNat, hv]
    exact hset ▸ csSup_Ioo (ENNReal.ofReal_pos.mpr hlam_pos)

/-! ### Weights and Difference Operators -/

/-- A weight family $\gamma \in \mathcal{W}_d$ is a nonnegative real-valued function on
$\mathcal{U}_d$. -/
def IsWeight {d : Dim} (γ : Subset d → ℝ) : Prop := ∀ u, 0 ≤ γ u

theorem isWeight_def {d : Dim} (γ : Subset d → ℝ) : IsWeight γ ↔ ∀ u, 0 ≤ γ u := Iff.rfl

@[simp, grind =] theorem isWeight_iff {d : Dim} {γ : Subset d → ℝ} : IsWeight γ ↔ ∀ u, 0 ≤ γ u :=
  Iff.rfl

theorem IsWeight.nonneg {d : Dim} {γ : Subset d → ℝ} (hγ : IsWeight γ) (u : Subset d) : 0 ≤ γ u :=
  hγ u

/-- The zero family is a weight. -/
theorem isWeight_zero {d : Dim} : IsWeight (0 : Subset d → ℝ) := fun _ ↦ le_rfl

/-- Any nonnegative constant family is a weight. -/
theorem isWeight_const {d : Dim} {c : ℝ} (hc : 0 ≤ c) : IsWeight (fun _ : Subset d ↦ c) :=
  fun _ ↦ hc

/-- Sum of two weights is a weight. -/
theorem IsWeight.add {d : Dim} {γ₁ γ₂ : Subset d → ℝ} (h₁ : IsWeight γ₁) (h₂ : IsWeight γ₂) :
    IsWeight (γ₁ + γ₂) := fun u ↦ add_nonneg (h₁ u) (h₂ u)

/-- Nonnegative scalar multiple of a weight is a weight. -/
theorem IsWeight.smul {d : Dim} {γ : Subset d → ℝ} (hγ : IsWeight γ) {c : ℝ} (hc : 0 ≤ c) :
    IsWeight (c • γ) := fun u ↦ mul_nonneg hc (hγ u)

/-- Real power of a weight is a weight. -/
theorem IsWeight.rpow {d : Dim} {γ : Subset d → ℝ} (hγ : IsWeight γ) (p : ℝ) :
    IsWeight (fun u ↦ γ u ^ p) := fun u ↦ Real.rpow_nonneg (hγ u) p

/-- Finite difference operator $\Delta_v$ on $\mathbb{R}^{\mathcal{U}_d}$, given by
$(\Delta_v \gamma)_u = \sum_{w \subseteq v} (-1)^{|w|} \gamma_{u \cup w}$. -/
def diffOp {d : Dim} (v : Subset d) (γ : Subset d → ℝ) (u : Subset d) : ℝ :=
  ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * γ (u ∪ w)

theorem diffOp_def {d : Dim} (v : Subset d) (γ : Subset d → ℝ) :
    diffOp v γ = fun u ↦ ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * γ (u ∪ w) := rfl

@[simp, grind =] theorem diffOp_apply {d : Dim} (v : Subset d) (γ : Subset d → ℝ)
    (u : Subset d) : diffOp v γ u = ∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card * γ (u ∪ w) := rfl

@[simp] theorem diffOp_empty {d : Dim} (γ : Subset d → ℝ) : diffOp (∅ : Subset d) γ = γ := by
  ext u; simp [diffOp]

/-- First-order difference formula `(Δ_{s} γ)_u = γ u - γ (insert s u)`. -/
theorem diffOp_singleton {d : Dim} (s : Coord d) (γ : Subset d → ℝ) (u : Subset d) :
    diffOp ({s} : Subset d) γ u = γ u - γ (insert s u) := by
  rw [diffOp_apply, show ({s} : Subset d) = insert s ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty s)]
  simp [sub_eq_add_neg]

@[simp] theorem diffOp_zero {d : Dim} (v : Subset d) : diffOp v (0 : Subset d → ℝ) = 0 := by
  ext u; simp [diffOp]

/-- Additivity of the finite difference operator `diffOp v`. -/
theorem diffOp_add {d : Dim} (v : Subset d) (γ₁ γ₂ : Subset d → ℝ) :
    diffOp v (γ₁ + γ₂) = diffOp v γ₁ + diffOp v γ₂ := by
  ext u; simp [diffOp, mul_add, Finset.sum_add_distrib]

/-- Negation commutes with `diffOp v`. -/
theorem diffOp_neg {d : Dim} (v : Subset d) (γ : Subset d → ℝ) :
    diffOp v (-γ) = -diffOp v γ := by ext u; simp [diffOp, Finset.sum_neg_distrib]

/-- Subtraction commutes with `diffOp v`. -/
theorem diffOp_sub {d : Dim} (v : Subset d) (γ₁ γ₂ : Subset d → ℝ) :
    diffOp v (γ₁ - γ₂) = diffOp v γ₁ - diffOp v γ₂ := by
  rw [sub_eq_add_neg, diffOp_add, diffOp_neg, ← sub_eq_add_neg]

/-- Scalar multiplication commutes with `diffOp v`. -/
theorem diffOp_smul {d : Dim} (v : Subset d) (c : ℝ) (γ : Subset d → ℝ) :
    diffOp v (c • γ) = c • diffOp v γ := by
  ext u; simp only [diffOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Difference of a constant family vanishes unless `v = ∅`. -/
theorem diffOp_const {d : Dim} (v : Subset d) (c : ℝ) (u : Subset d) :
    diffOp v (fun _ ↦ c) u = if v = ∅ then c else 0 := by
  split_ifs with hv
  · simp [hv]
  · rw [diffOp_apply, ← Finset.sum_mul]
    have hsum : (∑ w ∈ v.powerset, (-1 : ℝ) ^ w.card) = 0 := by
      exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.nonempty_iff_ne_empty.mpr hv)
    rw [hsum, zero_mul]

private lemma diffOp_insert_of_notMem {d : Dim} {s : Coord d} {v : Subset d} (hs : s ∉ v)
    (γ : Subset d → ℝ) (u : Subset d) :
    diffOp (insert s v) γ u = diffOp v γ u - diffOp v γ (insert s u) := by
  rw [diffOp_apply, Finset.sum_powerset_insert hs, diffOp_apply, diffOp_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hsw : s ∉ w := fun h ↦ hs (Finset.mem_powerset.mp hw h)
  rw [Finset.card_insert_of_notMem hsw, pow_succ, mul_neg_one, neg_mul,
    Finset.union_insert, Finset.insert_union]

/-- If `u` and `v` are not disjoint, then `(Δ_v γ)_u = 0`. -/
theorem diffOp_eq_zero_of_not_disjoint {d : Dim} {v u : Subset d}
    (γ : Subset d → ℝ) (h : ¬ Disjoint u v) : diffOp v γ u = 0 := by
  obtain ⟨s, hsu, hsv⟩ := Finset.not_disjoint_iff.mp h
  rw [← Finset.insert_erase hsv, diffOp_insert_of_notMem (Finset.notMem_erase s v),
    Finset.insert_eq_of_mem hsu, sub_self]

/-- Recursion formula `(Δ_{insert s v} γ)_u = (Δ_v γ)_u - (Δ_v γ)_{insert s u}`. -/
theorem diffOp_insert {d : Dim} (s : Coord d) (v : Subset d) (γ : Subset d → ℝ) (u : Subset d) :
    diffOp (insert s v) γ u = diffOp v γ u - diffOp v γ (insert s u) := by
  by_cases hs : s ∈ v
  · rw [Finset.insert_eq_of_mem hs, diffOp_eq_zero_of_not_disjoint γ
      (Finset.not_disjoint_iff.mpr ⟨s, Finset.mem_insert_self s u, hs⟩), sub_zero]
  · exact diffOp_insert_of_notMem hs γ u

/-- Composition of difference operators: `Δ_v (Δ_w γ) = Δ_{v ∪ w} γ`. -/
theorem diffOp_comp {d : Dim} (v w : Subset d) (γ : Subset d → ℝ) :
    diffOp v (diffOp w γ) = diffOp (v ∪ w) γ := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert s v _ ih => ext u; rw [diffOp_insert, ih, ← diffOp_insert, Finset.insert_union]

/-- Difference operators commute under composition. -/
theorem diffOp_comm {d : Dim} (v w : Subset d) (γ : Subset d → ℝ) :
    diffOp v (diffOp w γ) = diffOp w (diffOp v γ) := by
  rw [diffOp_comp, diffOp_comp, Finset.union_comm]

/-! ### Complete Monotonicity and Null Complete Monotonicity -/

/-- A weight family $\gamma \in \mathcal{W}_d$ is completely monotone ($\gamma \in \mathcal{M}_d$)
if $(\Delta_v \gamma)_u \ge 0$ for all $u, v \in \mathcal{U}_d$. -/
def IsCompletelyMonotone {d : Dim} (γ : Subset d → ℝ) : Prop :=
  IsWeight γ ∧ ∀ u v : Subset d, 0 ≤ diffOp v γ u

theorem isCompletelyMonotone_def {d : Dim} (γ : Subset d → ℝ) :
    IsCompletelyMonotone γ ↔ IsWeight γ ∧ ∀ u v : Subset d, 0 ≤ diffOp v γ u := Iff.rfl

@[simp, grind =] theorem isCompletelyMonotone_iff {d : Dim} {γ : Subset d → ℝ} :
    IsCompletelyMonotone γ ↔ IsWeight γ ∧ ∀ u v : Subset d, 0 ≤ diffOp v γ u := Iff.rfl

/-- Nonnegativity of all finite differences `diffOp v γ u` implies complete monotonicity. -/
theorem isCompletelyMonotone_of_diffOp_nonneg {d : Dim} {γ : Subset d → ℝ}
    (h : ∀ u v : Subset d, 0 ≤ diffOp v γ u) : IsCompletelyMonotone γ :=
  ⟨fun u ↦ by simpa using h u ∅, h⟩

theorem IsCompletelyMonotone.isWeight {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) : IsWeight γ := hγ.1

theorem IsCompletelyMonotone.nonneg {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) (u : Subset d) : 0 ≤ γ u := hγ.1 u

theorem IsCompletelyMonotone.diffOp_nonneg {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) (v u : Subset d) : 0 ≤ diffOp v γ u := hγ.2 u v

/-- For completely monotone weights $\gamma$, $v \mapsto \Delta_v \gamma$ is antitone with
respect to subset inclusion. -/
theorem IsCompletelyMonotone.diffOp_antitone {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) : Antitone (fun v ↦ diffOp v γ) := by
  have hstep : ∀ (v t u : Subset d), diffOp (v ∪ t) γ u ≤ diffOp v γ u := by
    intro v t
    induction t using Finset.induction_on with
    | empty => intro u; simp
    | @insert s t _ ih =>
      intro u
      rw [Finset.union_insert, diffOp_insert]
      exact (sub_le_self _ (hγ.diffOp_nonneg (v ∪ t) (insert s u))).trans (ih u)
  intro v w hvw u
  rw [← Finset.union_sdiff_of_subset hvw]
  exact hstep v (w \ v) u

/-- Strict-subset form of `IsCompletelyMonotone.diffOp_antitone`. -/
theorem IsCompletelyMonotone.diffOp_le_of_ssubset {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) {v w : Subset d} (hvw : v ⊂ w) : diffOp w γ ≤ diffOp v γ :=
  hγ.diffOp_antitone hvw.subset

/-- For completely monotone weights $\gamma$, $(\Delta_v \gamma)_u \le \gamma_u$. -/
theorem IsCompletelyMonotone.diffOp_le_self {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) (v u : Subset d) : diffOp v γ u ≤ γ u := by
  simpa using hγ.diffOp_antitone (Finset.empty_subset v) u

/-- Completely monotone weights are antitone with respect to subset inclusion. -/
theorem IsCompletelyMonotone.antitone {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) : Antitone γ := by
  have hstep : ∀ (v t : Subset d), γ (v ∪ t) ≤ γ v := by
    intro v t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert s t _ ih =>
      rw [Finset.union_insert]
      have h0 : 0 ≤ diffOp {s} γ (v ∪ t) := hγ.diffOp_nonneg {s} (v ∪ t)
      rw [diffOp_singleton] at h0
      exact (sub_nonneg.mp h0).trans ih
  intro v w hvw
  rw [← Finset.union_sdiff_of_subset hvw]
  exact hstep v (w \ v)

/-- Strict-subset form of `IsCompletelyMonotone.antitone`. -/
theorem IsCompletelyMonotone.le_of_ssubset {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) {v w : Subset d} (hvw : v ⊂ w) : γ w ≤ γ v :=
  hγ.antitone hvw.subset

/-- The class $\mathcal{N}_d$ of null completely monotone weights: equal to $\mathcal{M}_d$ for
finite $d$, and $\{\gamma \in \mathcal{M}_\infty : \lim_u \gamma_u = 0\}$ along `directedFilter`
for $d = \infty$. -/
def IsNullCompletelyMonotone {d : Dim} (γ : Subset d → ℝ) : Prop :=
  IsCompletelyMonotone γ ∧
    match d with
    | .fin _ => True
    | .inf => Filter.Tendsto γ directedFilter (nhds 0)

theorem isNullCompletelyMonotone_def {d : Dim} (γ : Subset d → ℝ) :
    IsNullCompletelyMonotone γ ↔
      IsCompletelyMonotone γ ∧
        match d with | .fin _ => True | .inf => Filter.Tendsto γ directedFilter (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem isNullCompletelyMonotone_iff {d : Dim} {γ : Subset d → ℝ} :
    IsNullCompletelyMonotone γ ↔
      IsCompletelyMonotone γ ∧
        match d with | .fin _ => True | .inf => Filter.Tendsto γ directedFilter (nhds 0) :=
  Iff.rfl

theorem isNullCompletelyMonotone_fin_iff {n : ℕ+} {γ : Subset (.fin n) → ℝ} :
    IsNullCompletelyMonotone γ ↔ IsCompletelyMonotone γ := by simp

theorem isNullCompletelyMonotone_inf_iff {γ : Subset .inf → ℝ} :
    IsNullCompletelyMonotone γ ↔
      IsCompletelyMonotone γ ∧ Filter.Tendsto γ directedFilter (nhds 0) := Iff.rfl

theorem IsNullCompletelyMonotone.isCompletelyMonotone {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsNullCompletelyMonotone γ) : IsCompletelyMonotone γ := hγ.1

theorem IsNullCompletelyMonotone.tendsto {γ : Subset .inf → ℝ}
    (hγ : IsNullCompletelyMonotone γ) : Filter.Tendsto γ directedFilter (nhds 0) := hγ.2

/-- Difference operators preserve complete monotonicity: $\Delta_v (\mathcal{M}_d) \subseteq
\mathcal{M}_d$. -/
theorem IsCompletelyMonotone.diffOp {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsCompletelyMonotone γ) (v : Subset d) : IsCompletelyMonotone (diffOp v γ) := by
  refine ⟨fun u ↦ hγ.diffOp_nonneg v u, fun u w ↦ ?_⟩
  rw [diffOp_comp]
  exact hγ.diffOp_nonneg (w ∪ v) u

/-- Difference operators preserve null complete monotonicity: $\Delta_v (\mathcal{N}_d) \subseteq
\mathcal{N}_d$. -/
theorem IsNullCompletelyMonotone.diffOp {d : Dim} {γ : Subset d → ℝ}
    (hγ : IsNullCompletelyMonotone γ) (v : Subset d) :
    IsNullCompletelyMonotone (diffOp v γ) := by
  have hcm : IsCompletelyMonotone (Papers.arxiv_2604_27160.diffOp v γ) :=
    hγ.isCompletelyMonotone.diffOp v
  refine ⟨hcm, ?_⟩
  cases d with
  | fin _ => trivial
  | inf =>
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hγ.tendsto
      (fun u ↦ hcm.nonneg u) (fun u ↦ hγ.isCompletelyMonotone.diffOp_le_self v u)

/-! ### Non-Vacuity Benchmarks -/

/-- Zero weights are completely monotone for every dimension `d`. -/
theorem isCompletelyMonotone_zero {d : Dim} : IsCompletelyMonotone (0 : Subset d → ℝ) :=
  isCompletelyMonotone_of_diffOp_nonneg fun _ _ ↦ by simp

/-- Constant nonnegative weights are completely monotone for every dimension `d`. -/
theorem isCompletelyMonotone_const {d : Dim} {c : ℝ} (hc : 0 ≤ c) :
    IsCompletelyMonotone (fun _ : Subset d ↦ c) := by
  refine isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ ?_
  rw [diffOp_const]
  split_ifs <;> linarith

private lemma not_tendsto_directedFilter_of_singleton_ge {γ : Subset .inf → ℝ} {c : ℝ}
    (hc : 0 < c) (hγ : ∀ j : Coord .inf, c ≤ γ {j}) :
    ¬ Filter.Tendsto γ directedFilter (nhds 0) := by
  rw [tendsto_directedFilter_nhds_iff]
  intro ht
  obtain ⟨N, hN⟩ := ht (c / 2) (half_pos hc)
  have hle : c ≤ γ {Coord.mkInf N.succPNat} := hγ _
  have hlt := hN {Coord.mkInf N.succPNat} (by
    simp only [maxIdx_singleton, Coord.val_mkInf, Nat.succPNat_coe]; exact Nat.le_succ N)
  rw [dist_zero_right, Real.norm_of_nonneg (hc.le.trans hle)] at hlt
  linarith

/-- Positive constant weights on `Dim.inf` are completely monotone but not null completely
monotone. -/
theorem not_isNullCompletelyMonotone_const_inf {c : ℝ} (hc : 0 < c) :
    ¬ IsNullCompletelyMonotone (fun _ : Subset .inf ↦ c) := fun h ↦
  not_tendsto_directedFilter_of_singleton_ge hc (fun _ ↦ le_rfl) h.tendsto

private lemma diffOp_prod_of_disjoint {d : Dim} (a : Coord d → ℝ) {u v : Subset d}
    (huv : Disjoint u v) :
    diffOp v (fun w ↦ ∏ j ∈ w, a j) u = (∏ j ∈ u, a j) * ∏ j ∈ v, (1 - a j) := by
  induction v using Finset.induction_on generalizing u with
  | empty => simp
  | @insert s v hs ih =>
    have hsu : s ∉ u := Finset.disjoint_right.mp huv (Finset.mem_insert_self s v)
    have huv' : Disjoint u v := huv.mono_right (Finset.subset_insert s v)
    have hsuv' : Disjoint (insert s u) v := Finset.disjoint_insert_left.mpr ⟨hs, huv'⟩
    rw [diffOp_insert, ih huv', ih hsuv', Finset.prod_insert hsu, Finset.prod_insert hs]
    ring

private lemma isCompletelyMonotone_prod {d : Dim} {a : Coord d → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    IsCompletelyMonotone (fun u : Subset d ↦ ∏ j ∈ u, a j) := by
  refine isCompletelyMonotone_of_diffOp_nonneg fun u v ↦ ?_
  by_cases huv : Disjoint u v
  · rw [diffOp_prod_of_disjoint a huv]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (ha j).1)
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (ha j).2)
  · rw [diffOp_eq_zero_of_not_disjoint _ huv]

/-- Geometric cardinality weights `u ↦ (1 / 2 : ℝ) ^ u.card` belong to $\mathcal{M}_d$ for
every `d`. -/
theorem isCompletelyMonotone_prod_half {d : Dim} :
    IsCompletelyMonotone (fun u : Subset d ↦ (1 / 2 : ℝ) ^ u.card) := by
  convert isCompletelyMonotone_prod (d := d) (a := fun _ ↦ 1 / 2)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) using 2
  simp

/-- On finite dimension `Dim.fin n`, `u ↦ (1 / 2 : ℝ) ^ u.card` belongs to $\mathcal{N}_d$. -/
theorem isNullCompletelyMonotone_prod_half_fin (n : ℕ+) :
    IsNullCompletelyMonotone (fun u : Subset (.fin n) ↦ (1 / 2 : ℝ) ^ u.card) :=
  (isNullCompletelyMonotone_fin_iff).mpr isCompletelyMonotone_prod_half

/-- On `Dim.inf`, `u ↦ (1 / 2 : ℝ) ^ u.card` does not tend to `0` along `directedFilter`. -/
theorem not_isNullCompletelyMonotone_prod_half_inf :
    ¬ IsNullCompletelyMonotone (fun u : Subset .inf ↦ (1 / 2 : ℝ) ^ u.card) := fun h ↦
  not_tendsto_directedFilter_of_singleton_ge (c := 1 / 2) (by norm_num) (fun _ ↦ by simp) h.tendsto

/-- Reciprocal product weights `u ↦ ∏ j ∈ u, (1 / (j.1 : ℝ))` belong to $\mathcal{N}_d$ for
every `d`. -/
theorem isNullCompletelyMonotone_prod_inv {d : Dim} :
    IsNullCompletelyMonotone (fun u : Subset d ↦ ∏ j ∈ u, (1 / (j.1 : ℝ))) := by
  have hcm : IsCompletelyMonotone (fun u : Subset d ↦ ∏ j ∈ u, (1 / (j.1 : ℝ))) := by
    refine isCompletelyMonotone_prod fun j ↦ ?_
    have hj : (1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (one_le : 1 ≤ j.1)
    exact ⟨by positivity, div_le_one_of_le₀ hj (by positivity)⟩
  refine ⟨hcm, ?_⟩
  cases d with
  | fin _ => trivial
  | inf =>
    dsimp only
    rw [tendsto_directedFilter_nhds_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N + 1, fun u hu ↦ ?_⟩
    have hne : u.Nonempty := maxIdx_pos_iff.mp (by omega)
    obtain ⟨s, hs_mem, hs_max⟩ := u.exists_mem_eq_sup' hne (fun j ↦ (j.1 : ℕ))
    have hs_eq : (s.1 : ℕ) = maxIdx u := by rw [maxIdx_def, ← Finset.sup'_eq_sup hne, hs_max]
    have hle_s : ∏ j ∈ u, (1 / (j.1 : ℝ)) ≤ 1 / (s.1 : ℝ) := by
      simpa using hcm.antitone (Finset.singleton_subset_iff.mpr hs_mem)
    rw [dist_zero_right, Real.norm_of_nonneg (hcm.nonneg u)]
    have hNs : (N + 1 : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hu.trans hs_eq.symm.le
    exact hle_s.trans_lt ((one_div_le_one_div_of_le (by positivity) hNs).trans_lt hN)

end Papers.arxiv_2604_27160
