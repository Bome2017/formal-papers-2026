module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Exact Algorithms for Minimum Steiner Point Trees

This module defines the foundational mathematical objects of
Eungyu Woo and Donghoon Shin, *Exact Algorithms for Minimum Steiner Point Trees with Bounded
Edge Length* (`arXiv:2608.00795`, Section 2 and Section 3.1–3.2):

- `LpMetricParam` and `lpNorm`: fixed `L_p` metrics on `ℝ²` for `p ∈ ℚ≥1 ∪ {∞}`, bridged
  directly to Mathlib's canonical `PiLp` norm.
- `ballFormula`: the existential polynomial formula `ℬ_p(y, t)` of constant size and degree
  encoding `0 ≤ t ∧ ‖y‖_p ≤ t` (`main.tex` lines 107–124).
- `TerminalInstance`, `boundingBox`, `boundingBoxDiam`, `clampToBox`: distinct terminal
  sets `P ⊂ ℝ²`, edge length bound `R > 0`, and nonexpansive axis-parallel bounding-box
  projection.
- `GeometricSteinerTree`, `optSteinerCount`, `bottleneckValue`: geometric straight-line
  trees spanning `P`, the STP-MSPBEL optimum `k*`, and the bottleneck optimum `β_j(P)`.
- `FullSteinerTopology` and `FullTopologyClass` (`deffulltopology`, `main.tex:98–101`):
  unrooted cubic trees with `n` labeled terminal leaves and `n - 2` unlabeled internal
  vertices, together with their terminal-preserving isomorphism classes `ℱ_n`.
- `ImplicitRepresentation`, `edgeSegCount`, `topoObj`, and `mu`: the bead formulation
  (`main.tex` equations `eqbeadnumber` and `eqbranchobjective`).
-/

public section

namespace Papers.arxiv_2608_00795

open scoped ENNReal

/-! ## Parent-Pointer Tree Helper -/

/-- Undirected graph induced by a parent map towards a designated `root`. -/
def parentGraph {V : Type*} (root : V) (parent : V → V) (h_ne : ∀ v, v ≠ root → parent v ≠ v) :
    SimpleGraph V where
  Adj u v := (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨hv, hpeq⟩ | ⟨hv, hpeq⟩ <;> exact h_ne v hv hpeq⟩

/-- Adjacency characterization for `parentGraph`. -/
theorem parentGraph_adj_iff {V : Type*} (root : V) (parent : V → V)
    (h_ne : ∀ v, v ≠ root → parent v ≠ v) (u v : V) :
    (parentGraph root parent h_ne).Adj u v ↔
      (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u) := Iff.rfl

/-- If `depth : V → ℕ` strictly decreases along `parent` away from `root` (and vanishes at
`root`), then `parentGraph root parent` is a tree on any finite vertex type `V`. -/
theorem isTree_parentGraph {V : Type*} [Finite V] (root : V) (parent : V → V)
    (depth : V → ℕ) (h_pos : ∀ v, v ≠ root → 0 < depth v)
    (h_step : ∀ v, v ≠ root → depth (parent v) + 1 = depth v)
    (h_ne : ∀ v, v ≠ root → parent v ≠ v) :
    (parentGraph root parent h_ne).IsTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  set G := parentGraph root parent h_ne
  have hreach_root : ∀ d : ℕ, ∀ v : V, depth v = d → G.Reachable v root := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hveq : v = root := by
        by_contra hne
        have := h_pos v hne
        omega
      subst hveq
      exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro v hv
      by_cases hveq : v = root
      · subst hveq; exact SimpleGraph.Reachable.refl _
      · have hdp : depth (parent v) = d := by have := h_step v hveq; omega
        have hadj : G.Adj v (parent v) := Or.inl ⟨hveq, rfl⟩
        exact hadj.reachable.trans (ih (parent v) hdp)
  have : Nonempty V := ⟨root⟩
  have hconn : G.Connected :=
    ⟨fun u v ↦ (hreach_root (depth u) u rfl).trans (hreach_root (depth v) v rfl).symm⟩
  let f : {v : V // v ≠ root} → Sym2 V := fun v ↦ s(v.1, parent v.1)
  have hsub : G.edgeSet ⊆ Set.range f := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rcases he with ⟨hu, hp⟩ | ⟨hv, hp⟩
      · exact ⟨⟨u, hu⟩, by simp [f, hp]⟩
      · exact ⟨⟨v, hv⟩, by simp [f, hp, Sym2.eq_swap]⟩
  have hedge_le : G.edgeSet.ncard ≤ Fintype.card V - 1 := by
    have hcard_range : (Set.range f).ncard ≤ Fintype.card {v : V // v ≠ root} := by
      have h1 : (Set.range f).ncard = (f '' Set.univ).ncard := by rw [Set.image_univ]
      rw [h1]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
    have hcard_sub : Fintype.card {v : V // v ≠ root} = Fintype.card V - 1 := by
      have h := Fintype.card_subtype_compl (fun v : V ↦ v = root)
      have h1 : Fintype.card {v : V // v = root} = 1 := Fintype.card_unique
      change Fintype.card {v : V // ¬v = root} = Fintype.card V - 1
      rw [h, h1]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcard_range.trans_eq hcard_sub)
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  have hTcard := hTtree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hTcard
  have hTeq : T.edgeSet = G.edgeSet := by
    refine Set.eq_of_subset_of_ncard_le (SimpleGraph.edgeSet_mono hTle) ?_ (Set.toFinite _)
    omega
  have hGeqT : G = T := SimpleGraph.edgeSet_inj.mp hTeq.symm
  rwa [hGeqT]

/-! ## Fixed `L_p` Metrics (`p ∈ ℚ≥1 ∪ {∞}`) -/

/-- A fixed `L_p` metric exponent `p ∈ ℚ≥1 ∪ {∞}` (`main.tex` Section 2.1). -/
inductive LpMetricParam where
  /-- Finite rational exponent `q ∈ ℚ` with `1 ≤ q`. -/
  | rat (q : ℚ) (hq : 1 ≤ q)
  /-- The `L_∞` (Chebyshev) norm. -/
  | infty
  deriving DecidableEq

namespace LpMetricParam

/-- Conversion of `LpMetricParam` to Mathlib's `ℝ≥0∞` exponent for `PiLp`. -/
noncomputable def toENNReal : LpMetricParam → ℝ≥0∞
  | rat q _ => ENNReal.ofReal (q : ℝ)
  | infty => ⊤

/-- Every `LpMetricParam` satisfies `1 ≤ p.toENNReal`. -/
theorem one_le_toENNReal (p : LpMetricParam) : (1 : ℝ≥0∞) ≤ p.toENNReal := by
  cases p with
  | rat q hq =>
    simp only [toENNReal]
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hqR
  | infty =>
    simp [toENNReal]

instance instFactOneLeToENNReal (p : LpMetricParam) : Fact (1 ≤ p.toENNReal) :=
  ⟨p.one_le_toENNReal⟩

/-- Constant polynomial degree bound for the existential formula `ℬ_p(y, t)`. -/
def polyDegree : LpMetricParam → ℕ
  | rat q _ => max (2 * q.den) q.num.toNat
  | infty => 1

/-- Number of local auxiliary variables used by one occurrence of `ℬ_p(y, t)`. -/
def localVarCount : LpMetricParam → ℕ
  | rat q _ => if q = 1 then 0 else 3
  | infty => 0

end LpMetricParam

/-- The fixed `L_p` norm on `ℝ²`, defined via Mathlib's canonical `PiLp` carrier. -/
noncomputable def lpNorm (p : LpMetricParam) (y : Fin 2 → ℝ) : ℝ :=
  ‖(WithLp.toLp p.toENNReal y : PiLp p.toENNReal (fun _ : Fin 2 ↦ ℝ))‖

/-- Nonnegativity of the `L_p` norm. -/
theorem lpNorm_nonneg (p : LpMetricParam) (y : Fin 2 → ℝ) : 0 ≤ lpNorm p y :=
  norm_nonneg _

/-- The `L_p` norm of zero is zero. -/
@[simp]
theorem lpNorm_zero (p : LpMetricParam) : lpNorm p 0 = 0 := by
  simp [lpNorm]

/-- The `L_p` norm vanishes if and only if the vector is zero. -/
theorem lpNorm_eq_zero_iff (p : LpMetricParam) (y : Fin 2 → ℝ) :
    lpNorm p y = 0 ↔ y = 0 := by
  simp [lpNorm]

/-- Negation invariance of the `L_p` norm. -/
@[simp]
theorem lpNorm_neg (p : LpMetricParam) (y : Fin 2 → ℝ) :
    lpNorm p (-y) = lpNorm p y := by
  change ‖-(WithLp.toLp p.toENNReal y : PiLp p.toENNReal (fun _ : Fin 2 ↦ ℝ))‖ = lpNorm p y
  exact norm_neg _

/-- Symmetry of the `L_p` distance `‖x - y‖_p = ‖y - x‖_p`. -/
theorem lpNorm_sub_comm (p : LpMetricParam) (x y : Fin 2 → ℝ) :
    lpNorm p (x - y) = lpNorm p (y - x) := by
  rw [← lpNorm_neg, neg_sub]

/-- Positive homogeneity of the `L_p` norm. -/
theorem lpNorm_smul (p : LpMetricParam) (c : ℝ) (y : Fin 2 → ℝ) :
    lpNorm p (c • y) = |c| * lpNorm p y := by
  change ‖c • (WithLp.toLp p.toENNReal y : PiLp p.toENNReal (fun _ : Fin 2 ↦ ℝ))‖ =
    |c| * lpNorm p y
  rw [norm_smul, Real.norm_eq_abs]
  rfl

/-- Triangle inequality for the `L_p` norm. -/
theorem lpNorm_add_le (p : LpMetricParam) (x y : Fin 2 → ℝ) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  change ‖(WithLp.toLp p.toENNReal x : PiLp p.toENNReal (fun _ : Fin 2 ↦ ℝ)) +
      WithLp.toLp p.toENNReal y‖ ≤ lpNorm p x + lpNorm p y
  exact norm_add_le _ _

/-- Distance triangle inequality for the `L_p` norm. -/
theorem lpNorm_sub_le (p : LpMetricParam) (x y z : Fin 2 → ℝ) :
    lpNorm p (x - z) ≤ lpNorm p (x - y) + lpNorm p (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact lpNorm_add_le p _ _

/-- Closed formula for the finite `L_q` norm (`1 ≤ q`) on `ℝ²`. -/
theorem lpNorm_rat_eq {q : ℚ} (hq : 1 ≤ q) (y : Fin 2 → ℝ) :
    lpNorm (.rat q hq) y = (|y 0| ^ (q : ℝ) + |y 1| ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hq)
  have htoReal : (LpMetricParam.rat q hq).toENNReal.toReal = (q : ℝ) := by
    simp [LpMetricParam.toENNReal, ENNReal.toReal_ofReal hqR.le]
  have hpos : 0 < (LpMetricParam.rat q hq).toENNReal.toReal := by
    rw [htoReal]; exact hqR
  unfold lpNorm
  rw [PiLp.norm_eq_sum hpos, htoReal, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Closed formula for the `L_1` norm on `ℝ²`. -/
theorem lpNorm_one_eq (y : Fin 2 → ℝ) :
    lpNorm (.rat 1 le_rfl) y = |y 0| + |y 1| := by
  rw [lpNorm_rat_eq le_rfl]
  simp

/-- Closed formula for the `L_∞` norm on `ℝ²`. -/
theorem lpNorm_infty_eq (y : Fin 2 → ℝ) :
    lpNorm .infty y = max |y 0| |y 1| := by
  unfold lpNorm
  change ‖(WithLp.toLp ⊤ y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))‖ = max |y 0| |y 1|
  rw [PiLp.norm_eq_ciSup]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦ ‖y i‖) := Set.Finite.bddAbove (Set.finite_range _)
  have hsup : (⨆ i : Fin 2, ‖y i‖) = max ‖y 0‖ ‖y 1‖ := by
    apply le_antisymm
    · refine ciSup_le fun i ↦ ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (le_ciSup hbdd (0 : Fin 2)) (le_ciSup hbdd (1 : Fin 2))
  rw [hsup]
  simp [Real.norm_eq_abs]

/-- Coordinatewise monotonicity of every `L_p` norm on `ℝ²`. -/
theorem lpNorm_le_of_abs_le (p : LpMetricParam) {x y : Fin 2 → ℝ}
    (h : ∀ i : Fin 2, |x i| ≤ |y i|) : lpNorm p x ≤ lpNorm p y := by
  cases p with
  | infty =>
    rw [lpNorm_infty_eq, lpNorm_infty_eq]
    exact max_le_max (h 0) (h 1)
  | rat q hq =>
    rw [lpNorm_rat_eq hq, lpNorm_rat_eq hq]
    have hqR : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one (by exact_mod_cast hq)
    have hinv : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    refine Real.rpow_le_rpow (by positivity) ?_ hinv
    exact add_le_add (Real.rpow_le_rpow (abs_nonneg _) (h 0) hqR)
      (Real.rpow_le_rpow (abs_nonneg _) (h 1) hqR)

/-- Each coordinate's absolute value is bounded by `lpNorm p y`. -/
theorem abs_apply_le_lpNorm (p : LpMetricParam) (y : Fin 2 → ℝ) (i : Fin 2) :
    |y i| ≤ lpNorm p y := by
  have h := PiLp.norm_apply_le (WithLp.toLp p.toENNReal y : PiLp p.toENNReal (fun _ : Fin 2 ↦ ℝ)) i
  simpa [lpNorm, Real.norm_eq_abs] using h

/-- Continuity of `lpNorm p` on `Fin 2 → ℝ`. -/
@[fun_prop]
theorem continuous_lpNorm (p : LpMetricParam) : Continuous (lpNorm p) := by
  cases p with
  | infty =>
    have h : lpNorm .infty = fun y : Fin 2 → ℝ ↦ max |y 0| |y 1| := funext lpNorm_infty_eq
    rw [h]
    fun_prop
  | rat q hq =>
    have h : lpNorm (.rat q hq) =
        fun y : Fin 2 → ℝ ↦ (|y 0| ^ (q : ℝ) + |y 1| ^ (q : ℝ)) ^ (1 / (q : ℝ)) :=
      funext (lpNorm_rat_eq hq)
    rw [h]
    have hqR : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hq)
    have h0 : Continuous fun y : Fin 2 → ℝ ↦ |y 0| ^ (q : ℝ) :=
      (continuous_abs.comp (continuous_apply 0)).rpow_const fun _ ↦ Or.inr hqR.le
    have h1 : Continuous fun y : Fin 2 → ℝ ↦ |y 1| ^ (q : ℝ) :=
      (continuous_abs.comp (continuous_apply 1)).rpow_const fun _ ↦ Or.inr hqR.le
    exact (h0.add h1).rpow_const fun _ ↦ Or.inr (by positivity)

/-- Comparison between `L_p` norm and `L_∞` norm on `ℝ²`: `‖y‖_p ≤ 2 ‖y‖_∞`. -/
theorem lpNorm_le_two_mul_max (p : LpMetricParam) (y : Fin 2 → ℝ) :
    lpNorm p y ≤ 2 * max |y 0| |y 1| := by
  set m : ℝ := max |y 0| |y 1|
  have hm : 0 ≤ m := le_trans (abs_nonneg (y 0)) (le_max_left _ _)
  have hdom : ∀ i : Fin 2, |y i| ≤ |(fun _ : Fin 2 ↦ m) i| := by
    intro i
    rw [abs_of_nonneg hm]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc lpNorm p y
      ≤ lpNorm p (fun _ ↦ m) := lpNorm_le_of_abs_le p hdom
    _ ≤ 2 * m := by
      cases p with
      | infty =>
        rw [lpNorm_infty_eq, abs_of_nonneg hm, max_self]
        linarith
      | rat q hq =>
        rw [lpNorm_rat_eq hq, abs_of_nonneg hm]
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hqR
        have hsum : m ^ (q : ℝ) + m ^ (q : ℝ) = 2 * m ^ (q : ℝ) := by ring
        rw [hsum, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm _),
          ← Real.rpow_mul hm, mul_one_div_cancel hqpos.ne', Real.rpow_one]
        have h2 : (2 : ℝ) ^ (1 / (q : ℝ)) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / (q : ℝ))
              ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hqR hqpos.le)
            _ = 2 := Real.rpow_one 2
        exact mul_le_mul_of_nonneg_right h2 hm

/-! ## Existential Polynomial Formula `ℬ_p(y, t)` (`main.tex` lines 107–124) -/

/-- The existential polynomial formula `ℬ_p(y, t)` of `main.tex` lines 107–124:
- For `p = 1`: `0 ≤ t` and `σ₁ y₁ + σ₂ y₂ ≤ t` for all `(σ₁, σ₂) ∈ {±1}²`.
- For `p = ∞`: `0 ≤ t` and `-t ≤ y_i ≤ t` for `i = 0, 1`.
- For `p = a / b > 1` (with `a = q.num.toNat`, `b = q.den` coprime positive integers):
  `0 ≤ t` and `∃ r₀, r₁, s ≥ 0` with `s^b = t`, `r_i^(2b) = y_i^2`, and `r₀^a + r₁^a ≤ s^a`. -/
def ballFormula (p : LpMetricParam) (y : Fin 2 → ℝ) (t : ℝ) : Prop :=
  match p with
  | .infty => 0 ≤ t ∧ ∀ i : Fin 2, -t ≤ y i ∧ y i ≤ t
  | .rat q _ =>
    if q = 1 then
      0 ≤ t ∧ ∀ s0 s1 : Bool,
        (if s0 then y 0 else -y 0) + (if s1 then y 1 else -y 1) ≤ t
    else
      let a : ℕ := q.num.toNat
      let b : ℕ := q.den
      0 ≤ t ∧ ∃ r0 r1 s : ℝ,
        0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ s ∧
        s ^ b = t ∧
        r0 ^ (2 * b) = y 0 ^ 2 ∧
        r1 ^ (2 * b) = y 1 ^ 2 ∧
        r0 ^ a + r1 ^ a ≤ s ^ a

/-- Exact equivalence between the existential polynomial formula `ℬ_p(y, t)` and the `L_p` ball
constraint `0 ≤ t ∧ ‖y‖_p ≤ t` (`main.tex` lines 107–124). -/
theorem ballFormula_iff_lpNorm_le (p : LpMetricParam) (y : Fin 2 → ℝ) (t : ℝ) :
    ballFormula p y t ↔ 0 ≤ t ∧ lpNorm p y ≤ t := by
  cases p with
  | infty =>
    simp only [ballFormula, lpNorm_infty_eq, max_le_iff, abs_le]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, h 0, h 1⟩
    · rintro ⟨ht, h0, h1⟩
      refine ⟨ht, fun i ↦ ?_⟩
      fin_cases i
      · exact h0
      · exact h1
  | rat q hq =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [ballFormula, ↓reduceIte, lpNorm_one_eq]
      constructor
      · rintro ⟨ht, h⟩
        refine ⟨ht, ?_⟩
        rcases le_total 0 (y 0) with h0 | h0 <;> rcases le_total 0 (y 1) with h1 | h1
        · simpa [abs_of_nonneg h0, abs_of_nonneg h1] using h true true
        · simpa [abs_of_nonneg h0, abs_of_nonpos h1] using h true false
        · simpa [abs_of_nonpos h0, abs_of_nonneg h1] using h false true
        · simpa [abs_of_nonpos h0, abs_of_nonpos h1] using h false false
      · rintro ⟨ht, h⟩
        refine ⟨ht, fun s0 s1 ↦ ?_⟩
        have h0 : (if s0 then y 0 else -y 0) ≤ |y 0| := by
          cases s0 <;> simp [le_abs_self, neg_le_abs]
        have h1 : (if s1 then y 1 else -y 1) ≤ |y 1| := by
          cases s1 <;> simp [le_abs_self, neg_le_abs]
        linarith
    · simp only [ballFormula, hq1, ↓reduceIte]
      set a : ℕ := q.num.toNat
      set b : ℕ := q.den
      have hb_pos : 0 < b := q.den_pos
      have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
      have hqR_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hq)
      have hnum_nonneg : 0 ≤ q.num := by
        have hq0 : (0 : ℚ) ≤ q := le_trans zero_le_one hq
        exact Rat.num_nonneg.mpr hq0
      have ha_cast : (a : ℝ) = (q.num : ℝ) := by
        have h : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
        exact_mod_cast h
      have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
        rw [ha_cast, Rat.cast_def]
      have hnorm_iff : ∀ t : ℝ, 0 ≤ t →
          (lpNorm (.rat q hq) y ≤ t ↔ |y 0| ^ (q : ℝ) + |y 1| ^ (q : ℝ) ≤ t ^ (q : ℝ)) := by
        intro t ht
        rw [lpNorm_rat_eq hq]
        constructor
        · intro hle
          have hpow := Real.rpow_le_rpow (by positivity) hle hqR_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hqR_pos.ne',
            Real.rpow_one] at hpow
        · intro hle
          have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
          rwa [← Real.rpow_mul ht, mul_one_div_cancel hqR_pos.ne', Real.rpow_one] at hpow
      constructor
      · rintro ⟨ht, r0, r1, s, hr0, hr1, hs, hsb, hr0b, hr1b, hineq⟩
        refine ⟨ht, (hnorm_iff t ht).mpr ?_⟩
        have hr0_pow : r0 ^ b = |y 0| := by
          have hsq : (r0 ^ b) ^ 2 = |y 0| ^ 2 := by
            rw [← pow_mul, mul_comm b 2, hr0b, sq_abs]
          nlinarith [pow_nonneg hr0 b, abs_nonneg (y 0)]
        have hr1_pow : r1 ^ b = |y 1| := by
          have hsq : (r1 ^ b) ^ 2 = |y 1| ^ 2 := by
            rw [← pow_mul, mul_comm b 2, hr1b, sq_abs]
          nlinarith [pow_nonneg hr1 b, abs_nonneg (y 1)]
        have hconv : ∀ (u x : ℝ), 0 ≤ u → u ^ b = x → x ^ (q : ℝ) = u ^ a := by
          intro u x hu hux
          rw [← hux, hq_eq, ← Real.rpow_natCast u b, ← Real.rpow_mul hu,
            mul_div_cancel₀ _ hbR.ne', Real.rpow_natCast]
        rw [hconv r0 |y 0| hr0 hr0_pow, hconv r1 |y 1| hr1 hr1_pow, hconv s t hs hsb]
        exact hineq
      · rintro ⟨ht, hle⟩
        have hpow := (hnorm_iff t ht).mp hle
        refine ⟨ht, |y 0| ^ (1 / (b : ℝ)), |y 1| ^ (1 / (b : ℝ)), t ^ (1 / (b : ℝ)),
          by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
        · rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel hbR.ne', Real.rpow_one]
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
            show (1 / (b : ℝ)) * (2 * (b : ℝ)) = 2 by field_simp,
            Real.rpow_two, sq_abs]
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
            show (1 / (b : ℝ)) * (2 * (b : ℝ)) = 2 by field_simp,
            Real.rpow_two, sq_abs]
        · have hconv : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / (b : ℝ))) ^ a = x ^ (q : ℝ) := by
            intro x hx
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div, ← hq_eq]
          rw [hconv |y 0| (abs_nonneg _), hconv |y 1| (abs_nonneg _), hconv t ht]
          exact hpow

/-! ## Terminal Instances and Bounding Box -/

/-- An instance of STP-MSPBEL / Bottleneck Steiner Tree: a fixed `L_p` metric, `n` distinct
terminals `pos : Fin n → ℝ²`, and a positive edge length bound `R > 0` (`main.tex` §2.1). -/
@[ext]
structure TerminalInstance (n : ℕ) where
  /-- Fixed `L_p` metric (`p ∈ ℚ≥1 ∪ {∞}`). -/
  metric : LpMetricParam
  /-- Coordinates of the `n` labeled terminals in `ℝ²`. -/
  pos : Fin n → (Fin 2 → ℝ)
  /-- Terminals are pairwise distinct. -/
  pos_injective : Function.Injective pos
  /-- Edge length bound `R > 0`. -/
  R : ℝ
  /-- Positivity of the edge length bound `R`. -/
  R_pos : 0 < R

namespace TerminalInstance

variable {n : ℕ} (P : TerminalInstance n)

/-- Lower coordinate bound of the axis-parallel bounding box `B(P)` along axis `j`. -/
noncomputable def boxMin (j : Fin 2) : ℝ :=
  if h : 0 < n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i : Fin n ↦ P.pos i j)
  else 0

/-- Upper coordinate bound of the axis-parallel bounding box `B(P)` along axis `j`. -/
noncomputable def boxMax (j : Fin 2) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i : Fin n ↦ P.pos i j)
  else 0

/-- The axis-parallel bounding box `B(P) ⊂ ℝ²` of the terminals (`main.tex` line 107). -/
def boundingBox : Set (Fin 2 → ℝ) :=
  {x | ∀ j : Fin 2, P.boxMin j ≤ x j ∧ x j ≤ P.boxMax j}

/-- Membership characterization for the axis-parallel bounding box `B(P)`. -/
theorem mem_boundingBox_iff {x : Fin 2 → ℝ} :
    x ∈ P.boundingBox ↔ ∀ j : Fin 2, P.boxMin j ≤ x j ∧ x j ≤ P.boxMax j := by
  rfl

/-- Every terminal belongs to the bounding box `B(P)`. -/
theorem pos_mem_boundingBox (i : Fin n) : P.pos i ∈ P.boundingBox := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  intro j
  simp only [boxMin, boxMax, hn, ↓reduceDIte]
  exact ⟨Finset.inf'_le (fun i : Fin n ↦ P.pos i j) (Finset.mem_univ i),
    Finset.le_sup' (fun i : Fin n ↦ P.pos i j) (Finset.mem_univ i)⟩

/-- `boxMin j ≤ boxMax j` for every axis `j`. -/
theorem boxMin_le_boxMax (j : Fin 2) : P.boxMin j ≤ P.boxMax j := by
  by_cases hn : 0 < n
  · exact le_trans (P.pos_mem_boundingBox ⟨0, hn⟩ j).1 (P.pos_mem_boundingBox ⟨0, hn⟩ j).2
  · simp [boxMin, boxMax, hn]

/-- The bounding box `B(P)` is compact. -/
theorem isCompact_boundingBox : IsCompact P.boundingBox := by
  have heq : P.boundingBox =
      Set.pi Set.univ (fun j : Fin 2 ↦ Set.Icc (P.boxMin j) (P.boxMax j)) := by
    ext x
    simp only [boundingBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The bounding box `B(P)` is convex. -/
theorem convex_boundingBox : Convex ℝ P.boundingBox := by
  have heq : P.boundingBox =
      Set.pi Set.univ (fun j : Fin 2 ↦ Set.Icc (P.boxMin j) (P.boxMax j)) := by
    ext x
    simp only [boundingBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- The bounding box `B(P)` is nonempty. -/
theorem boundingBox_nonempty : P.boundingBox.Nonempty :=
  ⟨fun j ↦ P.boxMin j, fun j ↦ ⟨le_rfl, P.boxMin_le_boxMax j⟩⟩

/-- Coordinatewise clamping projection onto the axis-parallel bounding box `B(P)`. -/
noncomputable def clampToBox (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j ↦ max (P.boxMin j) (min (P.boxMax j) (x j))

/-- Clamping maps every point into `B(P)`. -/
theorem clampToBox_mem_boundingBox (x : Fin 2 → ℝ) : P.clampToBox x ∈ P.boundingBox := by
  intro j
  simp only [clampToBox]
  exact ⟨le_max_left _ _, max_le (P.boxMin_le_boxMax j) (min_le_left _ _)⟩

/-- Clamping fixes every point already in `B(P)`. -/
theorem clampToBox_eq_self {x : Fin 2 → ℝ} (hx : x ∈ P.boundingBox) : P.clampToBox x = x := by
  funext j
  simp only [clampToBox, min_eq_right (hx j).2, max_eq_right (hx j).1]

/-- Clamping fixes every terminal. -/
theorem clampToBox_pos (i : Fin n) : P.clampToBox (P.pos i) = P.pos i :=
  P.clampToBox_eq_self (P.pos_mem_boundingBox i)

private theorem abs_max_sub_max_le (a u v : ℝ) : |max a u - max a v| ≤ |u - v| := by
  rw [abs_le]
  constructor
  · have h1 : -|u - v| ≤ u - v := neg_abs_le (u - v)
    have h2 : max a u ≤ max a v + |u - v| := by
      refine max_le (le_trans (le_max_left a v) (by linarith [abs_nonneg (u - v)])) ?_
      have hv : v ≤ max a v := le_max_right a v
      have hu : u - v ≤ |u - v| := le_abs_self (u - v)
      linarith
    have h3 : max a v ≤ max a u + |u - v| := by
      refine max_le (le_trans (le_max_left a u) (by linarith [abs_nonneg (u - v)])) ?_
      have hu : u ≤ max a u := le_max_right a u
      linarith
    linarith
  · have h1 : u - v ≤ |u - v| := le_abs_self (u - v)
    have h2 : max a u ≤ max a v + |u - v| := by
      refine max_le (le_trans (le_max_left a v) (by linarith [abs_nonneg (u - v)])) ?_
      have hv : v ≤ max a v := le_max_right a v
      linarith
    linarith

private theorem abs_min_sub_min_le (b u v : ℝ) : |min b u - min b v| ≤ |u - v| := by
  have h := abs_max_sub_max_le (-b) (-u) (-v)
  have hmin : ∀ x y : ℝ, max (-x) (-y) = -min x y := fun x y ↦ by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left (neg_le_neg hxy)]
    · rw [min_eq_right hyx, max_eq_right (neg_le_neg hyx)]
  have hl : max (-b) (-u) - max (-b) (-v) = -(min b u - min b v) := by
    rw [hmin, hmin]; ring
  rw [hl, abs_neg] at h
  have hr : -u - -v = -(u - v) := by ring
  rwa [hr, abs_neg] at h

/-- Clamping onto `B(P)` is 1-Lipschitz (nonexpansive) in every `L_p` norm (`main.tex` L298). -/
theorem lpNorm_clampToBox_sub_le (x y : Fin 2 → ℝ) :
    lpNorm P.metric (P.clampToBox x - P.clampToBox y) ≤ lpNorm P.metric (x - y) := by
  refine lpNorm_le_of_abs_le P.metric fun j ↦ ?_
  simp only [Pi.sub_apply, clampToBox]
  exact (abs_max_sub_max_le _ _ _).trans (abs_min_sub_min_le _ _ _)

/-- The `L_p`-diameter `Δ_B` of the axis-parallel bounding box `B(P)` (`main.tex` line 107). -/
noncomputable def boundingBoxDiam : ℝ :=
  lpNorm P.metric (fun j ↦ P.boxMax j - P.boxMin j)

/-- Nonnegativity of `Δ_B`. -/
theorem boundingBoxDiam_nonneg : 0 ≤ P.boundingBoxDiam :=
  lpNorm_nonneg _ _

/-- Every pair of points in `B(P)` has `L_p` distance at most `Δ_B`. -/
theorem lpNorm_sub_le_boundingBoxDiam {x y : Fin 2 → ℝ}
    (hx : x ∈ P.boundingBox) (hy : y ∈ P.boundingBox) :
    lpNorm P.metric (x - y) ≤ P.boundingBoxDiam := by
  refine lpNorm_le_of_abs_le P.metric fun j ↦ ?_
  have hx' := hx j
  have hy' := hy j
  have hdiff : 0 ≤ P.boxMax j - P.boxMin j := sub_nonneg.mpr (P.boxMin_le_boxMax j)
  rw [Pi.sub_apply, abs_of_nonneg hdiff, abs_le]
  constructor <;> linarith

end TerminalInstance

/-! ## Geometric Steiner Trees and STP-MSPBEL / Bottleneck Optima -/

/-- A straight-line geometric tree spanning the `n` terminals of `P` with `k` Steiner points
(`main.tex` §2.1). The first `n` vertices (`Fin.castAdd k i`) are the labeled terminals and
the remaining `k` vertices (`Fin.natAdd n j`) are the Steiner points. -/
@[ext]
structure GeometricSteinerTree {n : ℕ} (P : TerminalInstance n) (k : ℕ) where
  /-- Underlying abstract tree on `n + k` vertices. -/
  graph : SimpleGraph (Fin (n + k))
  /-- The graph is a tree. -/
  isTree : graph.IsTree
  /-- Coordinates of all `n + k` vertices in `ℝ²`. -/
  coord : Fin (n + k) → (Fin 2 → ℝ)
  /-- Each terminal vertex `i` sits at `P.pos i`. -/
  coord_terminal : ∀ i : Fin n, coord (Fin.castAdd k i) = P.pos i

namespace GeometricSteinerTree

variable {n k : ℕ} {P : TerminalInstance n}

/-- A geometric tree is feasible for STP-MSPBEL if every edge has `L_p` length at most `R`. -/
def IsFeasible (T : GeometricSteinerTree P k) : Prop :=
  ∀ u v : Fin (n + k), T.graph.Adj u v → lpNorm P.metric (T.coord u - T.coord v) ≤ P.R

/-- Characterization of STP-MSPBEL feasibility in terms of edge lengths. -/
theorem isFeasible_iff (T : GeometricSteinerTree P k) :
    T.IsFeasible ↔
      ∀ u v : Fin (n + k), T.graph.Adj u v → lpNorm P.metric (T.coord u - T.coord v) ≤ P.R :=
  Iff.rfl

/-- Distinctness of all vertex coordinates in the geometric tree. -/
def HasDistinctCoords (T : GeometricSteinerTree P k) : Prop :=
  Function.Injective T.coord

/-- Characterization of `HasDistinctCoords` as injectivity of `T.coord`. -/
theorem hasDistinctCoords_iff (T : GeometricSteinerTree P k) :
    T.HasDistinctCoords ↔ Function.Injective T.coord :=
  Iff.rfl

/-- Bottleneck edge length `max_{e ∈ E(T)} ‖e‖_p` of a geometric tree (equal to `0` when the
tree has no edges, i.e., `n + k ≤ 1`). -/
noncomputable def bottleneck (T : GeometricSteinerTree P k) : ℝ :=
  sSup (insert (0 : ℝ)
    {d : ℝ | ∃ u v : Fin (n + k), T.graph.Adj u v ∧ d = lpNorm P.metric (T.coord u - T.coord v)})

private theorem bddAbove_edgeLengths (T : GeometricSteinerTree P k) :
    BddAbove (insert (0 : ℝ) {d : ℝ | ∃ u v : Fin (n + k),
      T.graph.Adj u v ∧ d = lpNorm P.metric (T.coord u - T.coord v)}) := by
  have hfin : ({d : ℝ | ∃ u v : Fin (n + k),
      T.graph.Adj u v ∧ d = lpNorm P.metric (T.coord u - T.coord v)}).Finite := by
    refine Set.Finite.subset
      ((Set.finite_univ (α := Fin (n + k) × Fin (n + k))).image
        fun p ↦ lpNorm P.metric (T.coord p.1 - T.coord p.2)) ?_
    rintro d ⟨u, v, _, rfl⟩
    exact ⟨(u, v), Set.mem_univ _, rfl⟩
  exact (hfin.insert 0).bddAbove

/-- Nonnegativity of the bottleneck length. -/
theorem bottleneck_nonneg (T : GeometricSteinerTree P k) : 0 ≤ T.bottleneck :=
  le_csSup T.bddAbove_edgeLengths (Set.mem_insert 0 _)

/-- Every edge of `T` has length at most `T.bottleneck`. -/
theorem lpNorm_le_bottleneck (T : GeometricSteinerTree P k) {u v : Fin (n + k)}
    (h : T.graph.Adj u v) : lpNorm P.metric (T.coord u - T.coord v) ≤ T.bottleneck :=
  le_csSup T.bddAbove_edgeLengths (Set.mem_insert_of_mem 0 ⟨u, v, h, rfl⟩)

/-- Upper-bound characterization of the bottleneck length. -/
theorem bottleneck_le_iff (T : GeometricSteinerTree P k) {b : ℝ} (hb : 0 ≤ b) :
    T.bottleneck ≤ b ↔
      ∀ u v : Fin (n + k), T.graph.Adj u v → lpNorm P.metric (T.coord u - T.coord v) ≤ b := by
  constructor
  · intro h u v hadj
    exact (T.lpNorm_le_bottleneck hadj).trans h
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro d (rfl | ⟨u, v, hadj, rfl⟩)
    · exact hb
    · exact h u v hadj

/-- A geometric tree is STP-MSPBEL feasible if and only if its bottleneck is at most `P.R`. -/
theorem isFeasible_iff_bottleneck_le (T : GeometricSteinerTree P k) :
    T.IsFeasible ↔ T.bottleneck ≤ P.R :=
  (T.bottleneck_le_iff P.R_pos.le).symm

/-- Clamping all Steiner vertices of `T` into `B(P)` yields a geometric tree whose edge
lengths do not increase. -/
noncomputable def clampSteiner (T : GeometricSteinerTree P k) : GeometricSteinerTree P k where
  graph := T.graph
  isTree := T.isTree
  coord := fun v ↦ P.clampToBox (T.coord v)
  coord_terminal := fun i ↦ by rw [T.coord_terminal i, P.clampToBox_pos i]

/-- Clamping Steiner coordinates preserves the underlying graph. -/
@[simp]
theorem clampSteiner_graph (T : GeometricSteinerTree P k) : T.clampSteiner.graph = T.graph := by
  rfl

/-- Clamping Steiner coordinates applies `P.clampToBox` to every vertex coordinate. -/
@[simp]
theorem clampSteiner_coord (T : GeometricSteinerTree P k) (v : Fin (n + k)) :
    T.clampSteiner.coord v = P.clampToBox (T.coord v) := by
  rfl

/-- Clamping Steiner coordinates into `B(P)` does not increase the bottleneck length. -/
theorem bottleneck_clampSteiner_le (T : GeometricSteinerTree P k) :
    T.clampSteiner.bottleneck ≤ T.bottleneck := by
  rw [T.clampSteiner.bottleneck_le_iff T.bottleneck_nonneg]
  intro u v hadj
  exact (P.lpNorm_clampToBox_sub_le (T.coord u) (T.coord v)).trans (T.lpNorm_le_bottleneck hadj)

/-- Clamping Steiner coordinates into `B(P)` preserves feasibility. -/
theorem isFeasible_clampSteiner {T : GeometricSteinerTree P k} (hT : T.IsFeasible) :
    T.clampSteiner.IsFeasible := by
  rw [isFeasible_iff_bottleneck_le] at hT ⊢
  exact T.bottleneck_clampSteiner_le.trans hT

end GeometricSteinerTree

/-- Existence of a feasible geometric Steiner tree for any `n ≥ 1` terminals (obtained by
beading a star centered at terminal `0`). -/
theorem exists_feasible_geometricSteinerTree {n : ℕ} (P : TerminalInstance n) (hn : 1 ≤ n) :
    ∃ k : ℕ, ∃ T : GeometricSteinerTree P k, T.IsFeasible := by
  let M : ℕ := ⌈P.boundingBoxDiam / P.R⌉₊ + 1
  have hM_ge : P.boundingBoxDiam / P.R ≤ (M : ℝ) := by
    have h1 : P.boundingBoxDiam / P.R ≤ (⌈P.boundingBoxDiam / P.R⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈P.boundingBoxDiam / P.R⌉₊ : ℝ) ≤ (M : ℝ) := by
      simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    exact h1.trans h2
  let segs : ℕ := M - 1
  let k : ℕ := (n - 1) * segs
  have hk_def : k = (n - 1) * segs := rfl
  let root : Fin (n + k) := ⟨0, by omega⟩
  let idxOf (i : ℕ) (hi : 1 ≤ i) (hin : i < n) (t : ℕ) (ht : t < segs) : Fin (n + k) :=
    ⟨n + (i - 1) * segs + t, by
      have : (i - 1) * segs + t < (n - 1) * segs := by
        have h1 : i - 1 + 1 ≤ n - 1 := by omega
        calc (i - 1) * segs + t
            < (i - 1) * segs + segs := Nat.add_lt_add_left ht _
          _ = (i - 1 + 1) * segs := by ring
          _ ≤ (n - 1) * segs := Nat.mul_le_mul_right segs h1
      omega⟩
  let parent : Fin (n + k) → Fin (n + k) := fun v ↦
    if hv0 : v.val = 0 then root
    else if hvn : v.val < n then
      if hs : segs = 0 then root
      else idxOf v.val (by omega) hvn (segs - 1) (by omega)
    else
      let off := v.val - n
      let q := off / segs
      let r := off % segs
      if hr : r = 0 then root
      else ⟨n + q * segs + (r - 1), by
        have hs_pos : 0 < segs := by
          by_contra h0
          have h0' : segs = 0 := Nat.eq_zero_of_not_pos h0
          have : v.val < n + (n - 1) * 0 := by simpa [k, h0'] using v.isLt
          omega
        have hoff : off < (n - 1) * segs := by omega
        have hq_lt : q < n - 1 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hoff
        have hr_lt : r < segs := Nat.mod_lt off hs_pos
        have hlt : q * segs + (r - 1) < (n - 1) * segs := by
          calc q * segs + (r - 1)
              < q * segs + segs := Nat.add_lt_add_left (by omega) _
            _ = (q + 1) * segs := by ring
            _ ≤ (n - 1) * segs := Nat.mul_le_mul_right segs (by omega)
        omega⟩
  let depth : Fin (n + k) → ℕ := fun v ↦
    if hv0 : v.val = 0 then 0
    else if hvn : v.val < n then M
    else (v.val - n) % segs + 1
  have hdepth_root : depth root = 0 := by simp [depth, root]
  have hdepth_pos : ∀ v : Fin (n + k), v ≠ root → 0 < depth v := by
    intro v hv
    have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
    dsimp only [depth]
    split_ifs <;> omega
  have hdepth_parent : ∀ v : Fin (n + k), v ≠ root → depth (parent v) + 1 = depth v := by
    intro v hv
    have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
    by_cases hvn : v.val < n
    · have hdv : depth v = M := by simp [depth, hv0, hvn]
      by_cases hs : segs = 0
      · have hpv : parent v = root := by simp [parent, hv0, hvn, hs]
        rw [hpv, hdepth_root, hdv]
        omega
      · have hpv : parent v = idxOf v.val (by omega) hvn (segs - 1) (by omega) := by
          simp [parent, hv0, hvn, hs]
        have hval : (parent v).val = n + (v.val - 1) * segs + (segs - 1) := by
          rw [hpv]
        have hne0 : (parent v).val ≠ 0 := by omega
        have hnlt : ¬(parent v).val < n := by omega
        have hdp : depth (parent v) = ((parent v).val - n) % segs + 1 := by
          simp [depth, hne0, hnlt]
        have hmod : ((parent v).val - n) % segs = segs - 1 := by
          rw [hval, show n + (v.val - 1) * segs + (segs - 1) - n =
            (segs - 1) + (v.val - 1) * segs by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdp, hmod, hdv]
        omega
    · have hs_pos : 0 < segs := by
        by_contra h0
        have h0' : segs = 0 := Nat.eq_zero_of_not_pos h0
        have : v.val < n + (n - 1) * 0 := by simpa [k, h0'] using v.isLt
        omega
      have hdv : depth v = (v.val - n) % segs + 1 := by simp [depth, hv0, hvn]
      by_cases hr : (v.val - n) % segs = 0
      · have hpv : parent v = root := by simp [parent, hv0, hvn, hr]
        rw [hpv, hdepth_root, hdv, hr]
      · have hval : (parent v).val = n + (v.val - n) / segs * segs + ((v.val - n) % segs - 1) := by
          simp [parent, hv0, hvn, hr]
        have hne0 : (parent v).val ≠ 0 := by omega
        have hnlt : ¬(parent v).val < n := by omega
        have hdp : depth (parent v) = ((parent v).val - n) % segs + 1 := by
          simp [depth, hne0, hnlt]
        have hr_lt : (v.val - n) % segs < segs := Nat.mod_lt _ hs_pos
        have hmod : ((parent v).val - n) % segs = (v.val - n) % segs - 1 := by
          rw [hval, show n + (v.val - n) / segs * segs + ((v.val - n) % segs - 1) - n =
            ((v.val - n) % segs - 1) + (v.val - n) / segs * segs by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdp, hmod, hdv]
        omega
  have hparent_ne : ∀ v : Fin (n + k), v ≠ root → parent v ≠ v := by
    intro v hv heq
    have := hdepth_parent v hv
    rw [heq] at this
    omega
  let G := parentGraph root parent hparent_ne
  have hisTree : G.IsTree :=
    isTree_parentGraph root parent depth hdepth_pos hdepth_parent hparent_ne
  let coord : Fin (n + k) → (Fin 2 → ℝ) := fun v ↦
    if hvn : v.val < n then P.pos ⟨v.val, hvn⟩
    else
      let off := v.val - n
      let q := off / segs
      let r := off % segs
      let i : Fin n := ⟨q + 1, by
        have hs_pos : 0 < segs := by
          by_contra h0
          have h0' : segs = 0 := Nat.eq_zero_of_not_pos h0
          have : v.val < n + (n - 1) * 0 := by simpa [k, h0'] using v.isLt
          omega
        have : off < (n - 1) * segs := by omega
        have hq_lt : q < n - 1 := (Nat.div_lt_iff_lt_mul hs_pos).mpr this
        omega⟩
      let t : ℝ := ((r + 1 : ℕ) : ℝ) / (M : ℝ)
      (1 - t) • P.pos ⟨0, hn⟩ + t • P.pos i
  have hcoord_root : coord root = P.pos ⟨0, hn⟩ := by
    have h0n : root.val < n := hn
    simp [coord, h0n, root]
  refine ⟨k, ⟨G, hisTree, coord, ?_⟩, ?_⟩
  · intro i
    simp only [coord, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  · have hstep_le : ∀ (i : Fin n),
        lpNorm P.metric ((1 / (M : ℝ)) • (P.pos i - P.pos ⟨0, hn⟩)) ≤ P.R := by
      intro i
      rw [lpNorm_smul, abs_of_nonneg (by positivity)]
      have hdiam := P.lpNorm_sub_le_boundingBoxDiam (P.pos_mem_boundingBox i)
        (P.pos_mem_boundingBox ⟨0, hn⟩)
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      calc (1 / (M : ℝ)) * lpNorm P.metric (P.pos i - P.pos ⟨0, hn⟩)
          ≤ (1 / (M : ℝ)) * P.boundingBoxDiam := by gcongr
        _ = P.boundingBoxDiam / (M : ℝ) := by ring
        _ ≤ P.R := by
          rw [div_le_iff₀ hMposR]
          have := (div_le_iff₀ P.R_pos).mp hM_ge
          linarith
    have hparent_dist : ∀ v : Fin (n + k), v ≠ root →
        lpNorm P.metric (coord v - coord (parent v)) ≤ P.R := by
      intro v hv
      have hv0 : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      by_cases hvn : v.val < n
      · by_cases hs : segs = 0
        · have hM1 : M = 1 := by omega
          have hpv : parent v = root := by simp [parent, hv0, hvn, hs]
          rw [hpv, hcoord_root]
          have hcv : coord v = P.pos ⟨v.val, hvn⟩ := by simp [coord, hvn]
          rw [hcv]
          have h := hstep_le ⟨v.val, hvn⟩
          simpa [hM1] using h
        · have hs_pos : 0 < segs := Nat.pos_of_ne_zero hs
          have hpv : parent v = idxOf v.val (by omega) hvn (segs - 1) (by omega) := by
            simp [parent, hv0, hvn, hs]
          rw [hpv]
          have hcv : coord v = P.pos ⟨v.val, hvn⟩ := by simp [coord, hvn]
          have hlt : ¬(n + (v.val - 1) * segs + (segs - 1) < n) := by omega
          have hdiv : (n + (v.val - 1) * segs + (segs - 1) - n) / segs = v.val - 1 := by
            rw [show n + (v.val - 1) * segs + (segs - 1) - n = (segs - 1) + (v.val - 1) * segs by
              omega, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod : (n + (v.val - 1) * segs + (segs - 1) - n) % segs = segs - 1 := by
            rw [show n + (v.val - 1) * segs + (segs - 1) - n = (segs - 1) + (v.val - 1) * segs by
              omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hcp : coord (idxOf v.val (by omega) hvn (segs - 1) (by omega)) =
              (1 - ((segs : ℝ) / (M : ℝ))) • P.pos ⟨0, hn⟩ +
                ((segs : ℝ) / (M : ℝ)) • P.pos ⟨v.val, hvn⟩ := by
            simp only [coord, idxOf, hlt, ↓reduceDIte, hdiv, hmod]
            have h1 : (v.val - 1) + 1 = v.val := by omega
            have h2 : (segs - 1) + 1 = segs := by omega
            simp [h1, h2]
          rw [hcv, hcp]
          have hdiff : P.pos ⟨v.val, hvn⟩ -
              ((1 - (segs : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
                ((segs : ℝ) / (M : ℝ)) • P.pos ⟨v.val, hvn⟩) =
              (1 / (M : ℝ)) • (P.pos ⟨v.val, hvn⟩ - P.pos ⟨0, hn⟩) := by
            have hM_eq : (segs : ℝ) = (M : ℝ) - 1 := by
              have : segs + 1 = M := by omega
              have : (segs : ℝ) + 1 = (M : ℝ) := by exact_mod_cast this
              linarith
            ext j
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM_eq]
            field_simp [hMposR.ne']
            ring
          rw [hdiff]
          exact hstep_le ⟨v.val, hvn⟩
      · have hs_pos : 0 < segs := by
          by_contra h0
          have h0' : segs = 0 := Nat.eq_zero_of_not_pos h0
          have : v.val < n + (n - 1) * 0 := by simpa [k, h0'] using v.isLt
          omega
        set off := v.val - n
        set q := off / segs
        set r := off % segs
        have hq_lt : q < n - 1 := by
          have : off < (n - 1) * segs := by omega
          exact (Nat.div_lt_iff_lt_mul hs_pos).mpr this
        have hr_lt : r < segs := Nat.mod_lt off hs_pos
        let i : Fin n := ⟨q + 1, by omega⟩
        have hcv : coord v =
            (1 - ((r + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
              (((r + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos i := by
          simp only [coord, hvn, ↓reduceDIte]
          rfl
        by_cases hr0 : r = 0
        · have hpv : parent v = root := by simp [parent, hv0, hvn, off, r, hr0]
          rw [hpv, hcv, hcoord_root, hr0]
          have hdiff : ((1 - ((0 + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
              (((0 + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos i) - P.pos ⟨0, hn⟩ =
              (1 / (M : ℝ)) • (P.pos i - P.pos ⟨0, hn⟩) := by
            ext j
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add,
              Nat.cast_one]
            ring
          rw [hdiff]
          exact hstep_le i
        · have hpv_val : (parent v).val = n + q * segs + (r - 1) := by
            simp [parent, hv0, hvn, off, q, r, hr0]
          have hlt : ¬((parent v).val < n) := by omega
          have hdiv' : ((parent v).val - n) / segs = q := by
            rw [hpv_val, show n + q * segs + (r - 1) - n = (r - 1) + q * segs by omega,
              Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt (by omega), zero_add]
          have hmod' : ((parent v).val - n) % segs = r - 1 := by
            rw [hpv_val, show n + q * segs + (r - 1) - n = (r - 1) + q * segs by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hcp : coord (parent v) =
              (1 - ((r : ℕ) : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
                (((r : ℕ) : ℝ) / (M : ℝ)) • P.pos i := by
            simp only [coord, hlt, ↓reduceDIte, hdiv', hmod']
            have h1 : (r - 1) + 1 = r := by omega
            simp [h1, i]
          rw [hcv, hcp]
          have hdiff : ((1 - ((r + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
                (((r + 1 : ℕ) : ℝ) / (M : ℝ)) • P.pos i) -
              ((1 - ((r : ℕ) : ℝ) / (M : ℝ)) • P.pos ⟨0, hn⟩ +
                (((r : ℕ) : ℝ) / (M : ℝ)) • P.pos i) =
              (1 / (M : ℝ)) • (P.pos i - P.pos ⟨0, hn⟩) := by
            ext j
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            field_simp [hMposR.ne']
            ring
          rw [hdiff]
          exact hstep_le i
    intro u v hadj
    rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact hparent_dist u hu
    · rw [lpNorm_sub_comm]
      exact hparent_dist v hv

/-- The optimum number `k*` of Steiner points for the STP-MSPBEL instance `P`
(`main.tex` §2.1 & Lemma `lembeadcount`). -/
noncomputable def optSteinerCount {n : ℕ} (P : TerminalInstance n) : ℕ :=
  sInf {k : ℕ | ∃ T : GeometricSteinerTree P k, T.IsFeasible}

/-- An optimal STP-MSPBEL tree exists for any `n ≥ 1` terminals. -/
theorem exists_optimal_geometricSteinerTree {n : ℕ} (P : TerminalInstance n) (hn : 1 ≤ n) :
    ∃ T : GeometricSteinerTree P (optSteinerCount P), T.IsFeasible := by
  have hne : ({k : ℕ | ∃ T : GeometricSteinerTree P k, T.IsFeasible}).Nonempty :=
    exists_feasible_geometricSteinerTree P hn
  exact Nat.sInf_mem hne

/-- Lower bound: every feasible geometric Steiner tree has at least `optSteinerCount P`
Steiner points. -/
theorem optSteinerCount_le {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) (hT : T.IsFeasible) :
    optSteinerCount P ≤ k :=
  Nat.sInf_le ⟨T, hT⟩

/-- Existence of a geometric Steiner tree with `0` Steiner points for any `n ≥ 1` (a star
centered at terminal `0`), bounding `β_j(P) ≤ Δ_B`. -/
theorem exists_zero_steiner_tree {n : ℕ} (P : TerminalInstance n) (hn : 1 ≤ n) :
    ∃ T : GeometricSteinerTree P 0, T.bottleneck ≤ P.boundingBoxDiam := by
  let root : Fin (n + 0) := ⟨0, by omega⟩
  let parent : Fin (n + 0) → Fin (n + 0) := fun _ ↦ root
  let depth : Fin (n + 0) → ℕ := fun v ↦ if v = root then 0 else 1
  have hpos : ∀ v, v ≠ root → 0 < depth v := fun v hv ↦ by simp [depth, hv]
  have hstep : ∀ v, v ≠ root → depth (parent v) + 1 = depth v := fun v hv ↦ by
    simp [depth, parent, hv]
  have hne : ∀ v, v ≠ root → parent v ≠ v := fun v hv ↦ hv.symm
  let G := parentGraph root parent hne
  have hisTree : G.IsTree := isTree_parentGraph root parent depth hpos hstep hne
  let T : GeometricSteinerTree P 0 :=
    { graph := G
      isTree := hisTree
      coord := fun i ↦ P.pos ⟨i.val, by omega⟩
      coord_terminal := fun i ↦ rfl }
  refine ⟨T, ?_⟩
  rw [T.bottleneck_le_iff P.boundingBoxDiam_nonneg]
  intro u v _
  exact P.lpNorm_sub_le_boundingBoxDiam (P.pos_mem_boundingBox ⟨u.val, by omega⟩)
    (P.pos_mem_boundingBox ⟨v.val, by omega⟩)

/-- The bottleneck Steiner value `β_j(P)` for budget at most `j` Steiner points
(`main.tex` §3.6 & Appendix B). -/
noncomputable def bottleneckValue {n : ℕ} (P : TerminalInstance n) (j : ℕ) : ℝ :=
  sInf {b : ℝ | ∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.bottleneck = b}

/-- The bottleneck value `β_j(P)` is bounded below by `0`. -/
theorem bddBelow_bottleneckSet {n : ℕ} (P : TerminalInstance n) (j : ℕ) :
    BddBelow {b : ℝ | ∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.bottleneck = b} := by
  refine ⟨0, ?_⟩
  rintro b ⟨k, _, T, rfl⟩
  exact T.bottleneck_nonneg

/-- Nonnegativity of `β_j(P)`. -/
theorem bottleneckValue_nonneg {n : ℕ} (P : TerminalInstance n) (j : ℕ) :
    0 ≤ bottleneckValue P j := by
  by_cases hne : ({b : ℝ | ∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.bottleneck = b}).Nonempty
  · exact le_csInf hne (fun _ ⟨_, _, T, h⟩ ↦ h ▸ T.bottleneck_nonneg)
  · rw [bottleneckValue, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Upper bound `β_j(P) ≤ T.bottleneck` for any tree with at most `j` Steiner points. -/
theorem bottleneckValue_le {n k j : ℕ} {P : TerminalInstance n} (hk : k ≤ j)
    (T : GeometricSteinerTree P k) : bottleneckValue P j ≤ T.bottleneck :=
  csInf_le (bddBelow_bottleneckSet P j) ⟨k, hk, T, rfl⟩

/-- Lower bound `b ≤ β_j(P)` when `b ≤ T.bottleneck` for every tree with at most `j` Steiner
points (`n ≥ 1`). -/
theorem le_bottleneckValue {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (j : ℕ) {b : ℝ}
    (h : ∀ k ≤ j, ∀ T : GeometricSteinerTree P k, b ≤ T.bottleneck) :
    b ≤ bottleneckValue P j := by
  obtain ⟨T0, _⟩ := exists_zero_steiner_tree P hn
  refine le_csInf ⟨T0.bottleneck, 0, Nat.zero_le j, T0, rfl⟩ ?_
  rintro _ ⟨k, hk, T, rfl⟩
  exact h k hk T

/-- Upper bound `β_j(P) ≤ Δ_B` for any `n ≥ 1` and `j ≥ 0`. -/
theorem bottleneckValue_le_boundingBoxDiam {n : ℕ} (P : TerminalInstance n) (hn : 1 ≤ n) (j : ℕ) :
    bottleneckValue P j ≤ P.boundingBoxDiam := by
  obtain ⟨T, hT⟩ := exists_zero_steiner_tree P hn
  exact (bottleneckValue_le (Nat.zero_le j) T).trans hT

/-! ## Full Steiner Topologies (`deffulltopology`, `main.tex:98–101`) -/

/-- A concrete representative of a *full Steiner topology* on `n` labeled terminals (`n ≥ 2`):
an unrooted abstract tree on `Fin n ⊕ Fin (n - 2)` whose leaves (degree-1 vertices) are the
`n` labeled terminals `Sum.inl i` and whose `n - 2` unlabeled internal vertices `Sum.inr s`
all have degree `3` (`main.tex`, Definition `deffulltopology`, lines 98–101). -/
@[ext]
structure FullSteinerTopology (n : ℕ) where
  /-- Underlying undirected tree on `n` terminals and `n - 2` internal vertices. -/
  graph : SimpleGraph (Fin n ⊕ Fin (n - 2))
  /-- The topology is an unrooted tree. -/
  isTree : graph.IsTree
  /-- Every labeled terminal is a leaf (degree 1). -/
  terminal_deg : ∀ i : Fin n, (graph.neighborSet (Sum.inl i)).ncard = 1
  /-- Every internal vertex has degree 3. -/
  internal_deg : ∀ s : Fin (n - 2), (graph.neighborSet (Sum.inr s)).ncard = 3

namespace FullSteinerTopology

variable {n : ℕ}

/-- A full Steiner topology on `n ≥ 2` terminals has `2n - 2` vertices. -/
theorem card_vertices (hn : 2 ≤ n) :
    Fintype.card (Fin n ⊕ Fin (n - 2)) = 2 * n - 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- A full Steiner topology on `n ≥ 2` terminals has exactly `2n - 3` edges (`main.tex` L103). -/
theorem card_edgeSet (H : FullSteinerTopology n) (hn : 2 ≤ n) :
    H.graph.edgeSet.ncard = 2 * n - 3 := by
  have h := H.isTree.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, card_vertices hn] at h
  omega

/-- The leaves (degree-1 vertices) of a full Steiner topology are precisely the labeled
terminals (`main.tex`, Definition `deffulltopology`). -/
theorem isLeaf_iff (H : FullSteinerTopology n) (v : Fin n ⊕ Fin (n - 2)) :
    (H.graph.neighborSet v).ncard = 1 ↔ v.isLeft := by
  cases v with
  | inl i => simp [H.terminal_deg i]
  | inr s => simp [H.internal_deg s]

/-- Finite set of edges of a full Steiner topology `H` (as `Sym2` pairs). -/
noncomputable def edgeFinset (H : FullSteinerTopology n) : Finset (Sym2 (Fin n ⊕ Fin (n - 2))) := by
  classical
  exact H.graph.edgeFinset

/-- Membership in `H.edgeFinset` matches `H.graph.edgeSet`. -/
@[simp]
theorem mem_edgeFinset (H : FullSteinerTopology n) (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    e ∈ H.edgeFinset ↔ e ∈ H.graph.edgeSet := by
  classical
  simp [edgeFinset]

/-- Cardinality of `H.edgeFinset` equals `2n - 3` for `n ≥ 2`. -/
theorem card_edgeFinset (H : FullSteinerTopology n) (hn : 2 ≤ n) :
    H.edgeFinset.card = 2 * n - 3 := by
  classical
  have h : H.edgeFinset.card = H.graph.edgeSet.ncard := by
    simp only [edgeFinset, Set.ncard_eq_toFinset_card']
    congr 1
  rw [h, H.card_edgeSet hn]

/-- Terminal-preserving isomorphism between two concrete full Steiner topologies
(permuting the `n - 2` unlabeled internal vertices). -/
def IsIso (H₁ H₂ : FullSteinerTopology n) : Prop :=
  ∃ σ : Equiv.Perm (Fin (n - 2)),
    ∀ u v : Fin n ⊕ Fin (n - 2),
      H₁.graph.Adj u v ↔
        H₂.graph.Adj (Equiv.sumCongr (Equiv.refl (Fin n)) σ u)
          (Equiv.sumCongr (Equiv.refl (Fin n)) σ v)

/-- Characterization of terminal-preserving isomorphism. -/
theorem isIso_iff (H₁ H₂ : FullSteinerTopology n) :
    IsIso H₁ H₂ ↔
      ∃ σ : Equiv.Perm (Fin (n - 2)),
        ∀ u v : Fin n ⊕ Fin (n - 2),
          H₁.graph.Adj u v ↔
            H₂.graph.Adj (Equiv.sumCongr (Equiv.refl (Fin n)) σ u)
              (Equiv.sumCongr (Equiv.refl (Fin n)) σ v) := Iff.rfl

/-- Equivalence relation of terminal-preserving isomorphism on `FullSteinerTopology n`. -/
theorem isIso_equivalence (n : ℕ) : Equivalence (IsIso (n := n)) where
  refl H := ⟨Equiv.refl _, fun _ _ ↦ by simp⟩
  symm := by
    rintro H₁ H₂ ⟨σ, hσ⟩
    refine ⟨σ.symm, fun u v ↦ ?_⟩
    have h := hσ (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm u)
      (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm v)
    simpa [Equiv.sumCongr_apply] using h.symm
  trans := by
    rintro H₁ H₂ H₃ ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ.trans τ, fun u v ↦ ?_⟩
    rw [hσ u v, hτ]
    simp [Equiv.sumCongr_apply]

/-- Setoid of terminal-preserving isomorphism classes of full Steiner topologies. -/
def setoid (n : ℕ) : Setoid (FullSteinerTopology n) :=
  ⟨IsIso, isIso_equivalence n⟩

/-- Equivalence relation of `FullSteinerTopology.setoid` is `IsIso`. -/
theorem setoid_r_iff (H₁ H₂ : FullSteinerTopology n) :
    (setoid n).r H₁ H₂ ↔ IsIso H₁ H₂ := Iff.rfl

/-- Vertex position map `X_v(x)` assigning `P.pos i` to terminal `i` and `x s` to internal
vertex `s` (`main.tex` lines 273–279). -/
def vertexPos {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) : (Fin n ⊕ Fin (n - 2)) → (Fin 2 → ℝ)
  | Sum.inl i => P.pos i
  | Sum.inr s => x s

/-- Terminal evaluation of `vertexPos`. -/
@[simp]
theorem vertexPos_inl {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (i : Fin n) :
    vertexPos P x (Sum.inl i) = P.pos i := by rfl

/-- Internal-vertex evaluation of `vertexPos`. -/
@[simp]
theorem vertexPos_inr {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (s : Fin (n - 2)) :
    vertexPos P x (Sum.inr s) = x s := by rfl

/-- Edge length `‖X_u(x) - X_v(x)‖_p` lifted cleanly to unordered edges `Sym2`. -/
noncomputable def edgeLength {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) : Sym2 (Fin n ⊕ Fin (n - 2)) → ℝ :=
  Sym2.lift ⟨fun u v ↦ lpNorm P.metric (vertexPos P x u - vertexPos P x v),
    fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩

/-- Evaluation of `edgeLength` on `s(u, v)`. -/
@[simp]
theorem edgeLength_mk {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (u v : Fin n ⊕ Fin (n - 2)) :
    edgeLength P x s(u, v) = lpNorm P.metric (vertexPos P x u - vertexPos P x v) := by
  simp [edgeLength]

/-- Nonnegativity of `edgeLength`. -/
theorem edgeLength_nonneg {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    0 ≤ edgeLength P x e := by
  induction e using Sym2.ind with
  | _ u v => simp [lpNorm_nonneg]

/-- Continuity of `x ↦ edgeLength P x e`. -/
@[fun_prop]
theorem continuous_edgeLength {n : ℕ} (P : TerminalInstance n)
    (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    Continuous (fun x : Fin (n - 2) → (Fin 2 → ℝ) ↦ edgeLength P x e) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hpos : ∀ w : Fin n ⊕ Fin (n - 2),
        Continuous (fun x : Fin (n - 2) → (Fin 2 → ℝ) ↦ vertexPos P x w) := by
      intro w
      cases w with
      | inl i => exact continuous_const
      | inr s => exact continuous_apply s
    have hfun : (fun x : Fin (n - 2) → (Fin 2 → ℝ) ↦ edgeLength P x s(u, v)) =
        fun x ↦ lpNorm P.metric (vertexPos P x u - vertexPos P x v) := by
      funext x; exact edgeLength_mk P x u v
    rw [hfun]
    exact (continuous_lpNorm P.metric).comp ((hpos u).sub (hpos v))

/-- Segment count `q_e(x) = ⌈‖X_u(x) - X_v(x)‖_p / R⌉₊` (`main.tex` equation `eqbeadnumber`). -/
noncomputable def edgeSegCount {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (e : Sym2 (Fin n ⊕ Fin (n - 2))) : ℕ :=
  ⌈edgeLength P x e / P.R⌉₊

/-- Formula for `edgeSegCount`. -/
theorem edgeSegCount_eq {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    edgeSegCount P x e = ⌈edgeLength P x e / P.R⌉₊ := by rfl

/-- `q_e(x) = 0` if and only if `edgeLength P x e = 0` (`main.tex` line 288). -/
theorem edgeSegCount_eq_zero_iff {n : ℕ} (P : TerminalInstance n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) (e : Sym2 (Fin n ⊕ Fin (n - 2))) :
    edgeSegCount P x e = 0 ↔ edgeLength P x e = 0 := by
  simp only [edgeSegCount, Nat.ceil_eq_zero]
  constructor
  · intro h
    have h0 : 0 ≤ edgeLength P x e / P.R := div_nonneg (edgeLength_nonneg P x e) P.R_pos.le
    have hEq : edgeLength P x e / P.R = 0 := le_antisymm h h0
    exact (div_eq_zero_iff.mp hEq).resolve_right P.R_pos.ne'
  · intro h
    simp [h]

/-- Total segment count objective `∑_{e ∈ E(H)} q_e(x)` at branch coordinates `x`. -/
noncomputable def topoObj {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) : ℕ :=
  ∑ e ∈ H.edgeFinset, edgeSegCount P x e

/-- Formula for `topoObj`. -/
theorem topoObj_eq {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) :
    topoObj P H x = ∑ e ∈ H.edgeFinset, edgeSegCount P x e := by rfl

/-- Fixed-topology integer optimum `μ_H` over branch coordinates in `B(P)^{S(H)}`
(`main.tex` equation `eqbranchobjective`, lines 289–297). -/
noncomputable def mu {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) : ℕ :=
  sInf {m : ℕ | ∃ x : Fin (n - 2) → (Fin 2 → ℝ),
    (∀ s, x s ∈ P.boundingBox) ∧ topoObj P H x = m}

/-- Branch-coordinate domain `B(P)^{S(H)}` is nonempty, so `μ_H` is achieved by some `x`. -/
theorem exists_mu_minimizer {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧ topoObj P H x = mu P H := by
  obtain ⟨p0, hp0⟩ := P.boundingBox_nonempty
  have hne : ({m : ℕ | ∃ x : Fin (n - 2) → (Fin 2 → ℝ),
      (∀ s, x s ∈ P.boundingBox) ∧ topoObj P H x = m}).Nonempty :=
    ⟨topoObj P H (fun _ ↦ p0), fun _ ↦ p0, fun _ ↦ hp0, rfl⟩
  exact Nat.sInf_mem hne

/-- `μ_H ≤ topoObj P H x` for any branch coordinates `x` (even outside `B(P)`, via
nonexpansive clamping onto `B(P)`). -/
theorem mu_le_topoObj {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (x : Fin (n - 2) → (Fin 2 → ℝ)) : mu P H ≤ topoObj P H x := by
  let x' : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ P.clampToBox (x s)
  have hx' : ∀ s, x' s ∈ P.boundingBox := fun s ↦ P.clampToBox_mem_boundingBox (x s)
  have hle : topoObj P H x' ≤ topoObj P H x := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [edgeSegCount, edgeLength_mk]
      refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ P.R_pos.le)
      have hpos : ∀ w, vertexPos P x' w = P.clampToBox (vertexPos P x w) := by
        intro w
        cases w with
        | inl i => simp [vertexPos, P.clampToBox_pos i]
        | inr s => rfl
      rw [hpos u, hpos v]
      exact P.lpNorm_clampToBox_sub_le _ _
  have hmem : topoObj P H x' ∈ {m : ℕ | ∃ y : Fin (n - 2) → (Fin 2 → ℝ),
      (∀ s, y s ∈ P.boundingBox) ∧ topoObj P H y = m} := ⟨x', hx', rfl⟩
  exact (Nat.sInf_le hmem).trans hle

/-- `μ_H` is invariant under terminal-preserving topology isomorphism. -/
theorem mu_eq_of_isIso {n : ℕ} (P : TerminalInstance n) {H₁ H₂ : FullSteinerTopology n}
    (hiso : IsIso H₁ H₂) : mu P H₁ = mu P H₂ := by
  classical
  have hle_dir : ∀ (A B : FullSteinerTopology n), IsIso A B → mu P A ≤ mu P B := by
    rintro A B ⟨σ, hσ⟩
    obtain ⟨x, hx, hmuB⟩ := exists_mu_minimizer P B
    let x' : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ x (σ s)
    let eMap : (Fin n ⊕ Fin (n - 2)) ≃ (Fin n ⊕ Fin (n - 2)) :=
      Equiv.sumCongr (Equiv.refl (Fin n)) σ
    have hobj : topoObj P A x' = topoObj P B x := by
      unfold topoObj
      refine Finset.sum_bij (fun e _ ↦ Sym2.map eMap e) ?_ ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
          exact (hσ u v).mp he
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective eMap.injective h
      · intro e he
        refine ⟨Sym2.map eMap.symm e, ?_, by simp [Sym2.map_map]⟩
        induction e using Sym2.ind with
        | _ u v =>
          simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
          have hback : B.graph.Adj (eMap (eMap.symm u)) (eMap (eMap.symm v)) := by
            simpa using he
          exact (hσ (eMap.symm u) (eMap.symm v)).mpr hback
      · intro e _
        induction e using Sym2.ind with
        | _ u v =>
          have hpos : ∀ w, vertexPos P x' w = vertexPos P x (eMap w) := by
            intro w; cases w <;> rfl
          simp [edgeSegCount, edgeLength_mk, hpos]
    rw [← hmuB, ← hobj]
    exact mu_le_topoObj P A x'
  exact le_antisymm (hle_dir H₁ H₂ hiso) (hle_dir H₂ H₁ ((isIso_equivalence n).symm hiso))

end FullSteinerTopology

/-- The set `ℱ_n` of isomorphism classes of full Steiner topologies on `n` labeled terminals
(`main.tex` line 103). -/
abbrev FullTopologyClass (n : ℕ) : Type :=
  Quotient (FullSteinerTopology.setoid n)

/-- Finiteness of `FullSteinerTopology n`. -/
noncomputable instance instFiniteFullSteinerTopology (n : ℕ) : Finite (FullSteinerTopology n) := by
  have hinj : Function.Injective (FullSteinerTopology.graph (n := n)) :=
    fun _ _ h ↦ FullSteinerTopology.ext h
  exact Finite.of_injective _ hinj

/-- Finiteness of `ℱ_n = FullTopologyClass n`. -/
noncomputable instance instFiniteFullTopologyClass (n : ℕ) : Finite (FullTopologyClass n) :=
  Quotient.finite _

/-- Fixed-topology integer optimum `μ_H` lifted to isomorphism classes `ℱ_n`. -/
noncomputable def muClass {n : ℕ} (P : TerminalInstance n) : FullTopologyClass n → ℕ :=
  Quotient.lift (FullSteinerTopology.mu P) (fun _ _ h ↦ FullSteinerTopology.mu_eq_of_isIso P h)

/-- Evaluation of `muClass` on a representative topology `H`. -/
@[simp]
theorem muClass_mk {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) :
    muClass P (Quotient.mk (FullSteinerTopology.setoid n) H) = FullSteinerTopology.mu P H := by rfl

/-- An *implicit representation* `(H, x, q)` of a Steiner tree (`main.tex` line 105): a full
Steiner topology `H`, exact branch coordinates `x` for its `n - 2` unlabeled internal vertices,
and nonnegative integer segment counts `q_e ∈ ℕ` for every edge `e` of `H`. -/
@[ext]
structure ImplicitRepresentation {n : ℕ} (P : TerminalInstance n) where
  /-- Underlying full Steiner topology `H`. -/
  topology : FullSteinerTopology n
  /-- Coordinates of the `n - 2` unlabeled internal vertices. -/
  branchCoord : Fin (n - 2) → (Fin 2 → ℝ)
  /-- Nonnegative integer segment count `q_e` for each edge `e`. -/
  segCount : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ

namespace ImplicitRepresentation

variable {n : ℕ} {P : TerminalInstance n}

/-- Feasibility of an implicit representation: branch coordinates lie in `B(P)` and each
topology edge `e = uv` satisfies `‖X_u(x) - X_v(x)‖_p ≤ R * q_e`. -/
def IsFeasible (rep : ImplicitRepresentation P) : Prop :=
  (∀ s : Fin (n - 2), rep.branchCoord s ∈ P.boundingBox) ∧
  ∀ e ∈ rep.topology.edgeFinset,
    FullSteinerTopology.edgeLength P rep.branchCoord e ≤ P.R * (rep.segCount e : ℝ)

/-- Characterization of feasibility of an implicit representation. -/
theorem isFeasible_iff (rep : ImplicitRepresentation P) :
    rep.IsFeasible ↔
      (∀ s : Fin (n - 2), rep.branchCoord s ∈ P.boundingBox) ∧
      ∀ e ∈ rep.topology.edgeFinset,
        FullSteinerTopology.edgeLength P rep.branchCoord e ≤ P.R * (rep.segCount e : ℝ) :=
  Iff.rfl

/-- Total segment count `∑_{e ∈ E(H)} q_e` of an implicit representation. -/
noncomputable def totalSegCount (rep : ImplicitRepresentation P) : ℕ :=
  ∑ e ∈ rep.topology.edgeFinset, rep.segCount e

/-- Formula for `totalSegCount`. -/
theorem totalSegCount_eq (rep : ImplicitRepresentation P) :
    rep.totalSegCount = ∑ e ∈ rep.topology.edgeFinset, rep.segCount e := by rfl

/-- Implicit Steiner point count `1 - n + ∑_{e ∈ E(H)} q_e` (in `ℕ`: `totalSegCount - (n - 1)`). -/
noncomputable def implicitSteinerCount (rep : ImplicitRepresentation P) : ℕ :=
  rep.totalSegCount - (n - 1)

/-- Formula for `implicitSteinerCount`. -/
theorem implicitSteinerCount_eq (rep : ImplicitRepresentation P) :
    rep.implicitSteinerCount = rep.totalSegCount - (n - 1) := by rfl

/-- Optimality of an implicit representation: feasible and achieving the STP-MSPBEL optimum `k*`
with `totalSegCount = optSteinerCount P + (n - 1)`. -/
def IsOptimal (rep : ImplicitRepresentation P) : Prop :=
  rep.IsFeasible ∧ rep.totalSegCount = optSteinerCount P + (n - 1)

/-- Characterization of optimality of an implicit representation. -/
theorem isOptimal_iff (rep : ImplicitRepresentation P) :
    rep.IsOptimal ↔ rep.IsFeasible ∧ rep.totalSegCount = optSteinerCount P + (n - 1) :=
  Iff.rfl

end ImplicitRepresentation

end Papers.arxiv_2608_00795
