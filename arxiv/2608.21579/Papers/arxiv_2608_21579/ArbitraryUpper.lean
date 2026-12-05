module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Shay Moran, Shlomo Moran,
   "Sorting from Counterexamples", arXiv:2608.21579 (v1), https://arxiv.org/abs/2608.21579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21579.QueryComplexity
public import Papers.arxiv_2608_21579.RankingCells
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.Convex.LogConcave

/-!
# Deterministic Upper Bound for Arbitrary Rankings via Log-Concave Barycenters

This module formalizes the deterministic `k`-oblivious proper learner for arbitrary rankings and
its `O(n log n + n k)` query complexity bound from Noga Alon, Shay Moran, and Shlomo Moran,
*Sorting from Counterexamples* (`arXiv:2608.21579v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_21579.coordSortQuery`, `Papers.arxiv_2608_21579.orderedPairOf`,
  `Papers.arxiv_2608_21579.surrogateLoss`: coordinate-sorting query, pair orientation, and
  convex hinge surrogate loss.
* `Papers.arxiv_2608_21579.initWeightDensity`, `Papers.arxiv_2608_21579.stepWeightDensity`,
  `Papers.arxiv_2608_21579.weightDensity`, `Papers.arxiv_2608_21579.totalMass`,
  `Papers.arxiv_2608_21579.probDensity`, `Papers.arxiv_2608_21579.barycenterQuery`:
  log-concave multiplicative weight update and `k`-oblivious barycenter query rule.
* `Papers.arxiv_2608_21579.logConcave_weightDensity`,
  `Papers.arxiv_2608_21579.isLogConcaveDensity_probDensity`,
  `Papers.arxiv_2608_21579.grunbaumShrinkage`,
  `Papers.arxiv_2608_21579.totalMass_append_singleton_le`,
  `Papers.arxiv_2608_21579.totalMass_le_pow`: log-concavity and Grünbaum mass shrinkage.
* `Papers.arxiv_2608_21579.expected_surrogateLoss_truthful_le`,
  `Papers.arxiv_2608_21579.expected_surrogateLoss_untruthful_le`,
  `Papers.arxiv_2608_21579.targetCellMass_ge_along_history`,
  `Papers.arxiv_2608_21579.arbitraryRankingLearner`,
  `Papers.arxiv_2608_21579.arbitrary_rankings_upper_bound`: target-cell expected loss bounds,
  Jensen lower bound, and `O(n log n + n k)` deterministic query bound.

## Source correspondence

* Section 4.1 (`\eqref{eq:weight-update}`, Lemmas 4.2–4.4, `\eqref{eq:total-mass-upper}`,
  `\eqref{eq:jensen-target}`, `\eqref{eq:target-mass-lower}`, upper-bound completion):
  `main.tex` (lines 1244–1545).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_21579

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Coordinate-sorting query, pair orientation, and surrogate loss -/

/-- Query ranking obtained by sorting the coordinates of `c ∈ ℝ^n` in nondecreasing order. -/
noncomputable def coordSortQuery {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun i : Fin n ↦ c i)
theorem coordSortQuery_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    coordSortQuery c = Tuple.sort (fun i : Fin n ↦ c i) := by rfl

/-- If `coordSortQuery c` places item `i` before item `j`, then `c i ≤ c j`. -/
theorem coordSortQuery_le_of_precedes {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {i j : Fin n}
    (h : Precedes (coordSortQuery c) i j) : c i ≤ c j := by
  simpa [coordSortQuery] using
    Tuple.monotone_sort (fun r : Fin n ↦ c r) (le_of_lt (precedes_iff.mp h))

private noncomputable def orientPairAux {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    Fin n × Fin n := by
  classical exact if a = b then (a, b) else if Precedes π a b then (a, b) else (b, a)

private lemma orientPairAux_symm {n : ℕ} (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    orientPairAux π a b = orientPairAux π b a := by
  classical
  by_cases hab : a = b
  · subst hab; simp only [orientPairAux, ↓reduceIte]
  · have hba : b ≠ a := Ne.symm hab
    by_cases hp : Precedes π a b
    · simp only [orientPairAux, hab, hba, hp, precedes_asymm hp, ↓reduceIte]
    · simp only [orientPairAux, hab, hba, hp, (not_precedes_iff_of_ne hab).mp hp, ↓reduceIte]

/-- Orient an unordered item pair `p = {i, j}` as `(i, j)` so that `i` precedes `j` in `π`. -/
noncomputable def orderedPairOf {n : ℕ} (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    Fin n × Fin n := Sym2.lift ⟨orientPairAux π, orientPairAux_symm π⟩ p.1

theorem orderedPairOf_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    ∃ hne : (orderedPairOf π p).1 ≠ (orderedPairOf π p).2,
      mkItemPair hne = p ∧ Precedes π (orderedPairOf π p).1 (orderedPairOf π p).2 := by
  classical
  obtain ⟨s, hs⟩ := p; induction s using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hs
    by_cases hp : Precedes π a b
    · have heq : orderedPairOf π ⟨s(a, b), hs⟩ = (a, b) := by
        simp only [orderedPairOf, Sym2.lift_mk, orientPairAux, hab, hp, ↓reduceIte]
      exact ⟨by simpa [heq] using hab, Subtype.ext (by simp [mkItemPair_def, heq]),
        by simpa [heq] using hp⟩
    · have hp' : Precedes π b a := (not_precedes_iff_of_ne hab).mp hp
      have heq : orderedPairOf π ⟨s(a, b), hs⟩ = (b, a) := by
        simp only [orderedPairOf, Sym2.lift_mk, orientPairAux, hab, hp, ↓reduceIte]
      exact ⟨by simpa [heq] using hab.symm,
        Subtype.ext (by simp [mkItemPair_def, heq, Sym2.eq_swap]), by simpa [heq] using hp'⟩

/-- Hinge surrogate loss `(1 + γ n (x_j - x_i))_+` for ranking `π` and counterexample `p`, where
`(i, j) = orderedPairOf π p` satisfies `i ≺_π j`. -/
noncomputable def surrogateLoss {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let ij := orderedPairOf π p; max (1 + γ * (n : ℝ) * (x ij.2 - x ij.1)) 0
theorem surrogateLoss_def {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    surrogateLoss γ π p = fun x ↦
      max (1 + γ * (n : ℝ) * (x (orderedPairOf π p).2 - x (orderedPairOf π p).1)) 0 := by rfl
@[simp] theorem surrogateLoss_apply {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n)
    (x : EuclideanSpace ℝ (Fin n)) : surrogateLoss γ π p x =
      max (1 + γ * (n : ℝ) * (x (orderedPairOf π p).2 - x (orderedPairOf π p).1)) 0 := by rfl

theorem surrogateLoss_nonneg {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ surrogateLoss γ π p x := le_max_right _ _

theorem continuous_surrogateLoss {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    Continuous (surrogateLoss γ π p) := by
  rw [surrogateLoss_def]
  have hi := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (orderedPairOf π p).1
  have hj := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (orderedPairOf π p).2
  exact (continuous_const.add (continuous_const.mul (hj.sub hi))).max continuous_const

theorem convexOn_surrogateLoss {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n)) (p : ItemPair n) :
    ConvexOn ℝ Set.univ (surrogateLoss γ π p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [surrogateLoss_apply, smul_eq_mul]
  set i := (orderedPairOf π p).1; set j := (orderedPairOf π p).2
  let u : ℝ := 1 + γ * (n : ℝ) * (x j - x i); let v : ℝ := 1 + γ * (n : ℝ) * (y j - y i)
  have hlin : 1 + γ * (n : ℝ) * ((a • x + b • y) j - (a • x + b • y) i) = a * u + b * v := by
    change 1 + γ * (n : ℝ) * ((a * x j + b * y j) - (a * x i + b * y i)) = a * u + b * v
    rw [← hab]; dsimp [u, v]; ring
  rw [hlin]
  exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left u 0) ha)
    (mul_le_mul_of_nonneg_left (le_max_left v 0) hb)) (by positivity)

/-! ### Multiplicative weight density update and barycenter query rule -/

/-- Initial uniform weight density `1_{[0, 1]^n}` on the unit cube. -/
noncomputable def initWeightDensity (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  (unitCube n).indicator (fun _ ↦ 1)
theorem initWeightDensity_def (n : ℕ) :
    initWeightDensity n = (unitCube n).indicator (fun _ ↦ 1) := by rfl
@[simp] theorem initWeightDensity_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    initWeightDensity n x = (unitCube n).indicator (fun _ ↦ 1) x := by rfl

/-- Single-round multiplicative weight update `w(x) ↦ w(x) exp(-ℓ(x))` induced by normalizing
`w`, querying the coordinate order of its barycenter, and penalizing counterexample `p`. -/
noncomputable def stepWeightDensity {n : ℕ} (γ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ItemPair n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  let W := ∫ x, w x; let prob : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ w x / W
  let π := coordSortQuery (InformationTheory.densityFirstMoment prob)
  fun x ↦ w x * Real.exp (- surrogateLoss γ π p x)
theorem stepWeightDensity_def {n : ℕ} (γ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) (p : ItemPair n) :
    stepWeightDensity γ w p = let W := ∫ x, w x
      let prob : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ w x / W
      let π := coordSortQuery (InformationTheory.densityFirstMoment prob)
      fun x ↦ w x * Real.exp (- surrogateLoss γ π p x) := by rfl

/-- Weight density `w_t` on `ℝ^n` accumulated along counterexample history `cs`. -/
noncomputable def weightDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    EuclideanSpace ℝ (Fin n) → ℝ := cs.foldl (stepWeightDensity γ) (initWeightDensity n)
theorem weightDensity_def {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    weightDensity γ cs = cs.foldl (stepWeightDensity γ) (initWeightDensity n) := by rfl
@[simp] theorem weightDensity_nil {n : ℕ} (γ : ℝ) :
    weightDensity γ ([] : List (ItemPair n)) = initWeightDensity n := by rfl

/-- Total mass `W_t = ∫ w_t(x) dx` of the weight density after counterexample history `cs`. -/
noncomputable def totalMass {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) : ℝ :=
  ∫ x, weightDensity γ cs x
theorem totalMass_def {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    totalMass γ cs = ∫ x, weightDensity γ cs x := by rfl

/-- Normalized probability density `p_t(x) = w_t(x) / W_t` after counterexample history `cs`. -/
noncomputable def probDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ weightDensity γ cs x / totalMass γ cs
theorem probDensity_def {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    probDensity γ cs = fun x ↦ weightDensity γ cs x / totalMass γ cs := by rfl
@[simp] theorem probDensity_apply {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (x : EuclideanSpace ℝ (Fin n)) :
    probDensity γ cs x = weightDensity γ cs x / totalMass γ cs := by rfl

/-- Deterministic `k`-oblivious proper query rule sorting the coordinates of the barycenter of
`probDensity γ cs`. -/
noncomputable def barycenterQuery {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) : Equiv.Perm (Fin n) :=
  coordSortQuery (InformationTheory.densityFirstMoment (probDensity γ cs))
theorem barycenterQuery_def {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) : barycenterQuery γ cs =
    coordSortQuery (InformationTheory.densityFirstMoment (probDensity γ cs)) := by rfl

@[simp] theorem weightDensity_append_singleton {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (p : ItemPair n) (x : EuclideanSpace ℝ (Fin n)) : weightDensity γ (cs ++ [p]) x =
      weightDensity γ cs x * Real.exp (- surrogateLoss γ (barycenterQuery γ cs) p x) := by
  simp [weightDensity, stepWeightDensity, totalMass, probDensity, barycenterQuery]

private noncomputable def cumLossAux {n : ℕ} (γ : ℝ) :
    List (ItemPair n) → List (ItemPair n) → EuclideanSpace ℝ (Fin n) → ℝ
  | _, [] => 0
  | pref, p :: rest =>
      fun x ↦ surrogateLoss γ (barycenterQuery γ pref) p x + cumLossAux γ (pref ++ [p]) rest x
private lemma cumLossAux_append {n : ℕ} (γ : ℝ) (pref l₁ l₂ : List (ItemPair n))
    (x : EuclideanSpace ℝ (Fin n)) : cumLossAux γ pref (l₁ ++ l₂) x =
      cumLossAux γ pref l₁ x + cumLossAux γ (pref ++ l₁) l₂ x := by
  induction l₁ generalizing pref with
  | nil => simp [cumLossAux]
  | cons p rest ih =>
    simp only [List.cons_append, cumLossAux, ih (pref ++ [p]), List.append_assoc,
      List.nil_append, add_assoc]
private lemma continuous_cumLossAux {n : ℕ} (γ : ℝ) (pref l : List (ItemPair n)) :
    Continuous (cumLossAux γ pref l) := by
  induction l generalizing pref with
  | nil => exact continuous_const
  | cons p rest ih => exact (continuous_surrogateLoss γ _ p).add (ih (pref ++ [p]))
private lemma surrogateLoss_le_on_unitCube {n : ℕ} (γ : ℝ) (π : Equiv.Perm (Fin n))
    (p : ItemPair n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitCube n) :
    surrogateLoss γ π p x ≤ 1 + |γ| * (n : ℝ) := by
  rw [surrogateLoss_apply]; set i := (orderedPairOf π p).1; set j := (orderedPairOf π p).2
  have hxi := mem_unitCube_iff.mp hx i; have hxj := mem_unitCube_iff.mp hx j
  have hdiff : |x j - x i| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hxi.1, hxj.2], by linarith [hxj.1, hxi.2]⟩
  have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  have hprod : γ * (n : ℝ) * (x j - x i) ≤ |γ| * (n : ℝ) :=
    (le_abs_self _).trans (by rw [abs_mul, abs_mul, hn_abs]; simpa using
      mul_le_mul_of_nonneg_left hdiff (mul_nonneg (abs_nonneg γ) (Nat.cast_nonneg n)))
  exact max_le (by linarith) (by positivity)
private lemma cumLossAux_le_on_unitCube {n : ℕ} (γ : ℝ) (pref l : List (ItemPair n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitCube n) :
    cumLossAux γ pref l x ≤ (l.length : ℝ) * (1 + |γ| * (n : ℝ)) := by
  induction l generalizing pref with
  | nil => simp [cumLossAux]
  | cons p rest ih =>
    simp only [cumLossAux, List.length_cons, Nat.cast_add, Nat.cast_one, add_one_mul]
    linarith [surrogateLoss_le_on_unitCube γ (barycenterQuery γ pref) p hx, ih (pref ++ [p])]
private lemma weightDensity_eq_indicator_exp {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (x : EuclideanSpace ℝ (Fin n)) : weightDensity γ cs x =
      (unitCube n).indicator (fun y ↦ Real.exp (- cumLossAux γ [] cs y)) x := by
  induction cs using List.reverseRecOn with
  | nil => simp [cumLossAux]
  | append_singleton l p ih =>
    rw [weightDensity_append_singleton, ih]
    by_cases hx : x ∈ unitCube n
    · simp only [indicator_of_mem hx, ← Real.exp_add, cumLossAux_append, List.nil_append,
        cumLossAux, Pi.zero_apply, add_zero]; congr 1; ring
    · simp [indicator_of_notMem hx]

theorem weightDensity_eq_zero_of_notMem_unitCube {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ unitCube n) : weightDensity γ cs x = 0 := by
  rw [weightDensity_eq_indicator_exp, indicator_of_notMem hx]
theorem totalMass_eq_setIntegral_unitCube {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    totalMass γ cs = ∫ x in unitCube n, weightDensity γ cs x := by
  rw [totalMass_def, ← integral_indicator (measurableSet_unitCube n)]; congr 1; ext x
  by_cases hx : x ∈ unitCube n
  · exact (indicator_of_mem hx _).symm
  · rw [indicator_of_notMem hx, weightDensity_eq_zero_of_notMem_unitCube γ cs hx]

/-! ### Log-concavity of the weight and probability densities -/

theorem weightDensity_nonneg {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ weightDensity γ cs x := by
  rw [weightDensity_eq_indicator_exp]; exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
theorem integrable_weightDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    Integrable (weightDensity γ cs) volume := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (- cumLossAux γ [] cs y)) :=
    Real.continuous_exp.comp (continuous_cumLossAux γ [] cs).neg
  rw [funext (weightDensity_eq_indicator_exp γ cs)]
  exact (integrable_indicator_iff (measurableSet_unitCube n)).mpr
    (hcont.continuousOn.integrableOn_compact (isCompact_unitCube n))
theorem totalMass_pos {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) : 0 < totalMass γ cs := by
  let B : ℝ := (cs.length : ℝ) * (1 + |γ| * (n : ℝ))
  have hlow : ∀ x ∈ unitCube n, Real.exp (-B) ≤ weightDensity γ cs x := fun x hx ↦ by
    rw [weightDensity_eq_indicator_exp, indicator_of_mem hx]
    exact Real.exp_le_exp.mpr (neg_le_neg (cumLossAux_le_on_unitCube γ [] cs hx))
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-B))
      (unitCube n) volume := integrableOn_const (hs := by simp [volume_unitCube])
  have hmono := setIntegral_mono_on hconst (integrable_weightDensity γ cs).integrableOn
    (measurableSet_unitCube n) hlow
  rw [setIntegral_const, volume_real_unitCube, one_smul,
    ← totalMass_eq_setIntegral_unitCube] at hmono
  exact (Real.exp_pos (-B)).trans_le hmono
@[simp] theorem totalMass_nil (n : ℕ) (γ : ℝ) : totalMass γ ([] : List (ItemPair n)) = 1 := by
  rw [totalMass_def, weightDensity_nil, initWeightDensity_def,
    integral_indicator (measurableSet_unitCube n), setIntegral_const, volume_real_unitCube,
    one_smul]

/-- Every round's weight density `w_t` is log-concave on `ℝ^n`. -/
theorem logConcave_weightDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (weightDensity γ cs x)) := by
  induction cs using List.reverseRecOn with
  | nil =>
    have hind : (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (weightDensity γ [] x)) =
        (unitCube n).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ unitCube n <;> simp [hx]
    rw [hind]; exact Convex.logConcave_indicator (convex_unitCube n) 1
  | append_singleton l p ih =>
    have hmul : (fun x ↦ ENNReal.ofReal (weightDensity γ (l ++ [p]) x)) =
        (fun x ↦ ENNReal.ofReal (weightDensity γ l x)) *
          (fun x ↦ ENNReal.ofReal (Real.exp (- surrogateLoss γ (barycenterQuery γ l) p x))) := by
      ext x; rw [Pi.mul_apply, weightDensity_append_singleton,
        ENNReal.ofReal_mul (weightDensity_nonneg γ l x)]
    rw [hmul]; exact ih.mul (TauCeti.logConcave_ofReal_exp_iff.mpr
      (convexOn_surrogateLoss γ (barycenterQuery γ l) p).neg)

theorem isProbabilityDensity_probDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    InformationTheory.IsProbabilityDensity (probDensity γ cs) := by
  have hpos := totalMass_pos γ cs; rw [InformationTheory.isProbabilityDensity_iff]
  refine ⟨fun x ↦ div_nonneg (weightDensity_nonneg γ cs x) hpos.le,
    (integrable_weightDensity γ cs).div_const (totalMass γ cs), ?_⟩
  rw [probDensity_def, integral_div, ← totalMass_def, div_self hpos.ne']

/-- Every round's normalized weight density `p_t = w_t / W_t` is a log-concave probability
density on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLogConcaveDensity_probDensity {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) :
    MeasureTheory.IsLogConcaveDensity (probDensity γ cs) := by
  rw [MeasureTheory.isLogConcaveDensity_iff]; refine ⟨isProbabilityDensity_probDensity γ cs, ?_⟩
  have hmul : (fun x ↦ ENNReal.ofReal (probDensity γ cs x)) =
      (fun x ↦ ENNReal.ofReal (weightDensity γ cs x)) *
        (fun _ ↦ ENNReal.ofReal (totalMass γ cs)⁻¹) := by
    ext x; rw [Pi.mul_apply, probDensity_apply, div_eq_mul_inv,
      ENNReal.ofReal_mul (weightDensity_nonneg γ cs x)]
  rw [hmul]; exact (logConcave_weightDensity γ cs).mul (TauCeti.logConcave_const _)

/-! ### Total-mass shrinkage via Grünbaum's inequality -/

/-- Universal Grünbaum shrinkage factor `ρ = 1 - (1 - e⁻¹) e⁻¹ < 1`. -/
noncomputable def grunbaumShrinkage : ℝ := 1 - (1 - Real.exp (-1)) * Real.exp (-1)
theorem grunbaumShrinkage_def :
    grunbaumShrinkage = 1 - (1 - Real.exp (-1)) * Real.exp (-1) := by rfl

theorem grunbaumShrinkage_pos : 0 < grunbaumShrinkage := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsq : grunbaumShrinkage - Real.exp (-1) = (1 - Real.exp (-1)) ^ 2 := by
    rw [grunbaumShrinkage_def]; ring
  linarith [Real.exp_pos (-1), sq_pos_of_pos (sub_pos.mpr h1)]

theorem grunbaumShrinkage_lt_one : grunbaumShrinkage < 1 := by
  rw [grunbaumShrinkage_def]
  linarith [mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)))
    (Real.exp_pos (-1))]

/-- On every round with `γ > 0`, the total mass shrinks by at least the universal constant factor
`grunbaumShrinkage < 1`. -/
theorem totalMass_append_singleton_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (cs : List (ItemPair n)) (p : ItemPair n) :
    totalMass γ (cs ++ [p]) ≤ grunbaumShrinkage * totalMass γ cs := by
  set π := barycenterQuery γ cs; obtain ⟨_, _, hprec⟩ := orderedPairOf_spec π p
  set i := (orderedPairOf π p).1; set j := (orderedPairOf π p).2
  let H : Set (EuclideanSpace ℝ (Fin n)) := {x | x i ≤ x j}
  have hH_meas : MeasurableSet H := (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).measurableSet
  have hgrun : Real.exp (-1) ≤ ∫ x in H, probDensity γ cs x :=
    grunbaum_coord_le (isLogConcaveDensity_probDensity γ cs) (coordSortQuery_le_of_precedes hprec)
  have hp_prob := isProbabilityDensity_probDensity γ cs
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      probDensity γ cs x * Real.exp (- surrogateLoss γ π p x) ≤
        probDensity γ cs x - (1 - Real.exp (-1)) * H.indicator (probDensity γ cs) x := fun x ↦ by
    have hp_nn : 0 ≤ probDensity γ cs x := hp_prob.nonneg x
    by_cases hx : x ∈ H
    · have hzij : 0 ≤ x j - x i := sub_nonneg.mpr hx
      have hloss : 1 ≤ surrogateLoss γ π p x := by
        rw [surrogateLoss_apply]
        exact le_max_of_le_left (by linarith [show 0 ≤ γ * (n : ℝ) * (x j - x i) by positivity])
      rw [indicator_of_mem hx, show probDensity γ cs x - (1 - Real.exp (-1)) * probDensity γ cs x =
        probDensity γ cs x * Real.exp (-1) by ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hloss)) hp_nn
    · rw [indicator_of_notMem hx, mul_zero, sub_zero]
      exact mul_le_of_le_one_right hp_nn
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (surrogateLoss_nonneg γ π p x)))
  have heq_fn : (fun x ↦ probDensity γ cs x * Real.exp (- surrogateLoss γ π p x)) =
      fun x ↦ weightDensity γ (cs ++ [p]) x / totalMass γ cs := by
    ext x; rw [probDensity_apply, weightDensity_append_singleton, div_mul_eq_mul_div]
  have hint_lhs : Integrable
      (fun x ↦ probDensity γ cs x * Real.exp (- surrogateLoss γ π p x)) volume := by
    rw [heq_fn]; exact (integrable_weightDensity γ (cs ++ [p])).div_const _
  have hint_ind : Integrable (H.indicator (probDensity γ cs)) volume :=
    (integrable_indicator_iff hH_meas).mpr hp_prob.integrable.integrableOn
  have hint_rhs : Integrable
      (fun x ↦ probDensity γ cs x - (1 - Real.exp (-1)) * H.indicator (probDensity γ cs) x)
      volume := hp_prob.integrable.sub (hint_ind.const_mul _)
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  rw [heq_fn, integral_div, ← totalMass_def,
    integral_sub hp_prob.integrable (hint_ind.const_mul _), hp_prob.integral_eq_one,
    integral_const_mul, integral_indicator hH_meas] at hint_le
  have he1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  refine (div_le_iff₀ (totalMass_pos γ cs)).mp ?_
  rw [grunbaumShrinkage_def]; linarith [mul_le_mul_of_nonneg_left hgrun he1]

/-- After `cs.length` counterexamples with `γ > 0`, the total mass is at most
`grunbaumShrinkage ^ cs.length`. -/
theorem totalMass_le_pow {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (cs : List (ItemPair n)) :
    totalMass γ cs ≤ grunbaumShrinkage ^ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp
  | append_singleton l p ih =>
    rw [List.length_append, List.length_singleton, pow_add, pow_one, mul_comm]
    exact (totalMass_append_singleton_le hγ l p).trans
      (mul_le_mul_of_nonneg_left ih grunbaumShrinkage_pos.le)

/-! ### Expected surrogate loss on the target cell and Jensen lower bound -/

private lemma ae_mem_rankingCell_cellUniformMeasure {n : ℕ} (target : Equiv.Perm (Fin n)) :
    ∀ᵐ x ∂(cellUniformMeasure target), x ∈ rankingCell target := by
  rw [ae_iff, cellUniformMeasure_def, smul_apply,
    Measure.restrict_apply' (measurableSet_rankingCell target)]
  have hempty : {a | a ∉ rankingCell target} ∩ rankingCell target = ∅ :=
    Set.compl_inter_self (rankingCell target)
  rw [hempty, measure_empty, smul_zero]

private lemma integrable_cellUniformMeasure_of_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) (target : Equiv.Perm (Fin n)) :
    Integrable f (cellUniformMeasure target) := by
  rw [cellUniformMeasure_def]
  exact ((hf.continuousOn.integrableOn_compact (isCompact_unitCube n)).mono_set
    (rankingCell_subset_unitCube target)).smul_measure (ENNReal.natCast_ne_top _)

/-- On a truthful counterexample round (`IsTruthfulPair π target p`) with `γ > 0`, the expected
surrogate loss under the uniform distribution on `rankingCell target` is at most `1 / γ`. -/
theorem expected_surrogateLoss_truthful_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {π target : Equiv.Perm (Fin n)} {p : ItemPair n} (ht : IsTruthfulPair π target p) :
    ∫ x, surrogateLoss γ π p x ∂(cellUniformMeasure target) ≤ 1 / γ := by
  obtain ⟨hne, hp_eq, hπij⟩ := orderedPairOf_spec π p
  set i := (orderedPairOf π p).1; set j := (orderedPairOf π p).2
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnot_agrees : ¬ AgreesOnPair π target (mkItemPair hne) := by
    rw [hp_eq]; exact isTruthfulPair_iff.mp ht
  have hji : Precedes target j i := (not_precedes_iff_of_ne hne).mp fun htij ↦
    hnot_agrees ((agreesOnPair_mkItemPair hne).mpr ⟨fun _ ↦ htij, fun _ ↦ hπij⟩)
  let s : ℝ := 1 / (γ * (n : ℝ)); let S : Set (EuclideanSpace ℝ (Fin n)) := {x | x i - x j ≤ s}
  have hS_meas : MeasurableSet S :=
    (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)) continuous_const).measurableSet
  have hae : ∀ᵐ x ∂(cellUniformMeasure target),
      surrogateLoss γ π p x ≤ S.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_mem_rankingCell_cellUniformMeasure target] with x hx
    have hlt : x j < x i := (mem_rankingCell_iff_precedes.mp hx).2 hji; rw [surrogateLoss_apply]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      exact max_le (by linarith [mul_neg_of_pos_of_neg (mul_pos hγ hn_pos) (sub_neg.mpr hlt)])
        zero_le_one
    · rw [indicator_of_notMem hxS]
      have hmul : 1 < γ * (n : ℝ) * (x i - x j) :=
        (show 1 = γ * (n : ℝ) * s by dsimp [s]; field_simp).trans_lt
          (mul_lt_mul_of_pos_left (not_le.mp hxS) (mul_pos hγ hn_pos))
      exact max_le (by linarith) le_rfl
  have hint_loss := integrable_cellUniformMeasure_of_continuous (continuous_surrogateLoss γ π p)
    target
  have hint_ind : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) (cellUniformMeasure target) :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const (hs := measure_ne_top _ _))
  calc ∫ x, surrogateLoss γ π p x ∂(cellUniformMeasure target)
    _ ≤ ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(cellUniformMeasure target) :=
      integral_mono_ae hint_loss hint_ind hae
    _ = (cellUniformMeasure target).real S := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ (n : ℝ) * s := cellUniformMeasure_diff_le target hji (by dsimp [s]; positivity)
    _ = 1 / γ := by dsimp [s]; field_simp

/-- On an untruthful counterexample round (`IsUntruthfulPair π target p`) with `γ > 0`, the
surrogate loss throughout `rankingCell target` equals `1 + γ n (x_j - x_i) ≤ 1 + γ n`, so its
expectation under `cellUniformMeasure target` is at most `1 + γ n`. -/
theorem expected_surrogateLoss_untruthful_le {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {π target : Equiv.Perm (Fin n)} {p : ItemPair n} (hu : IsUntruthfulPair π target p) :
    ∫ x, surrogateLoss γ π p x ∂(cellUniformMeasure target) ≤ 1 + γ * (n : ℝ) := by
  obtain ⟨hne, hp_eq, hπij⟩ := orderedPairOf_spec π p
  set i := (orderedPairOf π p).1; set j := (orderedPairOf π p).2
  have hagrees : AgreesOnPair π target (mkItemPair hne) := by
    rw [hp_eq]; exact isUntruthfulPair_iff.mp hu
  have htij : Precedes target i j := ((agreesOnPair_mkItemPair hne).mp hagrees).mp hπij
  have hae : ∀ᵐ x ∂(cellUniformMeasure target),
      surrogateLoss γ π p x ≤ 1 + γ * (n : ℝ) := by
    filter_upwards [ae_mem_rankingCell_cellUniformMeasure target] with x hx
    obtain ⟨hcube, hord⟩ := mem_rankingCell_iff_precedes.mp hx
    have hdiff_pos : 0 < x j - x i := sub_pos.mpr (hord htij)
    have hdiff_le : x j - x i ≤ 1 := by linarith [(hcube i).1, (hcube j).2]
    rw [surrogateLoss_apply, max_eq_left (by positivity)]
    linarith [mul_le_of_le_one_right (show 0 ≤ γ * (n : ℝ) by positivity) hdiff_le]
  have hint_loss := integrable_cellUniformMeasure_of_continuous (continuous_surrogateLoss γ π p)
    target
  exact (integral_mono_ae hint_loss (integrable_const _) hae).trans_eq (by simp)

/-- Mass `M_T = ∫_{𝒞_{target}} w_T(x) dx` of the weight density inside the target ranking cell. -/
noncomputable def targetCellMass {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (target : Equiv.Perm (Fin n)) : ℝ := ∫ x in rankingCell target, weightDensity γ cs x
theorem targetCellMass_def {n : ℕ} (γ : ℝ) (cs : List (ItemPair n)) (target : Equiv.Perm (Fin n)) :
    targetCellMass γ cs target = ∫ x in rankingCell target, weightDensity γ cs x := by rfl
theorem targetCellMass_le_totalMass {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (target : Equiv.Perm (Fin n)) : targetCellMass γ cs target ≤ totalMass γ cs := by
  rw [targetCellMass_def, totalMass_eq_setIntegral_unitCube]
  exact setIntegral_mono_set (integrable_weightDensity γ cs).integrableOn
    (Filter.Eventually.of_forall (weightDensity_nonneg γ cs))
    (Filter.Eventually.of_forall (rankingCell_subset_unitCube target))

private lemma targetCellMass_ge_exp_neg_integral {n : ℕ} (γ : ℝ) (cs : List (ItemPair n))
    (target : Equiv.Perm (Fin n)) :
    ((n.factorial : ℝ))⁻¹ *
        Real.exp (- ∫ x, cumLossAux γ [] cs x ∂(cellUniformMeasure target)) ≤
      targetCellMass γ cs target := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ - cumLossAux γ [] cs x
  have hf_cont : Continuous f := (continuous_cumLossAux γ [] cs).neg
  have hjensen := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ ↦ trivial)
    (integrable_cellUniformMeasure_of_continuous hf_cont target)
    (integrable_cellUniformMeasure_of_continuous (Real.continuous_exp.comp hf_cont) target)
  have hcongr : ∫ x, Real.exp (f x) ∂(cellUniformMeasure target) =
      ∫ x, weightDensity γ cs x ∂(cellUniformMeasure target) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_rankingCell_cellUniformMeasure target] with x hx
    rw [weightDensity_eq_indicator_exp, indicator_of_mem (rankingCell_subset_unitCube target hx)]
  change Real.exp (∫ x, f x ∂(cellUniformMeasure target)) ≤
    ∫ x, Real.exp (f x) ∂(cellUniformMeasure target) at hjensen
  rw [integral_neg (cumLossAux γ [] cs), hcongr,
    integral_cellUniformMeasure target (weightDensity γ cs)] at hjensen
  have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact (mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hfac_pos.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul, targetCellMass_def])
private lemma integral_cumLossAux_le_along_history {n T : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {target : Equiv.Perm (Fin n)} {O : CounterexampleOracle n}
    {qs : List (Equiv.Perm (Fin n))} {cs : List (ItemPair n)}
    (h : counterexampleHistory (barycenterQuery γ) O T = some (qs, cs)) :
    ∫ x, cumLossAux γ [] cs x ∂(cellUniformMeasure target) ≤ (T : ℝ) / γ +
      (untruthfulCount target
        (List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs cs) : ℝ) *
        (1 + γ * (n : ℝ)) := by
  induction T generalizing qs cs with
  | zero =>
    simp only [counterexampleHistory_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp [cumLossAux]
  | succ t ih =>
    simp only [counterexampleHistory_succ] at h
    cases ht : counterexampleHistory (barycenterQuery γ) O t with
    | none => simp [ht] at h
    | some pair =>
      rcases pair with ⟨qs₀, cs₀⟩; simp only [ht] at h; set π := barycenterQuery γ cs₀
      cases hO_step : O qs₀ π with
      | correct => simp [hO_step] at h
      | counterexample p =>
        simp only [hO_step, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨hlenQ, hlenC, _, _⟩ := counterexampleHistory_eq_some_spec ht
        have hih := ih ht
        have hadd_fn : cumLossAux γ [] (cs₀ ++ [p]) =
            fun x ↦ cumLossAux γ [] cs₀ x + surrogateLoss γ π p x := by
          ext x; simpa [cumLossAux] using cumLossAux_append γ [] cs₀ [p] x
        rw [hadd_fn, integral_add
            (integrable_cellUniformMeasure_of_continuous (continuous_cumLossAux γ [] cs₀) target)
            (integrable_cellUniformMeasure_of_continuous (continuous_surrogateLoss γ π p) target),
          List.zipWith_append (hlenQ.trans hlenC.symm), List.zipWith_cons_cons,
          List.zipWith_nil_right, untruthfulCount_append]
        by_cases htruth : IsTruthfulPair π target p
        · have hstep_le := expected_surrogateLoss_truthful_le hγ htruth
          rw [untruthfulCount_cons_of_isTruthfulPair htruth, untruthfulCount_nil,
            add_zero, Nat.cast_add, Nat.cast_one, add_div]; linarith
        · have huntruth : IsUntruthfulPair π target p := not_isTruthfulPair_iff.mp htruth
          have hstep_le := expected_surrogateLoss_untruthful_le hγ huntruth
          have hinv_pos : 0 < 1 / γ := div_pos one_pos hγ
          rw [untruthfulCount_cons_of_isUntruthfulPair huntruth, untruthfulCount_nil, add_zero,
            Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, add_div, add_mul, one_mul]
          linarith

/-- Along any `T`-round counterexample trajectory of `barycenterQuery γ` (with `γ > 0`) against
an admissible `k`-lie oracle for `target`, the mass of `weightDensity γ cs` on
`rankingCell target` is at least `(n!)⁻¹ exp(-T / γ - k (1 + γ n))`. -/
theorem targetCellMass_ge_along_history {n k T : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {target : Equiv.Perm (Fin n)} {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O)
    {qs : List (Equiv.Perm (Fin n))} {cs : List (ItemPair n)}
    (h : counterexampleHistory (barycenterQuery γ) O T = some (qs, cs)) :
    ((n.factorial : ℝ))⁻¹ * Real.exp (- (T : ℝ) / γ - (k : ℝ) * (1 + γ * (n : ℝ))) ≤
      targetCellMass γ cs target := by
  have hu_le : (untruthfulCount target
      (List.zipWith (fun π p ↦ (π, OracleReply.counterexample p)) qs cs) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast untruthfulCount_zipWith_le_of_counterexampleHistory hO h
  have hint_le := (integral_cumLossAux_le_along_history hγ h).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hu_le (by positivity)) _)
  have hexp_le : Real.exp (- (T : ℝ) / γ - (k : ℝ) * (1 + γ * (n : ℝ))) ≤
      Real.exp (- ∫ x, cumLossAux γ [] cs x ∂(cellUniformMeasure target)) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  exact (mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (targetCellMass_ge_exp_neg_integral γ cs target)

/-! ### Deterministic `k`-oblivious learner and `O(n log n + n k)` upper bound -/

/-- Universal step-size parameter `γ = 2 / (-log ρ) > 0` satisfying `1 / γ = (-log ρ) / 2`. -/
noncomputable def barycenterGamma : ℝ := 2 / (- Real.log grunbaumShrinkage)
theorem barycenterGamma_def : barycenterGamma = 2 / (- Real.log grunbaumShrinkage) := by rfl
theorem neg_log_grunbaumShrinkage_pos : 0 < - Real.log grunbaumShrinkage :=
  neg_pos.mpr (Real.log_neg grunbaumShrinkage_pos grunbaumShrinkage_lt_one)
theorem barycenterGamma_pos : 0 < barycenterGamma := div_pos two_pos neg_log_grunbaumShrinkage_pos
theorem one_lt_barycenterGamma : 1 < barycenterGamma := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsq : grunbaumShrinkage - Real.exp (-1) = (1 - Real.exp (-1)) ^ 2 := by
    rw [grunbaumShrinkage_def]; ring
  have hrho_gt : Real.exp (-1) < grunbaumShrinkage := by linarith [sq_pos_of_pos (sub_pos.mpr h1)]
  have hlog_gt : -1 < Real.log grunbaumShrinkage := by
    simpa using Real.log_lt_log (Real.exp_pos (-1)) hrho_gt
  rw [barycenterGamma_def, one_lt_div neg_log_grunbaumShrinkage_pos]; linarith

/-- Deterministic `k`-oblivious proper learner for arbitrary rankings on `Fin n`. -/
noncomputable def arbitraryRankingLearner {n : ℕ} : DetLearner n := barycenterQuery barycenterGamma
theorem arbitraryRankingLearner_def {n : ℕ} :
    (arbitraryRankingLearner : DetLearner n) = barycenterQuery barycenterGamma := by rfl

private lemma log_factorial_le_mul_log (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (by exact_mod_cast Nat.factorial_le_pow n)).trans_eq (Real.log_pow (n : ℝ) n)
private lemma mul_log_self_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn))
private lemma counterexample_rounds_le_arbitraryRankingLearner {n k T : ℕ}
    {target : Equiv.Perm (Fin n)} {O : CounterexampleOracle n} (hO : IsAdmissibleOracle k target O)
    {qs : List (Equiv.Perm (Fin n))} {cs : List (ItemPair n)}
    (h : counterexampleHistory arbitraryRankingLearner O T = some (qs, cs)) :
    (T : ℝ) ≤ barycenterGamma ^ 2 *
      ((n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ)) := by
  rw [arbitraryRankingLearner_def] at h
  obtain ⟨_, hlenC, _, _⟩ := counterexampleHistory_eq_some_spec h
  have hhigh : totalMass barycenterGamma cs ≤ grunbaumShrinkage ^ T := by
    rw [← hlenC]; exact totalMass_le_pow barycenterGamma_pos cs
  have hineq := ((targetCellMass_ge_along_history barycenterGamma_pos hO h).trans
    (targetCellMass_le_totalMass barycenterGamma cs target)).trans hhigh
  have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlog_le := Real.log_le_log (mul_pos (inv_pos.mpr hfac_pos) (Real.exp_pos _)) hineq
  rw [Real.log_mul (inv_ne_zero hfac_pos.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
    Real.log_pow] at hlog_le
  set α := - Real.log grunbaumShrinkage; have hα_pos : 0 < α := neg_log_grunbaumShrinkage_pos
  have hγ_eq : barycenterGamma = 2 / α := barycenterGamma_def
  have hdiv_eq : (T : ℝ) / barycenterGamma = (α / 2) * (T : ℝ) := by rw [hγ_eq]; field_simp
  have hlog_rho : (T : ℝ) * Real.log grunbaumShrinkage = - (α * (T : ℝ)) := by dsimp [α]; ring
  rw [neg_div, hdiv_eq, hlog_rho] at hlog_le
  have hαT : (α / 2) * (T : ℝ) ≤
      Real.log (n.factorial : ℝ) + (k : ℝ) * (1 + barycenterGamma * (n : ℝ)) := by linarith
  have h1 : Real.log (n.factorial : ℝ) ≤ barycenterGamma * ((n : ℝ) * Real.log (n : ℝ)) :=
    (log_factorial_le_mul_log n).trans
      (by simpa using mul_le_mul_of_nonneg_right one_lt_barycenterGamma.le (mul_log_self_nonneg n))
  have h1g : 1 + barycenterGamma * (n : ℝ) ≤ barycenterGamma * ((n : ℝ) + 1) := by
    linarith [one_lt_barycenterGamma]
  have h2 : (k : ℝ) * (1 + barycenterGamma * (n : ℝ)) ≤
      barycenterGamma * (((n : ℝ) + 1) * (k : ℝ)) :=
    (mul_le_mul_of_nonneg_left h1g (Nat.cast_nonneg k)).trans_eq (by ring)
  have hrhs_le : Real.log (n.factorial : ℝ) + (k : ℝ) * (1 + barycenterGamma * (n : ℝ)) ≤
      barycenterGamma * ((n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ)) := by
    rw [mul_add]; linarith
  have hmul := mul_le_mul_of_nonneg_left (hαT.trans hrhs_le) (div_nonneg zero_le_two hα_pos.le)
  have hlhs_simp : (2 / α) * ((α / 2) * (T : ℝ)) = (T : ℝ) := by field_simp [hα_pos.ne']
  rw [hlhs_simp, ← hγ_eq, ← mul_assoc, ← sq] at hmul; exact hmul

/-- Deterministic `O(n log n + n k)` upper bound for learning arbitrary rankings from
counterexamples against any `k`-lie oracle without knowing `k`. -/
theorem arbitrary_rankings_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∀ k : ℕ, worstCaseDetQueries (Set.univ : Set (Equiv.Perm (Fin n))) k
        arbitraryRankingLearner ≤
        ENNReal.ofReal (C * ((n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ)) + 1)) ∧
      (2 ≤ n → ∀ k : ℕ, worstCaseDetQueries (Set.univ : Set (Equiv.Perm (Fin n))) k
        arbitraryRankingLearner ≤
        ENNReal.ofReal (C * ((n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * (k : ℝ)))) := by
  let C₀ : ℝ := barycenterGamma ^ 2; have hC₀_pos : 0 < C₀ := sq_pos_of_pos barycenterGamma_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₂ : ℝ := 1 / (2 * Real.log 2); have hc₂_pos : 0 < c₂ := by positivity
  let C : ℝ := 2 * C₀ + c₂; refine ⟨C, by positivity, fun n ↦ ?_⟩
  have hA_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := mul_log_self_nonneg n
  have hbase : ∀ k : ℕ, worstCaseDetQueries (Set.univ : Set (Equiv.Perm (Fin n))) k
      arbitraryRankingLearner ≤
      ENNReal.ofReal (C₀ * ((n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ)) + 1) := by
    intro k; rw [worstCaseDetQueries_le_iff]; intro target _ O hO
    exact queryCount_le_add_one_of_counterexample_bound (by positivity) fun T qs cs h ↦
      counterexample_rounds_le_arbitraryRankingLearner hO h
  refine ⟨fun k ↦ (hbase k).trans (ENNReal.ofReal_le_ofReal ?_),
    fun hn2 k ↦ (hbase k).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hD_nn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) + ((n : ℝ) + 1) * (k : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_right (show C₀ ≤ C by dsimp [C]; linarith) hD_nn]
  · set A : ℝ := (n : ℝ) * Real.log (n : ℝ); set B : ℝ := (n : ℝ) * (k : ℝ)
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hA_ge : 2 * Real.log 2 ≤ A :=
      mul_le_mul hn2_r (Real.log_le_log two_pos hn2_r) hlog2_pos.le (by positivity)
    have hone_le : 1 ≤ c₂ * A := (show 1 = c₂ * (2 * Real.log 2) by dsimp [c₂]; field_simp).trans_le
      (mul_le_mul_of_nonneg_left hA_ge hc₂_pos.le)
    have hn1k : ((n : ℝ) + 1) * (k : ℝ) ≤ 2 * B := by
      have h1n := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (n : ℝ)) (Nat.cast_nonneg k)
      dsimp [B]; linarith
    have hm1 : C₀ * (((n : ℝ) + 1) * (k : ℝ)) ≤ 2 * C₀ * B :=
      (mul_le_mul_of_nonneg_left hn1k hC₀_pos.le).trans_eq (by ring)
    have hm2 : (C₀ + c₂) * A ≤ C * A :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hA_nn
    have hm3 : 2 * C₀ * B ≤ C * B :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by dsimp [B]; positivity)
    rw [mul_add, mul_add]; linarith [add_mul C₀ c₂ A]

end Papers.arxiv_2608_21579
