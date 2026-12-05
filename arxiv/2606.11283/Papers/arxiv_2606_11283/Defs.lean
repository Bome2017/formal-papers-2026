module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Private Synthetic Data Generation (arXiv:2606.11283)

Core definitions from Section 2 (Preliminaries), Section 5 (Semirings and objective), and
Appendix A.4 of Ghazi, Guzmán, Kamath, Knop, Kumar, and Manurangsi, *Fixed-Parameter Tractability
of Private Synthetic Data Generation* (`arXiv:2606.11283`).

## Main definitions

* `Domain`, `Dataset`, `BoolQuery`, `boolToReal`: Boolean hypercube `{0, 1}^d`, datasets, and
  counting queries.
* `queryAvg`, `listQueryAvg`, `histEval`, `IsFracHist`, `empiricalHist`: dataset averages,
  fractional histograms on the simplex `Δ_D`, and empirical histograms.
* `queryError`, `listQueryError`, `expectedQueryError`, `expectedListQueryError`: `ℓ∞` synthetic
  data error and expected error for `PMF` mechanisms.
* `flipCoord`, `scope`, `incidenceGraph`: query scope (Definition, `main.tex:358`) and bipartite
  incidence graph `G(F)` (Definition, `main.tex:377`).
* `TreeDecomposition`, `NiceTreeDecomposition`, `treewidth`: canonical treewidth carriers from
  `CslibFrontier`.
* `DifferentiallyPrivate`, `HammingAdjacent`, `MeasureDP`: discrete (`PMF`) and measure-theoretic
  `(ε, δ)`-differential privacy.
* `MaxPlus`, `semiringObj`: commutative semiring objective (`main.tex:562`), instantiated on the
  max-plus algebra `(ℝ ∪ {-∞}, max, +, -∞, 0)` and sum-product algebra `(ℝ≥0, +, ·, 0, 1)`.
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Domain, Datasets, Histograms, and Queries -/

/-- The Boolean hypercube data domain `D = {0, 1}^d`. -/
abbrev Domain (d : ℕ) : Type := Fin d → Bool

/-- A dataset of `n` records in `D = {0, 1}^d`. -/
abbrev Dataset (n d : ℕ) : Type := Fin n → Domain d

/-- A Boolean counting query `f : {0, 1}^d → {0, 1}`. -/
abbrev BoolQuery (d : ℕ) : Type := Domain d → Bool

/-- Indicator conversion of a Boolean value to `{0, 1} ⊆ ℝ`. -/
@[expose] def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem boolToReal_false : boolToReal false = 0 := rfl

@[simp] theorem boolToReal_true : boolToReal true = 1 := rfl

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num [boolToReal]

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num [boolToReal]

theorem boolToReal_mem_Icc (b : Bool) : boolToReal b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨boolToReal_nonneg b, boolToReal_le_one b⟩

/-- Average value `f(X) = (1 / n) ∑_{i=1}^n f(x_i)` of a Boolean query on a dataset. -/
noncomputable def queryAvg {n d : ℕ} (f : BoolQuery d) (X : Dataset n d) : ℝ :=
  (∑ i : Fin n, boolToReal (f (X i))) / n

theorem queryAvg_eq_sum_div {n d : ℕ} (f : BoolQuery d) (X : Dataset n d) :
    queryAvg f X = (∑ i : Fin n, boolToReal (f (X i))) / n := by rfl

/-- Average value of a Boolean query on a variable-length list dataset `X ∈ D*`. -/
noncomputable def listQueryAvg {d : ℕ} (f : BoolQuery d) (X : List (Domain d)) : ℝ :=
  (X.map (fun x ↦ boolToReal (f x))).sum / X.length

theorem listQueryAvg_eq_sum_div {d : ℕ} (f : BoolQuery d) (X : List (Domain d)) :
    listQueryAvg f X = (X.map (fun x ↦ boolToReal (f x))).sum / X.length := by rfl

theorem queryAvg_nonneg {n d : ℕ} (f : BoolQuery d) (X : Dataset n d) :
    0 ≤ queryAvg f X := by
  unfold queryAvg
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ boolToReal_nonneg _) (Nat.cast_nonneg n)

theorem queryAvg_le_one {n d : ℕ} (f : BoolQuery d) (X : Dataset n d) :
    queryAvg f X ≤ 1 := by
  unfold queryAvg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    calc ∑ i : Fin n, boolToReal (f (X i))
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ boolToReal_le_one _
      _ = n := by simp

theorem listQueryAvg_nonneg {d : ℕ} (f : BoolQuery d) (X : List (Domain d)) :
    0 ≤ listQueryAvg f X := by
  unfold listQueryAvg
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact boolToReal_nonneg _

private theorem list_sum_boolToReal_le_length {d : ℕ} (f : BoolQuery d) (L : List (Domain d)) :
    (L.map (fun x ↦ boolToReal (f x))).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [boolToReal_le_one (f a)]

theorem listQueryAvg_le_one {d : ℕ} (f : BoolQuery d) (X : List (Domain d)) :
    listQueryAvg f X ≤ 1 := by
  unfold listQueryAvg
  rcases Nat.eq_zero_or_pos X.length with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact list_sum_boolToReal_le_length f X

theorem abs_queryAvg_sub_le_one {n m d : ℕ} (f : BoolQuery d)
    (X : Dataset n d) (Y : Dataset m d) :
    |queryAvg f X - queryAvg f Y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [queryAvg_nonneg f X, queryAvg_le_one f X,
    queryAvg_nonneg f Y, queryAvg_le_one f Y]

theorem abs_queryAvg_sub_listQueryAvg_le_one {n d : ℕ} (f : BoolQuery d)
    (X : Dataset n d) (Y : List (Domain d)) :
    |queryAvg f X - listQueryAvg f Y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [queryAvg_nonneg f X, queryAvg_le_one f X,
    listQueryAvg_nonneg f Y, listQueryAvg_le_one f Y]

/-- Changing a single record of a dataset changes `queryAvg f` by at most `1 / n`. -/
theorem sensitivity_queryAvg {n d : ℕ} (f : BoolQuery d) :
    Cslib.Privacy.Sensitivity (Cslib.Privacy.HammingAdjacent (ι := Fin n) (X := Domain d))
      (queryAvg f) (1 / (n : ℝ)) := by
  classical
  intro X Y hXY
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [queryAvg]
  by_cases hEq : X = Y
  · subst hEq
    simp only [sub_self, abs_zero]
    positivity
  have hex : ∃ i, X i ≠ Y i := by
    by_contra hall
    push Not at hall
    exact hEq (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hY : Y = Function.update X i₀ (Y i₀) := hXY.eq_update hi₀
  rw [hY]
  unfold queryAvg
  rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn),
    ← Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin n, (boolToReal (f (X i)) -
      boolToReal (f (Function.update X i₀ (Y i₀) i))) =
      boolToReal (f (X i₀)) - boolToReal (f (Y i₀)) := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [abs_le]
  constructor <;> linarith [boolToReal_nonneg (f (X i₀)), boolToReal_le_one (f (X i₀)),
    boolToReal_nonneg (f (Y i₀)), boolToReal_le_one (f (Y i₀))]

/-- A real vector `h : Domain d → ℝ` belongs to the fractional histogram simplex `Δ_D`. -/
@[expose] def IsFracHist {d : ℕ} (h : Domain d → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ ∑ x : Domain d, h x = 1

/-- Expected value `⟨f, h⟩ = ∑_{x ∈ D} f(x) · h_x` of a query under a fractional histogram. -/
def histEval {d : ℕ} (f : BoolQuery d) (h : Domain d → ℝ) : ℝ :=
  ∑ x : Domain d, boolToReal (f x) * h x

theorem histEval_eq_sum {d : ℕ} (f : BoolQuery d) (h : Domain d → ℝ) :
    histEval f h = ∑ x : Domain d, boolToReal (f x) * h x := by rfl

/-- Expected value `⟨f, p⟩` of a query under a probability mass function on `Domain d`. -/
noncomputable def pmfQueryEval {d : ℕ} (f : BoolQuery d) (p : PMF (Domain d)) : ℝ :=
  ∑ x : Domain d, (p x).toReal * boolToReal (f x)

theorem pmfQueryEval_eq_sum {d : ℕ} (f : BoolQuery d) (p : PMF (Domain d)) :
    pmfQueryEval f p = ∑ x : Domain d, (p x).toReal * boolToReal (f x) := by rfl

theorem isFracHist_of_pmf {d : ℕ} (p : PMF (Domain d)) :
    IsFracHist (fun x ↦ (p x).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hsum : ∑ x : Domain d, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset (Domain d)), p x ≠ ⊤ := fun x _ ↦ p.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

theorem histEval_of_pmf {d : ℕ} (f : BoolQuery d) (p : PMF (Domain d)) :
    histEval f (fun x ↦ (p x).toReal) = pmfQueryEval f p := by
  unfold histEval pmfQueryEval
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem histEval_nonneg {d : ℕ} (f : BoolQuery d) {h : Domain d → ℝ} (hh : IsFracHist h) :
    0 ≤ histEval f h :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (boolToReal_nonneg _) (hh.1 x)

theorem histEval_le_one {d : ℕ} (f : BoolQuery d) {h : Domain d → ℝ} (hh : IsFracHist h) :
    histEval f h ≤ 1 := by
  calc histEval f h
      ≤ ∑ x : Domain d, 1 * h x :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (boolToReal_le_one _) (hh.1 x)
    _ = 1 := by simp [hh.2]

/-- Empirical histogram `h^X` of a dataset `X : Dataset n d`. -/
noncomputable def empiricalHist {n d : ℕ} (X : Dataset n d) (x : Domain d) : ℝ :=
  (∑ i : Fin n, if X i = x then (1 : ℝ) else 0) / n

theorem isFracHist_empiricalHist {n d : ℕ} (hn : 0 < n) (X : Dataset n d) :
    IsFracHist (empiricalHist X) := by
  refine ⟨fun x ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
    (Nat.cast_nonneg n), ?_⟩
  unfold empiricalHist
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ i : Fin n, (∑ x : Domain d, if X i = x then (1 : ℝ) else 0) = 1 := fun i ↦ by
    simp
  simp [hinner, hn.ne']

theorem histEval_empiricalHist {n d : ℕ} (f : BoolQuery d) (X : Dataset n d) :
    histEval f (empiricalHist X) = queryAvg f X := by
  unfold histEval empiricalHist queryAvg
  simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Maximum (`ℓ∞`) query error between two fixed-size datasets on a finite query family `F`. -/
noncomputable def queryError {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : Dataset m d) : ℝ :=
  ((Finset.univ.sup (α := ℝ≥0) fun q : ι ↦
    Real.toNNReal |queryAvg (F q) X - queryAvg (F q) Y|) : ℝ)

/-- Maximum (`ℓ∞`) query error between a dataset `X` and a list synthetic dataset `Y`. -/
noncomputable def listQueryError {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : List (Domain d)) : ℝ :=
  ((Finset.univ.sup (α := ℝ≥0) fun q : ι ↦
    Real.toNNReal |queryAvg (F q) X - listQueryAvg (F q) Y|) : ℝ)

theorem queryError_nonneg {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : Dataset m d) :
    0 ≤ queryError F X Y := by
  unfold queryError
  exact NNReal.coe_nonneg _

theorem listQueryError_nonneg {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : List (Domain d)) :
    0 ≤ listQueryError F X Y := by
  unfold listQueryError
  exact NNReal.coe_nonneg _

theorem abs_sub_le_queryError {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : Dataset m d) (q : ι) :
    |queryAvg (F q) X - queryAvg (F q) Y| ≤ queryError F X Y := by
  unfold queryError
  have hle : Real.toNNReal |queryAvg (F q) X - queryAvg (F q) Y| ≤
      Finset.univ.sup (α := ℝ≥0) fun r : ι ↦
        Real.toNNReal |queryAvg (F r) X - queryAvg (F r) Y| :=
    Finset.le_sup (α := ℝ≥0)
      (f := fun r : ι ↦ Real.toNNReal |queryAvg (F r) X - queryAvg (F r) Y|) (Finset.mem_univ q)
  have hcoe : ((Real.toNNReal |queryAvg (F q) X - queryAvg (F q) Y|) : ℝ) ≤
      ((Finset.univ.sup (α := ℝ≥0) fun r : ι ↦
        Real.toNNReal |queryAvg (F r) X - queryAvg (F r) Y|) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

theorem abs_sub_le_listQueryError {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : List (Domain d)) (q : ι) :
    |queryAvg (F q) X - listQueryAvg (F q) Y| ≤ listQueryError F X Y := by
  unfold listQueryError
  have hle : Real.toNNReal |queryAvg (F q) X - listQueryAvg (F q) Y| ≤
      Finset.univ.sup (α := ℝ≥0) fun r : ι ↦
        Real.toNNReal |queryAvg (F r) X - listQueryAvg (F r) Y| :=
    Finset.le_sup (α := ℝ≥0)
      (f := fun r : ι ↦ Real.toNNReal |queryAvg (F r) X - listQueryAvg (F r) Y|) (Finset.mem_univ q)
  have hcoe : ((Real.toNNReal |queryAvg (F q) X - listQueryAvg (F q) Y|) : ℝ) ≤
      ((Finset.univ.sup (α := ℝ≥0) fun r : ι ↦
        Real.toNNReal |queryAvg (F r) X - listQueryAvg (F r) Y|) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

theorem queryError_le_iff {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : Dataset m d) {r : ℝ} (hr : 0 ≤ r) :
    queryError F X Y ≤ r ↔ ∀ q : ι, |queryAvg (F q) X - queryAvg (F q) Y| ≤ r := by
  constructor
  · intro h q
    exact (abs_sub_le_queryError F X Y q).trans h
  · intro h
    unfold queryError
    rw [← Real.coe_toNNReal r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro q _
    exact Real.toNNReal_le_toNNReal (h q)

theorem listQueryError_le_iff {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : List (Domain d)) {r : ℝ} (hr : 0 ≤ r) :
    listQueryError F X Y ≤ r ↔ ∀ q : ι, |queryAvg (F q) X - listQueryAvg (F q) Y| ≤ r := by
  constructor
  · intro h q
    exact (abs_sub_le_listQueryError F X Y q).trans h
  · intro h
    unfold listQueryError
    rw [← Real.coe_toNNReal r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro q _
    exact Real.toNNReal_le_toNNReal (h q)

theorem queryError_le_one {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : Dataset m d) :
    queryError F X Y ≤ 1 :=
  (queryError_le_iff F X Y zero_le_one).mpr fun q ↦ abs_queryAvg_sub_le_one (F q) X Y

theorem listQueryError_le_one {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (Y : List (Domain d)) :
    listQueryError F X Y ≤ 1 :=
  (listQueryError_le_iff F X Y zero_le_one).mpr fun q ↦
    abs_queryAvg_sub_listQueryAvg_le_one (F q) X Y

/-- Expected `ℓ∞` error `E[max_{f ∈ F} |f(X) - f(X̂)|]` of a `PMF`-valued synthetic data
mechanism outputting fixed-size datasets. -/
noncomputable def expectedQueryError {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Dataset m d)) : ℝ :=
  ∑ Y : Dataset m d, (p Y).toReal * queryError F X Y

theorem expectedQueryError_eq_sum {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Dataset m d)) :
    expectedQueryError F X p = ∑ Y : Dataset m d, (p Y).toReal * queryError F X Y := by rfl

theorem expectedQueryError_nonneg {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Dataset m d)) :
    0 ≤ expectedQueryError F X p :=
  Finset.sum_nonneg fun Y _ ↦ mul_nonneg ENNReal.toReal_nonneg (queryError_nonneg F X Y)

theorem expectedQueryError_le_one {ι : Type*} [Fintype ι] {n m d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (Dataset m d)) :
    expectedQueryError F X p ≤ 1 := by
  rw [expectedQueryError_eq_sum]
  calc ∑ Y : Dataset m d, (p Y).toReal * queryError F X Y
      ≤ ∑ Y : Dataset m d, (p Y).toReal * 1 :=
        Finset.sum_le_sum fun Y _ ↦ mul_le_mul_of_nonneg_left (queryError_le_one F X Y)
          ENNReal.toReal_nonneg
    _ = 1 := by
        simp only [mul_one]
        have h1 : ∑ Y : Dataset m d, p Y = 1 := by simpa [tsum_fintype] using p.tsum_coe
        rw [← ENNReal.toReal_sum (fun Y _ ↦ p.apply_ne_top Y), h1, ENNReal.toReal_one]

/-- Expected `ℓ∞` error of a `PMF`-valued mechanism outputting variable-length list datasets. -/
noncomputable def expectedListQueryError {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (List (Domain d))) : ℝ :=
  ∑' Y : List (Domain d), (p Y).toReal * listQueryError F X Y

theorem expectedListQueryError_eq_tsum {ι : Type*} [Fintype ι] {n d : ℕ}
    (F : ι → BoolQuery d) (X : Dataset n d) (p : PMF (List (Domain d))) :
    expectedListQueryError F X p =
      ∑' Y : List (Domain d), (p Y).toReal * listQueryError F X Y := by rfl

/-! ### Scope, Incidence Graph, and Treewidth (Section 2) -/

/-- Flip the `i`-th coordinate of a Boolean vector `x ∈ {0, 1}^d`, denoted `x^{\oplus i}`. -/
@[expose] def flipCoord {d : ℕ} (x : Domain d) (i : Fin d) : Domain d :=
  Function.update x i (!x i)

@[simp] theorem flipCoord_self {d : ℕ} (x : Domain d) (i : Fin d) :
    flipCoord x i i = !x i := by
  simp [flipCoord]

@[simp] theorem flipCoord_of_ne {d : ℕ} (x : Domain d) {i j : Fin d} (h : j ≠ i) :
    flipCoord x i j = x j := by
  simp [flipCoord, Function.update_of_ne h]

@[simp] theorem flipCoord_involutive {d : ℕ} (x : Domain d) (i : Fin d) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [flipCoord]
  · simp [flipCoord, hj]

/-- Scope of a Boolean function `f : {0, 1}^d → {0, 1}`: the set of coordinates on which `f`
depends (Definition, `main.tex:358-362`). -/
noncomputable def scope {d : ℕ} (f : BoolQuery d) : Finset (Fin d) :=
  by classical exact Finset.univ.filter fun i ↦ ∃ x : Domain d, f x ≠ f (flipCoord x i)

theorem mem_scope {d : ℕ} {f : BoolQuery d} {i : Fin d} :
    i ∈ scope f ↔ ∃ x : Domain d, f x ≠ f (flipCoord x i) := by
  classical
  simp [scope]

/-- A Boolean function depends only on coordinates in its scope (`main.tex:363-368`). -/
theorem eq_of_eqOn_scope {d : ℕ} {f : BoolQuery d} {x y : Domain d}
    (h : ∀ i ∈ scope f, x i = y i) : f x = f y := by
  classical
  have hgen : ∀ (S : Finset (Fin d)) (u v : Domain d),
      (∀ i, i ∉ S → u i = v i) → (∀ i ∈ S, i ∉ scope f) → f u = f v := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u v huv _
      congr 1
      ext i
      exact huv i (Finset.notMem_empty i)
    | @insert a s ha ih =>
      intro u v huv hns
      have hna : a ∉ scope f := hns a (Finset.mem_insert_self a s)
      have hflip : ∀ w : Domain d, f w = f (flipCoord w a) := by
        intro w
        by_contra hne
        exact hna (mem_scope.mpr ⟨w, hne⟩)
      have hstep : f u = f (Function.update u a (v a)) := by
        by_cases heq : u a = v a
        · rw [← heq, Function.update_eq_self]
        · have hnot : v a = !u a := by
            cases hua : u a <;> cases hva : v a <;>
              first | rfl | exact absurd (hua.trans hva.symm) heq
          rw [hnot]
          exact hflip u
      rw [hstep]
      refine ih (Function.update u a (v a)) v ?_ (fun i hi ↦ hns i (Finset.mem_insert_of_mem hi))
      intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]
        refine huv i ?_
        rw [Finset.mem_insert]
        push Not
        exact ⟨hia, hi⟩
  refine hgen (Finset.univ \ scope f) x y ?_ ?_
  · intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hi
    exact h i hi
  · intro i hi
    exact (Finset.mem_sdiff.mp hi).2

/-- The bipartite incidence graph `G(F) = ([d], F, {{i, f} : i ∈ scope[f]})` of a query family
(Definition, `main.tex:377-379`). -/
def incidenceGraph {ι : Type*} {d : ℕ} (F : ι → BoolQuery d) : SimpleGraph (Fin d ⊕ ι) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr q => i ∈ scope (F q)
    | Sum.inr q, Sum.inl i => i ∈ scope (F q)
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp] theorem incidenceGraph_adj_inl_inr {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (i : Fin d) (q : ι) :
    (incidenceGraph F).Adj (Sum.inl i) (Sum.inr q) ↔ i ∈ scope (F q) := Iff.rfl

@[simp] theorem incidenceGraph_adj_inr_inl {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (q : ι) (i : Fin d) :
    (incidenceGraph F).Adj (Sum.inr q) (Sum.inl i) ↔ i ∈ scope (F q) := Iff.rfl

@[simp] theorem incidenceGraph_adj_inl_inl {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (i j : Fin d) :
    ¬(incidenceGraph F).Adj (Sum.inl i) (Sum.inl j) := id

@[simp] theorem incidenceGraph_adj_inr_inr {ι : Type*} {d : ℕ} (F : ι → BoolQuery d)
    (q r : ι) :
    ¬(incidenceGraph F).Adj (Sum.inr q) (Sum.inr r) := id

/-- Tree decompositions (Definition, `main.tex:382-392`), reusing `CslibFrontier`. -/
abbrev TreeDecomposition {V : Type*} (G : SimpleGraph V) (ι : Type*) : Type _ :=
  SimpleGraph.TreeDecomposition G ι

/-- Nice tree decompositions (Definition, `main.tex:567-574`), reusing `CslibFrontier`. -/
abbrev NiceTreeDecomposition {V : Type*} (G : SimpleGraph V) [DecidableEq V] : Type _ :=
  SimpleGraph.NiceTreeDecomposition G

/-- Treewidth of a graph (Definition, `main.tex:391`), reusing `CslibFrontier`. -/
noncomputable abbrev treewidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  SimpleGraph.treewidth G

/-- Treewidth `tw(F)` of a query family's incidence graph (`main.tex:394`). -/
noncomputable abbrev familyTreewidth {ι : Type*} {d : ℕ} (F : ι → BoolQuery d) : ℕ :=
  SimpleGraph.treewidth (incidenceGraph F)

/-! ### Differential Privacy (Section 2 & Appendix A.1) -/

/-- Discrete `(ε, δ)`-differential privacy for `PMF`-valued mechanisms, reusing `CslibFrontier`. -/
abbrev DifferentiallyPrivate {D R : Type*}
    (Adj : D → D → Prop) (M : D → PMF R) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  Cslib.Privacy.DifferentiallyPrivate Adj M ε δ

/-- Substitution neighborhood `X ≃ X'` (`HammingAdjacent`), reusing `CslibFrontier`. -/
abbrev HammingAdjacent {ι X : Type*} (x y : ι → X) : Prop :=
  Cslib.Privacy.HammingAdjacent x y

/-- Measure-theoretic `(ε, δ)`-differential privacy for continuous mechanisms
(Section 2, `main.tex:318-322`). -/
@[expose] def MeasureDP {D O : Type*} [MeasurableSpace O]
    (Adj : D → D → Prop) (M : D → MeasureTheory.Measure O) (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ⦃X X' : D⦄, Adj X X' → ∀ E : Set O, MeasurableSet E →
    M X E ≤ ENNReal.ofReal (Real.exp ε) * M X' E + δ

/-! ### Commutative Semirings and Unified Objective (Section 5 & Appendix A.4) -/

/-- The max-plus commutative semiring `(ℝ ∪ {-∞}, max, +, -∞, 0)` (Appendix A.4,
`main.tex:1118`). -/
@[ext]
structure MaxPlus where
  /-- Underlying value in `WithBot ℝ`, where `⊥` represents `-∞`. -/
  val : WithBot ℝ

/-- Embed a real number into the max-plus semiring. -/
@[expose] def toMaxPlus (r : ℝ) : MaxPlus := ⟨(r : WithBot ℝ)⟩

instance : Zero MaxPlus where zero := ⟨⊥⟩
instance : One MaxPlus where one := ⟨(0 : ℝ)⟩
noncomputable instance : Add MaxPlus where add a b := ⟨max a.val b.val⟩
noncomputable instance : Mul MaxPlus where mul a b := ⟨a.val + b.val⟩

noncomputable instance : CommSemiring MaxPlus where
  add_assoc a b c := MaxPlus.ext (max_assoc a.val b.val c.val)
  zero_add a := MaxPlus.ext (max_eq_right bot_le)
  add_zero a := MaxPlus.ext (max_eq_left bot_le)
  add_comm a b := MaxPlus.ext (max_comm a.val b.val)
  nsmul := nsmulRec
  mul_assoc a b c := MaxPlus.ext (add_assoc a.val b.val c.val)
  one_mul a := MaxPlus.ext (zero_add a.val)
  mul_one a := MaxPlus.ext (add_zero a.val)
  mul_comm a b := MaxPlus.ext (add_comm a.val b.val)
  zero_mul a := MaxPlus.ext (WithBot.bot_add a.val)
  mul_zero a := MaxPlus.ext (WithBot.add_bot a.val)
  left_distrib a b c := MaxPlus.ext (by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    cases va with
    | bot => exact (WithBot.bot_add _).trans (max_eq_left bot_le).symm
    | coe x =>
      cases vb with
      | bot =>
        change ((x : WithBot ℝ) + max ⊥ vc) = max ((x : WithBot ℝ) + ⊥) ((x : WithBot ℝ) + vc)
        rw [max_eq_right bot_le, WithBot.add_bot, max_eq_right bot_le]
      | coe y =>
        cases vc with
        | bot =>
          change ((x : WithBot ℝ) + max (y : WithBot ℝ) ⊥) =
            max ((x : WithBot ℝ) + (y : WithBot ℝ)) ((x : WithBot ℝ) + ⊥)
          rw [max_eq_left bot_le, WithBot.add_bot, max_eq_left bot_le]
        | coe z =>
          change ((x : WithBot ℝ) + max (y : WithBot ℝ) (z : WithBot ℝ)) =
            max ((x : WithBot ℝ) + (y : WithBot ℝ)) ((x : WithBot ℝ) + (z : WithBot ℝ))
          rw [← WithBot.coe_max, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
            ← WithBot.coe_max, add_max])
  right_distrib a b c := MaxPlus.ext (by
    cases a with | mk va =>
    cases b with | mk vb =>
    cases c with | mk vc =>
    cases vc with
    | bot =>
      change (max va vb + ⊥) = max (va + ⊥) (vb + ⊥)
      rw [WithBot.add_bot, WithBot.add_bot, WithBot.add_bot, max_self]
    | coe z =>
      cases va with
      | bot =>
        change (max ⊥ vb + (z : WithBot ℝ)) = max (⊥ + (z : WithBot ℝ)) (vb + (z : WithBot ℝ))
        rw [max_eq_right bot_le, WithBot.bot_add, max_eq_right bot_le]
      | coe x =>
        cases vb with
        | bot =>
          change (max (x : WithBot ℝ) ⊥ + (z : WithBot ℝ)) =
            max ((x : WithBot ℝ) + (z : WithBot ℝ)) (⊥ + (z : WithBot ℝ))
          rw [max_eq_left bot_le, WithBot.bot_add, max_eq_left bot_le]
        | coe y =>
          change (max (x : WithBot ℝ) (y : WithBot ℝ) + (z : WithBot ℝ)) =
            max ((x : WithBot ℝ) + (z : WithBot ℝ)) ((y : WithBot ℝ) + (z : WithBot ℝ))
          rw [← WithBot.coe_max, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
            ← WithBot.coe_max, max_add])

@[simp] theorem toMaxPlus_add_eq_max (a b : ℝ) :
    toMaxPlus a + toMaxPlus b = toMaxPlus (max a b) := by
  apply MaxPlus.ext
  exact (WithBot.coe_max a b).symm

@[simp] theorem toMaxPlus_mul_eq_add (a b : ℝ) :
    toMaxPlus a * toMaxPlus b = toMaxPlus (a + b) :=
  MaxPlus.ext (WithBot.coe_add a b).symm

@[simp] theorem toMaxPlus_zero_eq_one : toMaxPlus 0 = (1 : MaxPlus) := rfl

theorem toMaxPlus_injective : Function.Injective toMaxPlus := by
  intro a b h
  have hv := congrArg MaxPlus.val h
  exact WithBot.coe_injective hv

/-- Unified semiring objective `⨁_{x ∈ {0, 1}^d} ⨂_{f ∈ F} ψ(z_f · f(x))`
(`main.tex:562`). -/
def semiringObj {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) : K :=
  ∑ x : Domain d, ∏ q : ι, ψ (z q * boolToReal (F q x))

theorem semiringObj_eq_sum_prod {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) :
    semiringObj F z ψ = ∑ x : Domain d, ∏ q : ι, ψ (z q * boolToReal (F q x)) := by rfl

/-- Specialization of `semiringObj` to the sum-product semiring `(ℝ≥0, +, ·, 0, 1)` recovers the
Gibbs partition function `∑_x ∏_f exp(z_f f(x))`. -/
theorem semiringObj_sumProduct {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) :
    ((semiringObj F z (fun r ↦ Real.toNNReal (Real.exp r)) : ℝ≥0) : ℝ) =
      ∑ x : Domain d, ∏ q : ι, Real.exp (z q * boolToReal (F q x)) := by
  unfold semiringObj
  push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- Specialization of `semiringObj` to the max-plus semiring computes
`max_{x ∈ {0, 1}^d} ∑_{f ∈ F} z_f f(x)`. -/
theorem semiringObj_maxPlus {ι : Type*} [Fintype ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) :
    semiringObj F z toMaxPlus =
      toMaxPlus (Finset.univ.sup' Finset.univ_nonempty
        fun x : Domain d ↦ ∑ q : ι, z q * boolToReal (F q x)) := by
  unfold semiringObj
  have hprod : ∀ x : Domain d,
      (∏ q : ι, toMaxPlus (z q * boolToReal (F q x))) =
        toMaxPlus (∑ q : ι, z q * boolToReal (F q x)) := by
    intro x
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, toMaxPlus_mul_eq_add]
  simp_rw [hprod]
  have hsum : ∀ (S : Finset (Domain d)) (hS : S.Nonempty) (g : Domain d → ℝ),
      (∑ x ∈ S, toMaxPlus (g x)) = toMaxPlus (S.sup' hS g) := by
    intro S hS g
    induction hS using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a s ha hs ih =>
      rw [Finset.sum_cons, Finset.sup'_cons hs, ih, toMaxPlus_add_eq_max]
  exact hsum Finset.univ Finset.univ_nonempty _

end Papers.arxiv_2606_11283
