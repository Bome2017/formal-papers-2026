module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Chen, "A Quantum/Classical Example
   Oracle Separation for Making Things Up", arXiv:2608.11648, https://arxiv.org/abs/2608.11648.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11648.Preliminaries
public import Papers.arxiv_2608_11648.Pseudoperiod
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Dual-Oracle Query Trees and Ideal-World Coupling

This module establishes the information-theoretic core of the classical-example lower bound in
Section 4.2 of `arXiv:2608.11648`, proved unconditionally under standard Lean axioms:

* **Adaptive dual-oracle query trees** (`DualQueryTree n α`): models deterministic adaptive
  algorithms with classical query access to both `f` (strictly stronger than `SAMPLE(D_f)`,
  Footnote 6 of `main.tex:476`) and the base oracle `g`.
* **TV lower bound via Lemma 2.1** (`tvDistPMF_inducedDist_ge_of_knownSet`): for any generator
  distribution `D`, target `f`, and known input set `K`,
  `TV(D, D_f) ≥ 1 - #K / 2^n - Pr_{(x*, y*) ∼ D}[x* ∉ K ∧ y* = f x*]`.
* **Ideal-World Coupling** (`PairFree`, `prob_freshGuess_avg_le`): whenever a run's touched
  vertices are `a`-pair-free (`∀ u ∈ S, u + a ∉ S`), the Real World `(g, pasFun g a)` and Ideal
  World `(g, h)` assign identical execution probabilities, and any fresh guess `x* ∉ fVisited`
  matches `pasFun g a x*` with probability at most `2⁻ⁿ`. Averaging over uniform `a ≠ 0` bounds
  the fresh-guess probability by `2⁻ⁿ + (q_s + q_g + 1).choose 2 / (2^n - 1)`.
* **Cleve-style period-finding lower bound** (`cleve_period_finding_lower_bound`): any
  `(q_f, q_g)`-query classical algorithm recovers a random nonzero period `a` with probability at
  most `(1 + (q_f + q_g).choose 2) / (2^n - 1)`, forcing `Ω(2^(n / 2))` queries (`main.tex:476`).
-/

public section

namespace Papers.arxiv_2608_11648

open Finset
open Cslib Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Adaptive Dual-Oracle Query Trees -/

/-- A deterministic adaptive decision tree making classical oracle queries to `f` (representing
`SAMPLE(D_f)` or full classical query access to `f`, which is strictly stronger) and `g` (the
auxiliary oracle `𝒲`). -/
inductive DualQueryTree (n : ℕ) (α : Type*) where
  | done (out : α) : DualQueryTree n α
  | queryF (x : BitString n) (next : BitString n → DualQueryTree n α) : DualQueryTree n α
  | queryG (w : BitString n) (next : BitString n → DualQueryTree n α) : DualQueryTree n α

namespace DualQueryTree

/-- Evaluate a `DualQueryTree` against concrete oracle functions `(f, g)`. -/
def eval {n : ℕ} {α : Type*} :
    DualQueryTree n α → (BitString n → BitString n) → (BitString n → BitString n) → α
  | .done out, _, _ => out
  | .queryF x next, f, g => (next (f x)).eval f g
  | .queryG w next, f, g => (next (g w)).eval f g

/-- Maximum number of `f`-queries along any branch of a `DualQueryTree`. -/
def fQueries {n : ℕ} {α : Type*} : DualQueryTree n α → ℕ
  | .done _ => 0
  | .queryF _ next => 1 + (univ : Finset (BitString n)).sup (fun y ↦ (next y).fQueries)
  | .queryG _ next => (univ : Finset (BitString n)).sup (fun y ↦ (next y).fQueries)

/-- Maximum number of `g`-queries along any branch of a `DualQueryTree`. -/
def gQueries {n : ℕ} {α : Type*} : DualQueryTree n α → ℕ
  | .done _ => 0
  | .queryF _ next => (univ : Finset (BitString n)).sup (fun y ↦ (next y).gQueries)
  | .queryG _ next => 1 + (univ : Finset (BitString n)).sup (fun y ↦ (next y).gQueries)

/-- A leaf tree `.done out` makes zero `f`-queries. -/
theorem fQueries_done {n : ℕ} {α : Type*} (out : α) :
    (DualQueryTree.done (n := n) out).fQueries = 0 := by rfl

/-- A leaf tree `.done out` makes zero `g`-queries. -/
theorem gQueries_done {n : ℕ} {α : Type*} (out : α) :
    (DualQueryTree.done (n := n) out).gQueries = 0 := by rfl

/-- The set of inputs queried to `f` during execution on `(f, g)`. -/
def fVisited {n : ℕ} {α : Type*} :
    DualQueryTree n α → (BitString n → BitString n) → (BitString n → BitString n) →
      Finset (BitString n)
  | .done _, _, _ => ∅
  | .queryF x next, f, g => insert x ((next (f x)).fVisited f g)
  | .queryG w next, f, g => (next (g w)).fVisited f g

/-- The set of inputs queried to `g` during execution on `(f, g)`. -/
def gVisited {n : ℕ} {α : Type*} :
    DualQueryTree n α → (BitString n → BitString n) → (BitString n → BitString n) →
      Finset (BitString n)
  | .done _, _, _ => ∅
  | .queryF x next, f, g => (next (f x)).gVisited f g
  | .queryG w next, f, g => insert w ((next (g w)).gVisited f g)

/-- The number of visited `f`-inputs is at most `T.fQueries`. -/
theorem card_fVisited_le {n : ℕ} {α : Type*} (T : DualQueryTree n α)
    (f g : BitString n → BitString n) :
    (T.fVisited f g).card ≤ T.fQueries := by
  induction T with
  | done _ => simp [fVisited, fQueries]
  | queryF x next ih =>
    simp only [fVisited, fQueries]
    calc (insert x ((next (f x)).fVisited f g)).card
        ≤ ((next (f x)).fVisited f g).card + 1 := Finset.card_insert_le _ _
      _ ≤ (next (f x)).fQueries + 1 := Nat.add_le_add_right (ih (f x)) 1
      _ ≤ (univ : Finset (BitString n)).sup (fun y ↦ (next y).fQueries) + 1 :=
          Nat.add_le_add_right
            (Finset.le_sup (f := fun y ↦ (next y).fQueries) (Finset.mem_univ (f x))) 1
      _ = 1 + (univ : Finset (BitString n)).sup (fun y ↦ (next y).fQueries) := Nat.add_comm _ _
  | queryG w next ih =>
    simp only [fVisited, fQueries]
    exact le_trans (ih (g w))
      (Finset.le_sup (f := fun y ↦ (next y).fQueries) (Finset.mem_univ (g w)))

/-- The number of visited `g`-inputs is at most `T.gQueries`. -/
theorem card_gVisited_le {n : ℕ} {α : Type*} (T : DualQueryTree n α)
    (f g : BitString n → BitString n) :
    (T.gVisited f g).card ≤ T.gQueries := by
  induction T with
  | done _ => simp [gVisited, gQueries]
  | queryF x next ih =>
    simp only [gVisited, gQueries]
    exact le_trans (ih (f x))
      (Finset.le_sup (f := fun y ↦ (next y).gQueries) (Finset.mem_univ (f x)))
  | queryG w next ih =>
    simp only [gVisited, gQueries]
    calc (insert w ((next (g w)).gVisited f g)).card
        ≤ ((next (g w)).gVisited f g).card + 1 := Finset.card_insert_le _ _
      _ ≤ (next (g w)).gQueries + 1 := Nat.add_le_add_right (ih (g w)) 1
      _ ≤ (univ : Finset (BitString n)).sup (fun y ↦ (next y).gQueries) + 1 :=
          Nat.add_le_add_right
            (Finset.le_sup (f := fun y ↦ (next y).gQueries) (Finset.mem_univ (g w))) 1
      _ = 1 + (univ : Finset (BitString n)).sup (fun y ↦ (next y).gQueries) := Nat.add_comm _ _

/-- If `T.fQueries = 0`, then `T` makes no `f`-queries on any execution. -/
theorem fVisited_eq_empty_of_fQueries_zero {n : ℕ} {α : Type*} {T : DualQueryTree n α}
    (h0 : T.fQueries = 0) (f g : BitString n → BitString n) :
    T.fVisited f g = ∅ := by
  have hc := T.card_fVisited_le f g
  rw [h0] at hc
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)

/-- Sequential composition of dual-oracle query trees. -/
def bind {n : ℕ} {α β : Type*} :
    DualQueryTree n α → (α → DualQueryTree n β) → DualQueryTree n β
  | .done a, k => k a
  | .queryF x next, k => .queryF x fun y ↦ (next y).bind k
  | .queryG w next, k => .queryG w fun y ↦ (next y).bind k

/-- Evaluating `T.bind k` equals evaluating `k (T.eval f g)`. -/
theorem eval_bind {n : ℕ} {α β : Type*} (T : DualQueryTree n α) (k : α → DualQueryTree n β)
    (f g : BitString n → BitString n) :
    (T.bind k).eval f g = (k (T.eval f g)).eval f g := by
  induction T with
  | done _ => rfl
  | queryF x next ih => exact ih (f x)
  | queryG w next ih => exact ih (g w)

/-- Visited `f`-inputs of `T.bind k` are the union of those of `T` and `k (T.eval f g)`. -/
theorem fVisited_bind {n : ℕ} {α β : Type*} (T : DualQueryTree n α) (k : α → DualQueryTree n β)
    (f g : BitString n → BitString n) :
    (T.bind k).fVisited f g = T.fVisited f g ∪ (k (T.eval f g)).fVisited f g := by
  induction T with
  | done _ => simp [bind, fVisited, eval]
  | queryF x next ih => simp [bind, fVisited, eval, ih (f x), Finset.insert_union]
  | queryG w next ih => exact ih (g w)

/-- `fQueries` bound for `T.bind k`. -/
theorem fQueries_bind_le {n : ℕ} {α β : Type*} (T : DualQueryTree n α)
    (k : α → DualQueryTree n β) {q : ℕ} (hk : ∀ a, (k a).fQueries ≤ q) :
    (T.bind k).fQueries ≤ T.fQueries + q := by
  induction T with
  | done a => simpa [bind, fQueries] using hk a
  | queryF x next ih =>
    simp only [bind, fQueries]
    have hsup : (univ : Finset (BitString n)).sup (fun y ↦ ((next y).bind k).fQueries) ≤
        (univ : Finset (BitString n)).sup (fun y ↦ (next y).fQueries) + q := by
      refine Finset.sup_le fun y _ ↦ le_trans (ih y) ?_
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun z ↦ (next z).fQueries) (Finset.mem_univ y)) q
    omega
  | queryG w next ih =>
    simp only [bind, fQueries]
    refine Finset.sup_le fun y _ ↦ le_trans (ih y) ?_
    exact Nat.add_le_add_right
      (Finset.le_sup (f := fun z ↦ (next z).fQueries) (Finset.mem_univ y)) q

/-- `gQueries` bound for `T.bind k`. -/
theorem gQueries_bind_le {n : ℕ} {α β : Type*} (T : DualQueryTree n α)
    (k : α → DualQueryTree n β) {q : ℕ} (hk : ∀ a, (k a).gQueries ≤ q) :
    (T.bind k).gQueries ≤ T.gQueries + q := by
  induction T with
  | done a => simpa [bind, gQueries] using hk a
  | queryF x next ih =>
    simp only [bind, gQueries]
    refine Finset.sup_le fun y _ ↦ le_trans (ih y) ?_
    exact Nat.add_le_add_right
      (Finset.le_sup (f := fun z ↦ (next z).gQueries) (Finset.mem_univ y)) q
  | queryG w next ih =>
    simp only [bind, gQueries]
    have hsup : (univ : Finset (BitString n)).sup (fun y ↦ ((next y).bind k).gQueries) ≤
        (univ : Finset (BitString n)).sup (fun y ↦ (next y).gQueries) + q := by
      refine Finset.sup_le fun y _ ↦ le_trans (ih y) ?_
      exact Nat.add_le_add_right
        (Finset.le_sup (f := fun z ↦ (next z).gQueries) (Finset.mem_univ y)) q
    omega

/-- Query `f` on a fixed list of inputs `xs : List (BitString n)` and return the labeled examples
`(x, f x)`. Used to embed non-adaptive `SAMPLE(D_f)` access into `DualQueryTree`. -/
def queryFList {n : ℕ} : List (BitString n) → DualQueryTree n (List (BitString n × BitString n))
  | [] => .done []
  | x :: xs => .queryF x fun y ↦ (queryFList xs).bind fun rest ↦ .done ((x, y) :: rest)

/-- `queryFList xs` evaluates to `xs.map fun x ↦ (x, f x)`. -/
theorem eval_queryFList {n : ℕ} (xs : List (BitString n)) (f g : BitString n → BitString n) :
    (queryFList xs).eval f g = xs.map fun x ↦ (x, f x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [queryFList, eval, eval_bind, ih]

/-- `queryFList xs` makes at most `xs.length` queries to `f`. -/
theorem fQueries_queryFList_le {n : ℕ} (xs : List (BitString n)) :
    (queryFList xs).fQueries ≤ xs.length := by
  induction xs with
  | nil => simp [queryFList, fQueries]
  | cons x xs ih =>
    simp only [queryFList, fQueries, List.length_cons]
    have hsup : (univ : Finset (BitString n)).sup
        (fun y ↦ ((queryFList xs).bind fun rest ↦ .done ((x, y) :: rest)).fQueries) ≤
        xs.length := by
      refine Finset.sup_le fun y _ ↦ ?_
      have hb := fQueries_bind_le (queryFList xs) (fun rest ↦ .done ((x, y) :: rest))
        (q := 0) (fun _ ↦ le_rfl)
      omega
    omega

/-- `queryFList xs` makes `0` queries to `g`. -/
theorem gQueries_queryFList {n : ℕ} (xs : List (BitString n)) :
    (queryFList xs).gQueries = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [queryFList, gQueries]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun y _ ↦ ?_)
    have hb := gQueries_bind_le (queryFList xs) (fun rest ↦ .done ((x, y) :: rest))
      (q := 0) (fun _ ↦ le_rfl)
    omega

end DualQueryTree

/-! ### TV Lower Bound from Lemma 2.1 -/

/-- **General TV lower bound via Lemma 2.1** (`main.tex:480-485`): for ANY distribution `D` on
`{0, 1}^n × {0, 1}^n`, ANY target function `f : {0, 1}^n → {0, 1}^n`, and ANY known input set
`K ⊆ {0, 1}^n`,
`TV(D, D_f) ≥ 1 - #K / 2^n - Pr_{(x*, y*) ∼ D}[x* ∉ K ∧ y* = f x*]`. -/
theorem tvDistPMF_inducedDist_ge_of_knownSet {n : ℕ}
    (D : PMF (BitString n × BitString n)) (f : BitString n → BitString n)
    (K : Finset (BitString n)) :
    1 - (#K : ℝ) / (2 : ℝ) ^ n -
      (D.toOuterMeasure {p | p.1 ∉ K ∧ p.2 = f p.1}).toReal ≤
    tvDistPMF D (inducedDist f) := by
  rw [tvDistPMF_eq_one_sub_sum_min, Fintype.sum_prod_type]
  have hinner (x : BitString n) :
      (∑ y : BitString n, min (D (x, y)).toReal (inducedDist f (x, y)).toReal) =
        min (D (x, f x)).toReal ((2 : ℝ) ^ n)⁻¹ := by
    rw [Finset.sum_eq_single (f x)]
    · rw [inducedDist_apply_toReal]; simp
    · intro y _ hy
      rw [inducedDist_apply_toReal, ite_eq_right hy, min_eq_right ENNReal.toReal_nonneg]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (BitString n)))
    (fun x ↦ x ∈ K) (fun x ↦ min (D (x, f x)).toReal ((2 : ℝ) ^ n)⁻¹)).symm
  have hK_le :
      (∑ x ∈ univ.filter (fun x ↦ x ∈ K), min (D (x, f x)).toReal ((2 : ℝ) ^ n)⁻¹) ≤
        (#K : ℝ) / (2 : ℝ) ^ n := by
    calc _ ≤ ∑ _x ∈ univ.filter (fun x ↦ x ∈ K), ((2 : ℝ) ^ n)⁻¹ :=
          Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = (#K : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
          have hf : (univ.filter fun x ↦ x ∈ K) = K := by ext x; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul]
      _ = (#K : ℝ) / (2 : ℝ) ^ n := by rw [div_eq_mul_inv]
  have hnotK_le :
      (∑ x ∈ univ.filter (fun x ↦ x ∉ K), min (D (x, f x)).toReal ((2 : ℝ) ^ n)⁻¹) ≤
        (D.toOuterMeasure {p | p.1 ∉ K ∧ p.2 = f p.1}).toReal := by
    have hsum_eq :
        (D.toOuterMeasure {p | p.1 ∉ K ∧ p.2 = f p.1}).toReal =
          ∑ x ∈ univ.filter (fun x ↦ x ∉ K), (D (x, f x)).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxK : x ∉ K
      · rw [ite_eq_left hxK, Finset.sum_eq_single (f x)]
        · simp [hxK]
        · intro y _ hy
          simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hxK]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hxK]
    rw [hsum_eq]
    exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
  linarith

/-! ### Ideal-World Coupling on `a`-Pair-Free Executions -/

/-- A subset `S ⊆ {0, 1}^n` is `a`-pair-free if no pair `{u, u + a}` lies simultaneously in `S`. -/
def PairFree {n : ℕ} (a : BitString n) (S : Finset (BitString n)) : Prop :=
  ∀ u ∈ S, u + a ∉ S

instance instDecidablePairFree {n : ℕ} (a : BitString n) (S : Finset (BitString n)) :
    Decidable (PairFree a S) :=
  inferInstanceAs (Decidable (∀ u ∈ S, u + a ∉ S))

private theorem PairFree.mono {n : ℕ} {a : BitString n} {S T : Finset (BitString n)}
    (h : PairFree a T) (hsub : S ⊆ T) : PairFree a S :=
  fun u hu hmem ↦ h u (hsub hu) (hsub hmem)

private def RealCompat {n : ℕ} (a : BitString n)
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n)
    (g : BitString n → BitString n) : Prop :=
  (∀ x ∈ domF, pasFun g a x = valF x) ∧ (∀ w ∈ domG, g w = valG w)

private instance instDecidableRealCompat {n : ℕ} (a : BitString n)
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n)
    (g : BitString n → BitString n) :
    Decidable (RealCompat a domF valF domG valG g) :=
  inferInstanceAs (Decidable ((∀ x ∈ domF, pasFun g a x = valF x) ∧
    (∀ w ∈ domG, g w = valG w)))

private def IdealCompat {n : ℕ}
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n)
    (g h : BitString n → BitString n) : Prop :=
  (∀ x ∈ domF, h x = valF x) ∧ (∀ w ∈ domG, g w = valG w)

private instance instDecidableIdealCompat {n : ℕ}
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n)
    (g h : BitString n → BitString n) :
    Decidable (IdealCompat domF valF domG valG g h) :=
  inferInstanceAs (Decidable ((∀ x ∈ domF, h x = valF x) ∧ (∀ w ∈ domG, g w = valG w)))

private theorem card_filter_eq_sum_fiber {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] (P : α → Prop) [DecidablePred P] (v : α → β) :
    #(univ.filter P) = ∑ y : β, #(univ.filter fun a ↦ P a ∧ v a = y) := by
  let _ := Classical.decEq α
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.2.symm.trans (Finset.mem_filter.mp ha₂).2.2)

private theorem prob_eq_of_iff {α β : Type*} [Fintype α] [Fintype β]
    {P₁ P₂ : α → Prop} {Q₁ Q₂ : β → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Q₁] [DecidablePred Q₂]
    {d₁ d₂ : ℝ} (hP : ∀ a, P₁ a ↔ P₂ a) (hQ : ∀ b, Q₁ b ↔ Q₂ b)
    (h : (#(univ.filter P₂) : ℝ) / d₁ = (#(univ.filter Q₂) : ℝ) / d₂) :
    (#(univ.filter P₁) : ℝ) / d₁ = (#(univ.filter Q₁) : ℝ) / d₂ := by
  rw [show univ.filter P₁ = univ.filter P₂ by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hP a,
      show univ.filter Q₁ = univ.filter Q₂ by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hQ b]
  exact h

private theorem prob_le_of_iff {α β : Type*} [Fintype α] [Fintype β]
    {P₁ P₂ : α → Prop} {Q₁ Q₂ : β → Prop}
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred Q₁] [DecidablePred Q₂]
    {c d₁ d₂ : ℝ} (hP : ∀ a, P₁ a ↔ P₂ a) (hQ : ∀ b, Q₁ b ↔ Q₂ b)
    (h : (#(univ.filter P₂) : ℝ) / d₁ ≤ c * ((#(univ.filter Q₂) : ℝ) / d₂)) :
    (#(univ.filter P₁) : ℝ) / d₁ ≤ c * ((#(univ.filter Q₁) : ℝ) / d₂) := by
  rw [show univ.filter P₁ = univ.filter P₂ by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hP a,
      show univ.filter Q₁ = univ.filter Q₂ by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hQ b]
  exact h

private theorem realCompat_insertF_iff {n : ℕ} {a x y : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hx : x ∉ domF) (g : BitString n → BitString n) :
    RealCompat a (insert x domF) (Function.update valF x y) domG valG g ↔
      RealCompat a domF valF domG valG g ∧ pasFun g a x = y := by
  constructor
  · intro h
    refine ⟨⟨fun z hz ↦ ?_, h.2⟩, by simpa using h.1 x (Finset.mem_insert_self x domF)⟩
    have := h.1 z (Finset.mem_insert_of_mem hz)
    rwa [Function.update_of_ne (fun heq : z = x ↦ hx (heq ▸ hz))] at this
  · rintro ⟨h, hxy⟩
    refine ⟨fun z hz ↦ ?_, h.2⟩
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · simpa using hxy
    · rw [Function.update_of_ne (fun heq : z = x ↦ hx (heq ▸ hzF))]
      exact h.1 z hzF

private theorem realCompat_insertG_iff {n : ℕ} {a w y : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hw : w ∉ domG) (g : BitString n → BitString n) :
    RealCompat a domF valF (insert w domG) (Function.update valG w y) g ↔
      RealCompat a domF valF domG valG g ∧ g w = y := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun z hz ↦ ?_⟩, by simpa using h.2 w (Finset.mem_insert_self w domG)⟩
    have := h.2 z (Finset.mem_insert_of_mem hz)
    rwa [Function.update_of_ne (fun heq : z = w ↦ hw (heq ▸ hz))] at this
  · rintro ⟨h, hwy⟩
    refine ⟨h.1, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzG
    · simpa using hwy
    · rw [Function.update_of_ne (fun heq : z = w ↦ hw (heq ▸ hzG))]
      exact h.2 z hzG

private theorem idealCompat_insertF_iff {n : ℕ} {x y : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hx : x ∉ domF) (g h : BitString n → BitString n) :
    IdealCompat (insert x domF) (Function.update valF x y) domG valG g h ↔
      IdealCompat domF valF domG valG g h ∧ h x = y := by
  constructor
  · intro hc
    refine ⟨⟨fun z hz ↦ ?_, hc.2⟩, by simpa using hc.1 x (Finset.mem_insert_self x domF)⟩
    have := hc.1 z (Finset.mem_insert_of_mem hz)
    rwa [Function.update_of_ne (fun heq : z = x ↦ hx (heq ▸ hz))] at this
  · rintro ⟨hc, hxy⟩
    refine ⟨fun z hz ↦ ?_, hc.2⟩
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · simpa using hxy
    · rw [Function.update_of_ne (fun heq : z = x ↦ hx (heq ▸ hzF))]
      exact hc.1 z hzF

private theorem idealCompat_insertG_iff {n : ℕ} {w y : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hw : w ∉ domG) (g h : BitString n → BitString n) :
    IdealCompat domF valF (insert w domG) (Function.update valG w y) g h ↔
      IdealCompat domF valF domG valG g h ∧ g w = y := by
  constructor
  · intro hc
    refine ⟨⟨hc.1, fun z hz ↦ ?_⟩, by simpa using hc.2 w (Finset.mem_insert_self w domG)⟩
    have := hc.2 z (Finset.mem_insert_of_mem hz)
    rwa [Function.update_of_ne (fun heq : z = w ↦ hw (heq ▸ hz))] at this
  · rintro ⟨hc, hwy⟩
    refine ⟨hc.1, fun z hz ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzG
    · simpa using hwy
    · rw [Function.update_of_ne (fun heq : z = w ↦ hw (heq ▸ hzG))]
      exact hc.2 z hzG

/-- Exact count of real-world functions `g` compatible with `(domF, valF, domG, valG)` whenever
`domF ∪ domG` is `a`-pair-free. -/
private theorem card_realCompat_eq {n : ℕ} {a : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hpf : PairFree a (domF ∪ domG)) :
    #(univ.filter fun g : BitString n → BitString n ↦
        RealCompat a domF valF domG valG g) =
      (2 ^ n) ^ (2 ^ n - (domF.card + domG.card)) := by
  let shifted : Finset (BitString n) := domF.image (· + a)
  let C : Finset (BitString n) := domG ∪ shifted
  have hdisj : Disjoint domG shifted := by
    rw [Finset.disjoint_left]
    intro u huG huS
    rcases Finset.mem_image.mp huS with ⟨x, hxF, rfl⟩
    exact hpf x (Finset.mem_union_left _ hxF) (Finset.mem_union_right _ huG)
  have hdisjF : Disjoint domF shifted := by
    rw [Finset.disjoint_left]
    intro u huF huS
    rcases Finset.mem_image.mp huS with ⟨x, hxF, rfl⟩
    exact hpf x (Finset.mem_union_left _ hxF) (Finset.mem_union_left _ huF)
  have hcard_shifted : shifted.card = domF.card :=
    Finset.card_image_of_injective domF fun x y hxy ↦ by
      have := congrArg (· + a) hxy
      simpa [Cslib.BitString.add_cancel_right] using this
  have hcardC : C.card = domF.card + domG.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_shifted, Nat.add_comm]
  have hmem_shifted_iff (u : BitString n) : u ∈ shifted ↔ u + a ∈ domF := by
    simp only [shifted, Finset.mem_image]
    constructor
    · rintro ⟨x, hxF, rfl⟩
      rwa [Cslib.BitString.add_cancel_right]
    · intro h
      exact ⟨u + a, h, Cslib.BitString.add_cancel_right u a⟩
  let g0 (free : {u : BitString n // u ∉ C} → BitString n) (u : BitString n) : BitString n :=
    if huG : u ∈ domG then valG u
    else if huC : u ∉ C then free ⟨u, huC⟩
    else 0
  let build (free : {u : BitString n // u ∉ C} → BitString n) (u : BitString n) : BitString n :=
    if huG : u ∈ domG then valG u
    else if huS : u + a ∈ domF then valF (u + a) + g0 free (u + a)
    else free ⟨u, fun huC ↦ by
      rcases Finset.mem_union.mp huC with h1 | h2
      · exact huG h1
      · exact huS ((hmem_shifted_iff u).mp h2)⟩
  let e : {g : BitString n → BitString n // RealCompat a domF valF domG valG g} ≃
      ({u : BitString n // u ∉ C} → BitString n) :=
    { toFun := fun g u ↦ g.1 u.1
      invFun := fun free ↦ ⟨build free, by
        constructor
        · intro x hxF
          have hx_notS : x ∉ shifted := Finset.disjoint_left.mp hdisjF hxF
          have hxa_notF : x + a ∉ domF := fun h ↦ hx_notS ((hmem_shifted_iff x).mpr h)
          have hxa_notG : x + a ∉ domG := fun h ↦
            hpf x (Finset.mem_union_left _ hxF) (Finset.mem_union_right _ h)
          have hgx : build free x = g0 free x := by
            dsimp only [build, g0]
            by_cases hxG : x ∈ domG
            · rw [dite_eq_left hxG, dite_eq_left hxG]
            · have hxC : x ∉ C := fun h ↦ by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hxG h1
                · exact hx_notS h2
              rw [dite_eq_right hxG, dite_eq_right hxa_notF, dite_eq_right hxG, dite_eq_left hxC]
          have hgxa : build free (x + a) = valF x + g0 free x := by
            dsimp only [build]
            have hxaa : (x + a) + a = x := Cslib.BitString.add_cancel_right x a
            have hxaaF : (x + a) + a ∈ domF := by rwa [hxaa]
            rw [dite_eq_right hxa_notG, dite_eq_left hxaaF, hxaa]
          rw [pasFun_apply, hgx, hgxa, add_comm (valF x), Cslib.BitString.add_cancel_left]
        · intro w hwG
          dsimp only [build]
          exact dite_eq_left hwG⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        funext u
        dsimp only [build]
        by_cases huG : u ∈ domG
        · rw [dite_eq_left huG]
          exact (g.2.2 u huG).symm
        · rw [dite_eq_right huG]
          by_cases huS : u + a ∈ domF
          · rw [dite_eq_left huS]
            have hx_notS : u + a ∉ shifted := Finset.disjoint_left.mp hdisjF huS
            have hg0 : g0 (fun v ↦ g.1 v.1) (u + a) = g.1 (u + a) := by
              dsimp only [g0]
              by_cases hG : u + a ∈ domG
              · rw [dite_eq_left hG]
                exact (g.2.2 (u + a) hG).symm
              · have hC : u + a ∉ C := fun h ↦ by
                  rcases Finset.mem_union.mp h with h1 | h2
                  · exact hG h1
                  · exact hx_notS h2
                rw [dite_eq_right hG, dite_eq_left hC]
            rw [hg0]
            have hpas := g.2.1 (u + a) huS
            rw [pasFun_apply, Cslib.BitString.add_cancel_right] at hpas
            rw [← hpas, add_comm (g.1 (u + a)), Cslib.BitString.add_cancel_right]
          · rw [dite_eq_right huS]
      right_inv := fun free ↦ by
        funext u
        have huG : u.1 ∉ domG := fun h ↦ u.2 (Finset.mem_union_left _ h)
        have huS : u.1 + a ∉ domF := fun h ↦
          u.2 (Finset.mem_union_right _ ((hmem_shifted_iff u.1).mpr h))
        dsimp only [build]
        rw [dite_eq_right huG, dite_eq_right huS] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Cslib.BitString.card,
    Fintype.card_subtype_compl, Fintype.card_coe, Cslib.BitString.card, hcardC]

private theorem card_agree_on_eq {n : ℕ} (dom : Finset (BitString n))
    (val : BitString n → BitString n) :
    #(univ.filter fun g : BitString n → BitString n ↦ ∀ x ∈ dom, g x = val x) =
      (2 ^ n) ^ (2 ^ n - dom.card) := by
  let e : {g : BitString n → BitString n // ∀ x ∈ dom, g x = val x} ≃
      ({x : BitString n // x ∉ dom} → BitString n) :=
    { toFun := fun g x ↦ g.1 x.1
      invFun := fun f ↦ ⟨fun x ↦ if hx : x ∈ dom then val x else f ⟨x, hx⟩,
        fun x hx ↦ dite_eq_left hx⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        funext x
        dsimp only
        split_ifs with hx
        · exact (g.2 x hx).symm
        · rfl
      right_inv := fun f ↦ by
        funext x
        dsimp only
        rw [dite_eq_right x.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Cslib.BitString.card,
    Fintype.card_subtype_compl, Fintype.card_coe, Cslib.BitString.card]

private theorem card_domF_add_domG_le {n : ℕ} {a : BitString n}
    {domF domG : Finset (BitString n)} (hpf : PairFree a (domF ∪ domG)) :
    domF.card + domG.card ≤ 2 ^ n := by
  have hdisj : Disjoint domG (domF.image (· + a)) := by
    rw [Finset.disjoint_left]
    intro u huG huS
    rcases Finset.mem_image.mp huS with ⟨x, hxF, rfl⟩
    exact hpf x (Finset.mem_union_left _ hxF) (Finset.mem_union_right _ huG)
  have himg : (domF.image (· + a)).card = domF.card :=
    Finset.card_image_of_injective domF fun x y hxy ↦ by
      have := congrArg (· + a) hxy
      simpa [Cslib.BitString.add_cancel_right] using this
  calc domF.card + domG.card = (domG ∪ domF.image (· + a)).card := by
        rw [Finset.card_union_of_disjoint hdisj, himg, Nat.add_comm]
    _ ≤ Fintype.card (BitString n) := Finset.card_le_univ _
    _ = 2 ^ n := Cslib.BitString.card

private theorem prob_realCompat_eq_idealCompat {n : ℕ} {a : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hpf : PairFree a (domF ∪ domG)) :
    (#(univ.filter fun g : BitString n → BitString n ↦
        RealCompat a domF valF domG valG g) : ℝ) / ((2 : ℝ) ^ n) ^ (2 ^ n) =
    (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
        IdealCompat domF valF domG valG p.1 p.2) : ℝ) /
      (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
  have hprod :
      #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          IdealCompat domF valF domG valG p.1 p.2) =
        (2 ^ n) ^ (2 ^ n - domG.card) * (2 ^ n) ^ (2 ^ n - domF.card) := by
    have hset :
        (univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            IdealCompat domF valF domG valG p.1 p.2) =
          (univ.filter fun g : BitString n → BitString n ↦ ∀ w ∈ domG, g w = valG w) ×ˢ
            (univ.filter fun h : BitString n → BitString n ↦ ∀ x ∈ domF, h x = valF x) := by
      ext ⟨g, h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      simp only [IdealCompat, and_comm]
    rw [hset, Finset.card_product, card_agree_on_eq, card_agree_on_eq]
  rw [card_realCompat_eq hpf, hprod]
  have hsum_le : domF.card + domG.card ≤ 2 ^ n := card_domF_add_domG_le hpf
  have hpow_ne : ((2 : ℝ) ^ n) ^ (2 ^ n) ≠ 0 := by positivity
  have h1 : ((2 : ℝ) ^ n) ^ (2 ^ n - (domF.card + domG.card)) *
      ((2 : ℝ) ^ n) ^ (domF.card + domG.card) = ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel hsum_le]
  have h2 : ((2 : ℝ) ^ n) ^ (2 ^ n - domG.card) * ((2 : ℝ) ^ n) ^ domG.card =
      ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h3 : ((2 : ℝ) ^ n) ^ (2 ^ n - domF.card) * ((2 : ℝ) ^ n) ^ domF.card =
      ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  push_cast
  rw [div_eq_div_iff hpow_ne (mul_ne_zero hpow_ne hpow_ne)]
  calc ((2 : ℝ) ^ n) ^ (2 ^ n - (domF.card + domG.card)) *
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))
      = ((2 : ℝ) ^ n) ^ (2 ^ n - (domF.card + domG.card)) *
          (((2 : ℝ) ^ n) ^ (2 ^ n - domG.card) * ((2 : ℝ) ^ n) ^ domG.card *
            (((2 : ℝ) ^ n) ^ (2 ^ n - domF.card) * ((2 : ℝ) ^ n) ^ domF.card)) := by
        rw [h2, h3]
    _ = (((2 : ℝ) ^ n) ^ (2 ^ n - (domF.card + domG.card)) *
          ((2 : ℝ) ^ n) ^ (domF.card + domG.card)) *
        (((2 : ℝ) ^ n) ^ (2 ^ n - domG.card) * ((2 : ℝ) ^ n) ^ (2 ^ n - domF.card)) := by
        rw [pow_add]; ring
    _ = ((2 : ℝ) ^ n) ^ (2 ^ n - domG.card) * ((2 : ℝ) ^ n) ^ (2 ^ n - domF.card) *
        ((2 : ℝ) ^ n) ^ (2 ^ n) := by
        rw [h1]; ring

private theorem prob_realCompat_insert_eq {n : ℕ} {a x y : BitString n}
    {domF : Finset (BitString n)} {valF : BitString n → BitString n}
    {domG : Finset (BitString n)} {valG : BitString n → BitString n}
    (hx : x ∉ domF) (hpf : PairFree a (insert x domF ∪ domG)) :
    (#(univ.filter fun g : BitString n → BitString n ↦
        RealCompat a (insert x domF) (Function.update valF x y) domG valG g) : ℝ) /
      ((2 : ℝ) ^ n) ^ (2 ^ n) =
    ((2 : ℝ) ^ n)⁻¹ *
      ((#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          IdealCompat domF valF domG valG p.1 p.2) : ℝ) /
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) := by
  have hpf0 : PairFree a (domF ∪ domG) :=
    hpf.mono (Finset.union_subset_union_left (Finset.subset_insert x domF))
  rw [← prob_realCompat_eq_idealCompat hpf0, card_realCompat_eq hpf, card_realCompat_eq hpf0,
    Finset.card_insert_of_notMem hx]
  have hsum_le : domF.card + 1 + domG.card ≤ 2 ^ n := by
    have := card_domF_add_domG_le hpf
    rwa [Finset.card_insert_of_notMem hx] at this
  have hsub : 2 ^ n - (domF.card + domG.card) = (2 ^ n - (domF.card + 1 + domG.card)) + 1 := by
    omega
  rw [hsub, pow_succ]
  push_cast
  field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- **Structural Ideal-World Coupling (Equality on `PairFree` runs)**: for any `DualQueryTree`,
any extra set function `extra`, and any output predicate `P`, the Real World and Ideal World assign
the exact same probability to `PairFree` executions satisfying `P`. -/
private theorem prob_real_pairFree_eq_ideal {n : ℕ} {α : Type*}
    (T : DualQueryTree n α) (extra : α → Finset (BitString n)) (P : α → Prop)
    [DecidablePred P] (a : BitString n)
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n) :
    (#(univ.filter fun g : BitString n → BitString n ↦
        RealCompat a domF valF domG valG g ∧
        PairFree a (domF ∪ domG ∪ T.fVisited (pasFun g a) g ∪
          T.gVisited (pasFun g a) g ∪ extra (T.eval (pasFun g a) g)) ∧
        P (T.eval (pasFun g a) g)) : ℝ) / ((2 : ℝ) ^ n) ^ (2 ^ n) =
    (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
        IdealCompat domF valF domG valG p.1 p.2 ∧
        PairFree a (domF ∪ domG ∪ T.fVisited p.2 p.1 ∪
          T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1)) ∧
        P (T.eval p.2 p.1)) : ℝ) /
      (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
  induction T generalizing domF valF domG valG with
  | done out =>
    simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval,
      Finset.union_empty]
    by_cases hcond : PairFree a (domF ∪ domG ∪ extra out) ∧ P out
    · have hpf0 : PairFree a (domF ∪ domG) := hcond.1.mono Finset.subset_union_left
      exact prob_eq_of_iff
        (fun _ ↦ by simp only [hcond.1, hcond.2, and_true])
        (fun _ ↦ by simp only [hcond.1, hcond.2, and_true])
        (prob_realCompat_eq_idealCompat (valF := valF) (valG := valG) hpf0)
    · have hL : (univ.filter fun g : BitString n → BitString n ↦
          RealCompat a domF valF domG valG g ∧
          PairFree a (domF ∪ domG ∪ extra out) ∧ P out) = ∅ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun ⟨_, h⟩ ↦ hcond h
      have hR : (univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          IdealCompat domF valF domG valG p.1 p.2 ∧
          PairFree a (domF ∪ domG ∪ extra out) ∧ P out) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun ⟨_, h⟩ ↦ hcond h
      rw [hL, hR]; simp
  | queryF x next ih =>
    by_cases hx : x ∈ domF
    · refine prob_eq_of_iff (fun g ↦ ?_) (fun p ↦ ?_) (ih (valF x) domF valF domG valG)
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hrc ↦ ?_
        rw [hrc.1 x hx, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))]
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hic ↦ ?_
        rw [hic.1 x hx, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))]
    · rw [card_filter_eq_sum_fiber _ (fun g ↦ pasFun g a x),
        card_filter_eq_sum_fiber _ (fun p ↦ p.2 x),
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦
        prob_eq_of_iff (fun g ↦ ?_) (fun p ↦ ?_)
          (ih y (insert x domF) (Function.update valF x y) domG valG)
      · simp only [realCompat_insertF_iff hx, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hrc, hpf, hP⟩, hxy⟩
          rw [hxy] at hpf hP
          refine ⟨⟨hrc, hxy⟩, ?_, hP⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hrc, hxy⟩, hpf, hP⟩
          refine ⟨⟨hrc, ?_, ?_⟩, hxy⟩
          · rw [hxy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hxy]
      · simp only [idealCompat_insertF_iff hx, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hic, hpf, hP⟩, hxy⟩
          rw [hxy] at hpf hP
          refine ⟨⟨hic, hxy⟩, ?_, hP⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hic, hxy⟩, hpf, hP⟩
          refine ⟨⟨hic, ?_, ?_⟩, hxy⟩
          · rw [hxy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hxy]
  | queryG w next ih =>
    by_cases hw : w ∈ domG
    · refine prob_eq_of_iff (fun g ↦ ?_) (fun p ↦ ?_) (ih (valG w) domF valF domG valG)
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hrc ↦ ?_
        rw [hrc.2 w hw, Finset.union_insert, Finset.insert_eq_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))]
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hic ↦ ?_
        rw [hic.2 w hw, Finset.union_insert, Finset.insert_eq_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))]
    · rw [card_filter_eq_sum_fiber _ (fun g : BitString n → BitString n ↦ g w),
        card_filter_eq_sum_fiber _
          (fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦ p.1 w),
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦
        prob_eq_of_iff (fun g ↦ ?_) (fun p ↦ ?_)
          (ih y domF valF (insert w domG) (Function.update valG w y))
      · simp only [realCompat_insertG_iff hw, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hrc, hpf, hP⟩, hwy⟩
          rw [hwy] at hpf hP
          refine ⟨⟨hrc, hwy⟩, ?_, hP⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hrc, hwy⟩, hpf, hP⟩
          refine ⟨⟨hrc, ?_, ?_⟩, hwy⟩
          · rw [hwy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hwy]
      · simp only [idealCompat_insertG_iff hw, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hic, hpf, hP⟩, hwy⟩
          rw [hwy] at hpf hP
          refine ⟨⟨hic, hwy⟩, ?_, hP⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hic, hwy⟩, hpf, hP⟩
          refine ⟨⟨hic, ?_, ?_⟩, hwy⟩
          · rw [hwy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hwy]

/-- **Structural Ideal-World Fresh-Guess Bound**: on `a`-pair-free runs, outputting a pair
`(x*, y*)` with `x*` never queried to `f` satisfies `y* = pasFun g a x*` with probability at most
`2⁻ⁿ` times the ideal-world `PairFree` probability. -/
private theorem prob_real_pairFree_freshGuess_le {n : ℕ}
    (T : DualQueryTree n (BitString n × BitString n)) (a : BitString n)
    (domF : Finset (BitString n)) (valF : BitString n → BitString n)
    (domG : Finset (BitString n)) (valG : BitString n → BitString n) :
    (#(univ.filter fun g : BitString n → BitString n ↦
        RealCompat a domF valF domG valG g ∧
        PairFree a (domF ∪ domG ∪ T.fVisited (pasFun g a) g ∪
          T.gVisited (pasFun g a) g ∪ {(T.eval (pasFun g a) g).1}) ∧
        (T.eval (pasFun g a) g).1 ∉ domF ∪ T.fVisited (pasFun g a) g ∧
        (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1) : ℝ) /
      ((2 : ℝ) ^ n) ^ (2 ^ n) ≤
    ((2 : ℝ) ^ n)⁻¹ *
      ((#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          IdealCompat domF valF domG valG p.1 p.2 ∧
          PairFree a (domF ∪ domG ∪ T.fVisited p.2 p.1 ∪
            T.gVisited p.2 p.1 ∪ {(T.eval p.2 p.1).1})) : ℝ) /
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) := by
  induction T generalizing domF valF domG valG with
  | done out =>
    rcases out with ⟨xStar, yStar⟩
    simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval,
      Finset.union_empty]
    by_cases hcond : PairFree a (domF ∪ domG ∪ {xStar}) ∧ xStar ∉ domF
    · have hpf_ins : PairFree a (insert xStar domF ∪ domG) := by
        convert hcond.1 using 1
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      exact prob_le_of_iff
        (fun g ↦ by
          simp only [hcond.1, hcond.2, not_false_eq_true, true_and,
            realCompat_insertF_iff hcond.2, eq_comm])
        (fun _ ↦ by simp only [hcond.1, and_true])
        (prob_realCompat_insert_eq (valF := valF) (valG := valG) (y := yStar) hcond.2 hpf_ins).le
    · have hL : (univ.filter fun g : BitString n → BitString n ↦
          RealCompat a domF valF domG valG g ∧
          PairFree a (domF ∪ domG ∪ {xStar}) ∧ xStar ∉ domF ∧ yStar = pasFun g a xStar) = ∅ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨_, h1, h2, _⟩; exact hcond ⟨h1, h2⟩
      rw [hL, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | queryF x next ih =>
    by_cases hx : x ∈ domF
    · refine prob_le_of_iff (fun g ↦ ?_) (fun p ↦ ?_) (ih (valF x) domF valF domG valG)
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hrc ↦ ?_
        rw [hrc.1 x hx, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
          Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hx)]
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hic ↦ ?_
        rw [hic.1 x hx, Finset.union_insert,
          Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hx))]
    · rw [card_filter_eq_sum_fiber _ (fun g ↦ pasFun g a x),
        card_filter_eq_sum_fiber _ (fun p ↦ p.2 x),
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦
        prob_le_of_iff (fun g ↦ ?_) (fun p ↦ ?_)
          (ih y (insert x domF) (Function.update valF x y) domG valG)
      · simp only [realCompat_insertF_iff hx, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hrc, hpf, hnf, hEq⟩, hxy⟩
          rw [hxy] at hpf hnf hEq
          refine ⟨⟨hrc, hxy⟩, ?_, ?_, hEq⟩
          · convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · convert hnf using 2; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hrc, hxy⟩, hpf, hnf, hEq⟩
          refine ⟨⟨hrc, ?_, ?_, ?_⟩, hxy⟩
          · rw [hxy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rw [hxy]; convert hnf using 2; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hxy]
      · simp only [idealCompat_insertF_iff hx, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hic, hpf⟩, hxy⟩
          rw [hxy] at hpf
          refine ⟨⟨hic, hxy⟩, ?_⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hic, hxy⟩, hpf⟩
          refine ⟨⟨hic, ?_⟩, hxy⟩
          rw [hxy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
  | queryG w next ih =>
    by_cases hw : w ∈ domG
    · refine prob_le_of_iff (fun g ↦ ?_) (fun p ↦ ?_) (ih (valG w) domF valF domG valG)
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hrc ↦ ?_
        rw [hrc.2 w hw, Finset.union_insert, Finset.insert_eq_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))]
      · simp only [DualQueryTree.fVisited, DualQueryTree.gVisited, DualQueryTree.eval]
        refine and_congr_right fun hic ↦ ?_
        rw [hic.2 w hw, Finset.union_insert, Finset.insert_eq_of_mem
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))]
    · rw [card_filter_eq_sum_fiber _ (fun g : BitString n → BitString n ↦ g w),
        card_filter_eq_sum_fiber _
          (fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦ p.1 w),
        Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦
        prob_le_of_iff (fun g ↦ ?_) (fun p ↦ ?_)
          (ih y domF valF (insert w domG) (Function.update valG w y))
      · simp only [realCompat_insertG_iff hw, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hrc, hpf, hnf, hEq⟩, hwy⟩
          rw [hwy] at hpf hnf hEq
          refine ⟨⟨hrc, hwy⟩, ?_, hnf, hEq⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hrc, hwy⟩, hpf, hnf, hEq⟩
          refine ⟨⟨hrc, ?_, ?_, ?_⟩, hwy⟩
          · rw [hwy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
          · rwa [hwy]
          · rwa [hwy]
      · simp only [idealCompat_insertG_iff hw, DualQueryTree.fVisited, DualQueryTree.gVisited,
          DualQueryTree.eval]
        constructor
        · rintro ⟨⟨hic, hpf⟩, hwy⟩
          rw [hwy] at hpf
          refine ⟨⟨hic, hwy⟩, ?_⟩
          convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]
        · rintro ⟨⟨hic, hwy⟩, hpf⟩
          refine ⟨⟨hic, ?_⟩, hwy⟩
          rw [hwy]; convert hpf using 1; ext z; simp [Finset.mem_union, Finset.mem_insert]

/-- At most `(#S).choose 2` nonzero shifts `a` violate `PairFree a S`. -/
private theorem card_not_pairFree_le {n : ℕ} (S : Finset (BitString n)) :
    #((univ.erase (0 : BitString n)).filter fun a ↦ ¬PairFree a S) ≤ S.card.choose 2 := by
  have hsub :
      ((univ.erase (0 : BitString n)).filter fun a ↦ ¬PairFree a S) ⊆
        (S.powersetCard 2).image (fun P ↦ ∑ u ∈ P, u) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha
    simp only [PairFree] at ha
    push Not at ha
    rcases ha.2 with ⟨u, huS, huaS⟩
    have hne : u ≠ u + a := fun h ↦ ha.1 (by
      have h' := congrArg (u + ·) h.symm
      rw [Cslib.BitString.add_cancel_left, Cslib.BitString.add_self] at h'
      exact h')
    refine Finset.mem_image.mpr ⟨{u, u + a}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
    · rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
        Cslib.BitString.add_cancel_left]
  calc _ ≤ ((S.powersetCard 2).image (fun P ↦ ∑ u ∈ P, u)).card := Finset.card_le_card hsub
    _ ≤ (S.powersetCard 2).card := Finset.card_image_le
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

private theorem card_filter_split_le {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (#(univ.filter P) : ℝ) ≤
      (#(univ.filter fun a ↦ Q a ∧ P a) : ℝ) + (#(univ.filter fun a ↦ ¬Q a) : ℝ) := by
  let _ := Classical.decEq α
  have hsub : univ.filter P ⊆ (univ.filter fun a ↦ Q a ∧ P a) ∪ (univ.filter fun a ↦ ¬Q a) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
    by_cases hq : Q a
    · exact Or.inl ⟨hq, ha⟩
    · exact Or.inr hq
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem two_pow_sub_one_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by
  have h2 : 2 ≤ 2 ^ n :=
    le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
  have h2R : (2 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
  linarith

/-- Real-vs-Ideal equality for the complement event `¬PairFree a (fVisited ∪ gVisited ∪ extra)`. -/
private theorem prob_real_notPairFree_eq_ideal {n : ℕ} {α : Type*}
    (T : DualQueryTree n α) (extra : α → Finset (BitString n)) (a : BitString n) :
    (#(univ.filter fun g : BitString n → BitString n ↦
        ¬PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
          extra (T.eval (pasFun g a) g))) : ℝ) / ((2 : ℝ) ^ n) ^ (2 ^ n) =
    (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
        ¬PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪
          extra (T.eval p.2 p.1))) : ℝ) /
      (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
  have hpf_eq := prob_real_pairFree_eq_ideal T extra (fun _ ↦ True) a
    ∅ (fun _ ↦ 0) ∅ (fun _ ↦ 0)
  simp only [RealCompat, IdealCompat, Finset.notMem_empty, false_implies, forall_const,
    and_self, true_and, and_true, Finset.empty_union] at hpf_eq
  have hLtot :
      (#(univ.filter fun g : BitString n → BitString n ↦
          PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
            extra (T.eval (pasFun g a) g))) : ℝ) +
      (#(univ.filter fun g : BitString n → BitString n ↦
          ¬PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
            extra (T.eval (pasFun g a) g))) : ℝ) = ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (BitString n → BitString n)))
      (fun g ↦ PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
        extra (T.eval (pasFun g a) g)))
    rw [Finset.card_univ, Fintype.card_fun, Cslib.BitString.card] at hnat
    exact_mod_cast hnat
  have hRtot :
      (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1))) : ℝ) +
      (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          ¬PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1))) : ℝ) =
        ((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset ((BitString n → BitString n) × (BitString n → BitString n))))
      (fun p ↦ PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1)))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Cslib.BitString.card] at hnat
    exact_mod_cast hnat
  have hden1 : ((2 : ℝ) ^ n) ^ (2 ^ n) ≠ 0 := by positivity
  have hden2 : ((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n) ≠ 0 := by positivity
  have hL1 : (#(univ.filter fun g : BitString n → BitString n ↦
        ¬PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
          extra (T.eval (pasFun g a) g))) : ℝ) / ((2 : ℝ) ^ n) ^ (2 ^ n) =
      1 - (#(univ.filter fun g : BitString n → BitString n ↦
        PairFree a (T.fVisited (pasFun g a) g ∪ T.gVisited (pasFun g a) g ∪
          extra (T.eval (pasFun g a) g))) : ℝ) / ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    field_simp [hden1]; linarith
  have hR1 : (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
        ¬PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1))) : ℝ) /
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) =
      1 - (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
        PairFree a (T.fVisited p.2 p.1 ∪ T.gVisited p.2 p.1 ∪ extra (T.eval p.2 p.1))) : ℝ) /
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
    field_simp [hden2]; linarith
  rw [hL1, hR1, hpf_eq]

/-- Summing ideal-world `¬PairFree` probabilities over all nonzero shifts `a` is bounded by
`q.choose 2` whenever every ideal-world touched set has cardinality at most `q`. -/
private theorem sum_ideal_notPairFree_le {n : ℕ}
    (S : (BitString n → BitString n) → (BitString n → BitString n) → Finset (BitString n))
    {q : ℕ} (hq : ∀ f g, (S f g).card ≤ q) :
    (∑ a ∈ univ.erase (0 : BitString n),
      (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
          ¬PairFree a (S p.2 p.1)) : ℝ) /
        (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) ≤
    (q.choose 2 : ℝ) := by
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have hswap :
      (∑ a ∈ univ.erase (0 : BitString n),
        #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (S p.2 p.1))) =
      ∑ p : (BitString n → BitString n) × (BitString n → BitString n),
        #((univ.erase (0 : BitString n)).filter fun a ↦ ¬PairFree a (S p.2 p.1)) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hnat_le :
      (∑ a ∈ univ.erase (0 : BitString n),
        #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (S p.2 p.1))) ≤
      q.choose 2 * ((2 ^ n) ^ (2 ^ n) * (2 ^ n) ^ (2 ^ n)) := by
    rw [hswap]
    calc _ ≤ ∑ _p : (BitString n → BitString n) × (BitString n → BitString n), q.choose 2 :=
          Finset.sum_le_sum fun p _ ↦
            le_trans (card_not_pairFree_le (S p.2 p.1)) (Nat.choose_le_choose 2 (hq p.2 p.1))
      _ = q.choose 2 * ((2 ^ n) ^ (2 ^ n) * (2 ^ n) ^ (2 ^ n)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fun, Cslib.BitString.card, Nat.mul_comm]
  exact_mod_cast hnat_le

/-- Average probability over uniform `g` and uniform nonzero `a` that a deterministic tree
`T : DualQueryTree n (BitString n × BitString n)` outputs a fresh input `x* ∉ T.fVisited` together
with the correct value `y* = pasFun g a x*`. -/
theorem prob_freshGuess_avg_le {n : ℕ} (hn : 1 ≤ n)
    (T : DualQueryTree n (BitString n × BitString n)) {q_s q_g : ℕ}
    (hf : T.fQueries ≤ q_s) (hg : T.gQueries ≤ q_g) :
    ((2 : ℝ) ^ n - 1)⁻¹ *
      ∑ a ∈ univ.erase (0 : BitString n),
        ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g | (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
            (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1}).toReal ≤
      ((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1) := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := two_pow_sub_one_pos hn
  have hcard_fun : (Fintype.card (BitString n → BitString n) : ℝ) = ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    rw [Fintype.card_fun, Cslib.BitString.card]; push_cast; rfl
  let touched (f g : BitString n → BitString n) : Finset (BitString n) :=
    T.fVisited f g ∪ T.gVisited f g ∪ {(T.eval f g).1}
  have hper_a (a : BitString n) :
      ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g | (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
            (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1}).toReal ≤
        ((2 : ℝ) ^ n)⁻¹ +
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (touched p.2 p.1)) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcard_fun]
    have hsplit_card := card_filter_split_le
      (fun g : BitString n → BitString n ↦
        (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
          (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1)
      (fun g : BitString n → BitString n ↦ PairFree a (touched (pasFun g a) g))
    have hfilt_eq :
        (univ.filter fun g : BitString n → BitString n ↦
            g ∈ ({g | (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
              (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1} :
              Set (BitString n → BitString n))) =
        univ.filter fun g : BitString n → BitString n ↦
          (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
            (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1 := by
      ext g; simp
    rw [hfilt_eq]
    have hfresh := prob_real_pairFree_freshGuess_le T a ∅ (fun _ ↦ 0) ∅ (fun _ ↦ 0)
    simp only [RealCompat, IdealCompat, Finset.notMem_empty, false_implies, forall_const,
      and_self, true_and, Finset.empty_union] at hfresh
    have hfresh_le :
        (#(univ.filter fun g : BitString n → BitString n ↦
            PairFree a (touched (pasFun g a) g) ∧
            (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
            (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1) : ℝ) /
          ((2 : ℝ) ^ n) ^ (2 ^ n) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      refine le_trans hfresh (mul_le_of_le_one_right (by positivity) ?_)
      have hle : #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            PairFree a (touched p.2 p.1)) ≤
          Fintype.card ((BitString n → BitString n) × (BitString n → BitString n)) :=
        Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fun, Cslib.BitString.card] at hle
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
    have hnot_eq := prob_real_notPairFree_eq_ideal T (fun p ↦ {p.1}) a
    have hdiv := div_le_div_of_nonneg_right hsplit_card (show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (2 ^ n) by
      positivity)
    rw [add_div] at hdiv
    linarith
  have herase_card : ((univ.erase (0 : BitString n)).card : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Cslib.BitString.card,
      Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rfl
  have hsum_ideal :
      (∑ a ∈ univ.erase (0 : BitString n),
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (touched p.2 p.1)) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) ≤
      ((q_s + q_g + 1).choose 2 : ℝ) :=
    sum_ideal_notPairFree_le touched fun f g ↦ by
      calc (touched f g).card
          ≤ (T.fVisited f g ∪ T.gVisited f g).card + 1 :=
            le_trans (Finset.card_union_le _ _) (by simp)
        _ ≤ (T.fVisited f g).card + (T.gVisited f g).card + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ ≤ q_s + q_g + 1 := by
            have h1 := le_trans (T.card_fVisited_le f g) hf
            have h2 := le_trans (T.card_gVisited_le f g) hg
            omega
  calc ((2 : ℝ) ^ n - 1)⁻¹ *
        ∑ a ∈ univ.erase (0 : BitString n),
          ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
            {g | (T.eval (pasFun g a) g).1 ∉ T.fVisited (pasFun g a) g ∧
              (T.eval (pasFun g a) g).2 = pasFun g a (T.eval (pasFun g a) g).1}).toReal
      ≤ ((2 : ℝ) ^ n - 1)⁻¹ *
        ∑ a ∈ univ.erase (0 : BitString n),
          (((2 : ℝ) ^ n)⁻¹ +
            (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
                ¬PairFree a (touched p.2 p.1)) : ℝ) /
              (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hper_a a)
          (inv_nonneg.mpr hden_pos.le)
    _ = ((2 : ℝ) ^ n - 1)⁻¹ *
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n)⁻¹ +
            ∑ a ∈ univ.erase (0 : BitString n),
              (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
                  ¬PairFree a (touched p.2 p.1)) : ℝ) /
                (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, herase_card]
    _ ≤ ((2 : ℝ) ^ n - 1)⁻¹ *
          (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + 1).choose 2 : ℝ)) := by
        gcongr
    _ = ((2 : ℝ) ^ n)⁻¹ + ((q_s + q_g + 1).choose 2 : ℝ) / ((2 : ℝ) ^ n - 1) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul, inv_mul_eq_div]

/-- **Cleve-style `Ω(2^(n / 2))` classical period-finding lower bound** (`main.tex:476`):
any deterministic adaptive algorithm making at most `q_f` queries to `f_a` and `q_g` queries to `g`
recovers a uniformly random nonzero period `a` with probability at most
`(1 + (q_f + q_g).choose 2) / (2^n - 1)`. -/
theorem cleve_period_finding_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (T : DualQueryTree n (BitString n)) {q_f q_g : ℕ}
    (hf : T.fQueries ≤ q_f) (hg : T.gQueries ≤ q_g) :
    ((2 : ℝ) ^ n - 1)⁻¹ *
      ∑ a ∈ univ.erase (0 : BitString n),
        ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g | T.eval (pasFun g a) g = a}).toReal ≤
      (1 + ((q_f + q_g).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) := by
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := two_pow_sub_one_pos hn
  have hcard_fun : (Fintype.card (BitString n → BitString n) : ℝ) = ((2 : ℝ) ^ n) ^ (2 ^ n) := by
    rw [Fintype.card_fun, Cslib.BitString.card]; push_cast; rfl
  let vis (f g : BitString n → BitString n) : Finset (BitString n) :=
    T.fVisited f g ∪ T.gVisited f g
  have hper_a (a : BitString n) :
      ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
          {g | T.eval (pasFun g a) g = a}).toReal ≤
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            T.eval p.2 p.1 = a) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) +
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (vis p.2 p.1)) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, hcard_fun]
    have hsplit := card_filter_split_le
      (fun g : BitString n → BitString n ↦ T.eval (pasFun g a) g = a)
      (fun g : BitString n → BitString n ↦ PairFree a (vis (pasFun g a) g))
    have hfilt_eq :
        (univ.filter fun g : BitString n → BitString n ↦
            g ∈ ({g | T.eval (pasFun g a) g = a} : Set (BitString n → BitString n))) =
        univ.filter fun g : BitString n → BitString n ↦ T.eval (pasFun g a) g = a := by
      ext g; simp
    rw [hfilt_eq]
    have hpf_hit := prob_real_pairFree_eq_ideal T (fun _ ↦ ∅) (fun b ↦ b = a) a
      ∅ (fun _ ↦ 0) ∅ (fun _ ↦ 0)
    simp only [RealCompat, IdealCompat, Finset.notMem_empty, false_implies, forall_const,
      and_self, true_and, Finset.empty_union, Finset.union_empty] at hpf_hit
    have hhit_le :
        (#(univ.filter fun g : BitString n → BitString n ↦
            PairFree a (vis (pasFun g a) g) ∧ T.eval (pasFun g a) g = a) : ℝ) /
          ((2 : ℝ) ^ n) ^ (2 ^ n) ≤
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            T.eval p.2 p.1 = a) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)) := by
      rw [hpf_hit]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_card (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2)
    have hnot_eq := prob_real_notPairFree_eq_ideal T (fun _ ↦ ∅) a
    simp only [Finset.union_empty] at hnot_eq
    have hdiv := div_le_div_of_nonneg_right hsplit (show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (2 ^ n) by
      positivity)
    rw [add_div] at hdiv
    linarith
  have hsum_hit :
      (∑ a ∈ univ.erase (0 : BitString n),
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            T.eval p.2 p.1 = a) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one (by positivity)]
    have hnat :
        (∑ a ∈ univ.erase (0 : BitString n),
          #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
              T.eval p.2 p.1 = a)) ≤
        (2 ^ n) ^ (2 ^ n) * (2 ^ n) ^ (2 ^ n) := by
      have hswap :
          (∑ a ∈ univ.erase (0 : BitString n),
            #(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
                T.eval p.2 p.1 = a)) =
          ∑ p : (BitString n → BitString n) × (BitString n → BitString n),
            #((univ.erase (0 : BitString n)).filter fun a ↦ T.eval p.2 p.1 = a) := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc _ ≤ ∑ _p : (BitString n → BitString n) × (BitString n → BitString n), 1 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hsub : ((univ.erase (0 : BitString n)).filter fun a ↦ T.eval p.2 p.1 = a) ⊆
                {T.eval p.2 p.1} := by
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_singleton] at ha ⊢
              exact ha.2.symm
            exact le_trans (Finset.card_le_card hsub) (by simp)
        _ = (2 ^ n) ^ (2 ^ n) * (2 ^ n) ^ (2 ^ n) := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
              Fintype.card_fun, Cslib.BitString.card]
    exact_mod_cast hnat
  have hsum_npf :
      (∑ a ∈ univ.erase (0 : BitString n),
        (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
            ¬PairFree a (vis p.2 p.1)) : ℝ) /
          (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) ≤
      ((q_f + q_g).choose 2 : ℝ) :=
    sum_ideal_notPairFree_le vis fun f g ↦ by
      calc (vis f g).card
          ≤ (T.fVisited f g).card + (T.gVisited f g).card := Finset.card_union_le _ _
        _ ≤ q_f + q_g :=
            Nat.add_le_add (le_trans (T.card_fVisited_le f g) hf)
              (le_trans (T.card_gVisited_le f g) hg)
  calc ((2 : ℝ) ^ n - 1)⁻¹ *
        ∑ a ∈ univ.erase (0 : BitString n),
          ((PMF.uniformOfFintype (BitString n → BitString n)).toOuterMeasure
            {g | T.eval (pasFun g a) g = a}).toReal
      ≤ ((2 : ℝ) ^ n - 1)⁻¹ *
        ((∑ a ∈ univ.erase (0 : BitString n),
          (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
              T.eval p.2 p.1 = a) : ℝ) /
            (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n))) +
        (∑ a ∈ univ.erase (0 : BitString n),
          (#(univ.filter fun p : (BitString n → BitString n) × (BitString n → BitString n) ↦
              ¬PairFree a (vis p.2 p.1)) : ℝ) /
            (((2 : ℝ) ^ n) ^ (2 ^ n) * ((2 : ℝ) ^ n) ^ (2 ^ n)))) := by
        rw [← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hper_a a)
          (inv_nonneg.mpr hden_pos.le)
    _ ≤ ((2 : ℝ) ^ n - 1)⁻¹ * (1 + ((q_f + q_g).choose 2 : ℝ)) := by gcongr
    _ = (1 + ((q_f + q_g).choose 2 : ℝ)) / ((2 : ℝ) ^ n - 1) := inv_mul_eq_div _ _

end Papers.arxiv_2608_11648
