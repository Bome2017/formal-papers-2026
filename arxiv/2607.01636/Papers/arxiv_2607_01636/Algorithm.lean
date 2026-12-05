module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Tsuruzono, Hiroki Arimura, Shunsuke
   Inenaga, "Output-Sensitive Construction of CDAWGs from BWT-Runs", arXiv:2607.01636,
   https://arxiv.org/abs/2607.01636. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2607_01636.CDAWG
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Algorithm 1: Compressed Suffix-Tree Query Model, Left-Closure Search, and Traversal

This module formalizes Algorithm 1 and its query/space analysis in
Sections 3–5 of `arXiv:2607.01636`, using `Cslib.FreeM` and `Cslib.Query.lowerBoundBy`:

* `CSTQuery` and `cstOracle`: black-box compressed suffix-tree interface supporting `SA`, `ISA`,
  `LCP`, `LCE`, `LF`, and BWT `rangeDistinct` queries, instantiated directly from `CslibFrontier`.
* `validLeftGrowthProg`: `≤ 7`-query `FreeM` implementation of `Valid(L, R, m, d)`.
* `expSearchLoop` and `leftClosureSearchProg`: exponential search followed by binary search via
  `Cslib.Query.lowerBoundBy`, computing exact `d*` in `O(log n)` CST queries.
* `LeftEdgeRep`, `processExtProg`, `traverseMRepProg`: Algorithm 1's maximal-repeat traversal.
* **Lemma 3** (`lem:extension-cost`, `IsMarkedString.extension_cost_bound`).
* **Lemma 6** (`lem:edge-representations`, `IsMarkedString.edge_representations_spec`).
-/

public section

namespace Papers.arxiv_2607_01636

open Cslib Cslib.Algorithms.Lean.BurrowsWheeler Cslib.Algorithms.Lean.SuffixArray

/-! ## Black-Box Compressed Suffix-Tree Query Signature (`Cslib.FreeM`) -/

section CSTInterface

/-- Primitive queries exposed by the black-box fully functional compressed suffix tree interface
for `T` (Sections 2–4 of `arXiv:2607.01636`). -/
inductive CSTQuery (α : Type) : Type → Type where
  /-- Suffix-array access `SA[idx]`. -/
  | sa (idx : ℕ) : CSTQuery α ℕ
  /-- Inverse suffix-array access `ISA[pos]`. -/
  | isa (pos : ℕ) : CSTQuery α ℕ
  /-- LCP-array access `LCP[idx]`. -/
  | lcp (idx : ℕ) : CSTQuery α ℕ
  /-- Longest common extension `LCE(i, j)`. -/
  | lce (i j : ℕ) : CSTQuery α ℕ
  /-- LF-mapping `LF(idx)`. -/
  | lf (idx : ℕ) : CSTQuery α ℕ
  /-- BWT range-distinct query on `[lo, hi]`, returning `(a, p_a, q_a)` triples. -/
  | rangeDistinct (lo hi : ℕ) : CSTQuery α (List (α × ℕ × ℕ))

/-- Lift a single `CSTQuery` into `FreeM`. -/
abbrev CSTQuery.ask {α ι : Type} (q : CSTQuery α ι) : FreeM (CSTQuery α) ι :=
  FreeM.lift q

variable {α : Type} [LinearOrder α]

/-- Canonical oracle answering `CSTQuery α` queries on a text `T` using `CslibFrontier`'s
`suffixArray`, `lcpArray`, `bwtLast`, `lfMap`, `isa`, `lce`, and `bwtRangeDistinct`. -/
def cstOracle (T : List α) : {ι : Type} → CSTQuery α ι → ι
  | _, .sa idx => (suffixArray T)[idx]!
  | _, .isa pos => isa T pos
  | _, .lcp idx => (lcpArray T (suffixArray T))[idx]!
  | _, .lce i j => lce T i j
  | _, .lf idx => lfMap (bwtLast T) idx
  | _, .rangeDistinct lo hi => bwtRangeDistinct (bwtLast T) lo hi

/-- A query cost weighting `weight` satisfies the `tGNP`-per-primitive resource bound on `T`:
each single primitive (`sa`, `isa`, `lcp`, `lce`, `lf`) costs at most `tGNP`, and a BWT
range-distinct query on `[lo, hi]` costs at most `tGNP` per reported distinct character. -/
def CSTWeightBound (T : List α) (tGNP : ℕ) (weight : {ι : Type} → CSTQuery α ι → ℕ) : Prop :=
  (∀ idx, weight (.sa idx) ≤ tGNP) ∧
  (∀ pos, weight (.isa pos) ≤ tGNP) ∧
  (∀ idx, weight (.lcp idx) ≤ tGNP) ∧
  (∀ i j, weight (.lce i j) ≤ tGNP) ∧
  (∀ idx, weight (.lf idx) ≤ tGNP) ∧
  (∀ lo hi, weight (.rangeDistinct lo hi) ≤ (bwtRangeDistinct (bwtLast T) lo hi).length * tGNP)

/-- Default unit-multiple weighting witnessing `CSTWeightBound T tGNP`. -/
def cstDefaultWeight (T : List α) (tGNP : ℕ) : {ι : Type} → CSTQuery α ι → ℕ
  | _, .sa _ => tGNP
  | _, .isa _ => tGNP
  | _, .lcp _ => tGNP
  | _, .lce _ _ => tGNP
  | _, .lf _ => tGNP
  | _, .rangeDistinct lo hi => (bwtRangeDistinct (bwtLast T) lo hi).length * tGNP

/-- `cstDefaultWeight T tGNP` satisfies `CSTWeightBound T tGNP`. -/
theorem cstWeightBound_default (T : List α) (tGNP : ℕ) :
    CSTWeightBound T tGNP (cstDefaultWeight T tGNP) :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ _ ↦ le_rfl⟩

end CSTInterface

/-! ## `Valid(L, R, m, d)` Program and Exponential + Binary Left-Closure Search -/

section LeftClosureSearch

variable {α : Type}

/-- `FreeM` implementation of the validity predicate `Valid(L, R, m, d)` using at most 7 CST
primitive queries (`sa`, `isa`, `lce`). -/
def validLeftGrowthProg (L R m d : ℕ) : FreeM (CSTQuery α) Bool := do
  let sL ← CSTQuery.ask (.sa L)
  let sR ← CSTQuery.ask (.sa R)
  if d ≤ sL ∧ d ≤ sR then
    let i_d := sL - d
    let j_d := sR - d
    let r1 ← CSTQuery.ask (.isa i_d)
    let r2 ← CSTQuery.ask (.isa j_d)
    let α_d := min r1 r2
    let β_d := max r1 r2
    let p1 ← CSTQuery.ask (.sa α_d)
    let p2 ← CSTQuery.ask (.sa β_d)
    let l ← CSTQuery.ask (.lce p1 p2)
    pure (decide (m + d ≤ l ∧ β_d - α_d = R - L))
  else
    pure false

/-- Evaluation of `validLeftGrowthProg` against `cstOracle T` agrees exactly with
`ValidLeftGrowth T L R m d` whenever `L < T.length` and `R < T.length`. -/
theorem eval_validLeftGrowthProg_iff [LinearOrder α] {T : List α} {L R m d : ℕ}
    (hL : L < T.length) (hR : R < T.length) :
    (validLeftGrowthProg (α := α) L R m d).eval (cstOracle T) = true ↔
      ValidLeftGrowth T L R m d := by
  have hLsa : L < (suffixArray T).length := by rwa [length_suffixArray]
  have hRsa : R < (suffixArray T).length := by rwa [length_suffixArray]
  rw [validLeftGrowth_iff_bounds]
  unfold validLeftGrowthProg CSTQuery.ask
  simp only [FreeM.eval_liftBind]
  split_ifs with hd
  · simp only [FreeM.eval_liftBind, FreeM.eval_pure, cstOracle,
      getElem!_pos (suffixArray T) L hLsa, getElem!_pos (suffixArray T) R hRsa] at hd ⊢
    exact ⟨fun hcond ↦ ⟨hLsa, hRsa, hd.1, hd.2, of_decide_eq_true hcond⟩,
      fun ⟨_, _, _, _, hcond⟩ ↦ decide_eq_true hcond⟩
  · simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff, cstOracle,
      getElem!_pos (suffixArray T) L hLsa, getElem!_pos (suffixArray T) R hRsa] at hd ⊢
    rintro ⟨_, _, h1, h2, _⟩
    exact hd ⟨h1, h2⟩

/-- Each evaluation of `validLeftGrowthProg` incurs weighted cost at most `7 * tGNP`. -/
theorem cost_validLeftGrowthProg_le [LinearOrder α] {T : List α} {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight)
    (L R m d : ℕ) :
    (validLeftGrowthProg (α := α) L R m d).cost (cstOracle T) weight ≤ 7 * tGNP := by
  unfold validLeftGrowthProg CSTQuery.ask
  simp only [FreeM.cost_liftBind]
  split_ifs
  · simp only [FreeM.cost_liftBind, FreeM.cost_pure, cstOracle, add_zero]
    have h1 : weight (.sa L) ≤ tGNP := hw.1 L
    have h2 : weight (.sa R) ≤ tGNP := hw.1 R
    have h3 : weight (.isa ((suffixArray T)[L]! - d)) ≤ tGNP := hw.2.1 _
    have h4 : weight (.isa ((suffixArray T)[R]! - d)) ≤ tGNP := hw.2.1 _
    have h5 : weight (.sa (min (isa T ((suffixArray T)[L]! - d))
        (isa T ((suffixArray T)[R]! - d)))) ≤ tGNP := hw.1 _
    have h6 : weight (.sa (max (isa T ((suffixArray T)[L]! - d))
        (isa T ((suffixArray T)[R]! - d)))) ≤ tGNP := hw.1 _
    have h7 : weight (.lce
        ((suffixArray T)[min (isa T ((suffixArray T)[L]! - d)) (isa T ((suffixArray T)[R]! - d))]!)
        ((suffixArray T)[max (isa T ((suffixArray T)[L]! - d)) (isa T ((suffixArray T)[R]! - d))]!))
        ≤ tGNP := hw.2.2.2.1 _ _
    omega
  · simp only [FreeM.cost_pure, add_zero]
    have h1 : weight (.sa L) ≤ tGNP := hw.1 L
    have h2 : weight (.sa R) ≤ tGNP := hw.1 R
    omega

/-- Exponential-search doubling loop over `[1, n]` for a monotone Boolean probe `ask`, returning
a bracket `(lo, hi)` with `lo ≤ d* < hi ≤ n + 1`. -/
def expSearchLoop {Q : Type → Type} (ask : ℕ → FreeM Q Bool) (n step : ℕ) : FreeM Q (ℕ × ℕ) :=
  if _ : 0 < step ∧ step ≤ n then do
    let b ← ask step
    if b then
      expSearchLoop ask n (2 * step)
    else
      pure (step / 2, step)
  else
    pure (step / 2, n + 1)
termination_by n + 1 - step
decreasing_by omega

/-- Correctness of `expSearchLoop`: when `ask` holds exactly on `[0, dStar]` with `dStar ≤ n` and
`0 < step` with `step / 2 ≤ dStar`, the returned bracket `(lo, hi)` satisfies
`lo ≤ dStar < hi ≤ n + 1`. -/
theorem eval_expSearchLoop_spec {Q : Type → Type} (oracle : {ι : Type} → Q ι → ι)
    (ask : ℕ → FreeM Q Bool) {n dStar step : ℕ}
    (hspec : ∀ d, (ask d).eval oracle = true ↔ d ≤ dStar)
    (hd : dStar ≤ n) (hpos : 0 < step) (hlo : step / 2 ≤ dStar) :
    let res := (expSearchLoop ask n step).eval oracle
    res.1 ≤ dStar ∧ dStar < res.2 ∧ res.2 ≤ n + 1 := by
  fun_induction expSearchLoop ask n step with
  | case1 step hcond ih =>
    simp only [FreeM.eval_bind]
    by_cases hb : (ask step).eval oracle = true
    · simp only [hb, ↓reduceIte]
      have hstep_le : step ≤ dStar := (hspec step).mp hb
      exact ih (by omega) (by omega)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure]
      have hlt : dStar < step := by
        by_contra hge
        exact hb ((hspec step).mpr (by omega))
      exact ⟨hlo, hlt, by omega⟩
  | case2 step hcond =>
    simp only [FreeM.eval_pure]
    have hgt : n < step := by omega
    exact ⟨hlo, by omega, le_rfl⟩

/-- Weighted query cost of `expSearchLoop`: if every probe in `[1, n]` costs at most `c`, then
`expSearchLoop ask n step` (for `0 < step`) has cost at most `c * (Nat.log 2 (n / step) + 1)`. -/
theorem cost_expSearchLoop_le {Q : Type → Type} (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℕ) (ask : ℕ → FreeM Q Bool) {c n step : ℕ}
    (hc : ∀ d, d ≤ n → (ask d).cost oracle weight ≤ c) (hpos : 0 < step) :
    (expSearchLoop ask n step).cost oracle weight ≤ c * (Nat.log 2 (n / step) + 1) := by
  fun_induction expSearchLoop ask n step with
  | case1 step hcond ih =>
    simp only [FreeM.cost_bind]
    have hstep_cost : (ask step).cost oracle weight ≤ c := hc step hcond.2
    by_cases hb : (ask step).eval oracle = true
    · simp only [hb, ↓reduceIte]
      have hrec := ih (by omega)
      have hdiv_ge : 1 ≤ n / step := Nat.div_pos hcond.2 hcond.1
      by_cases h2 : 2 * step ≤ n
      · have hdiv2_pos : 0 < n / (2 * step) := Nat.div_pos h2 (by omega)
        have hdiv_eq : n / step / 2 = n / (2 * step) := by
          rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
        have hlog_step : Nat.log 2 (n / (2 * step)) + 1 ≤ Nat.log 2 (n / step) := by
          rw [← Nat.log_mul_base (by decide) hdiv2_pos.ne']
          exact Nat.log_mono_right (by rw [← hdiv_eq]; omega)
        have hmul := Nat.mul_le_mul_left c hlog_step
        rw [Nat.mul_add, Nat.mul_one] at hrec hmul ⊢
        omega
      · have hzero : (expSearchLoop ask n (2 * step)).cost oracle weight = 0 := by
          rw [expSearchLoop, dite_eq_right (by omega)]
          rfl
        rw [hzero, add_zero]
        exact hstep_cost.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos _))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, FreeM.cost_pure, add_zero]
      exact hstep_cost.trans (Nat.le_mul_of_pos_right c (Nat.succ_pos _))
  | case2 step hcond =>
    simp only [FreeM.cost_pure, Nat.zero_le]

/-- Exponential search followed by `Cslib.Query.lowerBoundBy` binary search to compute the exact
left-closure growth `d*` (Section 4.2, Corollary 1). -/
def leftClosureSearchProg (n L R m : ℕ) : FreeM (CSTQuery α) ℕ := do
  let ask := validLeftGrowthProg (α := α) L R m
  let (lo, hi) ← expSearchLoop ask n 1
  let k ← Cslib.Query.lowerBoundBy ask (lo + 1) hi
  pure (k - 1)

/-- Exactness of `leftClosureSearchProg`: when `ValidLeftGrowth T L R m d ↔ d ≤ dStar` and
`dStar ≤ n` with `L, R < T.length`, evaluating `leftClosureSearchProg n L R m` returns `dStar`. -/
theorem eval_leftClosureSearchProg_eq [LinearOrder α] {T : List α} {n L R m dStar : ℕ}
    (hL : L < T.length) (hR : R < T.length) (hd : dStar ≤ n)
    (hspec : ∀ d, ValidLeftGrowth T L R m d ↔ d ≤ dStar) :
    (leftClosureSearchProg (α := α) n L R m).eval (cstOracle T) = dStar := by
  simp only [leftClosureSearchProg, FreeM.eval_bind, FreeM.eval_pure, Cslib.Query.eval_lowerBoundBy]
  have hask : ∀ d, (validLeftGrowthProg (α := α) L R m d).eval (cstOracle T) = true ↔ d ≤ dStar :=
    fun d ↦ (eval_validLeftGrowthProg_iff hL hR).trans (hspec d)
  set res := (expSearchLoop (validLeftGrowthProg (α := α) L R m) n 1).eval (cstOracle T)
  have hbr : res.1 ≤ dStar ∧ dStar < res.2 ∧ res.2 ≤ n + 1 :=
    eval_expSearchLoop_spec (cstOracle T) (validLeftGrowthProg (α := α) L R m)
      (step := 1) hask hd (by omega) (Nat.zero_le dStar)
  have hmono : ∀ a b, res.1 + 1 ≤ a → a ≤ b → b < res.2 →
      (validLeftGrowthProg (α := α) L R m b).eval (cstOracle T) = true →
      (validLeftGrowthProg (α := α) L R m a).eval (cstOracle T) = true := by
    intro a b _ hab _ hb
    exact (hask a).mpr (hab.trans ((hask b).mp hb))
  have hlb := Cslib.Algorithms.Lean.lowerBound_spec
    (fun d ↦ (validLeftGrowthProg (α := α) L R m d).eval (cstOracle T)) hmono
  set k := Cslib.Algorithms.Lean.lowerBound
    (fun d ↦ (validLeftGrowthProg (α := α) L R m d).eval (cstOracle T)) (res.1 + 1) res.2
  have hk_ge : dStar + 1 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ dStar := by omega
    have hfalse := hlb.2.2.2 k le_rfl (by omega)
    have htrue := (hask k).mpr hk_le
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hk_le : k ≤ dStar + 1 := by
    by_contra hgt
    have htrue := hlb.2.2.1 (dStar + 1) (by omega) (by omega)
    have hle := (hask (dStar + 1)).mp htrue
    omega
  omega

/-- Weighted query cost of `leftClosureSearchProg`: at most `14 * (Nat.log 2 n + 1) * tGNP`. -/
theorem cost_leftClosureSearchProg_le [LinearOrder α] {T : List α} {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight)
    (n L R m : ℕ) :
    (leftClosureSearchProg (α := α) n L R m).cost (cstOracle T) weight ≤
      14 * (Nat.log 2 n + 1) * tGNP := by
  simp only [leftClosureSearchProg, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  set ask := validLeftGrowthProg (α := α) L R m
  have hexp : (expSearchLoop ask n 1).cost (cstOracle T) weight ≤
      (7 * tGNP) * (Nat.log 2 n + 1) := by
    have := cost_expSearchLoop_le (cstOracle T) weight ask (c := 7 * tGNP) (n := n) (step := 1)
      (fun d _ ↦ cost_validLeftGrowthProg_le hw L R m d) (by omega)
    simpa using this
  set res := (expSearchLoop ask n 1).eval (cstOracle T)
  have hres_hi : res.2 ≤ n + 1 := by
    suffices ∀ step, 0 < step → ((expSearchLoop ask n step).eval (cstOracle T)).2 ≤ n + 1 from
      this 1 (by omega)
    intro step hpos
    fun_induction expSearchLoop ask n step with
    | case1 step hcond ih =>
      simp only [FreeM.eval_bind]
      split_ifs
      · exact ih (by omega)
      · simp only [FreeM.eval_pure]; omega
    | case2 => simp only [FreeM.eval_pure, le_rfl]
  have hbin : (Cslib.Query.lowerBoundBy ask (res.1 + 1) res.2).cost (cstOracle T) weight ≤
      (7 * tGNP) * (Nat.log 2 n + 1) := by
    have h1 := Cslib.Query.cost_lowerBoundBy_le (cstOracle T) weight ask (c := 7 * tGNP)
      (lo := res.1 + 1) (hi := res.2) (fun d _ _ ↦ cost_validLeftGrowthProg_le hw L R m d)
    have hlog : Nat.log 2 (res.2 - (res.1 + 1)) ≤ Nat.log 2 n :=
      Nat.log_mono_right (by omega)
    exact h1.trans (Nat.mul_le_mul_left (7 * tGNP) (Nat.add_le_add_right hlog 1))
  have hsum : (7 * tGNP) * (Nat.log 2 n + 1) + (7 * tGNP) * (Nat.log 2 n + 1) =
      14 * (Nat.log 2 n + 1) * tGNP := by
    have : 7 * tGNP * (Nat.log 2 n + 1) + 7 * tGNP * (Nat.log 2 n + 1) =
        (7 + 7) * tGNP * (Nat.log 2 n + 1) := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [this, Nat.mul_right_comm]
  omega

end LeftClosureSearch

/-! ## Algorithm 1: Maximal-Repeat Traversal (`traverseMRepProg`) -/

section Traversal

variable {α : Type}

/-- Edge representation produced during Algorithm 1's left-oriented traversal on `T = $S#`
(Section 3, L193–195 of `arXiv:2607.01636`). -/
inductive LeftEdgeRep (α : Type) where
  /-- Unique left extension `a :: w` targeting the sink, recording `srcKey = key(w)`, `ch = a`,
  and the unique text occurrence position `textPos = SA[L]`. -/
  | sink (srcKey : CanonicalKey) (ch : α) (textPos : ℕ)
  /-- Repeated left extension `a :: w` targeting `h = bothClosure T (a :: w)`, recording
  `srcKey = key(w)`, `dstKey = key(h)`, `ch = a`, `m = |rightClosure T (a :: w)|`, and
  `d = |h| - m`. -/
  | internal (srcKey dstKey : CanonicalKey) (ch : α) (m d : ℕ)
  deriving DecidableEq, Repr

/-- Source canonical key of a `LeftEdgeRep`. -/
def LeftEdgeRep.srcKey : LeftEdgeRep α → CanonicalKey
  | .sink k _ _ => k
  | .internal k _ _ _ _ => k

/-- Source key of a sink edge representation. -/
@[simp]
theorem LeftEdgeRep.srcKey_sink (k : CanonicalKey) (a : α) (pos : ℕ) :
    (LeftEdgeRep.sink k a pos).srcKey = k := by rfl

/-- Source key of an internal edge representation. -/
@[simp]
theorem LeftEdgeRep.srcKey_internal (k dst : CanonicalKey) (a : α) (m d : ℕ) :
    (LeftEdgeRep.internal k dst a m d).srcKey = k := by rfl

/-- Extension character `a` of a `LeftEdgeRep`. -/
def LeftEdgeRep.ch : LeftEdgeRep α → α
  | .sink _ a _ => a
  | .internal _ _ a _ _ => a

/-- Character of a sink edge representation. -/
@[simp]
theorem LeftEdgeRep.ch_sink (k : CanonicalKey) (a : α) (pos : ℕ) :
    (LeftEdgeRep.sink k a pos).ch = a := by rfl

/-- Character of an internal edge representation. -/
@[simp]
theorem LeftEdgeRep.ch_internal (k dst : CanonicalKey) (a : α) (m d : ℕ) :
    (LeftEdgeRep.internal k dst a m d).ch = a := by rfl

/-- Process one BWT range-distinct triple `(a, p_a, q_a)` of a maximal repeat with key `srcKey`
(Algorithm 1 lines 5–13). -/
def processExtProg (n : ℕ) (srcKey : CanonicalKey) (triple : α × ℕ × ℕ) :
    FreeM (CSTQuery α) (LeftEdgeRep α × Option CanonicalKey) := do
  let (a, p_a, q_a) := triple
  let L ← CSTQuery.ask (.lf p_a)
  let R ← CSTQuery.ask (.lf q_a)
  if L = R then
    let pos ← CSTQuery.ask (.sa L)
    pure (.sink srcKey a pos, none)
  else
    let iL ← CSTQuery.ask (.sa L)
    let iR ← CSTQuery.ask (.sa R)
    let m ← CSTQuery.ask (.lce iL iR)
    let d ← leftClosureSearchProg n L R m
    let r1 ← CSTQuery.ask (.isa (iL - d))
    let r2 ← CSTQuery.ask (.isa (iR - d))
    let dstKey : CanonicalKey := ⟨min r1 r2, max r1 r2, m + d⟩
    pure (.internal srcKey dstKey a m d, some dstKey)

/-- Process a list of BWT range-distinct triples sequentially in `FreeM`. -/
def processTriplesProg (n : ℕ) (srcKey : CanonicalKey) :
    List (α × ℕ × ℕ) → FreeM (CSTQuery α) (List (LeftEdgeRep α × Option CanonicalKey))
  | [] => pure []
  | t :: ts => do
    let r ← processExtProg n srcKey t
    let rs ← processTriplesProg n srcKey ts
    pure (r :: rs)

/-- Enqueue all unseen canonical keys from `cands` into `(visited, queue)` without duplicates. -/
def enqueueUnseen (visited queue : List CanonicalKey) :
    List CanonicalKey → List CanonicalKey × List CanonicalKey
  | [] => (visited, queue)
  | k :: ks =>
    if k ∈ visited then enqueueUnseen visited queue ks
    else enqueueUnseen (k :: visited) (queue ++ [k]) ks

/-- Bounded-fuel BFS worklist loop for Algorithm 1. -/
def traverseLoop (n : ℕ) :
    ℕ → List CanonicalKey → List CanonicalKey → List (LeftEdgeRep α) →
      FreeM (CSTQuery α) (List CanonicalKey × List (LeftEdgeRep α))
  | 0, visited, _, edges => pure (visited, edges)
  | _ + 1, visited, [], edges => pure (visited, edges)
  | fuel + 1, visited, k :: rest, edges => do
    let triples ← CSTQuery.ask (.rangeDistinct k.lo k.hi)
    let res ← processTriplesProg n k triples
    let newEdges := res.map Prod.fst
    let newTargets := res.filterMap Prod.snd
    let (visited', queue') := enqueueUnseen visited rest newTargets
    traverseLoop n fuel visited' queue' (edges ++ newEdges)

/-- Algorithm 1 left-oriented traversal starting from
`key(ε) = (0, n - 1, 0)` with fuel `n`. Returns `(discoveredKeys, edgeReps)`. -/
def traverseMRepProg (n : ℕ) : FreeM (CSTQuery α) (List CanonicalKey × List (LeftEdgeRep α)) :=
  let rootKey : CanonicalKey := ⟨0, n - 1, 0⟩
  traverseLoop n n [rootKey] [rootKey] []

variable [LinearOrder α]

/-- Weighted cost of processing one triple is at most `21 * (Nat.log 2 n + 1) * tGNP`. -/
theorem cost_processExtProg_le {T : List α} {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight)
    (n : ℕ) (srcKey : CanonicalKey) (triple : α × ℕ × ℕ) :
    (processExtProg n srcKey triple).cost (cstOracle T) weight ≤
      21 * (Nat.log 2 n + 1) * tGNP := by
  rcases triple with ⟨a, p_a, q_a⟩
  unfold processExtProg CSTQuery.ask
  simp only [FreeM.cost_liftBind]
  have hlf1 : weight (.lf p_a) ≤ tGNP := hw.2.2.2.2.1 p_a
  have hlf2 : weight (.lf q_a) ≤ tGNP := hw.2.2.2.2.1 q_a
  split_ifs
  · simp only [FreeM.cost_liftBind, FreeM.cost_pure, cstOracle, add_zero]
    have hsa : weight (.sa (lfMap (bwtLast T) p_a)) ≤ tGNP := hw.1 _
    have hpos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
    have hmul : 3 * tGNP ≤ 21 * (Nat.log 2 n + 1) * tGNP := by
      calc 3 * tGNP ≤ 21 * tGNP := Nat.mul_le_mul_right tGNP (by decide)
        _ = 21 * 1 * tGNP := by rw [Nat.mul_one]
        _ ≤ 21 * (Nat.log 2 n + 1) * tGNP :=
          Nat.mul_le_mul_right tGNP (Nat.mul_le_mul_left 21 hpos)
    omega
  · simp only [FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, FreeM.eval_lift, cstOracle,
      add_zero]
    have hsa1 : weight (.sa (lfMap (bwtLast T) p_a)) ≤ tGNP := hw.1 _
    have hsa2 : weight (.sa (lfMap (bwtLast T) q_a)) ≤ tGNP := hw.1 _
    have hlce : weight (.lce ((suffixArray T)[lfMap (bwtLast T) p_a]!)
        ((suffixArray T)[lfMap (bwtLast T) q_a]!)) ≤ tGNP := hw.2.2.2.1 _ _
    have hsearch := cost_leftClosureSearchProg_le hw n (lfMap (bwtLast T) p_a)
      (lfMap (bwtLast T) q_a)
      (lce T ((suffixArray T)[lfMap (bwtLast T) p_a]!) ((suffixArray T)[lfMap (bwtLast T) q_a]!))
    set d := (leftClosureSearchProg (α := α) n (lfMap (bwtLast T) p_a) (lfMap (bwtLast T) q_a)
      (lce T ((suffixArray T)[lfMap (bwtLast T) p_a]!)
        ((suffixArray T)[lfMap (bwtLast T) q_a]!))).eval (cstOracle T)
    have hisa1 : weight (.isa ((suffixArray T)[lfMap (bwtLast T) p_a]! - d)) ≤ tGNP := hw.2.1 _
    have hisa2 : weight (.isa ((suffixArray T)[lfMap (bwtLast T) q_a]! - d)) ≤ tGNP := hw.2.1 _
    have h7 : 7 * tGNP ≤ 7 * (Nat.log 2 n + 1) * tGNP := by
      calc 7 * tGNP = 7 * 1 * tGNP := by rw [Nat.mul_one]
        _ ≤ 7 * (Nat.log 2 n + 1) * tGNP :=
          Nat.mul_le_mul_right tGNP (Nat.mul_le_mul_left 7 (Nat.succ_pos _))
    have hsum : 7 * (Nat.log 2 n + 1) * tGNP + 14 * (Nat.log 2 n + 1) * tGNP =
        21 * (Nat.log 2 n + 1) * tGNP := by
      have : (7 + 14) * ((Nat.log 2 n + 1) * tGNP) =
          7 * ((Nat.log 2 n + 1) * tGNP) + 14 * ((Nat.log 2 n + 1) * tGNP) :=
        Nat.add_mul 7 14 _
      simpa only [Nat.mul_assoc] using this.symm
    omega

/-- Weighted cost of processing a list of triples. -/
theorem cost_processTriplesProg_le {T : List α} {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight)
    (n : ℕ) (srcKey : CanonicalKey) (triples : List (α × ℕ × ℕ)) :
    (processTriplesProg n srcKey triples).cost (cstOracle T) weight ≤
      triples.length * (21 * (Nat.log 2 n + 1) * tGNP) := by
  induction triples with
  | nil => simp [processTriplesProg]
  | cons t ts ih =>
    simp only [processTriplesProg, FreeM.cost_bind, FreeM.cost_pure, add_zero, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    have h1 := cost_processExtProg_le hw n srcKey t
    omega

/-- Evaluation of `processTriplesProg` maps `eval ∘ processExtProg` across the triples. -/
theorem eval_processTriplesProg (T : List α) (n : ℕ) (srcKey : CanonicalKey)
    (triples : List (α × ℕ × ℕ)) :
    (processTriplesProg n srcKey triples).eval (cstOracle T) =
      triples.map fun t ↦ (processExtProg n srcKey t).eval (cstOracle T) := by
  induction triples with
  | nil => rfl
  | cons t ts ih =>
    simp only [processTriplesProg, FreeM.eval_bind, FreeM.eval_pure, List.map_cons, ih]

/-- Specification of one left-extension step `processExtProg` on `T = $S#`. -/
theorem IsMarkedString.eval_processExtProg_spec {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {w : List α} (hw : IsMaximalRepeat T w)
    {L_w R_w : ℕ} (hrng_w : IsSARange T w L_w R_w) {a : α} {p_a q_a : ℕ}
    (htriple : (a, p_a, q_a) ∈ bwtRangeDistinct (bwtLast T) L_w R_w) :
    let srcKey := canonicalKeyOf T w
    let res := (processExtProg T.length srcKey (a, p_a, q_a)).eval (cstOracle T)
    a ∈ lChar T w ∧
    ((occ T (a :: w) = 1 ∧
      ∃ pos ∈ startPositions T (a :: w), res = (.sink srcKey a pos, none)) ∨
     (2 ≤ occ T (a :: w) ∧
      res = (.internal srcKey (canonicalKeyOf T (bothClosure T (a :: w))) a
              (rightClosure T (a :: w)).length
              ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length),
            some (canonicalKeyOf T (bothClosure T (a :: w)))))) := by
  have ha : a ∈ lChar T w :=
    (h.mem_bwtRangeDistinct_fst_iff_lChar hw hrng_w).mp
      (List.mem_map.mpr ⟨(a, p_a, q_a), htriple, rfl⟩)
  have hrng_aw : IsSARange T (a :: w) (lfMap (bwtLast T) p_a) (lfMap (bwtLast T) q_a) :=
    h.isSARange_cons_of_lfMap hw hrng_w htriple
  have hwidth := occ_eq_range_width (List.cons_ne_nil a w) hrng_aw
  obtain ⟨hLR_le, hR_lt, hspec_aw⟩ := isSARange_iff.mp hrng_aw
  set L := lfMap (bwtLast T) p_a
  set R := lfMap (bwtLast T) q_a
  have hL_sa : L < (suffixArray T).length := by rw [length_suffixArray]; omega
  have hR_sa : R < (suffixArray T).length := by rw [length_suffixArray]; omega
  refine ⟨ha, ?_⟩
  unfold processExtProg CSTQuery.ask
  simp only [FreeM.eval_liftBind]
  split_ifs with hLR
  · left
    simp only [FreeM.eval_liftBind, FreeM.eval_pure, cstOracle] at hLR ⊢
    refine ⟨by omega, (suffixArray T)[L]!, ?_, rfl⟩
    rw [getElem!_pos (suffixArray T) L hL_sa]
    exact mem_startPositions_iff.mpr
      ⟨((isSuffixArray_suffixArray T).getElem_lt hL_sa).le,
        (hspec_aw L hL_sa).mpr ⟨le_rfl, hLR_le⟩⟩
  · right
    simp only [FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, cstOracle] at hLR ⊢
    have hocc2 : 2 ≤ occ T (a :: w) := by omega
    have hLR_lt : L < R := by omega
    have hrc := h.rightClosure_lce_spec hrng_aw hLR_lt
    have hm_eq : lce T ((suffixArray T)[L]!) ((suffixArray T)[R]!) =
        (rightClosure T (a :: w)).length := by
      rw [getElem!_pos (suffixArray T) L hL_sa, getElem!_pos (suffixArray T) R hR_sa]
      exact hrc.1.symm
    have hq_ne : rightClosure T (a :: w) ≠ [] := by
      intro hnil
      have hpre := prefix_rightClosure (mem_lChar_iff.mp ha)
      rw [hnil] at hpre
      exact List.cons_ne_nil a w (List.prefix_nil.mp hpre)
    have hlc := leftClosure_search_spec hq_ne hrc.2 hLR_lt
    have hbc_eq : bothClosure T (a :: w) = leftClosure T (rightClosure T (a :: w)) :=
      bothClosure_eq T (a :: w)
    have hd_le_n :
        (bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length ≤ T.length := by
      have hsub := (h.isMaximalRepeat_bothClosure hocc2).isSubstr.length_le
      omega
    have hd_eval : (leftClosureSearchProg (α := α) T.length L R
        (lce T ((suffixArray T)[L]!) ((suffixArray T)[R]!))).eval (cstOracle T) =
        (bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length := by
      rw [hm_eq, hbc_eq]
      exact eval_leftClosureSearchProg_eq (by omega) hR_lt
        (by rw [← hbc_eq]; exact hd_le_n) hlc.1
    rw [hd_eval, hm_eq]
    have hkey_bc : canonicalKeyOf T (bothClosure T (a :: w)) =
        ⟨min (isa T ((suffixArray T)[L]! -
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)))
          (isa T ((suffixArray T)[R]! -
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length))),
         max (isa T ((suffixArray T)[L]! -
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)))
          (isa T ((suffixArray T)[R]! -
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length))),
         (rightClosure T (a :: w)).length +
           ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)⟩ := by
      have hrng_bc := hlc.2.2
      rw [← hbc_eq] at hrng_bc
      rw [canonicalKeyOf_eq_of_isSARange hrng_bc]
      apply CanonicalKey.ext
      · simp only [leftShiftBounds_eq]
      · simp only [leftShiftBounds_eq]
      · have hlen_bc := hlc.2.1
        rw [← hbc_eq] at hlen_bc
        exact hlen_bc
    exact ⟨hocc2, by rw [← hkey_bc]⟩

/-- Canonical specification of the `LeftEdgeRep` corresponding to `(w, a)` on `T = $S#`. -/
def IsValidLeftEdgeRep (T : List α) (e : LeftEdgeRep α) : Prop :=
  ∃ (w : List α) (a : α),
    IsMaximalRepeat T w ∧ a ∈ lChar T w ∧
    ((occ T (a :: w) = 1 ∧
      ∃ pos ∈ startPositions T (a :: w), e = .sink (canonicalKeyOf T w) a pos) ∨
     (2 ≤ occ T (a :: w) ∧
      e = .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
        (rightClosure T (a :: w)).length
        ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)))

/-- Unfolding characterization of `IsValidLeftEdgeRep`. -/
theorem isValidLeftEdgeRep_iff {T : List α} {e : LeftEdgeRep α} :
    IsValidLeftEdgeRep T e ↔
      ∃ (w : List α) (a : α),
        IsMaximalRepeat T w ∧ a ∈ lChar T w ∧
        ((occ T (a :: w) = 1 ∧
          ∃ pos ∈ startPositions T (a :: w), e = .sink (canonicalKeyOf T w) a pos) ∨
         (2 ≤ occ T (a :: w) ∧
          e = .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
            (rightClosure T (a :: w)).length
            ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length))) := by rfl

private theorem enqueueUnseen_spec (visited queue cands : List CanonicalKey)
    (hndV : visited.Nodup) (hndQ : queue.Nodup) (hsub : ∀ x ∈ queue, x ∈ visited) :
    let res := enqueueUnseen visited queue cands
    res.1.Nodup ∧ res.2.Nodup ∧
      (∀ x, x ∈ res.1 ↔ x ∈ visited ∨ x ∈ cands) ∧
      (∀ x, x ∈ res.2 ↔ x ∈ queue ∨ (x ∈ cands ∧ x ∉ visited)) := by
  induction cands generalizing visited queue with
  | nil =>
    exact ⟨hndV, hndQ, fun x ↦ by simp [enqueueUnseen], fun x ↦ by simp [enqueueUnseen]⟩
  | cons k ks ih =>
    simp only [enqueueUnseen]
    split_ifs with hk
    · obtain ⟨h1, h2, h3, h4⟩ := ih visited queue hndV hndQ hsub
      refine ⟨h1, h2, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [h3]; simp only [List.mem_cons]
        constructor
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl hk
          · exact Or.inr hx
      · rw [h4]; simp only [List.mem_cons]
        constructor
        · rintro (hx | ⟨hx, hnv⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨Or.inr hx, hnv⟩
        · rintro (hx | ⟨rfl | hx, hnv⟩)
          · exact Or.inl hx
          · exact (hnv hk).elim
          · exact Or.inr ⟨hx, hnv⟩
    · have hndV' : (k :: visited).Nodup := List.nodup_cons.mpr ⟨hk, hndV⟩
      have hkQ : k ∉ queue := fun hq ↦ hk (hsub k hq)
      have hndQ' : (queue ++ [k]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hndQ, List.nodup_singleton k, fun a ha b hb heq ↦ by
          simp only [List.mem_singleton] at hb; subst hb; exact hkQ (heq ▸ ha)⟩
      have hsub' : ∀ x ∈ queue ++ [k], x ∈ k :: visited := by
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hq | rfl
        · exact Or.inr (hsub x hq)
        · exact Or.inl rfl
      obtain ⟨h1, h2, h3, h4⟩ := ih (k :: visited) (queue ++ [k]) hndV' hndQ' hsub'
      refine ⟨h1, h2, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [h3]; simp only [List.mem_cons]; tauto
      · rw [h4]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        constructor
        · rintro ((hx | rfl) | ⟨hx, hne, hnv⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨Or.inl rfl, hk⟩
          · exact Or.inr ⟨Or.inr hx, hnv⟩
        · rintro (hx | ⟨rfl | hx, hnv⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr rfl)
          · by_cases hxk : x = k
            · subst hxk; exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hx, hxk, hnv⟩

/-- Loop invariant and cost bound for `traverseLoop` on `T = $S#`. -/
private theorem traverseLoop_spec {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight) :
    ∀ (fuel : ℕ) (expanded visited queue : List CanonicalKey) (edges : List (LeftEdgeRep α)),
      expanded.length + fuel = T.length →
      expanded.Nodup → visited.Nodup → queue.Nodup →
      (∀ k ∈ visited, k ∈ expanded ∨ k ∈ queue) →
      (∀ k ∈ expanded, k ∈ visited ∧ k ∉ queue) →
      (∀ k ∈ queue, k ∈ visited) →
      (∀ k ∈ visited, ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w) →
      (∀ w, IsMaximalRepeat T w → canonicalKeyOf T w ∈ expanded →
        ∀ a ∈ lChar T w, 2 ≤ occ T (a :: w) →
          canonicalKeyOf T (bothClosure T (a :: w)) ∈ visited) →
      (∀ e, e ∈ edges ↔ ∃ w, IsMaximalRepeat T w ∧ canonicalKeyOf T w ∈ expanded ∧
        e.srcKey = canonicalKeyOf T w ∧ IsValidLeftEdgeRep T e) →
      edges.Nodup →
      let out := (traverseLoop (α := α) T.length fuel visited queue edges).eval (cstOracle T)
      out.1.Nodup ∧ out.2.Nodup ∧
      (∀ k ∈ out.1, ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w) ∧
      (∀ k ∈ visited, k ∈ out.1) ∧
      (∀ w, IsMaximalRepeat T w → canonicalKeyOf T w ∈ out.1 →
        ∀ a ∈ lChar T w, 2 ≤ occ T (a :: w) →
          canonicalKeyOf T (bothClosure T (a :: w)) ∈ out.1) ∧
      (∀ e, e ∈ out.2 ↔ ∃ w, IsMaximalRepeat T w ∧ canonicalKeyOf T w ∈ out.1 ∧
        e.srcKey = canonicalKeyOf T w ∧ IsValidLeftEdgeRep T e) ∧
      (traverseLoop (α := α) T.length fuel visited queue edges).cost (cstOracle T) weight ≤
        ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ expanded).sum
          (fun w ↦ (lChar T w).card) * (22 * (Nat.log 2 T.length + 1) * tGNP) := by
  intro fuel
  induction fuel with
  | zero =>
    intro expanded visited queue edges hfuel hndE hndV hndQ hcov hE hQ hmrep hclosed hedges hndEd
    exfalso
    have hsub_fin : expanded.toFinset.image (keyStr T) ⊆ mrepFinset T := by
      intro w hw_img
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw_img
      have hkV : k ∈ visited := (hE k (List.mem_toFinset.mp hk)).1
      obtain ⟨w₀, hm₀, rfl⟩ := hmrep k hkV
      rw [keyStr_canonicalKeyOf h.ne_nil hm₀.isSubstr, mem_mrepFinset_iff]
      exact hm₀
    have hinj : Set.InjOn (keyStr T) (expanded.toFinset : Set CanonicalKey) := by
      intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨w₁, hm₁, rfl⟩ := hmrep k₁ (hE k₁ (List.mem_toFinset.mp hk₁)).1
      obtain ⟨w₂, hm₂, rfl⟩ := hmrep k₂ (hE k₂ (List.mem_toFinset.mp hk₂)).1
      rw [keyStr_canonicalKeyOf h.ne_nil hm₁.isSubstr,
        keyStr_canonicalKeyOf h.ne_nil hm₂.isSubstr] at heq
      rw [heq]
    have hcard_exp : expanded.length < T.length := by
      calc expanded.length = expanded.toFinset.card := (List.toFinset_card_of_nodup hndE).symm
        _ = (expanded.toFinset.image (keyStr T)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (mrepFinset T).card := Finset.card_le_card hsub_fin
        _ < T.length := h.card_mrep_lt_length
    omega
  | succ fuel ih =>
    intro expanded visited queue edges hfuel hndE hndV hndQ hcov hE hQ hmrep hclosed hedges hndEd
    cases queue with
    | nil =>
      have hVeqE : ∀ k, k ∈ visited ↔ k ∈ expanded := fun k ↦
        ⟨fun hk ↦ (hcov k hk).elim id (fun hq ↦ (List.not_mem_nil hq).elim),
          fun hk ↦ (hE k hk).1⟩
      simp only [traverseLoop, FreeM.eval_pure, FreeM.cost_pure, Nat.zero_le, and_true]
      refine ⟨hndV, hndEd, hmrep, fun _ hk ↦ hk, fun w hm hk ↦ hclosed w hm ((hVeqE _).mp hk),
        fun e ↦ ?_⟩
      rw [hedges]
      exact ⟨fun ⟨w, hm, hk, hs, hv⟩ ↦ ⟨w, hm, (hVeqE _).mpr hk, hs, hv⟩,
        fun ⟨w, hm, hk, hs, hv⟩ ↦ ⟨w, hm, (hVeqE _).mp hk, hs, hv⟩⟩
    | cons k rest =>
      have hkV : k ∈ visited := hQ k List.mem_cons_self
      have hk_not_E : k ∉ expanded := fun hmem ↦ (hE k hmem).2 List.mem_cons_self
      have hk_not_rest : k ∉ rest := (List.nodup_cons.mp hndQ).1
      have hnd_rest : rest.Nodup := (List.nodup_cons.mp hndQ).2
      obtain ⟨w₀, hw₀, hk_eq⟩ := hmrep k hkV
      obtain ⟨L_w, R_w, hrng_w⟩ := exists_isSARange_of_isSubstr h.ne_nil hw₀.isSubstr
      have hk_rng : k = ⟨L_w, R_w, w₀.length⟩ := hk_eq.trans (canonicalKeyOf_eq_of_isSARange hrng_w)
      have hklo : k.lo = L_w := by rw [hk_rng]
      have hkhi : k.hi = R_w := by rw [hk_rng]
      set triples := bwtRangeDistinct (bwtLast T) L_w R_w
      set res := (processTriplesProg (α := α) T.length k triples).eval (cstOracle T)
      set newEdges := res.map Prod.fst
      set newTargets := res.filterMap Prod.snd
      have hres_eq : res = triples.map fun t ↦ (processExtProg T.length k t).eval (cstOracle T) :=
        eval_processTriplesProg T T.length k triples
      have hnewE_valid : ∀ e ∈ newEdges,
          e.srcKey = k ∧ IsValidLeftEdgeRep T e := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        rw [hres_eq] at hp
        obtain ⟨⟨a, p_a, q_a⟩, htr, rfl⟩ := List.mem_map.mp hp
        have hstep := h.eval_processExtProg_spec hw₀ hrng_w htr
        rw [← hk_eq] at hstep
        refine ⟨?_, w₀, a, hw₀, hstep.1, ?_⟩
        · rcases hstep.2 with ⟨_, pos, _, heq⟩ | ⟨_, heq⟩ <;> simp [heq, LeftEdgeRep.srcKey]
        · rw [← hk_eq]
          rcases hstep.2 with ⟨h1, pos, hpos, heq⟩ | ⟨h2, heq⟩
          · left; exact ⟨h1, pos, hpos, by simpa using congrArg Prod.fst heq⟩
          · right; exact ⟨h2, by simpa using congrArg Prod.fst heq⟩
      have hnewE_complete : ∀ e, e.srcKey = k → IsValidLeftEdgeRep T e → e ∈ newEdges := by
        rintro e hsrc ⟨w, a, hw, ha, hcase⟩
        have hw_eq : w = w₀ := by
          have hk_w : canonicalKeyOf T w = canonicalKeyOf T w₀ := by
            rw [← hk_eq, ← hsrc]
            rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          exact canonicalKeyOf_inj h.ne_nil hw.isSubstr hw₀.isSubstr hk_w
        subst hw_eq
        have ha_fst : a ∈ triples.map Prod.fst :=
          (h.mem_bwtRangeDistinct_fst_iff_lChar hw hrng_w).mpr ha
        obtain ⟨⟨a', p_a, q_a⟩, htr, ha_eq⟩ := List.mem_map.mp ha_fst
        dsimp only at ha_eq; subst ha_eq
        have hstep := h.eval_processExtProg_spec hw hrng_w htr
        rw [← hk_eq] at hstep
        refine List.mem_map.mpr
          ⟨(processExtProg T.length k (a', p_a, q_a)).eval (cstOracle T),
            hres_eq ▸ List.mem_map.mpr ⟨(a', p_a, q_a), htr, rfl⟩, ?_⟩
        rcases hcase with ⟨h1, pos, hpos, rfl⟩ | ⟨h2, rfl⟩
        · rcases hstep.2 with ⟨_, pos', hpos', heq⟩ | ⟨h2', _⟩
          · have hpos_eq : pos' = pos := by
              have hcard1 : (startPositions T (a' :: w)).card ≤ 1 := by
                rw [← occ_eq_card_startPositions]; omega
              exact Finset.card_le_one.mp hcard1 _ hpos' _ hpos
            subst hpos_eq
            simpa [hk_eq] using congrArg Prod.fst heq
          · omega
        · rcases hstep.2 with ⟨h1', _⟩ | ⟨_, heq⟩
          · omega
          · simpa [hk_eq] using congrArg Prod.fst heq
      have hnewE_nodup : newEdges.Nodup := by
        have hnd_fst : (triples.map Prod.fst).Nodup :=
          (isBWTRangeDistinctSpec_iff.mp
            (isBWTRangeDistinctSpec_bwtRangeDistinct (bwtLast T) L_w R_w)).1
        have hch_map : newEdges.map LeftEdgeRep.ch = triples.map Prod.fst := by
          simp only [newEdges, hres_eq, List.map_map]
          refine List.map_congr_left fun t htr ↦ ?_
          rcases t with ⟨a, p_a, q_a⟩
          have hstep := h.eval_processExtProg_spec hw₀ hrng_w htr
          rw [← hk_eq] at hstep
          rcases hstep.2 with ⟨_, _, _, heq⟩ | ⟨_, heq⟩ <;>
            simp [Function.comp, heq, LeftEdgeRep.ch]
        exact List.Nodup.of_map LeftEdgeRep.ch (hch_map ▸ hnd_fst)
      have hnewT_spec : ∀ tk, tk ∈ newTargets ↔
          ∃ a ∈ lChar T w₀, 2 ≤ occ T (a :: w₀) ∧
            tk = canonicalKeyOf T (bothClosure T (a :: w₀)) := by
        intro tk
        simp only [newTargets, List.mem_filterMap, hres_eq, List.mem_map]
        constructor
        · rintro ⟨p, ⟨⟨a, p_a, q_a⟩, htr, rfl⟩, hp⟩
          have hstep := h.eval_processExtProg_spec hw₀ hrng_w htr
          rw [← hk_eq] at hstep
          rcases hstep.2 with ⟨_, _, _, heq⟩ | ⟨h2, heq⟩
          · simp only [heq] at hp; cases hp
          · simp only [heq] at hp; exact ⟨a, hstep.1, h2, (Option.some.inj hp).symm⟩
        · rintro ⟨a, ha, h2, rfl⟩
          have ha_fst : a ∈ triples.map Prod.fst :=
            (h.mem_bwtRangeDistinct_fst_iff_lChar hw₀ hrng_w).mpr ha
          obtain ⟨⟨a', p_a, q_a⟩, htr, ha_eq⟩ := List.mem_map.mp ha_fst
          dsimp only at ha_eq; subst ha_eq
          have hstep := h.eval_processExtProg_spec hw₀ hrng_w htr
          rw [← hk_eq] at hstep
          rcases hstep.2 with ⟨h1, _⟩ | ⟨_, heq⟩
          · omega
          · exact ⟨_, ⟨(a', p_a, q_a), htr, rfl⟩, by rw [heq]⟩
      have hsub_rest : ∀ x ∈ rest, x ∈ visited := fun x hx ↦ hQ x (List.mem_cons_of_mem k hx)
      have henq := enqueueUnseen_spec visited rest newTargets hndV hnd_rest hsub_rest
      set vq := enqueueUnseen visited rest newTargets
      have hndE' : (k :: expanded).Nodup := List.nodup_cons.mpr ⟨hk_not_E, hndE⟩
      have hcov' : ∀ x ∈ vq.1, x ∈ k :: expanded ∨ x ∈ vq.2 := by
        intro x hx
        rcases (henq.2.2.1 x).mp hx with hxV | hxT
        · rcases hcov x hxV with hxE | hxQ
          · exact Or.inl (List.mem_cons_of_mem k hxE)
          · rcases List.mem_cons.mp hxQ with rfl | hxR
            · exact Or.inl List.mem_cons_self
            · exact Or.inr ((henq.2.2.2 x).mpr (Or.inl hxR))
        · by_cases hxV : x ∈ visited
          · rcases hcov x hxV with hxE | hxQ
            · exact Or.inl (List.mem_cons_of_mem k hxE)
            · rcases List.mem_cons.mp hxQ with rfl | hxR
              · exact Or.inl List.mem_cons_self
              · exact Or.inr ((henq.2.2.2 x).mpr (Or.inl hxR))
          · exact Or.inr ((henq.2.2.2 x).mpr (Or.inr ⟨hxT, hxV⟩))
      have hE' : ∀ x ∈ k :: expanded, x ∈ vq.1 ∧ x ∉ vq.2 := by
        intro x hx
        rcases List.mem_cons.mp hx with hxk | hxE
        · subst hxk
          refine ⟨(henq.2.2.1 x).mpr (Or.inl hkV), fun hq ↦ ?_⟩
          rcases (henq.2.2.2 x).mp hq with hR | ⟨_, hnv⟩
          · exact hk_not_rest hR
          · exact hnv hkV
        · obtain ⟨hxV, hxQ⟩ := hE x hxE
          refine ⟨(henq.2.2.1 x).mpr (Or.inl hxV), fun hq ↦ ?_⟩
          rcases (henq.2.2.2 x).mp hq with hR | ⟨_, hnv⟩
          · exact hxQ (List.mem_cons_of_mem k hR)
          · exact hnv hxV
      have hQ' : ∀ x ∈ vq.2, x ∈ vq.1 := by
        intro x hx
        rcases (henq.2.2.2 x).mp hx with hR | ⟨hT, _⟩
        · exact (henq.2.2.1 x).mpr (Or.inl (hsub_rest x hR))
        · exact (henq.2.2.1 x).mpr (Or.inr hT)
      have hmrep' : ∀ x ∈ vq.1, ∃ w, IsMaximalRepeat T w ∧ x = canonicalKeyOf T w := by
        intro x hx
        rcases (henq.2.2.1 x).mp hx with hxV | hxT
        · exact hmrep x hxV
        · obtain ⟨a, _, h2, rfl⟩ := (hnewT_spec x).mp hxT
          exact ⟨bothClosure T (a :: w₀), h.isMaximalRepeat_bothClosure h2, rfl⟩
      have hclosed' : ∀ w, IsMaximalRepeat T w → canonicalKeyOf T w ∈ k :: expanded →
          ∀ a ∈ lChar T w, 2 ≤ occ T (a :: w) →
            canonicalKeyOf T (bothClosure T (a :: w)) ∈ vq.1 := by
        intro w hm hmem a ha h2
        rcases List.mem_cons.mp hmem with hwk | hwE
        · have hw_eq : w = w₀ :=
            canonicalKeyOf_inj h.ne_nil hm.isSubstr hw₀.isSubstr (hwk.trans hk_eq)
          subst hw_eq
          exact (henq.2.2.1 _).mpr (Or.inr ((hnewT_spec _).mpr ⟨a, ha, h2, rfl⟩))
        · exact (henq.2.2.1 _).mpr (Or.inl (hclosed w hm hwE a ha h2))
      have hedges' : ∀ e, e ∈ edges ++ newEdges ↔
          ∃ w, IsMaximalRepeat T w ∧ canonicalKeyOf T w ∈ k :: expanded ∧
            e.srcKey = canonicalKeyOf T w ∧ IsValidLeftEdgeRep T e := by
        intro e
        rw [List.mem_append, hedges]
        constructor
        · rintro (⟨w, hm, hwE, hs, hv⟩ | heNew)
          · exact ⟨w, hm, List.mem_cons_of_mem k hwE, hs, hv⟩
          · obtain ⟨hs, hv⟩ := hnewE_valid e heNew
            exact ⟨w₀, hw₀, hk_eq ▸ List.mem_cons_self, hs.trans hk_eq, hv⟩
        · rintro ⟨w, hm, hmem, hs, hv⟩
          rcases List.mem_cons.mp hmem with hwk | hwE
          · exact Or.inr (hnewE_complete e (hs.trans hwk) hv)
          · exact Or.inl ⟨w, hm, hwE, hs, hv⟩
      have hndEd' : (edges ++ newEdges).Nodup := by
        rw [List.nodup_append]
        refine ⟨hndEd, hnewE_nodup, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
        subst heq
        obtain ⟨w, hm, hwE, hs₁, _⟩ := (hedges e₁).mp he₁
        obtain ⟨hs₂, _⟩ := hnewE_valid e₁ he₂
        have hk_in : k ∈ expanded := by rwa [← hs₂, hs₁]
        exact hk_not_E hk_in
      have hrec := ih (k :: expanded) vq.1 vq.2 (edges ++ newEdges) (by simp; omega)
        hndE' henq.1 henq.2.1 hcov' hE' hQ' hmrep' hclosed' hedges' hndEd'
      simp only [traverseLoop, CSTQuery.ask, FreeM.eval_bind, FreeM.eval_lift, FreeM.cost_bind,
        FreeM.cost_lift, cstOracle, hklo, hkhi]
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1,
        fun x hx ↦ hrec.2.2.2.1 x ((henq.2.2.1 x).mpr (Or.inl hx)),
        hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      have hcost_rd : weight (.rangeDistinct L_w R_w) ≤
          (lChar T w₀).card * tGNP := by
        have h1 := hw.2.2.2.2.2 L_w R_w
        rwa [h.length_bwtRangeDistinct_eq_card_lChar hw₀ hrng_w] at h1
      have hcost_tr : (processTriplesProg (α := α) T.length k triples).cost (cstOracle T) weight ≤
          (lChar T w₀).card * (21 * (Nat.log 2 T.length + 1) * tGNP) := by
        have h1 := cost_processTriplesProg_le hw T.length k triples
        rwa [h.length_bwtRangeDistinct_eq_card_lChar hw₀ hrng_w] at h1
      have hcost_step : weight (.rangeDistinct L_w R_w) +
          (processTriplesProg (α := α) T.length k triples).cost (cstOracle T) weight ≤
          (lChar T w₀).card * (22 * (Nat.log 2 T.length + 1) * tGNP) := by
        have h1t : (lChar T w₀).card * tGNP ≤
            (lChar T w₀).card * (1 * (Nat.log 2 T.length + 1) * tGNP) := by
          refine Nat.mul_le_mul_left _ ?_
          rw [Nat.one_mul]
          exact Nat.le_mul_of_pos_left tGNP (Nat.succ_pos _)
        have hsum22 : (lChar T w₀).card * (1 * (Nat.log 2 T.length + 1) * tGNP) +
            (lChar T w₀).card * (21 * (Nat.log 2 T.length + 1) * tGNP) =
            (lChar T w₀).card * (22 * (Nat.log 2 T.length + 1) * tGNP) := by
          rw [← Nat.mul_add]
          congr 1
          have : (1 + 21) * ((Nat.log 2 T.length + 1) * tGNP) =
              1 * ((Nat.log 2 T.length + 1) * tGNP) + 21 * ((Nat.log 2 T.length + 1) * tGNP) :=
            Nat.add_mul 1 21 _
          simpa only [Nat.mul_assoc] using this.symm
        omega
      have hfin_split :
          ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ expanded) =
            insert w₀ ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ k :: expanded) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons, not_or]
        constructor
        · rintro ⟨hm, hnot⟩
          by_cases heq : w = w₀
          · exact Or.inl heq
          · refine Or.inr ⟨hm, fun hwk ↦ heq ?_, hnot⟩
            exact canonicalKeyOf_inj h.ne_nil ((mem_mrepFinset_iff.mp hm).isSubstr) hw₀.isSubstr
              (hwk.trans hk_eq)
        · rintro (rfl | ⟨hm, _, hnot⟩)
          · exact ⟨mem_mrepFinset_iff.mpr hw₀, hk_eq ▸ hk_not_E⟩
          · exact ⟨hm, hnot⟩
      have hw₀_not_in :
          w₀ ∉ (mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ k :: expanded := by
        simp [hk_eq]
      have hsum_split :
          ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ expanded).sum
            (fun w ↦ (lChar T w).card) =
          (lChar T w₀).card +
            ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ k :: expanded).sum
              (fun w ↦ (lChar T w).card) := by
        rw [hfin_split, Finset.sum_insert hw₀_not_in]
      have hrec_cost := hrec.2.2.2.2.2.2
      rw [hsum_split, Nat.add_mul]
      calc weight (.rangeDistinct L_w R_w) +
            ((processTriplesProg (α := α) T.length k triples).cost (cstOracle T) weight +
              (traverseLoop (α := α) T.length fuel vq.1 vq.2 (edges ++ newEdges)).cost
                (cstOracle T) weight)
          = (weight (.rangeDistinct L_w R_w) +
              (processTriplesProg (α := α) T.length k triples).cost (cstOracle T) weight) +
            (traverseLoop (α := α) T.length fuel vq.1 vq.2 (edges ++ newEdges)).cost
              (cstOracle T) weight := (Nat.add_assoc _ _ _).symm
        _ ≤ (lChar T w₀).card * (22 * (Nat.log 2 T.length + 1) * tGNP) +
            ((mrepFinset T).filter fun w ↦ canonicalKeyOf T w ∉ k :: expanded).sum
              (fun w ↦ (lChar T w).card) * (22 * (Nat.log 2 T.length + 1) * tGNP) :=
          Nat.add_le_add hcost_step hrec_cost

/-- **Complete specification of Algorithm 1's traversal (`traverseMRepProg`)**, establishing
**Lemma 6** and **Lemma 3**:
1. `out.1` is a duplicate-free list of the canonical keys `{ canonicalKeyOf T w | w ∈ MRep(T) }`.
2. `out.2` is a duplicate-free list of exactly the left-extension edge representations of all
   `w ∈ MRep(T)` and `a ∈ lChar T w` (with exact length `out.2.length = eL T`).
3. The total CST query cost of `traverseMRepProg T.length` under any `CSTWeightBound T tGNP weight`
   is at most `22 * eL T * (Nat.log 2 T.length + 1) * tGNP`. -/
theorem IsMarkedString.traverseMRepProg_spec {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) {tGNP : ℕ}
    {weight : {ι : Type} → CSTQuery α ι → ℕ} (hw : CSTWeightBound T tGNP weight) :
    let out := (traverseMRepProg (α := α) T.length).eval (cstOracle T)
    out.1.Nodup ∧ out.2.Nodup ∧
    (∀ k, k ∈ out.1 ↔ ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w) ∧
    (∀ e, e ∈ out.2 ↔ IsValidLeftEdgeRep T e) ∧
    out.1.length ≤ eL T ∧
    out.2.length = eL T ∧
    (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight ≤
      22 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
  have hroot_eq : (⟨0, T.length - 1, 0⟩ : CanonicalKey) = canonicalKeyOf T [] :=
    (canonicalKeyOf_nil h.ne_nil).symm
  have hspec := traverseLoop_spec h hw T.length [] [⟨0, T.length - 1, 0⟩] [⟨0, T.length - 1, 0⟩] []
    (by simp) List.nodup_nil (List.nodup_singleton _) (List.nodup_singleton _)
    (fun _ hx ↦ Or.inr hx) (fun _ hx ↦ (List.not_mem_nil hx).elim) (fun _ hx ↦ hx)
    (fun k hk ↦ by
      simp only [List.mem_singleton] at hk; subst hk
      exact ⟨[], h.isMaximalRepeat_nil, hroot_eq⟩)
    (fun _ _ hx ↦ (List.not_mem_nil hx).elim)
    (fun e ↦ by simp)
    List.nodup_nil
  set out := (traverseMRepProg (α := α) T.length).eval (cstOracle T)
  have hnd1 : out.1.Nodup := hspec.1
  have hnd2 : out.2.Nodup := hspec.2.1
  have hall_mrep : ∀ w, IsMaximalRepeat T w → canonicalKeyOf T w ∈ out.1 := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      intro hm
      rcases eq_or_ne w [] with rfl | hwne
      · exact hspec.2.2.2.1 _ (hroot_eq ▸ List.mem_singleton_self _)
      · obtain ⟨u, a, hu, hulen, ha, hocc2, _, hbc⟩ := h.exists_mrep_pred_of_ne_nil hm hwne
        have hu_in : canonicalKeyOf T u ∈ out.1 := ih u.length (by omega) u rfl hu
        rw [← hbc]
        exact hspec.2.2.2.2.1 u hu hu_in a ha hocc2
  have hkeys_iff : ∀ k, k ∈ out.1 ↔ ∃ w, IsMaximalRepeat T w ∧ k = canonicalKeyOf T w := fun k ↦
    ⟨hspec.2.2.1 k, fun ⟨w, hm, heq⟩ ↦ heq ▸ hall_mrep w hm⟩
  have hedges_spec : ∀ e, e ∈ out.2 ↔
      ∃ w, IsMaximalRepeat T w ∧ canonicalKeyOf T w ∈ out.1 ∧
        e.srcKey = canonicalKeyOf T w ∧ IsValidLeftEdgeRep T e := hspec.2.2.2.2.2.1
  have hedges_iff : ∀ e, e ∈ out.2 ↔ IsValidLeftEdgeRep T e := by
    intro e
    rw [hedges_spec]
    constructor
    · rintro ⟨_, _, _, _, hv⟩; exact hv
    · intro hv
      obtain ⟨w, a, hm, ha, hcase⟩ := hv
      refine ⟨w, hm, hall_mrep w hm, ?_, w, a, hm, ha, hcase⟩
      rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hkeys_le : out.1.length ≤ eL T := by
    have hcard_mrep : out.1.length = (mrepFinset T).card := by
      have himg : out.1.toFinset = (mrepFinset T).image (canonicalKeyOf T) := by
        ext k
        simp only [List.mem_toFinset, Finset.mem_image, mem_mrepFinset_iff, hkeys_iff]
        exact ⟨fun ⟨w, hm, heq⟩ ↦ ⟨w, hm, heq.symm⟩, fun ⟨w, hm, heq⟩ ↦ ⟨w, hm, heq.symm⟩⟩
      rw [← List.toFinset_card_of_nodup hnd1, himg, Finset.card_image_of_injOn]
      intro w₁ hw₁ w₂ hw₂ heq
      exact canonicalKeyOf_inj h.ne_nil
        (mem_mrepFinset_iff.mp hw₁).isSubstr (mem_mrepFinset_iff.mp hw₂).isSubstr heq
    rw [hcard_mrep, eL_eq_sum]
    calc (mrepFinset T).card = ∑ _w ∈ mrepFinset T, 1 := by simp
      _ ≤ ∑ w ∈ mrepFinset T, (lChar T w).card :=
        Finset.sum_le_sum fun w hw_m ↦ by
          have := (mem_mrepFinset_iff.mp hw_m).leftMaximal.two_le_card; omega
  have hedges_len : out.2.length = eL T := by
    rw [← List.toFinset_card_of_nodup hnd2, eL_eq_sum]
    let pairFinset : Finset (List α × α) :=
      (mrepFinset T).biUnion fun w ↦ (lChar T w).image fun a ↦ (w, a)
    have hcard_pairs : pairFinset.card = ∑ w ∈ mrepFinset T, (lChar T w).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ heq ↦ (Prod.mk.inj heq).2
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hcard_pairs]
    refine Finset.card_bij (fun e _ ↦ (keyStr T e.srcKey, e.ch)) ?_ ?_ ?_
    · intro e he
      obtain ⟨w, a, hm, ha, hcase⟩ := (hedges_iff e).mp (List.mem_toFinset.mp he)
      have hsrc : e.srcKey = canonicalKeyOf T w := by
        rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hch : e.ch = a := by
        rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      rw [hsrc, hch, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
      exact Finset.mem_biUnion.mpr ⟨w, mem_mrepFinset_iff.mpr hm,
        Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨w₁, a₁, hm₁, ha₁, hc₁⟩ := (hedges_iff e₁).mp (List.mem_toFinset.mp he₁)
      obtain ⟨w₂, a₂, hm₂, ha₂, hc₂⟩ := (hedges_iff e₂).mp (List.mem_toFinset.mp he₂)
      have hsrc₁ : e₁.srcKey = canonicalKeyOf T w₁ := by
        rcases hc₁ with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hch₁ : e₁.ch = a₁ := by rcases hc₁ with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hsrc₂ : e₂.srcKey = canonicalKeyOf T w₂ := by
        rcases hc₂ with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hch₂ : e₂.ch = a₂ := by rcases hc₂ with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      rw [hsrc₁, hch₁, hsrc₂, hch₂, keyStr_canonicalKeyOf h.ne_nil hm₁.isSubstr,
        keyStr_canonicalKeyOf h.ne_nil hm₂.isSubstr] at heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rcases hc₁ with ⟨h1, pos₁, hpos₁, rfl⟩ | ⟨h2, rfl⟩ <;>
        rcases hc₂ with ⟨h1', pos₂, hpos₂, rfl⟩ | ⟨h2', rfl⟩
      · have hcard1 : (startPositions T (a₁ :: w₁)).card ≤ 1 := by
          rw [← occ_eq_card_startPositions]; omega
        rw [Finset.card_le_one.mp hcard1 _ hpos₁ _ hpos₂]
      · omega
      · omega
      · rfl
    · intro p hp
      obtain ⟨w, hw_m, hp_img⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp_img
      have hm := mem_mrepFinset_iff.mp hw_m
      have hpos_occ : 0 < occ T (a :: w) := isSubstr_iff_occ_pos.mp (mem_lChar_iff.mp ha)
      rcases lt_or_ge (occ T (a :: w)) 2 with hlt2 | hge2
      · have hocc1 : occ T (a :: w) = 1 := by omega
        obtain ⟨pos, hpos⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_lChar_iff.mp ha)
        refine ⟨.sink (canonicalKeyOf T w) a pos,
          List.mem_toFinset.mpr ((hedges_iff _).mpr ⟨w, a, hm, ha, Or.inl ⟨hocc1, pos, hpos, rfl⟩⟩),
          ?_⟩
        simp [LeftEdgeRep.srcKey, LeftEdgeRep.ch, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
      · refine ⟨.internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
          (rightClosure T (a :: w)).length
          ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length),
          List.mem_toFinset.mpr ((hedges_iff _).mpr ⟨w, a, hm, ha, Or.inr ⟨hge2, rfl⟩⟩), ?_⟩
        simp [LeftEdgeRep.srcKey, LeftEdgeRep.ch, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
  have hcost : (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight ≤
      22 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
    have h1 := hspec.2.2.2.2.2.2
    simp only [List.not_mem_nil, not_false_eq_true, Finset.filter_true] at h1
    rw [← eL_eq_sum] at h1
    have hmul_eq : eL T * (22 * (Nat.log 2 T.length + 1) * tGNP) =
        22 * eL T * (Nat.log 2 T.length + 1) * tGNP := by
      calc eL T * (22 * (Nat.log 2 T.length + 1) * tGNP)
          = (eL T * 22) * (Nat.log 2 T.length + 1) * tGNP := by simp only [Nat.mul_assoc]
        _ = 22 * eL T * (Nat.log 2 T.length + 1) * tGNP := by rw [Nat.mul_comm (eL T) 22]
    rwa [hmul_eq] at h1
  exact ⟨hspec.1, hspec.2.1, hkeys_iff, hedges_iff, hkeys_le, hedges_len, hcost⟩

/-- **Lemma 3**: Uniform constants `C_t, C_s` independent of the
input string such that over all maximal repeats processed by Algorithm 1 on `T = $S#`, the
interval computations take at most `C_t * eL(T) * (log₂ n + 1) * tGNP` time and store at most
`C_s * eL(T)` edge representations and discovered keys. -/
theorem extension_cost_bound :
    ∃ C_t C_s : ℕ, ∀ {α : Type} [LinearOrder α] (S T : List α) (dollar hsh : α),
      IsMarkedString S dollar hsh T →
      ∀ (tGNP : ℕ) (weight : {ι : Type} → CSTQuery α ι → ℕ),
        CSTWeightBound T tGNP weight →
        (traverseMRepProg (α := α) T.length).cost (cstOracle T) weight ≤
          C_t * eL T * (Nat.log 2 T.length + 1) * tGNP ∧
        ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).1.length +
          ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2.length ≤
            C_s * eL T := by
  refine ⟨22, 2, fun S T dollar hsh h tGNP weight hw ↦ ?_⟩
  have hspec := h.traverseMRepProg_spec hw
  exact ⟨hspec.2.2.2.2.2.2, by omega⟩

/-- **Lemma 6**: Every edge representation added by
Algorithm 1 corresponds to a left extension `(w, a)` of a maximal repeat `w ∈ MRep(T)`, and
conversely every left-oriented CDAWG edge of `T = $S#` is represented by a unique edge
representation added by Algorithm 1. -/
theorem IsMarkedString.edge_representations_spec {S T : List α} {dollar hsh : α}
    (h : IsMarkedString S dollar hsh T) :
    let edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
    (∀ e ∈ edges, IsValidLeftEdgeRep T e) ∧
    (∀ u v : CDAWGNode α, ∀ a : α,
      IsLeftOrientedCDAWGEdge T u v a ↔
        ∃ e ∈ edges, e.ch = a ∧ u = .internal (keyStr T e.srcKey) ∧
          match e with
          | .sink _ _ _ => v = .sink
          | .internal _ dstKey _ _ _ => v = .internal (keyStr T dstKey)) := by
  have hspec := h.traverseMRepProg_spec (cstWeightBound_default T 1)
  set edges := ((traverseMRepProg (α := α) T.length).eval (cstOracle T)).2
  refine ⟨fun e he ↦ (hspec.2.2.2.1 e).mp he, fun u v a ↦ ?_⟩
  rw [isLeftOrientedCDAWGEdge_iff]
  constructor
  · rintro ⟨w, rfl, hm, ha, ⟨h2, rfl⟩ | ⟨h1, rfl⟩⟩
    · let e : LeftEdgeRep α :=
        .internal (canonicalKeyOf T w) (canonicalKeyOf T (bothClosure T (a :: w))) a
          (rightClosure T (a :: w)).length
          ((bothClosure T (a :: w)).length - (rightClosure T (a :: w)).length)
      refine ⟨e, (hspec.2.2.2.1 e).mpr ⟨w, a, hm, ha, Or.inr ⟨h2, rfl⟩⟩, rfl, ?_, ?_⟩
      · simp [e, LeftEdgeRep.srcKey, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
      · simp [e, keyStr_canonicalKeyOf h.ne_nil (h.isMaximalRepeat_bothClosure h2).isSubstr]
    · obtain ⟨pos, hpos⟩ := isSubstr_iff_startPositions_nonempty.mp (mem_lChar_iff.mp ha)
      let e : LeftEdgeRep α := .sink (canonicalKeyOf T w) a pos
      refine ⟨e, (hspec.2.2.2.1 e).mpr ⟨w, a, hm, ha, Or.inl ⟨h1, pos, hpos, rfl⟩⟩, rfl, ?_, rfl⟩
      simp [e, LeftEdgeRep.srcKey, keyStr_canonicalKeyOf h.ne_nil hm.isSubstr]
  · rintro ⟨e, he, hch, hu, hv⟩
    obtain ⟨w, a', hm, ha', hcase⟩ := (hspec.2.2.2.1 e).mp he
    rcases hcase with ⟨h1, pos, _, rfl⟩ | ⟨h2, rfl⟩
    · simp only [LeftEdgeRep.ch, LeftEdgeRep.srcKey,
        keyStr_canonicalKeyOf h.ne_nil hm.isSubstr] at hch hu hv
      subst hch hu hv
      exact ⟨w, rfl, hm, ha', Or.inr ⟨h1, rfl⟩⟩
    · simp only [LeftEdgeRep.ch, LeftEdgeRep.srcKey,
        keyStr_canonicalKeyOf h.ne_nil hm.isSubstr,
        keyStr_canonicalKeyOf h.ne_nil (h.isMaximalRepeat_bothClosure h2).isSubstr] at hch hu hv
      subst hch hu hv
      exact ⟨w, rfl, hm, ha', Or.inl ⟨h2, rfl⟩⟩

end Traversal

end Papers.arxiv_2607_01636
