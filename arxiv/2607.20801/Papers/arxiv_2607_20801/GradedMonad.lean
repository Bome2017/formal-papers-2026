module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2607_20801.Grades
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Ring

/-!
# The Graded Monad DSL and Credal Semantics

Formalizes the `Imp` syntax (`§3`), smart constructors and derived combinators (`knight`, `tag`,
`flip`, `observe`, `interval`, `knightMap`, `intervalMap`, `tagMap`, `foldN`, `scanN`, `foldmN`),
the denotational graded monad semantics $T_g(a) = (2^g \to D(a))$ with per-valuation conditioning
renormalization (`§3.6`, `§4.2`), credal sets (`convexHull`), and the graded monad laws (left and
right identity, associativity, commutativity under disjoint grades, and tag invariance, `§3.3`,
`§3.6`).

## Main declarations

- `Papers.arxiv_2607_20801.Imp`: graded monad syntax tree indexed by strictly sorted lists of
  Knightian uncertainty names.
- `Papers.arxiv_2607_20801.knight`, `Papers.arxiv_2607_20801.tag`,
  `Papers.arxiv_2607_20801.interval`, `Papers.arxiv_2607_20801.knightMap`,
  `Papers.arxiv_2607_20801.intervalMap`, `Papers.arxiv_2607_20801.tagMap`,
  `Papers.arxiv_2607_20801.foldN`, `Papers.arxiv_2607_20801.scanN`,
  `Papers.arxiv_2607_20801.foldmN`: smart constructors and library combinators (`§3.1`, `§3.4`).
- `Papers.arxiv_2607_20801.weightedOutcomes`, `Papers.arxiv_2607_20801.massOfImp`,
  `Papers.arxiv_2607_20801.totalMassOfImp`, `Papers.arxiv_2607_20801.condProbOfImp`:
  denotational graded monad semantics and per-valuation normalization.
- `Papers.arxiv_2607_20801.credalVertices`, `Papers.arxiv_2607_20801.credalVerticesList`,
  `Papers.arxiv_2607_20801.credalSet`, `Papers.arxiv_2607_20801.denotePMF`:
  extreme-point distributions, convex-hull credal set, and Mathlib `PMF` denotation.
- `Papers.arxiv_2607_20801.intervalProbability_interval`,
  `Papers.arxiv_2607_20801.credalSet_interval`: exact interval and credal-set characterizations
  for `interval n lo hi`.
- `Papers.arxiv_2607_20801.massOfImp_bind_assoc`,
  `Papers.arxiv_2607_20801.massOfImp_bind_comm`,
  `Papers.arxiv_2607_20801.credalSet_bind_comm`,
  `Papers.arxiv_2607_20801.credalSet_impTag`,
  `Papers.arxiv_2607_20801.denotePMF_bind_comm`: graded monad laws, commutativity under disjoint
  grades, and tag invariance.

## Source correspondence

- `pearl.tex` §1, §3, §3.1, §3.2, §3.3, §3.4, §3.6 (graded monad
  laws and partiality), and §4.2 (renormalization).
-/

public section

namespace Papers.arxiv_2607_20801

/-- Graded monad syntax tree for imprecise probabilistic programs (`§3`).
The grade `g : List KnightName` tracks the active sources of Knightian uncertainty as a
strictly sorted list of names, enforcing disjointness on `impBind` via `mergeGrades`. -/
inductive Imp : List KnightName → Type → Type 1 where
  | impReturn {α : Type} (a : α) : Imp [] α
  | impBind {α β : Type} {g1 g2 g : List KnightName}
      (hmerge : mergeGrades g1 g2 = some g) (m : Imp g1 α) (f : α → Imp g2 β) : Imp g β
  | impFlip (p : ℝ) : Imp [] Bool
  | impKnight (n : KnightName) : Imp [n] Bool
  | impObserve (b : Bool) : Imp [] Unit
  | impTag (t : KnightName) {α : Type} {g : List KnightName} (m : Imp g α) :
      Imp (tagGrade t g) α

/-- Every `Imp g α` term yields at least one syntactic return branch, so its output type is
inhabited. -/
private theorem imp_nonempty_output {α : Type} {g : List KnightName} (m : Imp g α) :
    Nonempty α := by
  induction m with
  | impReturn a => exact ⟨a⟩
  | impBind _ _ _ ihm ihf =>
    rcases ihm with ⟨a⟩
    exact ihf a
  | impFlip _ => exact ⟨true⟩
  | impKnight _ => exact ⟨true⟩
  | impObserve _ => exact ⟨()⟩
  | impTag _ _ ihm => exact ihm

/-- Every well-typed `Imp g α` term has a strictly sorted grade list `g`. -/
theorem Imp.isSortedGrade {α : Type} {g : List KnightName} (m : Imp g α) :
    IsSortedGrade g := by
  induction m with
  | impReturn _ => exact isSortedGrade_nil
  | impBind hmerge m _ ihm ihf =>
    rcases imp_nonempty_output m with ⟨a⟩
    exact isSortedGrade_of_mergeGrades ihm (ihf a) hmerge
  | impFlip _ => exact isSortedGrade_nil
  | impKnight n => exact isSortedGrade_singleton n
  | impObserve _ => exact isSortedGrade_nil
  | impTag t _ ihm => exact isSortedGrade_tagGrade t ihm

/-- Smart constructor for a Knightian coin flip named `n` (`§3.1`). -/
def knight (n : KnightName) : Imp [n] Bool :=
  Imp.impKnight n

theorem knight_def (n : KnightName) : knight n = Imp.impKnight n := by rfl

/-- Smart constructor for hierarchical regrading by prefix `t` (`§3.1`). -/
def tag (t : KnightName) {α : Type} {g : List KnightName} (m : Imp g α) :
    Imp (tagGrade t g) α :=
  Imp.impTag t m

theorem tag_def (t : KnightName) {α : Type} {g : List KnightName} (m : Imp g α) :
    tag t m = Imp.impTag t m := by rfl

/-- Smart constructor for a biased probabilistic coin flip (`§3.1`). -/
def flip (p : ℝ) : Imp [] Bool :=
  Imp.impFlip p

theorem flip_def (p : ℝ) : flip p = Imp.impFlip p := by rfl

/-- Smart constructor for boolean conditioning (`§3.1`). -/
def observe (b : Bool) : Imp [] Unit :=
  Imp.impObserve b

theorem observe_def (b : Bool) : observe b = Imp.impObserve b := by rfl

/-- Imprecise coin flip whose bias lies in the closed interval `[lo, hi]` (`§3.1`). -/
def interval (n : KnightName) (lo hi : ℝ) : Imp [n] Bool :=
  Imp.impBind (mergeGrades_nil_right [n]) (Imp.impKnight n) fun b ↦
    Imp.impFlip (if b then hi else lo)

theorem interval_def (n : KnightName) (lo hi : ℝ) :
    interval n lo hi =
      Imp.impBind (mergeGrades_nil_right [n]) (Imp.impKnight n) fun b ↦
        Imp.impFlip (if b then hi else lo) := by rfl

/-- Monadic fold over a fixed number of ungraded steps (`foldmN` in `§3.4`). -/
def foldmN {α : Type} (k : ℕ) (step : α → Imp [] α) (init : α) : Imp [] α :=
  match k with
  | 0 => Imp.impReturn init
  | k + 1 => Imp.impBind (mergeGrades_nil_left []) (step init) (foldmN k step)

@[simp]
theorem foldmN_zero {α : Type} (step : α → Imp [] α) (init : α) :
    foldmN 0 step init = Imp.impReturn init := by rfl

theorem foldmN_succ {α : Type} (k : ℕ) (step : α → Imp [] α) (init : α) :
    foldmN (k + 1) step init =
      Imp.impBind (mergeGrades_nil_left []) (step init) (foldmN k step) := by rfl

theorem foldmN_def {α : Type} (k : ℕ) (step : α → Imp [] α) (init : α) :
    foldmN k step init =
      match k with
      | 0 => Imp.impReturn init
      | k + 1 => Imp.impBind (mergeGrades_nil_left []) (step init) (foldmN k step) := by
  cases k <;> rfl

/-- Merging a singleton head `[n]` with a sorted tail `ns` where `n :: ns` is strictly sorted
recovers `n :: ns`. -/
theorem mergeGrades_singleton_cons {n : KnightName} {ns : List KnightName}
    (hsort : IsSortedGrade (n :: ns)) :
    mergeGrades [n] ns = some (n :: ns) := by
  cases ns with
  | nil => simp
  | cons y ys =>
    have hny : n < y := (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).1 y
      List.mem_cons_self
    simp [mergeGrades_cons_cons, hny]

/-- Populate a strictly sorted list of Knightian names with independent `knight` choices
(`knightMap` in `§3.4`). -/
def knightMap : {g : List KnightName} → IsSortedGrade g → Imp g (List Bool)
  | [], _ => Imp.impReturn []
  | n :: ns, hsort =>
    Imp.impBind (mergeGrades_singleton_cons hsort) (knight n) fun b ↦
      Imp.impBind (mergeGrades_nil_right ns)
        (knightMap ((isSortedGrade_iff _).mpr
          (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2))
        fun bs ↦ Imp.impReturn (b :: bs)

@[simp]
theorem knightMap_nil (hsort : IsSortedGrade [] := isSortedGrade_nil) :
    knightMap hsort = Imp.impReturn [] := by rfl

theorem knightMap_cons (n : KnightName) (ns : List KnightName)
    (hsort : IsSortedGrade (n :: ns)) :
    knightMap hsort =
      Imp.impBind (mergeGrades_singleton_cons hsort) (knight n) fun b ↦
        Imp.impBind (mergeGrades_nil_right ns)
          (knightMap ((isSortedGrade_iff _).mpr
            (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2))
          fun bs ↦ Imp.impReturn (b :: bs) := by rfl

/-- Numbered `knight` choices over `"prefix1", ..., "prefixk"` (`knightN` in `§3.4`). -/
def knightN (prefixName : KnightName) (k : ℕ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) :
    Imp (numberedNames prefixName k) (List Bool) :=
  knightMap hsort

theorem knightN_def (prefixName : KnightName) (k : ℕ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) :
    knightN prefixName k hsort = knightMap hsort := by rfl

/-- Populate a strictly sorted list of Knightian names with independent `interval` choices
(`intervalMap` in `§3.4`). -/
def intervalMap : {g : List KnightName} → IsSortedGrade g → ℝ → ℝ → Imp g (List Bool)
  | [], _, _, _ => Imp.impReturn []
  | n :: ns, hsort, lo, hi =>
    Imp.impBind (mergeGrades_singleton_cons hsort) (interval n lo hi) fun b ↦
      Imp.impBind (mergeGrades_nil_right ns)
        (intervalMap ((isSortedGrade_iff _).mpr
          (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2) lo hi)
        fun bs ↦ Imp.impReturn (b :: bs)

@[simp]
theorem intervalMap_nil (lo hi : ℝ) (hsort : IsSortedGrade [] := isSortedGrade_nil) :
    intervalMap hsort lo hi = Imp.impReturn [] := by rfl

theorem intervalMap_cons (n : KnightName) (ns : List KnightName)
    (hsort : IsSortedGrade (n :: ns)) (lo hi : ℝ) :
    intervalMap hsort lo hi =
      Imp.impBind (mergeGrades_singleton_cons hsort) (interval n lo hi) fun b ↦
        Imp.impBind (mergeGrades_nil_right ns)
          (intervalMap ((isSortedGrade_iff _).mpr
            (List.pairwise_cons.mp ((isSortedGrade_iff _).mp hsort)).2) lo hi)
          fun bs ↦ Imp.impReturn (b :: bs) := by rfl

/-- Numbered `interval` choices over `"prefix1", ..., "prefixk"` (`intervalN` in `§3.4`). -/
def intervalN (prefixName : KnightName) (k : ℕ) (lo hi : ℝ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) :
    Imp (numberedNames prefixName k) (List Bool) :=
  intervalMap hsort lo hi

theorem intervalN_def (prefixName : KnightName) (k : ℕ) (lo hi : ℝ)
    (hsort : IsSortedGrade (numberedNames prefixName k)) :
    intervalN prefixName k lo hi hsort = intervalMap hsort lo hi := by rfl

/-- Combined grade obtained by tagging `g` sequentially with each tag prefix in `ts`. -/
@[expose]
def mergeTagGrades (ts g : List KnightName) : Option (List KnightName) :=
  match ts with
  | [] => some []
  | t :: ts' => (mergeTagGrades ts' g).bind (mergeGrades (tagGrade t g))

@[simp]
theorem mergeTagGrades_nil (g : List KnightName) :
    mergeTagGrades [] g = some [] := by rfl

@[simp]
theorem mergeTagGrades_cons (t : KnightName) (ts g : List KnightName) :
    mergeTagGrades (t :: ts) g =
      (mergeTagGrades ts g).bind (mergeGrades (tagGrade t g)) := by rfl

/-- Replicate an imprecise sub-program across a list of distinct tag prefixes (`tagMap` in
`§3.4`). -/
def tagMap {α : Type} {g G : List KnightName} (ts : List KnightName) (m : Imp g α)
    (h : mergeTagGrades ts g = some G) : Imp G (List α) :=
  match ts with
  | [] =>
    have hG : [] = G := Option.some.inj h
    hG ▸ Imp.impReturn []
  | t :: ts' =>
    match hrest : mergeTagGrades ts' g with
    | none => by
      simp [mergeTagGrades, hrest] at h
    | some G' =>
      have hhead : mergeGrades (tagGrade t g) G' = some G := by
        simpa [mergeTagGrades, hrest, Option.bind] using h
      Imp.impBind hhead (tag t m) fun x ↦
        Imp.impBind (mergeGrades_nil_right G') (tagMap ts' m hrest) fun xs ↦
          Imp.impReturn (x :: xs)

@[simp]
theorem tagMap_nil {α : Type} {g : List KnightName} (m : Imp g α)
    (h : mergeTagGrades [] g = some [] := rfl) :
    tagMap [] m h = Imp.impReturn [] := by rfl

theorem tagMap_cons {α : Type} {g G : List KnightName} (t : KnightName)
    (ts : List KnightName) (m : Imp g α)
    (h : mergeTagGrades (t :: ts) g = some G)
    {G' : List KnightName} (hrest : mergeTagGrades ts g = some G')
    (hhead : mergeGrades (tagGrade t g) G' = some G) :
    tagMap (t :: ts) m h =
      Imp.impBind hhead (tag t m) fun x ↦
        Imp.impBind (mergeGrades_nil_right G') (tagMap ts m hrest) fun xs ↦
          Imp.impReturn (x :: xs) := by
  rw [tagMap]
  dsimp only
  split
  · next heq => rw [hrest] at heq; contradiction
  · next G0 heq =>
    rw [hrest] at heq
    injection heq with hG0
    subst hG0
    rfl

/-- Replicate an imprecise sub-program across `k` numbered tags (`tagN` in `§3.4`). -/
def tagN {α : Type} {g G : List KnightName} (prefixName : KnightName) (k : ℕ) (m : Imp g α)
    (h : mergeTagGrades (numberedTags prefixName k) g = some G) : Imp G (List α) :=
  tagMap (numberedTags prefixName k) m h

theorem tagN_def {α : Type} {g G : List KnightName} (prefixName : KnightName) (k : ℕ)
    (m : Imp g α) (h : mergeTagGrades (numberedTags prefixName k) g = some G) :
    tagN prefixName k m h = tagMap (numberedTags prefixName k) m h := by rfl

/-- Fold an accumulation step over independently tagged executions of `m` (`foldN` in `§3.4`). -/
def foldN {α σ : Type} {g G : List KnightName} (ts : List KnightName) (m : Imp g α)
    (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G) : Imp G σ :=
  Imp.impBind (mergeGrades_nil_right G) (tagMap ts m h) fun xs ↦
    Imp.impReturn (xs.foldl step init)

theorem foldN_def {α σ : Type} {g G : List KnightName} (ts : List KnightName) (m : Imp g α)
    (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G) :
    foldN ts m init step h =
      Imp.impBind (mergeGrades_nil_right G) (tagMap ts m h) fun xs ↦
        Imp.impReturn (xs.foldl step init) := by rfl

/-- Scan an accumulation step over independently tagged executions of `m` (`scanN` in `§3.4`). -/
def scanN {α σ : Type} {g G : List KnightName} (ts : List KnightName) (m : Imp g α)
    (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G) : Imp G (List σ) :=
  Imp.impBind (mergeGrades_nil_right G) (tagMap ts m h) fun xs ↦
    Imp.impReturn (xs.scanl step init)

theorem scanN_def {α σ : Type} {g G : List KnightName} (ts : List KnightName) (m : Imp g α)
    (init : σ) (step : σ → α → σ) (h : mergeTagGrades ts g = some G) :
    scanN ts m init step h =
      Imp.impBind (mergeGrades_nil_right G) (tagMap ts m h) fun xs ↦
        Imp.impReturn (xs.scanl step init) := by rfl

/-- Clamp a real bias into `[0, 1]`, agreeing with `p` whenever `0 ≤ p ∧ p ≤ 1`. -/
def clamp01 (p : ℝ) : ℝ :=
  max 0 (min 1 p)

theorem clamp01_def (p : ℝ) : clamp01 p = max 0 (min 1 p) := by rfl

theorem clamp01_nonneg (p : ℝ) : 0 ≤ clamp01 p :=
  le_max_left 0 _

theorem clamp01_le_one (p : ℝ) : clamp01 p ≤ 1 :=
  max_le zero_le_one (min_le_left 1 p)

theorem one_sub_clamp01_nonneg (p : ℝ) : 0 ≤ 1 - clamp01 p :=
  sub_nonneg.mpr (clamp01_le_one p)

theorem clamp01_eq_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    clamp01 p = p := by
  unfold clamp01
  rw [min_eq_right hp1, max_eq_right hp0]

theorem clamp01_eq_zero_of_nonpos {p : ℝ} (hp : p ≤ 0) : clamp01 p = 0 := by
  unfold clamp01
  exact max_eq_left (le_trans (min_le_right 1 p) hp)

theorem clamp01_eq_one_of_one_le {p : ℝ} (hp : 1 ≤ p) : clamp01 p = 1 := by
  unfold clamp01
  rw [min_eq_left hp, max_eq_right zero_le_one]

@[simp]
theorem clamp01_zero : clamp01 0 = 0 :=
  clamp01_eq_of_mem_Icc (le_refl 0) zero_le_one

@[simp]
theorem clamp01_one : clamp01 1 = 1 :=
  clamp01_eq_of_mem_Icc zero_le_one (le_refl 1)

/-- A valuation assigning a Boolean resolution to every Knightian name. -/
abbrev KnightValuation := KnightName → Bool

/-- Unnormalized weighted execution paths of an `Imp` program under a Knightian valuation `v`. -/
def weightedOutcomes {α : Type} {g : List KnightName} (m : Imp g α) (v : KnightValuation) :
    List (α × ℝ) :=
  match m with
  | .impReturn a => [(a, 1)]
  | .impBind _ m f =>
    (weightedOutcomes m v).flatMap fun p ↦
      (weightedOutcomes (f p.1) v).map fun q ↦ (q.1, p.2 * q.2)
  | .impFlip p => [(true, clamp01 p), (false, 1 - clamp01 p)]
  | .impKnight n => [(v n, 1)]
  | .impObserve b => if b then [((), 1)] else []
  | .impTag t m => weightedOutcomes m (fun n ↦ v (tagName t n))

@[simp]
theorem weightedOutcomes_impReturn {α : Type} (a : α) (v : KnightValuation) :
    weightedOutcomes (Imp.impReturn a) v = [(a, 1)] := by rfl

@[simp]
theorem weightedOutcomes_impBind {α β : Type} {g1 g2 g : List KnightName}
    (hmerge : mergeGrades g1 g2 = some g) (m : Imp g1 α) (f : α → Imp g2 β)
    (v : KnightValuation) :
    weightedOutcomes (Imp.impBind hmerge m f) v =
      (weightedOutcomes m v).flatMap fun p ↦
        (weightedOutcomes (f p.1) v).map fun q ↦ (q.1, p.2 * q.2) := by rfl

@[simp]
theorem weightedOutcomes_impFlip (p : ℝ) (v : KnightValuation) :
    weightedOutcomes (Imp.impFlip p) v = [(true, clamp01 p), (false, 1 - clamp01 p)] := by rfl

@[simp]
theorem weightedOutcomes_impKnight (n : KnightName) (v : KnightValuation) :
    weightedOutcomes (Imp.impKnight n) v = [(v n, 1)] := by rfl

@[simp]
theorem weightedOutcomes_impObserve (b : Bool) (v : KnightValuation) :
    weightedOutcomes (Imp.impObserve b) v = if b then [((), 1)] else [] := by rfl

@[simp]
theorem weightedOutcomes_impTag {α : Type} {g : List KnightName} (t : KnightName)
    (m : Imp g α) (v : KnightValuation) :
    weightedOutcomes (Imp.impTag t m) v = weightedOutcomes m (fun n ↦ v (tagName t n)) := by rfl

/-- Every weighted outcome carries a nonnegative weight. -/
theorem weightedOutcomes_nonneg {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) {p : α × ℝ} (hp : p ∈ weightedOutcomes m v) :
    0 ≤ p.2 := by
  induction m generalizing v with
  | impReturn a =>
    simp only [weightedOutcomes, List.mem_singleton] at hp
    subst hp
    exact zero_le_one
  | impBind _ m f ihm ihf =>
    simp only [weightedOutcomes, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq, r, hr, rfl⟩
    exact mul_nonneg (ihm v hq) (ihf q.1 v hr)
  | impFlip bias =>
    simp only [weightedOutcomes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact clamp01_nonneg bias
    · exact one_sub_clamp01_nonneg bias
  | impKnight n =>
    simp only [weightedOutcomes, List.mem_singleton] at hp
    subst hp
    exact zero_le_one
  | impObserve b =>
    cases b <;> simp only [weightedOutcomes, Bool.false_eq_true, ↓reduceIte,
      List.not_mem_nil, List.mem_singleton] at hp
    subst hp
    exact zero_le_one
  | impTag t m ihm =>
    exact ihm (fun n ↦ v (tagName t n)) hp

/-- `weightedOutcomes m v` depends only on the values of `v` on names in the grade `g`. -/
theorem weightedOutcomes_congr_on_grade {α : Type} {g : List KnightName} (m : Imp g α)
    {v₁ v₂ : KnightValuation} (hv : ∀ n ∈ g, v₁ n = v₂ n) :
    weightedOutcomes m v₁ = weightedOutcomes m v₂ := by
  induction m generalizing v₁ v₂ with
  | impReturn _ => rfl
  | impBind hmerge m f ihm ihf =>
    simp only [weightedOutcomes]
    have hm : weightedOutcomes m v₁ = weightedOutcomes m v₂ :=
      ihm fun n hn ↦ hv n ((mem_mergeGrades_iff hmerge n).mpr (Or.inl hn))
    rw [hm]
    congr 1
    funext p
    have hf : weightedOutcomes (f p.1) v₁ = weightedOutcomes (f p.1) v₂ :=
      ihf p.1 fun n hn ↦ hv n ((mem_mergeGrades_iff hmerge n).mpr (Or.inr hn))
    rw [hf]
  | impFlip _ => rfl
  | impKnight n =>
    simp only [weightedOutcomes]
    rw [hv n List.mem_cons_self]
  | impObserve _ => rfl
  | impTag t m ihm =>
    simp only [weightedOutcomes]
    exact ihm fun n hn ↦ hv (tagName t n) ((mem_tagGrade_iff t _ _).mpr ⟨n, hn, rfl⟩)

/-- Unnormalized probability mass assigned to outcome `a` under Knightian valuation `v`. -/
noncomputable def massOfImp {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) : ℝ :=
  (((weightedOutcomes m v).filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum

theorem massOfImp_def {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) :
    massOfImp m v a =
      (((weightedOutcomes m v).filter fun p ↦ decide (p.1 = a)).map Prod.snd).sum := by rfl

@[simp]
theorem massOfImp_impReturn {α : Type} [DecidableEq α] (x a : α) (v : KnightValuation) :
    massOfImp (Imp.impReturn x) v a = if x = a then 1 else 0 := by
  by_cases h : x = a <;> simp [massOfImp, h]

@[simp]
theorem massOfImp_impFlip (p : ℝ) (a : Bool) (v : KnightValuation) :
    massOfImp (Imp.impFlip p) v a = if a then clamp01 p else 1 - clamp01 p := by
  cases a <;> simp [massOfImp]

@[simp]
theorem massOfImp_impKnight (n : KnightName) (a : Bool) (v : KnightValuation) :
    massOfImp (Imp.impKnight n) v a = if v n = a then 1 else 0 := by
  cases a <;> cases hv : v n <;> simp [massOfImp, hv]

@[simp]
theorem massOfImp_impObserve (b : Bool) (a : Unit) (v : KnightValuation) :
    massOfImp (Imp.impObserve b) v a = if b then 1 else 0 := by
  cases b <;> simp [massOfImp]

@[simp]
theorem massOfImp_impTag {α : Type} [DecidableEq α] {g : List KnightName} (t : KnightName)
    (m : Imp g α) (v : KnightValuation) (a : α) :
    massOfImp (Imp.impTag t m) v a = massOfImp m (fun n ↦ v (tagName t n)) a := by rfl

/-- Total normalizing probability mass (likelihood of `observe` guards) under valuation `v`. -/
def totalMassOfImp {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) : ℝ :=
  ((weightedOutcomes m v).map Prod.snd).sum

theorem totalMassOfImp_def {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) :
    totalMassOfImp m v = ((weightedOutcomes m v).map Prod.snd).sum := by rfl

/-- Normalized conditional probability of outcome `a` under valuation `v` (`0` if `v` is
inconsistent with observations, implementing Walley's natural extension in `§4.2`). -/
noncomputable def condProbOfImp {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) : ℝ :=
  if totalMassOfImp m v = 0 then 0 else massOfImp m v a / totalMassOfImp m v

theorem condProbOfImp_def {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) :
    condProbOfImp m v a =
      if totalMassOfImp m v = 0 then 0 else massOfImp m v a / totalMassOfImp m v := by rfl

theorem massOfImp_nonneg {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) : 0 ≤ massOfImp m v a := by
  unfold massOfImp
  apply List.sum_nonneg
  intro w hw
  rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
  exact weightedOutcomes_nonneg m v (List.mem_of_mem_filter hp)

theorem totalMassOfImp_nonneg {α : Type} {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) : 0 ≤ totalMassOfImp m v := by
  unfold totalMassOfImp
  apply List.sum_nonneg
  intro w hw
  rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
  exact weightedOutcomes_nonneg m v hp

/-- Helper lemma: filtered sum of weights in `flatMap` factors cleanly. -/
private lemma filter_sum_flatMap_mul {α β : Type} [DecidableEq β]
    (xs : List (α × ℝ)) (f : α → List (β × ℝ)) (b : β) :
    (((xs.flatMap fun p ↦ (f p.1).map fun q ↦ (q.1, p.2 * q.2)).filter
        fun r ↦ decide (r.1 = b)).map Prod.snd).sum =
      (xs.map fun p ↦ p.2 *
        (((f p.1).filter fun q ↦ decide (q.1 = b)).map Prod.snd).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    rw [ih]
    congr 1
    induction f x.1 with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hyb : y.1 = b
      · simp only [hyb, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ihy]
        ring
      · simp only [hyb, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ihy

/-- Unnormalized bind expansion formula (`massOfImp_bind`). -/
theorem massOfImp_bind {α β : Type} [DecidableEq β] {g1 g2 g : List KnightName}
    (hmerge : mergeGrades g1 g2 = some g) (m : Imp g1 α) (f : α → Imp g2 β)
    (v : KnightValuation) (b : β) :
    massOfImp (Imp.impBind hmerge m f) v b =
      ((weightedOutcomes m v).map fun p ↦ p.2 * massOfImp (f p.1) v b).sum := by
  unfold massOfImp
  simp only [weightedOutcomes]
  exact filter_sum_flatMap_mul (weightedOutcomes m v) (fun a ↦ weightedOutcomes (f a) v) b

/-- Helper lemma: linear weighted sum over `flatMap` factors cleanly. -/
private lemma sum_flatMap_mul_right {α β : Type} (xs : List (α × ℝ))
    (f : α → List (β × ℝ)) (F : β → ℝ) :
    ((xs.flatMap fun p ↦ (f p.1).map fun q ↦ (q.1, p.2 * q.2)).map
        fun r ↦ r.2 * F r.1).sum =
      (xs.map fun p ↦ p.2 * ((f p.1).map fun q ↦ q.2 * F q.1).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih]
    congr 1
    induction f x.1 with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [ihy]
      ring

/-- Total normalizing mass expansion for `impBind`. -/
theorem totalMassOfImp_bind {α β : Type} {g1 g2 g : List KnightName}
    (hmerge : mergeGrades g1 g2 = some g) (m : Imp g1 α) (f : α → Imp g2 β)
    (v : KnightValuation) :
    totalMassOfImp (Imp.impBind hmerge m f) v =
      ((weightedOutcomes m v).map fun p ↦ p.2 * totalMassOfImp (f p.1) v).sum := by
  rw [totalMassOfImp_def, weightedOutcomes_impBind]
  have h := sum_flatMap_mul_right (weightedOutcomes m v)
    (fun a ↦ weightedOutcomes (f a) v) (fun _ ↦ (1 : ℝ))
  simpa [totalMassOfImp_def] using h

/-- Associativity graded monad law on unnormalized mass (`§3.6`). -/
theorem massOfImp_bind_assoc {α β γ : Type} [DecidableEq γ]
    {g1 g2 g3 g12 g123 g23 g1_23 : List KnightName}
    (h12 : mergeGrades g1 g2 = some g12)
    (h12_3 : mergeGrades g12 g3 = some g123)
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g1_23)
    (m : Imp g1 α) (f : α → Imp g2 β) (k : β → Imp g3 γ)
    (v : KnightValuation) (c : γ) :
    massOfImp (Imp.impBind h12_3 (Imp.impBind h12 m f) k) v c =
      massOfImp (Imp.impBind h1_23 m (fun x ↦ Imp.impBind h23 (f x) k)) v c := by
  rw [massOfImp_bind, massOfImp_bind, weightedOutcomes_impBind,
    sum_flatMap_mul_right (weightedOutcomes m v) (fun a ↦ weightedOutcomes (f a) v)
      (fun b ↦ massOfImp (k b) v c)]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  rw [massOfImp_bind]

/-- Associativity graded monad law on total normalizing mass (`§3.6`). -/
theorem totalMassOfImp_bind_assoc {α β γ : Type}
    {g1 g2 g3 g12 g123 g23 g1_23 : List KnightName}
    (h12 : mergeGrades g1 g2 = some g12)
    (h12_3 : mergeGrades g12 g3 = some g123)
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g1_23)
    (m : Imp g1 α) (f : α → Imp g2 β) (k : β → Imp g3 γ)
    (v : KnightValuation) :
    totalMassOfImp (Imp.impBind h12_3 (Imp.impBind h12 m f) k) v =
      totalMassOfImp (Imp.impBind h1_23 m (fun x ↦ Imp.impBind h23 (f x) k)) v := by
  rw [totalMassOfImp_bind, totalMassOfImp_bind, weightedOutcomes_impBind,
    sum_flatMap_mul_right (weightedOutcomes m v) (fun a ↦ weightedOutcomes (f a) v)
      (fun b ↦ totalMassOfImp (k b) v)]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  rw [totalMassOfImp_bind]

/-- Left identity graded monad law on total mass (`§3.6`). -/
theorem totalMassOfImp_bind_return_left {α β : Type} {g : List KnightName}
    (hmerge : mergeGrades [] g = some g) (a : α) (f : α → Imp g β)
    (v : KnightValuation) :
    totalMassOfImp (Imp.impBind hmerge (Imp.impReturn a) f) v = totalMassOfImp (f a) v := by
  rw [totalMassOfImp_bind]
  simp [weightedOutcomes]

/-- Right identity graded monad law on total mass (`§3.6`). -/
theorem totalMassOfImp_bind_return_right {α : Type} {g : List KnightName}
    (hmerge : mergeGrades g [] = some g) (m : Imp g α) (v : KnightValuation) :
    totalMassOfImp (Imp.impBind hmerge m Imp.impReturn) v = totalMassOfImp m v := by
  rw [totalMassOfImp_bind, totalMassOfImp_def]
  induction weightedOutcomes m v with
  | nil => simp
  | cons p ps ih =>
    have hret : totalMassOfImp (Imp.impReturn p.1) v = 1 := by
      simp [totalMassOfImp_def, weightedOutcomes]
    simp only [List.map_cons, List.sum_cons, hret, mul_one, ih]

/-- Left identity graded monad law on unnormalized mass (`§3.6`). -/
theorem massOfImp_bind_return_left {α β : Type} [DecidableEq β] {g : List KnightName}
    (hmerge : mergeGrades [] g = some g) (a : α) (f : α → Imp g β)
    (v : KnightValuation) (b : β) :
    massOfImp (Imp.impBind hmerge (Imp.impReturn a) f) v b = massOfImp (f a) v b := by
  rw [massOfImp_bind]
  simp [weightedOutcomes]

/-- Right identity graded monad law on unnormalized mass (`§3.6`). -/
theorem massOfImp_bind_return_right {α : Type} [DecidableEq α] {g : List KnightName}
    (hmerge : mergeGrades g [] = some g) (m : Imp g α) (v : KnightValuation) (a : α) :
    massOfImp (Imp.impBind hmerge m Imp.impReturn) v a = massOfImp m v a := by
  rw [massOfImp_bind, massOfImp_def]
  simp only [massOfImp_impReturn]
  induction weightedOutcomes m v with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases hpa : p.1 = a <;> simp [hpa]

/-- Commutativity of `Imp` bind on total normalizing mass under disjoint grades (`§3.3`). -/
theorem totalMassOfImp_bind_comm {α β γ : Type}
    {g1 g2 g3 g23 g123 g13 g213 : List KnightName}
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g123)
    (h13 : mergeGrades g1 g3 = some g13)
    (h2_13 : mergeGrades g2 g13 = some g213)
    (p : Imp g1 α) (q : Imp g2 β) (f : α → β → Imp g3 γ)
    (v : KnightValuation) :
    totalMassOfImp (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) v =
    totalMassOfImp (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) v := by
  rw [totalMassOfImp_bind, totalMassOfImp_bind]
  simp only [totalMassOfImp_bind]
  induction weightedOutcomes p v with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction weightedOutcomes q v with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, mul_zero, zero_add] at ihy ⊢
      exact ihy
  | cons x xs ihx =>
    simp only [List.map_cons, List.sum_cons]
    rw [ihx]
    induction weightedOutcomes q v with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihy]
      ring

/-- Commutativity of `Imp` bind on unnormalized mass under disjoint grades (`§3.3`). -/
theorem massOfImp_bind_comm {α β γ : Type} [DecidableEq γ]
    {g1 g2 g3 g23 g123 g13 g213 : List KnightName}
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g123)
    (h13 : mergeGrades g1 g3 = some g13)
    (h2_13 : mergeGrades g2 g13 = some g213)
    (p : Imp g1 α) (q : Imp g2 β) (f : α → β → Imp g3 γ)
    (v : KnightValuation) (c : γ) :
    massOfImp (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) v c =
    massOfImp (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) v c := by
  rw [massOfImp_bind, massOfImp_bind]
  simp only [massOfImp_bind]
  induction weightedOutcomes p v with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction weightedOutcomes q v with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons, mul_zero, zero_add] at ihy ⊢
      exact ihy
  | cons x xs ihx =>
    simp only [List.map_cons, List.sum_cons]
    rw [ihx]
    induction weightedOutcomes q v with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihy]
      ring

/-- Normalized left identity graded monad law (`§3.6`). -/
theorem condProbOfImp_bind_return_left {α β : Type} [DecidableEq β] {g : List KnightName}
    (hmerge : mergeGrades [] g = some g) (a : α) (f : α → Imp g β)
    (v : KnightValuation) (b : β) :
    condProbOfImp (Imp.impBind hmerge (Imp.impReturn a) f) v b = condProbOfImp (f a) v b := by
  simp only [condProbOfImp_def, totalMassOfImp_bind_return_left, massOfImp_bind_return_left]

/-- Normalized right identity graded monad law (`§3.6`). -/
theorem condProbOfImp_bind_return_right {α : Type} [DecidableEq α] {g : List KnightName}
    (hmerge : mergeGrades g [] = some g) (m : Imp g α)
    (v : KnightValuation) (a : α) :
    condProbOfImp (Imp.impBind hmerge m Imp.impReturn) v a = condProbOfImp m v a := by
  simp only [condProbOfImp_def, totalMassOfImp_bind_return_right, massOfImp_bind_return_right]

/-- Normalized associativity graded monad law (`§3.6`). -/
theorem condProbOfImp_bind_assoc {α β γ : Type} [DecidableEq γ]
    {g1 g2 g3 g12 g123 g23 g1_23 : List KnightName}
    (h12 : mergeGrades g1 g2 = some g12)
    (h12_3 : mergeGrades g12 g3 = some g123)
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g1_23)
    (m : Imp g1 α) (f : α → Imp g2 β) (k : β → Imp g3 γ)
    (v : KnightValuation) (c : γ) :
    condProbOfImp (Imp.impBind h12_3 (Imp.impBind h12 m f) k) v c =
      condProbOfImp (Imp.impBind h1_23 m (fun x ↦ Imp.impBind h23 (f x) k)) v c := by
  simp only [condProbOfImp_def, totalMassOfImp_bind_assoc h12 h12_3 h23 h1_23,
    massOfImp_bind_assoc h12 h12_3 h23 h1_23]

/-- Normalized commutativity under disjoint Knightian grades (`§3.3`). -/
theorem condProbOfImp_bind_comm {α β γ : Type} [DecidableEq γ]
    {g1 g2 g3 g23 g123 g13 g213 : List KnightName}
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g123)
    (h13 : mergeGrades g1 g3 = some g13)
    (h2_13 : mergeGrades g2 g13 = some g213)
    (p : Imp g1 α) (q : Imp g2 β) (f : α → β → Imp g3 γ)
    (v : KnightValuation) (c : γ) :
    condProbOfImp (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) v c =
    condProbOfImp (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) v c := by
  simp only [condProbOfImp_def, totalMassOfImp_bind_comm h23 h1_23 h13 h2_13,
    massOfImp_bind_comm h23 h1_23 h13 h2_13]

@[simp]
theorem totalMassOfImp_impTag {α : Type} {g : List KnightName} (t : KnightName)
    (m : Imp g α) (v : KnightValuation) :
    totalMassOfImp (Imp.impTag t m) v = totalMassOfImp m (fun n ↦ v (tagName t n)) := by rfl

@[simp]
theorem condProbOfImp_impTag {α : Type} [DecidableEq α] {g : List KnightName} (t : KnightName)
    (m : Imp g α) (v : KnightValuation) (a : α) :
    condProbOfImp (Imp.impTag t m) v a = condProbOfImp m (fun n ↦ v (tagName t n)) a := by rfl

/-- Every normalized conditional probability is nonnegative. -/
theorem condProbOfImp_nonneg {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (v : KnightValuation) (a : α) : 0 ≤ condProbOfImp m v a := by
  rw [condProbOfImp_def]
  split_ifs
  · exact le_refl 0
  · exact div_nonneg (massOfImp_nonneg m v a) (totalMassOfImp_nonneg m v)

/-- Summing `massOfImp` over a finite outcome type recovers `totalMassOfImp`. -/
theorem sum_massOfImp_eq_totalMassOfImp {α : Type} [Fintype α] [DecidableEq α]
    {g : List KnightName} (m : Imp g α) (v : KnightValuation) :
    ∑ a : α, massOfImp m v a = totalMassOfImp m v := by
  rw [totalMassOfImp_def]
  simp_rw [massOfImp_def]
  induction weightedOutcomes m v with
  | nil => simp
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have hpt : ∀ a : α,
        ((if decide (p.1 = a) then p :: ps.filter (fun q ↦ decide (q.1 = a))
          else ps.filter (fun q ↦ decide (q.1 = a))).map Prod.snd).sum =
        (if p.1 = a then p.2 else 0) +
          ((ps.filter (fun q ↦ decide (q.1 = a))).map Prod.snd).sum := by
      intro a
      by_cases hpa : p.1 = a <;> simp [hpa]
    simp_rw [hpt, Finset.sum_add_distrib, ih]
    simp

/-- For any feasible valuation on a finite outcome type, `condProbOfImp m v` sums to `1`. -/
theorem sum_condProbOfImp_eq_one {α : Type} [Fintype α] [DecidableEq α]
    {g : List KnightName} (m : Imp g α) {v : KnightValuation} (hv : totalMassOfImp m v ≠ 0) :
    ∑ a : α, condProbOfImp m v a = 1 := by
  simp only [condProbOfImp_def, hv, ↓reduceIte, div_eq_mul_inv]
  rw [← Finset.sum_mul, sum_massOfImp_eq_totalMassOfImp, mul_inv_cancel₀ hv]

/-- Enumerate all `2^(g.length)` Boolean valuations supported on the grade list `g`. -/
def allValuations : List KnightName → List KnightValuation
  | [] => [fun _ ↦ false]
  | n :: ns =>
    let rest := allValuations ns
    (rest.map fun v k ↦ if k = n then false else v k) ++
      (rest.map fun v k ↦ if k = n then true else v k)

theorem allValuations_nil : allValuations [] = [fun _ ↦ false] := by rfl

theorem allValuations_cons (n : KnightName) (ns : List KnightName) :
    allValuations (n :: ns) =
      let rest := allValuations ns
      (rest.map fun v k ↦ if k = n then false else v k) ++
        (rest.map fun v k ↦ if k = n then true else v k) := by rfl

/-- `allValuations g` enumerates exactly `2 ^ g.length` Boolean valuations (`§5`). -/
theorem allValuations_length (g : List KnightName) :
    (allValuations g).length = 2 ^ g.length := by
  induction g with
  | nil => simp [allValuations_nil]
  | cons n ns ih =>
    simp only [allValuations_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

/-- Every valuation `v : KnightValuation` agrees on `g` with a valuation in `allValuations g`. -/
theorem exists_mem_allValuations_eqOn (g : List KnightName) (v : KnightValuation) :
    ∃ w ∈ allValuations g, ∀ k ∈ g, w k = v k := by
  induction g with
  | nil => exact ⟨fun _ ↦ false, by simp [allValuations_nil], fun _ h ↦ nomatch h⟩
  | cons n ns ih =>
    rcases ih with ⟨w, hw_mem, hw_eq⟩
    by_cases hvn : v n = false
    · refine ⟨fun k ↦ if k = n then false else w k, ?_, fun k hk ↦ ?_⟩
      · rw [allValuations_cons, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨w, hw_mem, rfl⟩)
      · rcases List.mem_cons.mp hk with rfl | hk'
        · simp [hvn]
        · by_cases hkn : k = n
          · subst hkn; simp [hvn]
          · simp [hkn, hw_eq k hk']
    · have hvnt : v n = true := Bool.eq_true_of_not_eq_false hvn
      refine ⟨fun k ↦ if k = n then true else w k, ?_, fun k hk ↦ ?_⟩
      · rw [allValuations_cons, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨w, hw_mem, rfl⟩)
      · rcases List.mem_cons.mp hk with rfl | hk'
        · simp [hvnt]
        · by_cases hkn : k = n
          · subst hkn; simp [hvnt]
          · simp [hkn, hw_eq k hk']

/-- List of normalized extreme-point distributions for `m : Imp g α` across all feasible
valuations in `allValuations g` (`credalVertices` in `§2.1`). -/
noncomputable def credalVertices {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) : List (α → ℝ) :=
  ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v a ↦
    condProbOfImp m v a

theorem credalVertices_def {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) :
    credalVertices m =
      ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v a ↦
        condProbOfImp m v a := by rfl

/-- The credal set of `m : Imp g α`, defined as the convex hull of its extreme vertex
distributions (`§1`, `§3.2`). -/
def credalSet {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) : Set (α → ℝ) :=
  convexHull ℝ { p : α → ℝ | ∃ v : KnightValuation,
    totalMassOfImp m v ≠ 0 ∧ p = condProbOfImp m v }

theorem credalSet_def {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α) :
    credalSet m =
      convexHull ℝ { p : α → ℝ | ∃ v : KnightValuation,
        totalMassOfImp m v ≠ 0 ∧ p = condProbOfImp m v } := by rfl

theorem mem_credalSet_iff {α : Type} [DecidableEq α] {g : List KnightName} (m : Imp g α)
    (p : α → ℝ) :
    p ∈ credalSet m ↔
      p ∈ convexHull ℝ { q : α → ℝ | ∃ v : KnightValuation,
        totalMassOfImp m v ≠ 0 ∧ q = condProbOfImp m v } := Iff.rfl

/-- `massOfImp m v a` depends only on the values of `v` on names in the grade `g`. -/
theorem massOfImp_congr_on_grade {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) {v₁ v₂ : KnightValuation} (hv : ∀ n ∈ g, v₁ n = v₂ n) (a : α) :
    massOfImp m v₁ a = massOfImp m v₂ a := by
  simp only [massOfImp_def, weightedOutcomes_congr_on_grade m hv]

/-- `totalMassOfImp m v` depends only on the values of `v` on names in the grade `g`. -/
theorem totalMassOfImp_congr_on_grade {α : Type} {g : List KnightName}
    (m : Imp g α) {v₁ v₂ : KnightValuation} (hv : ∀ n ∈ g, v₁ n = v₂ n) :
    totalMassOfImp m v₁ = totalMassOfImp m v₂ := by
  simp only [totalMassOfImp_def, weightedOutcomes_congr_on_grade m hv]

/-- `condProbOfImp m v` depends only on the values of `v` on names in the grade `g`. -/
theorem condProbOfImp_congr_on_grade {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) {v₁ v₂ : KnightValuation} (hv : ∀ n ∈ g, v₁ n = v₂ n) :
    condProbOfImp m v₁ = condProbOfImp m v₂ := by
  funext a
  simp only [condProbOfImp_def, totalMassOfImp_congr_on_grade m hv,
    massOfImp_congr_on_grade m hv]

/-- `credalVertices m` lists exactly the feasible distributions `condProbOfImp m v` across
all Knightian valuations `v`. -/
theorem mem_credalVertices_iff {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (p : α → ℝ) :
    p ∈ credalVertices m ↔
      ∃ v : KnightValuation, totalMassOfImp m v ≠ 0 ∧ p = condProbOfImp m v := by
  rw [credalVertices_def, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq] at hv
    exact ⟨v, hv.2, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    rcases exists_mem_allValuations_eqOn g v with ⟨w, hw_mem, hw_eq⟩
    refine ⟨w, List.mem_filter.mpr ⟨hw_mem, decide_eq_true ?_⟩, ?_⟩
    · rwa [totalMassOfImp_congr_on_grade m hw_eq]
    · funext a
      exact congrFun (condProbOfImp_congr_on_grade m hw_eq) a

/-- Every vertex in `credalVertices m` lies in `credalSet m`. -/
theorem credalVertices_mem_credalSet {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) {p : α → ℝ} (hp : p ∈ credalVertices m) :
    p ∈ credalSet m := by
  rw [mem_credalVertices_iff] at hp
  rcases hp with ⟨v, hv, rfl⟩
  exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- `credalSet m` equals the convex hull of `credalVertices m` (`§2.1`). -/
theorem credalSet_eq_convexHull_credalVertices {α : Type} [DecidableEq α]
    {g : List KnightName} (m : Imp g α) :
    credalSet m = convexHull ℝ { p : α → ℝ | p ∈ credalVertices m } := by
  rw [credalSet_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, mem_credalVertices_iff]

/-- Every feasible valuation induces a distribution in `credalSet m`. -/
theorem condProbOfImp_mem_credalSet {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) {v : KnightValuation} (hv : totalMassOfImp m v ≠ 0) :
    condProbOfImp m v ∈ credalSet m :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- `credalSet m` is convex. -/
theorem convex_credalSet {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) : Convex ℝ (credalSet m) :=
  convex_convexHull ℝ _

/-- Every distribution in `credalSet m` on a finite type is nonnegative and sums to `1`. -/
theorem credalSet_nonneg_and_sum_one {α : Type} [Fintype α] [DecidableEq α]
    {g : List KnightName} (m : Imp g α) {p : α → ℝ} (hp : p ∈ credalSet m) :
    (∀ a : α, 0 ≤ p a) ∧ ∑ a : α, p a = 1 := by
  have hsub : { q : α → ℝ | ∃ v : KnightValuation,
      totalMassOfImp m v ≠ 0 ∧ q = condProbOfImp m v } ⊆
      { q : α → ℝ | (∀ a : α, 0 ≤ q a) ∧ ∑ a : α, q a = 1 } := by
    rintro q ⟨v, hv, rfl⟩
    exact ⟨condProbOfImp_nonneg m v, sum_condProbOfImp_eq_one m hv⟩
  have hconv : Convex ℝ { q : α → ℝ | (∀ a : α, 0 ≤ q a) ∧ ∑ a : α, q a = 1 } := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun c ↦ add_nonneg (mul_nonneg ha (hx.1 c)) (mul_nonneg hb (hy.1 c)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one]
    exact hab
  exact convexHull_min hsub hconv hp

/-- Disjointness-enforced commutativity preserves the full credal set (`§3.3`). -/
theorem credalSet_bind_comm {α β γ : Type} [DecidableEq γ]
    {g1 g2 g3 g23 g123 g13 g213 : List KnightName}
    (h23 : mergeGrades g2 g3 = some g23)
    (h1_23 : mergeGrades g1 g23 = some g123)
    (h13 : mergeGrades g1 g3 = some g13)
    (h2_13 : mergeGrades g2 g13 = some g213)
    (p : Imp g1 α) (q : Imp g2 β) (f : α → β → Imp g3 γ) :
    credalSet (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) =
      credalSet (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) := by
  rw [credalSet_def, credalSet_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, ?_, funext fun c ↦ condProbOfImp_bind_comm h23 h1_23 h13 h2_13 p q f v c⟩
    rwa [← totalMassOfImp_bind_comm h23 h1_23 h13 h2_13 p q f v]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v, ?_, funext fun c ↦ (condProbOfImp_bind_comm h23 h1_23 h13 h2_13 p q f v c).symm⟩
    rwa [totalMassOfImp_bind_comm h23 h1_23 h13 h2_13 p q f v]

/-- Hierarchical name regrading (`impTag`) preserves the credal set (`§3.6`). -/
theorem credalSet_impTag {α : Type} [DecidableEq α] {g : List KnightName} (t : KnightName)
    (m : Imp g α) :
    credalSet (Imp.impTag t m) = credalSet m := by
  rw [credalSet_def, credalSet_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun n ↦ v (tagName t n), hv, rfl⟩
  · rintro ⟨v', hv', rfl⟩
    classical
    let v : KnightValuation := fun k ↦
      if h : ∃ n, tagName t n = k then v' h.choose else false
    have htag : (fun n ↦ v (tagName t n)) = v' := by
      funext n
      dsimp only [v]
      split_ifs with h
      · exact congrArg v' (tagName_injective t h.choose_spec)
      · exact False.elim (h ⟨n, rfl⟩)
    refine ⟨v, ?_, ?_⟩
    · rw [totalMassOfImp_impTag, htag]
      exact hv'
    · funext a
      rw [condProbOfImp_impTag, htag]

/-- Exact lower and upper probability of event `pred : α → Bool` across `allValuations g`
(`intervalProbability` in `§5`). -/
noncomputable def intervalProbability {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) : ℝ × ℝ :=
  let vals := ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
    (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum / totalMassOfImp m v
  match vals with
  | [] => (0, 0)
  | x :: xs => (xs.foldl min x, xs.foldl max x)

theorem intervalProbability_def {α : Type} {g : List KnightName}
    (m : Imp g α) (pred : α → Bool) :
    intervalProbability m pred =
      let vals := ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
        (((weightedOutcomes m v).filter fun p ↦ pred p.1).map Prod.snd).sum / totalMassOfImp m v
      match vals with
      | [] => (0, 0)
      | x :: xs => (xs.foldl min x, xs.foldl max x) := by rfl

/-- Total normalizing mass of `interval n lo hi` is `1` under every valuation (`§3.1`). -/
theorem totalMassOfImp_interval (n : KnightName) (lo hi : ℝ) (v : KnightValuation) :
    totalMassOfImp (interval n lo hi) v = 1 := by
  simp [totalMassOfImp_def, interval_def, weightedOutcomes_impBind, weightedOutcomes_impKnight,
    weightedOutcomes_impFlip]

/-- Unnormalized probability mass of `interval n lo hi` (`§3.1`). -/
theorem massOfImp_interval (n : KnightName) (lo hi : ℝ) (v : KnightValuation) (b : Bool) :
    massOfImp (interval n lo hi) v b =
      if b then clamp01 (if v n then hi else lo) else 1 - clamp01 (if v n then hi else lo) := by
  rw [interval_def, massOfImp_bind]
  simp only [weightedOutcomes_impKnight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, one_mul, add_zero, massOfImp_impFlip]

/-- Exact lower and upper probability of `interval n lo hi` is `(lo, hi)` when
`0 ≤ lo ≤ hi ≤ 1` (`§3.1`). -/
theorem intervalProbability_interval (n : KnightName) {lo hi : ℝ}
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ 1) :
    intervalProbability (interval n lo hi) id = (lo, hi) := by
  have hval : ∀ v : KnightValuation,
      (((weightedOutcomes (interval n lo hi) v).filter fun p ↦ id p.1).map Prod.snd).sum =
      clamp01 (if v n then hi else lo) := by
    intro v
    rw [interval_def, weightedOutcomes_impBind]
    simp [weightedOutcomes_impKnight, weightedOutcomes_impFlip]
  rw [intervalProbability_def]
  simp only [allValuations_cons, allValuations_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.filter_cons, totalMassOfImp_interval, ne_eq,
    one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte, List.filter_nil, div_one,
    List.foldl_cons, List.foldl_nil]
  rw [hval, hval]
  have hlo : clamp01 lo = lo := clamp01_eq_of_mem_Icc hlo0 (hlohi.trans hhi1)
  have hhi : clamp01 hi = hi := clamp01_eq_of_mem_Icc (hlo0.trans hlohi) hhi1
  simp [hlo, hhi, min_eq_left hlohi, max_eq_right hlohi]

/-- The credal set of `interval n lo hi` for `0 ≤ lo ≤ hi ≤ 1` consists of all Bernoulli
distributions whose `true` probability lies in `[lo, hi]` (`§3.1`). -/
theorem credalSet_interval (n : KnightName) {lo hi : ℝ}
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi1 : hi ≤ 1) (p : Bool → ℝ) :
    p ∈ credalSet (interval n lo hi) ↔ p true ∈ Set.Icc lo hi ∧ p false = 1 - p true := by
  have hcond : ∀ v : KnightValuation, condProbOfImp (interval n lo hi) v =
      fun b : Bool ↦ if b then (if v n then hi else lo) else 1 - (if v n then hi else lo) := by
    intro v
    funext b
    simp only [condProbOfImp_def, totalMassOfImp_interval, one_ne_zero, ↓reduceIte, div_one,
      massOfImp_interval]
    cases hvn : v n
    · simp [clamp01_eq_of_mem_Icc hlo0 (hlohi.trans hhi1)]
    · simp [clamp01_eq_of_mem_Icc (hlo0.trans hlohi) hhi1]
  let qLo : Bool → ℝ := fun b ↦ if b then lo else 1 - lo
  let qHi : Bool → ℝ := fun b ↦ if b then hi else 1 - hi
  have hgen : { q : Bool → ℝ | ∃ v : KnightValuation,
      totalMassOfImp (interval n lo hi) v ≠ 0 ∧ q = condProbOfImp (interval n lo hi) v } =
      ({qLo, qHi} : Set (Bool → ℝ)) := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      totalMassOfImp_interval, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcond v]
      cases hvn : v n
      · exact Or.inl (by funext b; cases b <;> rfl)
      · exact Or.inr (by funext b; cases b <;> rfl)
    · rintro (rfl | rfl)
      · refine ⟨fun _ ↦ false, ?_⟩
        rw [hcond]
        funext b; cases b <;> rfl
      · refine ⟨fun _ ↦ true, ?_⟩
        rw [hcond]
        funext b; cases b <;> rfl
  rw [credalSet_def, hgen]
  constructor
  · intro hp
    let S : Set (Bool → ℝ) := { q | q true ∈ Set.Icc lo hi ∧ q false = 1 - q true }
    change p ∈ S
    refine convexHull_min ?_ ?_ hp
    · rintro q (rfl | rfl)
      · exact ⟨⟨le_rfl, hlohi⟩, rfl⟩
      · exact ⟨⟨hlohi, le_rfl⟩, rfl⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
          _ ≤ a * x true + b * y true :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1.1 ha)
              (mul_le_mul_of_nonneg_left hy.1.1 hb)
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * x true + b * y true ≤ a * hi + b * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1.2 ha)
              (mul_le_mul_of_nonneg_left hy.1.2 hb)
          _ = hi := by rw [← add_mul, hab, one_mul]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2]
        calc a * (1 - x true) + b * (1 - y true)
            = (a + b) - (a * x true + b * y true) := by ring
          _ = 1 - (a * x true + b * y true) := by rw [hab]
  · intro hp
    have hqLo : qLo ∈ convexHull ℝ ({qLo, qHi} : Set (Bool → ℝ)) :=
      subset_convexHull ℝ _ (Or.inl rfl)
    have hqHi : qHi ∈ convexHull ℝ ({qLo, qHi} : Set (Bool → ℝ)) :=
      subset_convexHull ℝ _ (Or.inr rfl)
    by_cases hlt : lo < hi
    · let t : ℝ := (p true - lo) / (hi - lo)
      have hpos : 0 < hi - lo := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1.1) (le_of_lt hpos)
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hp.1.2 lo)
      have hp_eq : (1 - t) • qLo + t • qHi = p := by
        have hne : hi - lo ≠ 0 := ne_of_gt hpos
        funext b
        cases b
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qLo, qHi,
            Bool.false_eq_true, ↓reduceIte, hp.2, t]
          field_simp [hne]
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qLo, qHi, ↓reduceIte, t]
          field_simp [hne]
          ring
      rw [← hp_eq]
      exact convex_convexHull ℝ _ hqLo hqHi (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    · have hle : hi ≤ lo := not_lt.mp hlt
      have hpeq : p true = lo := le_antisymm (hp.1.2.trans hle) hp.1.1
      have hp_eq : qLo = p := by
        funext b
        cases b
        · simp only [qLo, Bool.false_eq_true, ↓reduceIte, hp.2, hpeq]
        · simp only [qLo, ↓reduceIte, hpeq]
      rwa [← hp_eq]

/-- Association-list representation of normalized extreme-point distributions across all feasible
valuations in `allValuations g` (`credalVertices :: Ord a => Imp g a -> [[(a, Double)]]` in
`§2.1`). -/
noncomputable def credalVerticesList {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) : List (List (α × ℝ)) :=
  ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
    (((weightedOutcomes m v).map Prod.fst).eraseDups).map fun a ↦ (a, condProbOfImp m v a)

theorem credalVerticesList_def {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) :
    credalVerticesList m =
      ((allValuations g).filter fun v ↦ decide (totalMassOfImp m v ≠ 0)).map fun v ↦
        (((weightedOutcomes m v).map Prod.fst).eraseDups).map fun a ↦
          (a, condProbOfImp m v a) := by rfl

/-- `credalVerticesList m` has the same length as `credalVertices m`. -/
theorem credalVerticesList_length {α : Type} [DecidableEq α] {g : List KnightName}
    (m : Imp g α) :
    (credalVerticesList m).length = (credalVertices m).length := by
  simp only [credalVerticesList_def, credalVertices_def, List.length_map]

/-- Denotation of `m : Imp g α` under a feasible Knightian valuation `v` as a Mathlib `PMF α`
(`T_g(a) = (2^g → D(a))` in `§3.6`). -/
noncomputable def denotePMF {α : Type} [Fintype α] [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (v : KnightValuation) (hv : totalMassOfImp m v ≠ 0) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (condProbOfImp m v a)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ condProbOfImp_nonneg m v a,
      sum_condProbOfImp_eq_one m hv, ENNReal.ofReal_one]

/-- Evaluation of `denotePMF m v hv` at an outcome `a : α`. -/
@[simp]
theorem denotePMF_apply {α : Type} [Fintype α] [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (v : KnightValuation) (hv : totalMassOfImp m v ≠ 0) (a : α) :
    denotePMF m v hv a = ENNReal.ofReal (condProbOfImp m v a) := by
  unfold denotePMF
  exact PMF.ofFintype_apply _ a

/-- Real-valued probability mass of `denotePMF m v hv` at an outcome `a : α`. -/
theorem toReal_denotePMF_apply {α : Type} [Fintype α] [DecidableEq α] {g : List KnightName}
    (m : Imp g α) (v : KnightValuation) (hv : totalMassOfImp m v ≠ 0) (a : α) :
    (denotePMF m v hv a).toReal = condProbOfImp m v a := by
  rw [denotePMF_apply, ENNReal.toReal_ofReal (condProbOfImp_nonneg m v a)]

/-- Left identity graded monad law for `denotePMF` (`§3.6`). -/
theorem denotePMF_bind_return_left {α β : Type} [Fintype β] [DecidableEq β] {g : List KnightName}
    (hmerge : mergeGrades [] g = some g) (a : α) (f : α → Imp g β) (v : KnightValuation)
    (hv : totalMassOfImp (Imp.impBind hmerge (Imp.impReturn a) f) v ≠ 0)
    (hv' : totalMassOfImp (f a) v ≠ 0) :
    denotePMF (Imp.impBind hmerge (Imp.impReturn a) f) v hv = denotePMF (f a) v hv' := by
  ext b
  simp only [denotePMF_apply, condProbOfImp_bind_return_left]

/-- Right identity graded monad law for `denotePMF` (`§3.6`). -/
theorem denotePMF_bind_return_right {α : Type} [Fintype α] [DecidableEq α] {g : List KnightName}
    (hmerge : mergeGrades g [] = some g) (m : Imp g α) (v : KnightValuation)
    (hv : totalMassOfImp (Imp.impBind hmerge m Imp.impReturn) v ≠ 0)
    (hv' : totalMassOfImp m v ≠ 0) :
    denotePMF (Imp.impBind hmerge m Imp.impReturn) v hv = denotePMF m v hv' := by
  ext a
  simp only [denotePMF_apply, condProbOfImp_bind_return_right]

/-- Associativity graded monad law for `denotePMF` (`§3.6`). -/
theorem denotePMF_bind_assoc {α β γ : Type} [Fintype γ] [DecidableEq γ]
    {g1 g2 g3 g12 g123 g23 g1_23 : List KnightName}
    (h12 : mergeGrades g1 g2 = some g12) (h12_3 : mergeGrades g12 g3 = some g123)
    (h23 : mergeGrades g2 g3 = some g23) (h1_23 : mergeGrades g1 g23 = some g1_23)
    (m : Imp g1 α) (f : α → Imp g2 β) (k : β → Imp g3 γ) (v : KnightValuation)
    (hv1 : totalMassOfImp (Imp.impBind h12_3 (Imp.impBind h12 m f) k) v ≠ 0)
    (hv2 : totalMassOfImp (Imp.impBind h1_23 m (fun x ↦ Imp.impBind h23 (f x) k)) v ≠ 0) :
    denotePMF (Imp.impBind h12_3 (Imp.impBind h12 m f) k) v hv1 =
      denotePMF (Imp.impBind h1_23 m (fun x ↦ Imp.impBind h23 (f x) k)) v hv2 := by
  ext c
  simp only [denotePMF_apply, condProbOfImp_bind_assoc h12 h12_3 h23 h1_23]

/-- Disjoint-grade commutativity for `denotePMF` (`§3.3`). -/
theorem denotePMF_bind_comm {α β γ : Type} [Fintype γ] [DecidableEq γ]
    {g1 g2 g3 g23 g123 g13 g213 : List KnightName}
    (h23 : mergeGrades g2 g3 = some g23) (h1_23 : mergeGrades g1 g23 = some g123)
    (h13 : mergeGrades g1 g3 = some g13) (h2_13 : mergeGrades g2 g13 = some g213)
    (p : Imp g1 α) (q : Imp g2 β) (f : α → β → Imp g3 γ) (v : KnightValuation)
    (hv1 : totalMassOfImp (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) v ≠ 0)
    (hv2 : totalMassOfImp (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) v ≠ 0) :
    denotePMF (Imp.impBind h1_23 p (fun x ↦ Imp.impBind h23 q (fun y ↦ f x y))) v hv1 =
      denotePMF (Imp.impBind h2_13 q (fun y ↦ Imp.impBind h13 p (fun x ↦ f x y))) v hv2 := by
  ext c
  simp only [denotePMF_apply, condProbOfImp_bind_comm h23 h1_23 h13 h2_13]

/-- Tag regrading for `denotePMF` (`§3.6`). -/
theorem denotePMF_impTag {α : Type} [Fintype α] [DecidableEq α] {g : List KnightName}
    (t : KnightName) (m : Imp g α) (v : KnightValuation)
    (hv : totalMassOfImp (Imp.impTag t m) v ≠ 0) :
    denotePMF (Imp.impTag t m) v hv =
      denotePMF m (fun n ↦ v (tagName t n)) (totalMassOfImp_impTag t m v ▸ hv) := by
  ext a
  simp only [denotePMF_apply, condProbOfImp_impTag]

end Papers.arxiv_2607_20801
