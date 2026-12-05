module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjan Cornelissen, Nikhil S. Mande, Nithish
   Raja, "Subcube Stifling", arXiv:2607.04850, https://arxiv.org/abs/2607.04850. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Core Definitions and Elementary Bounds for Subcube Stifling

This module formalizes the foundational definitions and elementary bounds of
Arjan Cornelissen, Nikhil S. Mande, and Nithish Raja, *Subcube Stifling* (`arXiv:2607.04850`):

## Main definitions

* `Papers.arxiv_2607_04850.booleanOr`, `booleanAnd`, `booleanMaj`, `booleanXor`: standard
  Boolean functions via `Cslib.threshold`, `Cslib.strictMajority`, and `Cslib.parity`.
* `Papers.arxiv_2607_04850.compose`: Boolean function composition `f ∘ g`.
* `Papers.arxiv_2607_04850.restrictOutside`, `pointIndicator`, `IsSubcubeStifled`,
  `subcubeStiflingNumber`: the subcube stifling number `μ(f)`.
* `Papers.arxiv_2607_04850.IsStifled`: `k`-stifled Boolean functions.
* `Papers.arxiv_2607_04850.WildcardQuery`, `wildcardEncoding`, `wildcardDomain`,
  `searchWithBoundedWildcards`: the partial function `SW_k`.
* `Papers.arxiv_2607_04850.codeDist`, `codeIndicator`, `affineCodeIndicator`: binary linear code
  distance in `ℕ∞` and indicator Boolean functions.
* `Papers.arxiv_2607_04850.IsBinaryCoveringArray`, `IsMatrixBinaryCoveringArray`,
  `IsBinaryOrthogonalArray`, `IsMatrixBinaryOrthogonalArray`: binary covering and orthogonal
  arrays.

## Main results

* `Papers.arxiv_2607_04850.card_le_six_mul_approxDegree_booleanAnd_sq`,
  `Papers.arxiv_2607_04850.approxDegree_booleanAnd_le_sqrt`: `adeg(AND_n) = Θ(√n)` (Theorem 2.6).
* `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_six_mul_approxDegree_sq`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_degree`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_sensitivity`: lower bounds on `adeg`, `deg`,
  and `s` in terms of `μ(f)` (Claim 2.7).
* `Papers.arxiv_2607_04850.subcubeStiflingNumber_le_one_of_isSymmetric`,
  `Papers.arxiv_2607_04850.subcubeStiflingNumber_eq_zero_of_monotone`: bounds for symmetric and
  monotone Boolean functions, plus exact values for `AND`, `OR`, `Maj`, and `XOR` (Claim 4.2).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2607_04850

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Standard Boolean functions and composition -/

/-- The `n`-bit disjunction `OR(x) = 1 ↔ wt_H(x) > 0`. -/
abbrev booleanOr (n : ℕ) : BooleanFunction n := Cslib.threshold n 1

/-- The `n`-bit conjunction `AND(x) = 1 ↔ wt_H(x) = n`. -/
abbrev booleanAnd (n : ℕ) : BooleanFunction n := Cslib.threshold n n

/-- The `n`-bit majority `Maj(x) = 1 ↔ wt_H(x) > n / 2`. -/
abbrev booleanMaj (n : ℕ) : BooleanFunction n := Cslib.strictMajority n

/-- The `n`-bit parity `XOR(x) = 1 ↔ wt_H(x)` is odd. -/
abbrev booleanXor (n : ℕ) : BooleanFunction n := Cslib.parity n

/-- Composition `f ∘ g : {0,1}^{n m} → {0,1}` of Boolean functions `f : {0,1}^n → {0,1}` and
`g : {0,1}^m → {0,1}`. -/
def compose {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x => f fun i => g fun j => x (finProdFinEquiv (i, j))

theorem compose_apply {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (x : BitString (n * m)) :
    compose f g x = f (fun i => g fun j => x (finProdFinEquiv (i, j))) := by
  rfl

/-- Splitting a flat `(n * m)`-bit string into `n` blocks of `m` bits. -/
def unflatten {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) : Bool :=
  x (finProdFinEquiv (i, j))

theorem unflatten_apply {n m : ℕ} (x : BitString (n * m)) (i : Fin n) (j : Fin m) :
    unflatten x i j = x (finProdFinEquiv (i, j)) := by
  rfl

/-- Flattening `n` blocks of `m` bits into a single `(n * m)`-bit string. -/
def flatten {n m : ℕ} (w : Fin n → BitString m) : BitString (n * m) :=
  fun p => w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

theorem flatten_apply {n m : ℕ} (w : Fin n → BitString m) (p : Fin (n * m)) :
    flatten w p = w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  rfl

@[simp]
theorem unflatten_flatten {n m : ℕ} (w : Fin n → BitString m) (i : Fin n) (j : Fin m) :
    unflatten (flatten w) i j = w i j := by
  simp [unflatten, flatten]

@[simp]
theorem flatten_unflatten {n m : ℕ} (x : BitString (n * m)) :
    flatten (unflatten x) = x := by
  funext p
  simp only [flatten, unflatten, finProdFinEquiv.apply_symm_apply]

theorem compose_flatten {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m)
    (w : Fin n → BitString m) :
    compose f g (flatten w) = f (fun i => g (w i)) := by
  simp [compose, flatten]

/-! ### Subcube restrictions and subcube stifling number -/

/-- Combine an assignment `y : S → Bool` on `S` and `c : Sᶜ → Bool` outside `S` into a full bit
string on `Fin n`. -/
def patchString {n : ℕ} (S : Finset (Fin n)) (y : S → Bool)
    (c : (Sᶜ : Finset (Fin n)) → Bool) : BitString n :=
  fun i => if hi : i ∈ S then y ⟨i, hi⟩ else c ⟨i, Finset.mem_compl.mpr hi⟩

theorem patchString_of_mem {n : ℕ} {S : Finset (Fin n)} {y : S → Bool}
    {c : (Sᶜ : Finset (Fin n)) → Bool} {i : Fin n} (hi : i ∈ S) :
    patchString S y c i = y ⟨i, hi⟩ := by
  simp [patchString, hi]

theorem patchString_of_notMem {n : ℕ} {S : Finset (Fin n)} {y : S → Bool}
    {c : (Sᶜ : Finset (Fin n)) → Bool} {i : Fin n} (hi : i ∉ S) :
    patchString S y c i = c ⟨i, Finset.mem_compl.mpr hi⟩ := by
  simp [patchString, hi]

theorem patchString_restrict {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    patchString S (fun i : S => x i.1) (fun j : (Sᶜ : Finset (Fin n)) => x j.1) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [patchString, hi]

/-- The restricted Boolean function `f_{S | c} : {0,1}^S → {0,1}` obtained by fixing coordinates
outside `S` to `c`. -/
def restrictOutside {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (c : (Sᶜ : Finset (Fin n)) → Bool) : (S → Bool) → Bool :=
  fun y => f (patchString S y c)

theorem restrictOutside_apply {n : ℕ} (f : BooleanFunction n) (S : Finset (Fin n))
    (c : (Sᶜ : Finset (Fin n)) → Bool) (y : S → Bool) :
    restrictOutside f S c y = f (patchString S y c) := by
  rfl

/-- The point indicator `I[y = b]` on `{0,1}^S`. -/
def pointIndicator {n : ℕ} (S : Finset (Fin n)) (b : S → Bool) : (S → Bool) → Bool :=
  fun y => decide (y = b)

theorem pointIndicator_apply {n : ℕ} (S : Finset (Fin n)) (b y : S → Bool) :
    pointIndicator S b y = decide (y = b) := by
  rfl

theorem pointIndicator_self {n : ℕ} (S : Finset (Fin n)) (b : S → Bool) :
    pointIndicator S b b = true := by
  simp [pointIndicator]

theorem pointIndicator_eq_true_iff {n : ℕ} {S : Finset (Fin n)} {b y : S → Bool} :
    pointIndicator S b y = true ↔ y = b := by
  simp [pointIndicator]

/-- A Boolean function `f` is **`k`-subcube-stifled** if for every `S ⊆ Fin n` with `|S| ≤ k` and
every `b : S → Bool`, there exists a fixing `c : Sᶜ → Bool` outside `S` such that
`f_{S | c} = I[y = b]`. -/
@[expose] def IsSubcubeStifled {n : ℕ} (f : BooleanFunction n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ k → ∀ b : S → Bool,
    ∃ c : (Sᶜ : Finset (Fin n)) → Bool, restrictOutside f S c = pointIndicator S b

theorem isSubcubeStifled_mono {n : ℕ} {f : BooleanFunction n} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) (hf : IsSubcubeStifled f k₂) : IsSubcubeStifled f k₁ :=
  fun S hS => hf S (hS.trans h)

theorem isSubcubeStifled_zero_iff {n : ℕ} {f : BooleanFunction n} :
    IsSubcubeStifled f 0 ↔ ∃ c : BitString n, f c = true := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := hf ∅ (by simp) (fun i => False.elim (Finset.notMem_empty i.1 i.2))
    refine ⟨patchString ∅ (fun i => False.elim (Finset.notMem_empty i.1 i.2)) c, ?_⟩
    have h := congrFun hc (fun i => False.elim (Finset.notMem_empty i.1 i.2))
    simpa [restrictOutside, pointIndicator] using h
  · rintro ⟨c, hc⟩ S hS b
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe
    refine ⟨fun j => c j.1, ?_⟩
    funext y
    have hy : y = b := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
    subst hy
    have hp : patchString ∅ y (fun j => c j.1) = c := by
      funext i
      simp [patchString]
    simp [restrictOutside, pointIndicator, hp, hc]

theorem not_isSubcubeStifled_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k)
    (f : BooleanFunction n) : ¬ IsSubcubeStifled f k := by
  intro hf
  have hcard : (Finset.univ : Finset (Fin n)).card ≤ k := by simpa using hk
  obtain ⟨c₀, hc₀⟩ := hf Finset.univ hcard (fun _ => false)
  obtain ⟨c₁, hc₁⟩ := hf Finset.univ hcard (fun _ => true)
  have heq_c : c₀ = c₁ := funext fun j => by
    exfalso
    exact (Finset.mem_compl.mp j.2) (Finset.mem_univ j.1)
  subst heq_c
  have h0 := congrFun hc₀ (fun _ => false)
  have h1 := congrFun hc₁ (fun _ => false)
  have hne : (fun _ : (Finset.univ : Finset (Fin n)) => false) ≠ (fun _ => true) := by
    intro h
    have := congrFun h ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    simp at this
  simp only [restrictOutside, pointIndicator, decide_true, decide_eq_false hne] at h0 h1
  rw [h0] at h1
  exact Bool.noConfusion h1

/-- The **subcube stifling number** `μ(f)` of a Boolean function `f : {0,1}^n → {0,1}`: the largest
`k ≤ n` (equivalently, for `n ≥ 1`, the largest `k ∈ ℕ`) such that `f` is `k`-subcube-stifled,
with value `0` if `f` is identically `false`. -/
noncomputable def subcubeStiflingNumber {n : ℕ} (f : BooleanFunction n) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => IsSubcubeStifled f k).sup id

theorem subcubeStiflingNumber_le_card {n : ℕ} (f : BooleanFunction n) :
    subcubeStiflingNumber f ≤ n := by
  classical
  unfold subcubeStiflingNumber
  refine Finset.sup_le fun k hk => ?_
  have := (Finset.mem_filter.mp hk).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)

theorem subcubeStiflingNumber_lt_card {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    subcubeStiflingNumber f < n := by
  classical
  unfold subcubeStiflingNumber
  refine (Finset.sup_lt_iff (show (⊥ : ℕ) < n from Nat.pos_of_ne_zero (by omega))).mpr
    fun k hk => ?_
  have ⟨_, hst⟩ := Finset.mem_filter.mp hk
  by_contra hge
  exact not_isSubcubeStifled_of_le hn (Nat.le_of_not_lt hge) f hst

theorem le_subcubeStiflingNumber_of_isSubcubeStifled {n k : ℕ} {f : BooleanFunction n}
    (hk : k ≤ n) (hf : IsSubcubeStifled f k) : k ≤ subcubeStiflingNumber f := by
  classical
  unfold subcubeStiflingNumber
  have hmem : k ∈ (Finset.range (n + 1)).filter fun j => IsSubcubeStifled f j :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hf⟩
  exact Finset.le_sup (f := id) hmem

theorem isSubcubeStifled_of_pos_le_subcubeStiflingNumber {n k : ℕ} {f : BooleanFunction n}
    (hk : 1 ≤ k) (hkle : k ≤ subcubeStiflingNumber f) : IsSubcubeStifled f k := by
  classical
  unfold subcubeStiflingNumber at hkle
  set A := (Finset.range (n + 1)).filter fun j => IsSubcubeStifled f j
  have hne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hkle
    omega
  obtain ⟨m, hmA, hmsup⟩ := Finset.exists_mem_eq_sup A hne id
  rw [hmsup] at hkle
  exact isSubcubeStifled_mono hkle (Finset.mem_filter.mp hmA).2

theorem isSubcubeStifled_subcubeStiflingNumber_of_pos {n : ℕ} {f : BooleanFunction n}
    (hpos : 0 < subcubeStiflingNumber f) :
    IsSubcubeStifled f (subcubeStiflingNumber f) :=
  isSubcubeStifled_of_pos_le_subcubeStiflingNumber hpos le_rfl

theorem subcubeStiflingNumber_lt_of_not_isSubcubeStifled {n k : ℕ} {f : BooleanFunction n}
    (hk : 1 ≤ k) (hf : ¬ IsSubcubeStifled f k) : subcubeStiflingNumber f < k := by
  by_contra hge
  exact hf (isSubcubeStifled_of_pos_le_subcubeStiflingNumber hk (Nat.le_of_not_lt hge))

theorem isSubcubeStifled_iff_le_subcubeStiflingNumber {n k : ℕ} {f : BooleanFunction n}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsSubcubeStifled f k ↔ k ≤ subcubeStiflingNumber f := by
  constructor
  · intro h
    have hlt : k < n := by
      by_contra hge
      exact not_isSubcubeStifled_of_le hn (Nat.le_of_not_lt hge) f h
    exact le_subcubeStiflingNumber_of_isSubcubeStifled hlt.le h
  · exact isSubcubeStifled_of_pos_le_subcubeStiflingNumber hk

/-! ### Stifled Boolean functions (Chattopadhyay et al. 2023) -/

/-- A Boolean function `g : {0,1}^m → {0,1}` is **`k`-stifled** if for every `S ⊆ Fin m` with
`|S| ≤ k` and every target output bit `b : Bool`, there exists a fixing `c : Sᶜ → Bool` such that
`g_{S | c}` is the constant function `b`. -/
@[expose] def IsStifled {m : ℕ} (g : BooleanFunction m) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ k → ∀ b : Bool,
    ∃ c : (Sᶜ : Finset (Fin m)) → Bool, ∀ y : S → Bool, restrictOutside g S c y = b

theorem isStifled_mono {m k₁ k₂ : ℕ} {g : BooleanFunction m}
    (h : k₁ ≤ k₂) (hg : IsStifled g k₂) : IsStifled g k₁ :=
  fun S hS => hg S (hS.trans h)

/-! ### Search with bounded wildcards (`SW_k`) -/

/-- An index `(S, b)` for a `k`-bounded wildcard query on `n` bits, consisting of a coordinate
subset `S ⊆ Fin n` of size at most `k` and a target assignment `b : S → Bool`. -/
structure WildcardQuery (n k : ℕ) where
  /-- Queried coordinate subset `S ⊆ Fin n`. -/
  coords : Finset (Fin n)
  /-- Size bound `|S| ≤ k`. -/
  card_le : coords.card ≤ k
  /-- Target Boolean assignment `b : S → Bool` on the queried coordinates. -/
  vals : coords → Bool

/-- Equivalence between `WildcardQuery n k` and the dependent sum over subsets of size `≤ k`. -/
def wildcardQueryEquivSigma (n k : ℕ) :
    WildcardQuery n k ≃ Σ S : {S : Finset (Fin n) // S.card ≤ k}, S.1 → Bool where
  toFun q := ⟨⟨q.coords, q.card_le⟩, q.vals⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv q := by cases q; rfl
  right_inv p := by rcases p with ⟨⟨S, hS⟩, v⟩; rfl

instance instDecidableEqWildcardQuery (n k : ℕ) : DecidableEq (WildcardQuery n k) :=
  (wildcardQueryEquivSigma n k).decidableEq

instance instFintypeWildcardQuery (n k : ℕ) : Fintype (WildcardQuery n k) :=
  Fintype.ofEquiv _ (wildcardQueryEquivSigma n k).symm

/-- The `k`-bounded wildcard encoding `z(x) : WildcardQuery n k → Bool` of `x : BitString n`,
with `z_{S, b} = 1` iff `x_S = b`. -/
def wildcardEncoding (n k : ℕ) (x : BitString n) : WildcardQuery n k → Bool :=
  fun q => decide (∀ i : q.coords, x i.1 = q.vals i)

theorem wildcardEncoding_eq_true_iff {n k : ℕ} {x : BitString n} {q : WildcardQuery n k} :
    wildcardEncoding n k x q = true ↔ ∀ i : q.coords, x i.1 = q.vals i := by
  simp [wildcardEncoding]

theorem wildcardEncoding_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (wildcardEncoding n k) := by
  intro x y hxy
  funext i
  let q : WildcardQuery n k := ⟨{i}, by simpa using hk, fun _ => true⟩
  have hq := congrFun hxy q
  simp only [wildcardEncoding, q] at hq
  have hx : (∀ j : ({i} : Finset (Fin n)), x j.1 = true) ↔ x i = true := by
    constructor
    · intro h; exact h ⟨i, Finset.mem_singleton_self i⟩
    · intro h ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; exact h
  have hy : (∀ j : ({i} : Finset (Fin n)), y j.1 = true) ↔ y i = true := by
    constructor
    · intro h; exact h ⟨i, Finset.mem_singleton_self i⟩
    · intro h ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; exact h
  cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- The promise domain `D = {z(x) : x ∈ {0,1}^n}` of `SW_k`. -/
@[expose] def wildcardDomain (n k : ℕ) : Set (WildcardQuery n k → Bool) :=
  Set.range (wildcardEncoding n k)

/-- The partial Boolean function **Search with `k`-bounded wildcards** (`SW_k`): on a valid
wildcard encoding `z(x) ∈ wildcardDomain n k`, it outputs `XOR(x)`. -/
noncomputable def searchWithBoundedWildcards (n k : ℕ) (z : WildcardQuery n k → Bool) : Bool := by
  classical
  exact if h : z ∈ wildcardDomain n k then booleanXor n h.choose else false

theorem searchWithBoundedWildcards_wildcardEncoding {n k : ℕ} (hk : 1 ≤ k) (x : BitString n) :
    searchWithBoundedWildcards n k (wildcardEncoding n k x) = booleanXor n x := by
  classical
  have hmem : wildcardEncoding n k x ∈ wildcardDomain n k := ⟨x, rfl⟩
  simp only [searchWithBoundedWildcards, hmem, ↓reduceDIte]
  exact congrArg (booleanXor n) (wildcardEncoding_injective hk hmem.choose_spec)

/-! ### Binary linear codes, dual codes, and extended minimum distance -/

/-- Canonical equivalence between `BitString n` (`Fin n → Bool`) and `Fin n → ZMod 2`. -/
def bitStringEquivZMod2 (n : ℕ) : BitString n ≃ (Fin n → ZMod 2) where
  toFun x i := if x i then 1 else 0
  invFun v i := decide (v i ≠ 0)
  left_inv x := by
    funext i
    cases hx : x i <;> simp [hx]
  right_inv v := by
    funext i
    have h : ∀ a : ZMod 2, (if decide (a ≠ 0) then (1 : ZMod 2) else 0) = a := by decide
    exact h (v i)

theorem bitStringEquivZMod2_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitStringEquivZMod2 n x i = if x i then 1 else 0 := by
  rfl

theorem bitStringEquivZMod2_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    (bitStringEquivZMod2 n).symm v i = decide (v i ≠ 0) := by
  rfl

theorem bitStringEquivZMod2_add {n : ℕ} (x y : BitString n) :
    bitStringEquivZMod2 n (fun i => x i ^^ y i) =
      bitStringEquivZMod2 n x + bitStringEquivZMod2 n y := by
  funext i
  simp only [Pi.add_apply, bitStringEquivZMod2_apply]
  cases x i <;> cases y i <;> decide

theorem bitStringEquivZMod2_symm_add {n : ℕ} (u v : Fin n → ZMod 2) :
    (bitStringEquivZMod2 n).symm (u + v) =
      fun i => (bitStringEquivZMod2 n).symm u i ^^ (bitStringEquivZMod2 n).symm v i := by
  funext i
  have h := bitStringEquivZMod2_add
    ((bitStringEquivZMod2 n).symm u) ((bitStringEquivZMod2 n).symm v)
  have h' : bitStringEquivZMod2 n (fun j =>
      (bitStringEquivZMod2 n).symm u j ^^ (bitStringEquivZMod2 n).symm v j) = u + v := by
    simpa using h
  have := congrArg (bitStringEquivZMod2 n).symm h'
  simpa using congrFun this.symm i

theorem weight_eq_hammingNorm_bitStringEquivZMod2 {n : ℕ} (x : BitString n) :
    weight x = hammingNorm (bitStringEquivZMod2 n x) := by
  simp only [weight, hammingNorm, bitStringEquivZMod2]
  congr 1
  ext i
  cases hx : x i <;> simp [hx]

theorem hammingDist_bitStringEquivZMod2 {n : ℕ} (x y : BitString n) :
    hammingDist (bitStringEquivZMod2 n x) (bitStringEquivZMod2 n y) = hammingDist x y := by
  simp only [hammingDist, bitStringEquivZMod2]
  congr 1
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

/-- Extended minimum distance `d(S) ∈ ℕ∞` of a binary linear code `S ≤ (Fin n → ZMod 2)`, equal to
`Set.hammingMinDist S` for `S ≠ ⊥` and `⊤` for `S = ⊥`. -/
noncomputable def codeDist {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) : ℕ∞ :=
  if S = ⊥ then ⊤ else (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ∞)

theorem codeDist_bot {n : ℕ} : codeDist (⊥ : TauCeti.LinearCode (ZMod 2) (Fin n)) = ⊤ := by
  simp [codeDist]

theorem codeDist_of_ne_bot {n : ℕ} {S : TauCeti.LinearCode (ZMod 2) (Fin n)} (hS : S ≠ ⊥) :
    codeDist S = (Set.hammingMinDist (S : Set (Fin n → ZMod 2)) : ℕ∞) := by
  simp [codeDist, hS]

theorem le_codeDist_iff {n : ℕ} {S : TauCeti.LinearCode (ZMod 2) (Fin n)} {d : ℕ} :
    (d : ℕ∞) ≤ codeDist S ↔ ∀ x ∈ S, x ≠ 0 → d ≤ hammingNorm x := by
  by_cases hS : S = ⊥
  · subst hS
    simp only [codeDist_bot, le_top, true_iff]
    intro x hx hx0
    exact (hx0 (Submodule.mem_bot (R := ZMod 2).mp hx)).elim
  · rw [codeDist_of_ne_bot hS, Nat.cast_le]
    have hE : (S.toAddSubgroup : AddSubgroup (Fin n → ZMod 2)) ≠ ⊥ := by
      intro h
      apply hS
      ext x
      have hx := congrArg (x ∈ ·) h
      simpa using hx
    simpa using (Set.le_hammingMinDist_iff_hammingNorm (E := S.toAddSubgroup) hE (d := d))

theorem codeDist_pos {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    (1 : ℕ∞) ≤ codeDist S := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, le_codeDist_iff]
  intro x _ hx0
  exact Nat.one_le_iff_ne_zero.mpr (hammingNorm_eq_zero.not.mpr hx0)

theorem exists_hammingNorm_eq_codeDist {n : ℕ} {S : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hS : S ≠ ⊥) :
    ∃ x ∈ S, x ≠ 0 ∧ (hammingNorm x : ℕ∞) = codeDist S := by
  have hE : (S.toAddSubgroup : AddSubgroup (Fin n → ZMod 2)) ≠ ⊥ := by
    intro h
    apply hS
    ext x
    have hx := congrArg (x ∈ ·) h
    simpa using hx
  obtain ⟨x, hx, hx0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := S.toAddSubgroup) hE
  refine ⟨x, hx, hx0, ?_⟩
  rw [codeDist_of_ne_bot hS]
  exact_mod_cast hdist

/-- The indicator Boolean function `f(x) = I[x ∈ S]` of a binary linear code `S`. -/
noncomputable def codeIndicator {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    BooleanFunction n := by
  classical
  exact fun x => decide (bitStringEquivZMod2 n x ∈ S)

theorem codeIndicator_eq_true_iff {n : ℕ} {S : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {x : BitString n} :
    codeIndicator S x = true ↔ bitStringEquivZMod2 n x ∈ S := by
  classical
  simp [codeIndicator]

/-- The indicator Boolean function `f(x) = I[x ∈ a + S]` of an affine coset `a + S`. -/
noncomputable def affineCodeIndicator {n : ℕ} (a : Fin n → ZMod 2)
    (S : TauCeti.LinearCode (ZMod 2) (Fin n)) : BooleanFunction n := by
  classical
  exact fun x => decide (bitStringEquivZMod2 n x - a ∈ S)

theorem affineCodeIndicator_eq_true_iff {n : ℕ} {a : Fin n → ZMod 2}
    {S : TauCeti.LinearCode (ZMod 2) (Fin n)} {x : BitString n} :
    affineCodeIndicator a S x = true ↔ bitStringEquivZMod2 n x - a ∈ S := by
  classical
  simp [affineCodeIndicator]

theorem affineCodeIndicator_zero {n : ℕ} (S : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    affineCodeIndicator 0 S = codeIndicator S := by
  classical
  funext x
  simp [affineCodeIndicator, codeIndicator]

/-! ### Binary covering arrays -/

/-- A finite set of `n`-bit words `R : Finset (BitString n)` is a **binary covering array** of
strength `k` if for every `k`-element coordinate subset `S ⊆ Fin n`, every `u : S → Bool` occurs as
the restriction of some word `x ∈ R`. -/
@[expose] def IsBinaryCoveringArray {n : ℕ} (R : Finset (BitString n)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ u : S → Bool, ∃ x ∈ R, ∀ i : S, x i.1 = u i

/-- Matrix formulation of a binary covering array `CA(N; k, n, 2)`. -/
@[expose] def IsMatrixBinaryCoveringArray {ρ : Type*} {n : ℕ} (M : Matrix ρ (Fin n) Bool)
    (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ u : S → Bool, ∃ r : ρ, ∀ i : S, M r i.1 = u i

/-- A finite set of `n`-bit words `R : Finset (BitString n)` is a **binary orthogonal array**
`OA_λ(|R|; k, n, 2)` of strength `k` and index `λ` if for every `k`-element coordinate subset
`S ⊆ Fin n` and every `u : S → Bool`, exactly `λ` words in `R` agree with `u` on `S`. -/
@[expose] def IsBinaryOrthogonalArray {n : ℕ} (R : Finset (BitString n)) (k lam : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ u : S → Bool,
    (R.filter fun x => ∀ i : S, x i.1 = u i).card = lam

/-- Matrix formulation of a binary orthogonal array `OA_λ(N; k, n, 2)`. -/
@[expose] def IsMatrixBinaryOrthogonalArray {ρ : Type*} [Fintype ρ] {n : ℕ}
    (M : Matrix ρ (Fin n) Bool) (k lam : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ u : S → Bool,
    (Finset.univ.filter fun r : ρ => ∀ i : S, M r i.1 = u i).card = lam

/-! ### Approximate degree of `AND` (Theorem 2.6 / Nisan–Szegedy 1994) -/

theorem approxDegree_comp_not {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegree ε (fun x => f fun i => !x i) = approxDegree ε f := by
  have hle (g : BooleanFunction n) :
      approxDegree ε (fun x => g fun i => !x i) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    exact approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp) fun x => hpg (fun i => !x i)
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x => f fun i => !x i)
  simpa only [Bool.not_not] using h2

theorem approxDegree_booleanAnd_eq_booleanOr (n : ℕ) (ε : ℝ≥0) :
    approxDegree ε (booleanAnd n) = approxDegree ε (booleanOr n) := by
  have h : booleanOr n = fun x => !booleanAnd n fun i => !x i := by
    funext x
    simp [booleanOr, booleanAnd, threshold_one_right, threshold_self, ← decide_not]
  rw [h, approxDegree_not, approxDegree_comp_not]

/-- **Theorem 2.6 (lower bound, Nisan–Szegedy 1994)**: `n ≤ 6 * adeg(AND_n)^2`. -/
theorem card_le_six_mul_approxDegree_booleanAnd_sq (n : ℕ) :
    n ≤ 6 * approxDegree (1 / 3) (booleanAnd n) ^ 2 := by
  rw [approxDegree_booleanAnd_eq_booleanOr]
  exact card_le_six_mul_approxDegree_threshold_one_right_sq

/-- **Theorem 2.6 (upper bound, Nisan–Szegedy 1994)**: `adeg(AND_n) ≤ ⌊√(2 n)⌋ + 1`. -/
theorem approxDegree_booleanAnd_le_sqrt (n : ℕ) :
    approxDegree (1 / 3) (booleanAnd n) ≤ Nat.sqrt (2 * n) + 1 := by
  rw [approxDegree_booleanAnd_eq_booleanOr]
  exact approxDegree_threshold_one_right_le_sqrt

/-! ### Restriction monotonicity for `lowDegree`, `approxDegree`, `degree`, and `sensitivity` -/

/-- Embedding a bit string on `Fin k` into `Fin n` along an equivalence `e : Fin k ≃ S` with fixed
outside assignment `c : Sᶜ → Bool`. -/
def embedAlong {n k : ℕ} (S : Finset (Fin n)) (e : Fin k ≃ S)
    (c : (Sᶜ : Finset (Fin n)) → Bool) (y : BitString k) : BitString n :=
  patchString S (fun i : S => y (e.symm i)) c

theorem embedAlong_mem_lowDegree {n k : ℕ} (S : Finset (Fin n)) (e : Fin k ≃ S)
    (c : (Sᶜ : Finset (Fin n)) → Bool) (i : Fin n) :
    (fun y : BitString k => bitVal ℝ (embedAlong S e c y i)) ∈ lowDegree ℝ (Fin k) 1 := by
  by_cases hi : i ∈ S
  · have h : (fun y : BitString k => bitVal ℝ (embedAlong S e c y i)) =
        fun y => bitVal ℝ (y (e.symm ⟨i, hi⟩)) := by
      funext y
      simp [embedAlong, patchString, hi]
    rw [h]
    exact bitVal_mem_lowDegree (e.symm ⟨i, hi⟩)
  · have h : (fun y : BitString k => bitVal ℝ (embedAlong S e c y i)) =
        fun _ => bitVal ℝ (c ⟨i, Finset.mem_compl.mpr hi⟩) := by
      funext y
      simp [embedAlong, patchString, hi]
    rw [h]
    exact const_mem_lowDegree 1 _

theorem approxDegree_embedAlong_le {n k : ℕ} (ε : ℝ≥0) (f : BooleanFunction n)
    (S : Finset (Fin n)) (e : Fin k ≃ S) (c : (Sᶜ : Finset (Fin n)) → Bool) :
    approxDegree ε (fun y => f (embedAlong S e c y)) ≤ approxDegree ε f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact approxDegree_le_of_mem_lowDegree
    (comp_mem_lowDegree (embedAlong_mem_lowDegree S e c) hp)
    fun y => hpf (embedAlong S e c y)

theorem degree_embedAlong_le {n k : ℕ} (f : BooleanFunction n)
    (S : Finset (Fin n)) (e : Fin k ≃ S) (c : (Sᶜ : Finset (Fin n)) → Bool) :
    degree (fun y => f (embedAlong S e c y)) ≤ degree f := by
  have h := approxDegree_embedAlong_le 0 f S e c
  simpa only [approxDegree_zero] using h

theorem exists_embedAlong_eq_booleanAnd {n : ℕ} (f : BooleanFunction n) :
    ∃ (S : Finset (Fin n)) (e : Fin (subcubeStiflingNumber f) ≃ S)
      (c : (Sᶜ : Finset (Fin n)) → Bool),
      (fun y => f (embedAlong S e c y)) = booleanAnd (subcubeStiflingNumber f) ∨
        subcubeStiflingNumber f = 0 := by
  rcases Nat.eq_zero_or_pos (subcubeStiflingNumber f) with h0 | hpos
  · refine ⟨∅, Fintype.equivFinOfCardEq (by simp [h0]) |>.symm,
      fun _ => false, Or.inr h0⟩
  · have hle : subcubeStiflingNumber f ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using subcubeStiflingNumber_le_card f
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
    have hst := isSubcubeStifled_subcubeStiflingNumber_of_pos hpos
    obtain ⟨c, hc⟩ := hst S hScard.le (fun _ => true)
    let e : Fin (subcubeStiflingNumber f) ≃ S :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    refine ⟨S, e, c, Or.inl ?_⟩
    funext y
    have hy := congrFun hc (fun i : S => y (e.symm i))
    simp only [restrictOutside, pointIndicator] at hy
    change f (patchString S (fun i : S => y (e.symm i)) c) = booleanAnd _ y
    rw [hy, booleanAnd, threshold_self]
    refine decide_eq_decide.mpr ?_
    constructor
    · intro h j
      have := congrFun h (e j)
      simpa using this
    · intro h
      funext i
      exact h (e.symm i)

/-! ### Claim 2.7: Elementary lower bounds from embedding `AND_{μ(f)}` -/

/-- **Claim 2.7(1)**: `μ(f) ≤ 6 * adeg(f)^2`, i.e., `adeg(f) = Ω(√(μ(f)))`. -/
theorem subcubeStiflingNumber_le_six_mul_approxDegree_sq {n : ℕ} (f : BooleanFunction n) :
    subcubeStiflingNumber f ≤ 6 * approxDegree (1 / 3) f ^ 2 := by
  obtain ⟨S, e, c, h | h0⟩ := exists_embedAlong_eq_booleanAnd f
  · have h1 := card_le_six_mul_approxDegree_booleanAnd_sq (subcubeStiflingNumber f)
    have h2 := approxDegree_embedAlong_le (1 / 3) f S e c
    rw [h] at h2
    exact h1.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h2 2))
  · omega

/-- **Claim 2.7(2)**: `μ(f) ≤ deg(f)`. -/
theorem subcubeStiflingNumber_le_degree {n : ℕ} (f : BooleanFunction n) :
    subcubeStiflingNumber f ≤ degree f := by
  obtain ⟨S, e, c, h | h0⟩ := exists_embedAlong_eq_booleanAnd f
  · have h1 : degree (booleanAnd (subcubeStiflingNumber f)) = subcubeStiflingNumber f :=
      degree_threshold_self
    have h2 := degree_embedAlong_le f S e c
    rw [h, h1] at h2
    exact h2
  · omega

/-- **Claim 2.7(3)**: `μ(f) ≤ s(f)`. -/
theorem subcubeStiflingNumber_le_sensitivity {n : ℕ} (f : BooleanFunction n) :
    subcubeStiflingNumber f ≤ sensitivity f := by
  rcases Nat.eq_zero_or_pos (subcubeStiflingNumber f) with h0 | hpos
  · omega
  · have hle : subcubeStiflingNumber f ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa using subcubeStiflingNumber_le_card f
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
    have hst := isSubcubeStifled_subcubeStiflingNumber_of_pos hpos
    obtain ⟨c, hc⟩ := hst S hScard.le (fun _ => true)
    let x₀ : BitString n := patchString S (fun _ => true) c
    have hx₀ : f x₀ = true := by
      have h := congrFun hc (fun _ => true)
      simpa [x₀, restrictOutside, pointIndicator] using h
    rw [← hScard]
    refine card_le_sensitivity_of_forall_isSensitiveCoord (x := x₀) fun i hi => ?_
    change f (Function.update x₀ i (!x₀ i)) ≠ f x₀
    rw [hx₀]
    let y' : S → Bool := fun j => if j.1 = i then false else true
    have hupd : Function.update x₀ i (!x₀ i) = patchString S y' c := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp [x₀, y', patchString, hi]
      · by_cases hjS : j ∈ S
        · simp [x₀, y', patchString, hji, hjS]
        · simp [x₀, patchString, hji, hjS]
    rw [hupd]
    have hy' : y' ≠ fun _ => true := by
      intro h
      have := congrFun h ⟨i, hi⟩
      simp [y'] at this
    have hval := congrFun hc y'
    simp only [restrictOutside, pointIndicator, decide_eq_false hy'] at hval
    rw [hval]
    decide

/-! ### Claim 4.2 and basic symmetric/monotone functions -/

/-- **Claim 4.2(1)**: every symmetric Boolean function satisfies `μ(f) ≤ 1`. -/
theorem subcubeStiflingNumber_le_one_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : f.IsSymmetric) : subcubeStiflingNumber f ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ subcubeStiflingNumber f := by omega
  have hn2 : 2 ≤ n := h2.trans (subcubeStiflingNumber_le_card f)
  have hst := isSubcubeStifled_of_pos_le_subcubeStiflingNumber (by omega : 1 ≤ 2) h2
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let S : Finset (Fin n) := {i₀, i₁}
  have hScard : S.card ≤ 2 := by rw [Finset.card_pair hne01]
  let b : S → Bool := fun j => decide (j.1 = i₁)
  obtain ⟨c, hc⟩ := hst S hScard b
  let b' : S → Bool := fun j => decide (j.1 = i₀)
  have hbne : b' ≠ b := by
    intro h
    have := congrFun h ⟨i₀, Finset.mem_insert_self i₀ {i₁}⟩
    simp [b, b', hne01] at this
  have h1 : f (patchString S b c) = true := by
    have := congrFun hc b
    simpa [restrictOutside, pointIndicator] using this
  have h0 : f (patchString S b' c) = false := by
    have := congrFun hc b'
    simpa [restrictOutside, pointIndicator, hbne] using this
  obtain ⟨g, hg⟩ := hf.exists_eq_comp_weight
  have hwt : weight (patchString S b c) = weight (patchString S b' c) := by
    have hswap : patchString S b' c = patchString S b c ∘ Equiv.swap i₀ i₁ := by
      funext j
      by_cases hj0 : j = i₀
      · subst hj0
        simp [patchString, S, b, b', hne01, hne01.symm]
      · by_cases hj1 : j = i₁
        · subst hj1
          simp [patchString, S, b, b', hne01, hne01.symm]
        · have hjS : j ∉ S := by simp [S, hj0, hj1]
          simp [patchString, hjS, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    rw [hswap]
    simp only [weight]
    refine Finset.card_bij (fun j _ => Equiv.swap i₀ i₁ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.swap_apply_self] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact (Equiv.swap i₀ i₁).injective h
    · intro j hj
      refine ⟨Equiv.swap i₀ i₁ j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  rw [← hg (patchString S b c), hwt, hg (patchString S b' c)] at h1
  rw [h1] at h0
  exact Bool.noConfusion h0

/-- **Claim 4.2(2)**: every monotone Boolean function satisfies `μ(f) = 0`. -/
theorem subcubeStiflingNumber_eq_zero_of_monotone {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) : subcubeStiflingNumber f = 0 := by
  by_contra hne
  have h1 : 1 ≤ subcubeStiflingNumber f := Nat.pos_of_ne_zero hne
  have hn1 : 1 ≤ n := h1.trans (subcubeStiflingNumber_le_card f)
  have hst := isSubcubeStifled_of_pos_le_subcubeStiflingNumber le_rfl h1
  let i₀ : Fin n := ⟨0, hn1⟩
  obtain ⟨c, hc⟩ := hst {i₀} (by simp) (fun _ => false)
  have htrue : f (patchString {i₀} (fun _ => false) c) = true := by
    have := congrFun hc (fun _ => false)
    simpa [restrictOutside, pointIndicator] using this
  have hne_ft : (fun _ : ({i₀} : Finset (Fin n)) => true) ≠ (fun _ => false) := by
    intro h
    have := congrFun h ⟨i₀, Finset.mem_singleton_self i₀⟩
    simp at this
  have hfalse : f (patchString {i₀} (fun _ => true) c) = false := by
    have := congrFun hc (fun _ => true)
    simpa [restrictOutside, pointIndicator, hne_ft] using this
  have hle : patchString {i₀} (fun _ => false) c ≤ patchString {i₀} (fun _ => true) c := by
    intro j
    by_cases hj : j ∈ ({i₀} : Finset (Fin n))
    · simp [patchString, hj]
    · simp [patchString, hj]
  have hmono := hf hle
  rw [htrue, hfalse] at hmono
  exact (by decide : ¬ (true ≤ false)) hmono

theorem subcubeStiflingNumber_booleanAnd (n : ℕ) :
    subcubeStiflingNumber (booleanAnd n) = 0 :=
  subcubeStiflingNumber_eq_zero_of_monotone (monotone_threshold n)

theorem subcubeStiflingNumber_booleanOr (n : ℕ) :
    subcubeStiflingNumber (booleanOr n) = 0 :=
  subcubeStiflingNumber_eq_zero_of_monotone (monotone_threshold 1)

theorem subcubeStiflingNumber_booleanMaj (n : ℕ) :
    subcubeStiflingNumber (booleanMaj n) = 0 := by
  refine subcubeStiflingNumber_eq_zero_of_monotone fun x y hxy => ?_
  by_cases hx : booleanMaj n x = true
  · rw [hx]
    have hwx : n / 2 < weight x := strictMajority_eq_true_iff.mp hx
    have hwle : weight x ≤ weight y := by
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hxy i
      rw [hi] at this
      exact Bool.eq_true_of_true_le this
    exact (strictMajority_eq_true_iff.mpr (lt_of_lt_of_le hwx hwle)).symm.le
  · simp [Bool.eq_false_iff.mpr hx]

/-- `μ(XOR_n) = 1` for every `n ≥ 2` (and `0` for `n ≤ 1`). -/
theorem subcubeStiflingNumber_booleanXor {n : ℕ} (hn : 2 ≤ n) :
    subcubeStiflingNumber (booleanXor n) = 1 := by
  have hsym : (booleanXor n).IsSymmetric := by
    intro x y hwt
    have hpar (z : BitString n) : booleanXor n z = decide (Odd (weight z)) := by
      have heq : (booleanXor n z).toNat % 2 = weight z % 2 := by
        simp only [booleanXor, parity]
        have hsum : ∀ s : Finset (Fin n),
            (parityOn s z).toNat % 2 = (s.filter fun i => z i = true).card % 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [parityOn_empty]
          | insert a s ha ih =>
            rw [parityOn_insert ha, Finset.filter_insert]
            cases hza : z a <;> cases hp : parityOn s z <;> simp_all <;> omega
        exact hsum Finset.univ
      cases hb : booleanXor n z
      · simp only [hb, Bool.toNat_false, Nat.zero_mod] at heq
        simp only [false_eq_decide_iff, Nat.not_odd_iff_even]
        exact Nat.even_iff.mpr heq.symm
      · simp only [hb, Bool.toNat_true, Nat.one_mod] at heq
        simp only [true_eq_decide_iff]
        exact Nat.odd_iff.mpr heq.symm
    rw [hpar x, hpar y, hwt]
  refine le_antisymm (subcubeStiflingNumber_le_one_of_isSymmetric hsym) ?_
  refine le_subcubeStiflingNumber_of_isSubcubeStifled (by omega) ?_
  intro S hS b
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      ((Finset.card_le_card (Finset.Subset.refl S)).trans hS) with h0 | h1
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨fun j => decide (j.1 = i₀), ?_⟩
    funext y
    have hy : y = b := funext fun i => False.elim (Finset.notMem_empty i.1 i.2)
    subst hy
    have hp : patchString ∅ y (fun j => decide (j.1 = i₀)) = fun j => decide (j = i₀) := by
      funext j; simp [patchString]
    rw [restrictOutside, hp, pointIndicator_self]
    rw [booleanXor, parity, parityOn_eq_sum]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hne; simp [hne]; rfl
    · simp
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hcompl_ne : ({i}ᶜ : Finset (Fin n)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
      omega
    obtain ⟨j₀, hj₀⟩ := hcompl_ne
    let target : Bool := !(b ⟨i, Finset.mem_singleton_self i⟩)
    refine ⟨fun j => if j.1 = j₀ then target else false, ?_⟩
    funext y
    have hpar_split : ∀ x : BitString n,
        booleanXor n x = (x i ^^ parityOn ({i}ᶜ : Finset (Fin n)) x) := by
      intro x
      have hunion : ({i} : Finset (Fin n)) ∪ ({i}ᶜ : Finset (Fin n)) = Finset.univ :=
        Finset.union_compl {i}
      have hdisj : Disjoint ({i} : Finset (Fin n)) ({i}ᶜ : Finset (Fin n)) :=
        disjoint_compl_right
      simpa [booleanXor, parity, parityOn_singleton, hunion] using
        parityOn_union hdisj x
    rw [restrictOutside, hpar_split]
    have hrest : parityOn ({i}ᶜ : Finset (Fin n))
        (patchString {i} y fun j => if j.1 = j₀ then target else false) = target := by
      rw [parityOn_eq_sum]
      rw [Finset.sum_eq_single j₀]
      · have hj₀_not : j₀ ∉ ({i} : Finset (Fin n)) := Finset.mem_compl.mp hj₀
        simp [patchString, hj₀_not]
      · intro k hk hkj
        have hk_not : k ∉ ({i} : Finset (Fin n)) := Finset.mem_compl.mp hk
        simp [patchString, hk_not, hkj]; rfl
      · intro h; exact (h hj₀).elim
    rw [hrest, patchString_of_mem (Finset.mem_singleton_self i), pointIndicator]
    have hyb : decide (y = b) =
        decide (y ⟨i, Finset.mem_singleton_self i⟩ = b ⟨i, Finset.mem_singleton_self i⟩) := by
      rw [decide_eq_decide]
      constructor
      · intro h; exact congrFun h _
      · intro h; funext ⟨k, hk⟩; cases Finset.mem_singleton.mp hk; exact h
    rw [hyb]
    dsimp [target]
    have hbool : ∀ a c : Bool, (a ^^ !c) = decide (a = c) := by decide
    exact hbool (y ⟨i, Finset.mem_singleton_self i⟩) (b ⟨i, Finset.mem_singleton_self i⟩)

end Papers.arxiv_2607_04850
