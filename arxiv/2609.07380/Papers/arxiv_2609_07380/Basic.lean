module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bora Ulu, Mirjam Weilenmann, Nicolas
   Brunner, "Multi-copy and Catalytic Superactivation of Genuine Multipartite Nonlocality",
   arXiv:2609.07380 (v1), https://arxiv.org/abs/2609.07380v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multipartite Bell Behaviours, Non-Signalling, Biseparability, and Genuine Multipartite Nonlocality

Foundational framework for multipartite Bell scenarios (`Section 2.1`) in Bora Ulu, Mirjam
Weilenmann, and Nicolas Brunner, *Multi-copy and Catalytic
Superactivation of Genuine Multipartite Nonlocality* (`arXiv:2609.07380v1`):

1. **Conditional distributions (`Behaviour`) and local models (`IsLocal`)**: Multipartite
   conditional probability tables `P(a | x)`, local deterministic response behaviours
   `detBehaviour`, convex mixtures of deterministic behaviours (`IsLocal`), and equivalence with
   convex mixtures of factorized single-party conditional distributions.
2. **Non-signalling (`IsNonSignalling`)**: Marginal invariance under arbitrary party subsets
   `S ⊆ Fin K` and equivalence with the bipartition formulation over
   `{α ⊂ Fin K : 0 ∈ α ∧ α ≠ univ}` and complements.
3. **Biseparable (`IsBiseparableNS`) and `(K - 1)`-separable (`IsKMinusOneSeparableNS`)
   no-signalling sets, and GMNL (`IsGMNL`)**: Bipartition products `bipartitionProd`, the
   inclusion hierarchy `ℒ_K ⊆ 𝒩^{K-1}_K ⊆ 𝒩²_K ⊆ 𝒩𝒮_K`, and affine Bell witness
   certification `isGMNL_of_bipartition_bound`.

## Main declarations

- `Papers.arxiv_2609_07380.Behaviour`, `Papers.arxiv_2609_07380.IsBehaviour`,
  `Papers.arxiv_2609_07380.detBehaviour`, `Papers.arxiv_2609_07380.IsLocal`,
  `Papers.arxiv_2609_07380.isLocal_iff_exists_prod`.
- `Papers.arxiv_2609_07380.marginalSum`, `Papers.arxiv_2609_07380.IsNonSignalling`,
  `Papers.arxiv_2609_07380.isNonSignalling_iff_bipartitions`.
- `Papers.arxiv_2609_07380.bipartitionProd`, `Papers.arxiv_2609_07380.IsBiseparableNS`,
  `Papers.arxiv_2609_07380.IsKMinusOneSeparableNS`, `Papers.arxiv_2609_07380.IsGMNL`,
  `Papers.arxiv_2609_07380.isKMinusOneSeparableNS_of_isLocal`,
  `Papers.arxiv_2609_07380.isBiseparableNS_of_isKMinusOneSeparableNS`,
  `Papers.arxiv_2609_07380.isNonSignalling_of_isBiseparableNS`,
  `Papers.arxiv_2609_07380.isGMNL_of_bipartition_bound`.

## Source correspondence

- `paper__.tex`, Section 2.1 (`\label{sec:preliminaries}`,
  Eq. `\label{gmnl_set}`, lines 142–174).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07380

private lemma sum_finSigmaFinEquiv {m : ℕ} (r : Fin m → ℕ) (g : Fin (∑ l, r l) → ℝ) :
    ∑ idx, g idx = ∑ l, ∑ j, g (finSigmaFinEquiv ⟨l, j⟩) := by
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]

private lemma sum_finSigmaFin_mul_weights {m : ℕ} {r : Fin m → ℕ}
    (q : Fin m → ℝ) (w : ∀ l, Fin (r l) → ℝ)
    (hsum : ∑ l, q l = 1) (hwsum : ∀ l, ∑ j, w l j = 1) :
    (∑ idx : Fin (∑ l, r l),
      q (finSigmaFinEquiv.symm idx).1 * w (finSigmaFinEquiv.symm idx).1
        (finSigmaFinEquiv.symm idx).2) = 1 := by
  rw [sum_finSigmaFinEquiv]
  have hinner : ∀ l : Fin m,
      (∑ j : Fin (r l), q (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)).1 *
        w (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨l, j⟩)).2) = q l := by
    intro l
    have hterm : ∀ j : Fin (r l),
        q (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l)))).1 *
          w (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l)))).1
            (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l)))).2 =
          q l * w l j := fun j ↦ by rw [Equiv.symm_apply_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hwsum l, mul_one]
  rw [Finset.sum_congr rfl fun l _ ↦ hinner l]
  exact hsum

/-! ### 1. Conditional probability distributions (`Behaviour`) -/

section Behaviour

/-- A multipartite conditional probability table (behaviour/box) `P(a | x)` indexed by party
type `ι`, with party input types `X i` and party output types `A i`. -/
abbrev Behaviour {ι : Type*} (X A : ι → Type*) : Type _ :=
  (∀ i, A i) → (∀ i, X i) → ℝ

/-- Extensionality for `Behaviour`. -/
@[ext] theorem Behaviour.ext {ι : Type*} {X A : ι → Type*} {P Q : Behaviour X A}
    (h : ∀ a x, P a x = Q a x) : P = Q :=
  funext fun a ↦ funext fun x ↦ h a x

/-- Pointwise equality characterization for `Behaviour`. -/
theorem Behaviour.ext_iff' {ι : Type*} {X A : ι → Type*} {P Q : Behaviour X A} :
    P = Q ↔ ∀ a x, P a x = Q a x :=
  ⟨fun h a x ↦ congrFun (congrFun h a) x, Behaviour.ext⟩

/-- Validity predicate for a multipartite conditional distribution: nonnegativity and
normalization for every joint input `x`. -/
def IsBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (P : Behaviour X A) : Prop :=
  (∀ a x, 0 ≤ P a x) ∧ (∀ x, ∑ a, P a x = 1)

/-- Definitional unfolding of `IsBehaviour`. -/
theorem isBehaviour_def {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (P : Behaviour X A) :
    IsBehaviour P = ((∀ a x, 0 ≤ P a x) ∧ (∀ x, ∑ a, P a x = 1)) := by rfl

/-- Characterization of `IsBehaviour`. -/
theorem isBehaviour_iff {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (P : Behaviour X A) :
    IsBehaviour P ↔ (∀ a x, 0 ≤ P a x) ∧ (∀ x, ∑ a, P a x = 1) := Iff.rfl

/-- Pointwise nonnegativity of a valid behaviour. -/
theorem IsBehaviour.nonneg {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {P : Behaviour X A} (hP : IsBehaviour P)
    (a : ∀ i, A i) (x : ∀ i, X i) : 0 ≤ P a x :=
  hP.1 a x

/-- Normalization of a valid behaviour for each joint input `x`. -/
theorem IsBehaviour.sum_eq_one {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {P : Behaviour X A} (hP : IsBehaviour P) (x : ∀ i, X i) :
    ∑ a, P a x = 1 :=
  hP.2 x

/-- Any entry of a valid behaviour is at most `1`. -/
theorem IsBehaviour.le_one {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {P : Behaviour X A} (hP : IsBehaviour P)
    (a : ∀ i, A i) (x : ∀ i, X i) : P a x ≤ 1 := by
  calc P a x ≤ ∑ b : ∀ i, A i, P b x :=
        Finset.single_le_sum (fun b _ ↦ hP.nonneg b x) (Finset.mem_univ a)
    _ = 1 := hP.sum_eq_one x

/-- Convex combinations preserve `IsBehaviour`. -/
theorem isBehaviour_convexComb {ι : Type*} {m : ℕ} {X A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsBehaviour (P l)) :
    IsBehaviour (fun a x ↦ ∑ l, q l * P l a x) := by
  refine ⟨fun a x ↦ Finset.sum_nonneg fun l _ ↦ mul_nonneg (hq l) ((hP l).nonneg a x), fun x ↦ ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hP _).sum_eq_one x, mul_one]
  exact hsum

/-- Local deterministic behaviour `δ_{a, f(x)}` induced by local response functions
`f : ∀ i, X i → A i`. -/
def detBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (f : ∀ i, X i → A i) : Behaviour X A :=
  fun a x ↦ if a = fun i ↦ f i (x i) then 1 else 0

/-- Definitional unfolding of `detBehaviour`. -/
theorem detBehaviour_def {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (f : ∀ i, X i → A i) (a : ∀ i, A i) (x : ∀ i, X i) :
    detBehaviour f a x = if a = fun i ↦ f i (x i) then 1 else 0 := by rfl

/-- Product factorization `∏ i, δ_{a_i, f_i(x_i)}` of `detBehaviour`. -/
theorem detBehaviour_eq_prod {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (f : ∀ i, X i → A i) (a : ∀ i, A i) (x : ∀ i, X i) :
    detBehaviour f a x = ∏ i, if a i = f i (x i) then (1 : ℝ) else 0 := by
  rw [detBehaviour_def]
  by_cases h : a = fun i ↦ f i (x i)
  · subst h; simp
  · rw [ite_eq_right (fun h' ↦ absurd h' h)]
    have hex : ∃ i, a i ≠ f i (x i) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (fun h' ↦ absurd h' hi₀))

/-- Every local deterministic behaviour is a valid conditional probability distribution. -/
theorem detBehaviour_isBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (f : ∀ i, X i → A i) :
    IsBehaviour (detBehaviour f) := by
  refine ⟨fun a x ↦ by rw [detBehaviour_def]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  simp [detBehaviour_def]

end Behaviour

/-! ### 2. Local distributions `ℒ_K` -/

section Local

/-- A multipartite behaviour belongs to the local polytope `ℒ_K` (`IsLocal P`) if it is a finite
convex combination of local deterministic behaviours. -/
def IsLocal {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (P : Behaviour X A) : Prop :=
  ∃ (m : ℕ) (q : Fin m → ℝ) (f : Fin m → ∀ i, X i → A i),
    (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧ P = fun a x ↦ ∑ l, q l * detBehaviour (f l) a x

/-- Definitional unfolding of `IsLocal`. -/
theorem isLocal_iff {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (P : Behaviour X A) :
    IsLocal P ↔ ∃ (m : ℕ) (q : Fin m → ℝ) (f : Fin m → ∀ i, X i → A i),
      (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧ P = fun a x ↦ ∑ l, q l * detBehaviour (f l) a x :=
  Iff.rfl

/-- Every local deterministic behaviour belongs to `ℒ_K`. -/
theorem isLocal_detBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [∀ i, DecidableEq (A i)]
    (f : ∀ i, X i → A i) : IsLocal (detBehaviour f) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ f, fun _ ↦ zero_le_one, by simp, by ext a x; simp⟩

/-- Every local behaviour is a valid conditional probability distribution. -/
theorem isLocal_isBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {P : Behaviour X A} (hP : IsLocal P) :
    IsBehaviour P := by
  obtain ⟨m, q, f, hq, hsum, rfl⟩ := hP
  exact isBehaviour_convexComb q (fun l ↦ detBehaviour (f l)) hq hsum
    (fun l ↦ detBehaviour_isBehaviour (f l))

/-- Convex combinations of local behaviours remain local. -/
theorem isLocal_convexComb {ι : Type*} {m : ℕ} {X A : ι → Type*} [Fintype ι]
    [∀ i, DecidableEq (A i)] (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsLocal (P l)) :
    IsLocal (fun a x ↦ ∑ l, q l * P l a x) := by
  choose r w f hw hwsum hPeq using hP
  refine ⟨∑ l, r l,
    fun idx ↦ q (finSigmaFinEquiv.symm idx).1 * w (finSigmaFinEquiv.symm idx).1
      (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ f (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ mul_nonneg (hq _) (hw _ _),
    sum_finSigmaFin_mul_weights q w hsum hwsum, ?_⟩
  · ext a x
    rw [sum_finSigmaFinEquiv]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hPeq l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [Equiv.symm_apply_apply]
    ring

/-- Any product of single-party conditional distributions is local. -/
theorem isLocal_of_singlePartyProd {ι : Type*} {X A : ι → Type*} [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Finite (X i)]
    (p : ∀ i, A i → X i → ℝ) (hp_nonneg : ∀ i a x, 0 ≤ p i a x)
    (hp_sum : ∀ i x, ∑ a, p i a x = 1) :
    IsLocal (fun a x ↦ ∏ i, p i (a i) (x i)) := by
  classical
  let _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  let Resp := ∀ i, X i → A i
  let weight : Resp → ℝ := fun f ↦ ∏ i, ∏ x, p i (f i x) x
  have hweight_nonneg : ∀ f, 0 ≤ weight f := fun f ↦
    Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun x _ ↦ hp_nonneg i (f i x) x
  have hweight_sum : ∑ f : Resp, weight f = 1 := by
    have h1 : (∑ f : Resp, ∏ i, ∏ x, p i (f i x) x) =
        ∏ i, ∑ g : X i → A i, ∏ x, p i (g x) x :=
      (Fintype.prod_sum (fun i (g : X i → A i) ↦ ∏ x, p i (g x) x)).symm
    rw [h1]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [(Fintype.prod_sum (fun x (b : A i) ↦ p i b x)).symm]
    exact Finset.prod_eq_one fun x _ ↦ hp_sum i x
  have hrepr : ∀ a x, (∏ i, p i (a i) (x i)) = ∑ f : Resp, weight f * detBehaviour f a x := by
    intro a x
    have hprod_eq : ∀ f : Resp, weight f * detBehaviour f a x =
        ∏ i, ∏ y, if y = x i then (if a i = f i y then p i (f i y) y else 0)
          else p i (f i y) y := by
      intro f
      rw [detBehaviour_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsplit : (∏ y : X i, if y = x i then (if a i = f i y then p i (f i y) y else 0)
          else p i (f i y) y) =
          (if a i = f i (x i) then p i (f i (x i)) (x i) else 0) *
            ∏ y ∈ Finset.univ.erase (x i), p i (f i y) y := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (x i))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun y hy ↦ ?_
        rw [ite_eq_right (fun h' ↦ absurd h' (Finset.ne_of_mem_erase hy))]
      rw [hsplit, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (x i))]
      split_ifs <;> ring
    simp_rw [hprod_eq]
    rw [(Fintype.prod_sum (fun i (g : X i → A i) ↦ ∏ y, if y = x i then
      (if a i = g y then p i (g y) y else 0) else p i (g y) y)).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(Fintype.prod_sum (fun y (b : A i) ↦ if y = x i then
      (if a i = b then p i b y else 0) else p i b y)).symm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (x i))]
    have hhead : (∑ b : A i, if x i = x i then (if a i = b then p i b (x i) else 0)
        else p i b (x i)) = p i (a i) (x i) := by
      simp
    have htail : (∏ y ∈ Finset.univ.erase (x i), ∑ b : A i,
        if y = x i then (if a i = b then p i b y else 0) else p i b y) = 1 := by
      refine Finset.prod_eq_one fun y hy ↦ ?_
      simp [Finset.ne_of_mem_erase hy, hp_sum i y]
    rw [hhead, htail, mul_one]
  let e := Fintype.equivFin Resp
  refine ⟨Fintype.card Resp, fun l ↦ weight (e.symm l), fun l ↦ e.symm l,
    fun l ↦ hweight_nonneg (e.symm l), ?_, ?_⟩
  · rw [Equiv.sum_comp e.symm]
    exact hweight_sum
  · ext a x
    rw [hrepr]
    exact (Equiv.sum_comp e.symm (fun f ↦ weight f * detBehaviour f a x)).symm

/-- Characterization of `IsLocal` as convex mixtures of single-party product distributions
(Eq. `(1)` of the paper). -/
theorem isLocal_iff_exists_prod {ι : Type*} {X A : ι → Type*} [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Finite (X i)] (P : Behaviour X A) :
    IsLocal P ↔ ∃ (m : ℕ) (q : Fin m → ℝ) (p : Fin m → ∀ i, A i → X i → ℝ),
      (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
      (∀ l i a x, 0 ≤ p l i a x) ∧ (∀ l i x, ∑ a, p l i a x = 1) ∧
      P = fun a x ↦ ∑ l, q l * ∏ i, p l i (a i) (x i) := by
  have _ : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  constructor
  · rintro ⟨m, q, f, hq, hsum, rfl⟩
    refine ⟨m, q, fun l i a x ↦ if a = f l i x then 1 else 0, hq, hsum, ?_, ?_, ?_⟩
    · intro l i a x; dsimp only; split_ifs <;> norm_num
    · intro l i x; simp
    · ext a x; simp_rw [detBehaviour_eq_prod]
  · rintro ⟨m, q, p, hq, hsum, hp_nonneg, hp_sum, rfl⟩
    exact isLocal_convexComb q (fun l a x ↦ ∏ i, p l i (a i) (x i)) hq hsum
      (fun l ↦ isLocal_of_singlePartyProd (p l) (hp_nonneg l) (hp_sum l))

end Local

/-! ### 3. Non-signalling distributions `𝒩𝒮_K` -/

section NonSignalling

/-- Marginal probability of obtaining outputs matching `a₀` outside `S` on joint input `x`. -/
def marginalSum {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (S : Finset ι) (a₀ : ∀ i, A i) (P : Behaviour X A) (x : ∀ i, X i) : ℝ :=
  ∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then P a x else 0

/-- Definitional unfolding of `marginalSum`. -/
theorem marginalSum_def {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (S : Finset ι) (a₀ : ∀ i, A i) (P : Behaviour X A) (x : ∀ i, X i) :
    marginalSum S a₀ P x = ∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then P a x else 0 := by rfl

/-- A multipartite behaviour `P` is *non-signalling* (`IsNonSignalling P`, `P ∈ 𝒩𝒮_K`) if it is a
valid conditional distribution whose marginal over the complement of any party subset `S` is
independent of the inputs of the parties in `S`. -/
def IsNonSignalling {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (P : Behaviour X A) : Prop :=
  IsBehaviour P ∧
    ∀ (S : Finset ι) (a₀ : ∀ i, A i) (x x' : ∀ i, X i),
      (∀ i ∉ S, x i = x' i) → marginalSum S a₀ P x = marginalSum S a₀ P x'

/-- Characterization of `IsNonSignalling`. -/
theorem isNonSignalling_iff {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (P : Behaviour X A) :
    IsNonSignalling P ↔ IsBehaviour P ∧
      ∀ (S : Finset ι) (a₀ : ∀ i, A i) (x x' : ∀ i, X i),
        (∀ i ∉ S, x i = x' i) → marginalSum S a₀ P x = marginalSum S a₀ P x' := Iff.rfl

/-- Underlying `IsBehaviour` of a non-signalling distribution. -/
theorem IsNonSignalling.isBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {P : Behaviour X A} (hP : IsNonSignalling P) :
    IsBehaviour P := hP.1

/-- Marginal invariance property of a non-signalling distribution. -/
theorem IsNonSignalling.marginal_eq {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {P : Behaviour X A} (hP : IsNonSignalling P)
    (S : Finset ι) (a₀ : ∀ i, A i) {x x' : ∀ i, X i} (hx : ∀ i ∉ S, x i = x' i) :
    marginalSum S a₀ P x = marginalSum S a₀ P x' := hP.2 S a₀ x x' hx

/-- Equivalence of `IsNonSignalling` with the bipartition formulation over
`ℬ = {α ⊂ Fin K : 0 ∈ α ∧ α ≠ univ}` and their complements `Finset.univ \ α`. -/
theorem isNonSignalling_iff_bipartitions {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hK : 0 < K) (P : Behaviour X A) :
    IsNonSignalling P ↔ IsBehaviour P ∧
      ∀ (α : Finset (Fin K)) (_ : (⟨0, hK⟩ : Fin K) ∈ α), α ≠ Finset.univ →
        (∀ (a₀ : ∀ i, A i) (x x' : ∀ i, X i), (∀ i ∉ α, x i = x' i) →
          marginalSum α a₀ P x = marginalSum α a₀ P x') ∧
        (∀ (a₀ : ∀ i, A i) (x x' : ∀ i, X i), (∀ i ∈ α, x i = x' i) →
          marginalSum (Finset.univ \ α) a₀ P x = marginalSum (Finset.univ \ α) a₀ P x') := by
  refine ⟨fun ⟨hB, hNS⟩ ↦ ⟨hB, fun α _ _ ↦ ⟨fun a₀ x x' hx ↦ hNS α a₀ x x' hx,
    fun a₀ x x' hx ↦ hNS (Finset.univ \ α) a₀ x x' fun i hi ↦ hx i (by simpa using hi)⟩⟩, ?_⟩
  rintro ⟨hB, hBip⟩
  refine ⟨hB, fun S a₀ x x' hx ↦ ?_⟩
  by_cases hS_empty : S = ∅
  · subst hS_empty; rw [show x = x' from funext fun i ↦ hx i (Finset.notMem_empty i)]
  · by_cases hS_univ : S = Finset.univ
    · subst hS_univ; simp [marginalSum_def, hB.sum_eq_one]
    · by_cases h0 : (⟨0, hK⟩ : Fin K) ∈ S
      · exact (hBip S h0 hS_univ).1 a₀ x x' hx
      · have h0' : (⟨0, hK⟩ : Fin K) ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
        have huniv' : Finset.univ \ S ≠ Finset.univ := fun heq ↦ hS_empty <| by
          ext i; simp only [Finset.notMem_empty, iff_false]; intro hiS
          exact (Finset.mem_sdiff.mp (heq.symm ▸ Finset.mem_univ i)).2 hiS
        have hcomp : Finset.univ \ (Finset.univ \ S) = S := by ext i; simp
        simpa [hcomp] using (hBip (Finset.univ \ S) h0' huniv').2 a₀ x x'
          (fun i hi ↦ hx i (Finset.mem_sdiff.mp hi).2)

/-- Every local deterministic behaviour is non-signalling. -/
theorem isNonSignalling_detBehaviour {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (f : ∀ i, X i → A i) :
    IsNonSignalling (detBehaviour f) := by
  classical
  refine ⟨detBehaviour_isBehaviour f, fun S a₀ x x' hx ↦ ?_⟩
  have hval : ∀ y : ∀ i, X i,
      marginalSum S a₀ (detBehaviour f) y = if ∀ i ∉ S, f i (y i) = a₀ i then 1 else 0 := by
    intro y; rw [marginalSum_def]
    have hrew : (∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then detBehaviour f a y else 0) =
        ∑ a : ∀ i, A i, if a = fun i ↦ f i (y i) then
          (if ∀ i ∉ S, f i (y i) = a₀ i then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [detBehaviour_def]; by_cases ha : a = fun i ↦ f i (y i) <;> simp [ha]
    rw [hrew, Finset.sum_ite_eq']; simp
  rw [hval x, hval x']
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun i hi ↦ hx i hi ▸ h1 i hi) h2
  · exact absurd (fun i hi ↦ (hx i hi).symm ▸ h2 i hi) h1
  · rfl

/-- Convex combinations preserve `IsNonSignalling`. -/
theorem isNonSignalling_convexComb {ι : Type*} {m : ℕ} {X A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsNonSignalling (P l)) :
    IsNonSignalling (fun a x ↦ ∑ l, q l * P l a x) := by
  refine ⟨isBehaviour_convexComb q P hq hsum (fun l ↦ (hP l).1), fun S a₀ x x' hx ↦ ?_⟩
  have hswap : ∀ y : ∀ i, X i,
      marginalSum S a₀ (fun a x ↦ ∑ l, q l * P l a x) y =
        ∑ l, q l * marginalSum S a₀ (P l) y := by
    intro y; simp only [marginalSum_def]
    have hpull : ∀ l, q l * (∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then P l a y else 0) =
        ∑ a : ∀ i, A i, if ∀ i ∉ S, a i = a₀ i then q l * P l a y else 0 := fun l ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : ∀ i ∉ S, a i = a₀ i <;> simp [h]
    simp_rw [hpull]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases h : ∀ i ∉ S, a i = a₀ i <;> simp [h]
  rw [hswap x, hswap x']
  exact Finset.sum_congr rfl fun l _ ↦ by rw [(hP l).marginal_eq S a₀ hx]

/-- Every local behaviour is non-signalling (`ℒ_K ⊆ 𝒩𝒮_K`). -/
theorem isNonSignalling_of_isLocal {ι : Type*} {X A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {P : Behaviour X A} (hP : IsLocal P) :
    IsNonSignalling P := by
  obtain ⟨m, q, f, hq, hsum, rfl⟩ := hP
  exact isNonSignalling_convexComb q (fun l ↦ detBehaviour (f l)) hq hsum
    (fun l ↦ isNonSignalling_detBehaviour (f l))

end NonSignalling

/-! ### 4. Bipartition products, biseparability `𝒩²_K`, `(K - 1)`-separability `𝒩^{K-1}_K`, and
GMNL -/

section Biseparable

/-- Product of two subsystem behaviours across a subset `α : Finset (Fin K)` and its complement
`{i // i ∉ α}`. -/
def bipartitionProd {K : ℕ} {X A : Fin K → Type*} (α : Finset (Fin K))
    (P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1)) :
    Behaviour X A :=
  fun a x ↦ P₁ (fun i ↦ a i.1) (fun i ↦ x i.1) * P₂ (fun i ↦ a i.1) (fun i ↦ x i.1)

/-- Definitional unfolding of `bipartitionProd`. -/
theorem bipartitionProd_def {K : ℕ} {X A : Fin K → Type*} (α : Finset (Fin K))
    (P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1))
    (a : ∀ i, A i) (x : ∀ i, X i) :
    bipartitionProd α P₁ P₂ a x =
      P₁ (fun i ↦ a i.1) (fun i ↦ x i.1) * P₂ (fun i ↦ a i.1) (fun i ↦ x i.1) := by rfl

/-- Equivalence between `∀ i : Fin K, β i` and
`(∀ i : α, β i.1) × (∀ i : {i // i ∉ α}, β i.1)`. -/
def splitPiEquiv {K : ℕ} (α : Finset (Fin K)) (β : Fin K → Type*) :
    (∀ i, β i) ≃ (∀ i : α, β i.1) × (∀ i : {i // i ∉ α}, β i.1) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun p i := if hi : i ∈ α then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv f := by ext i; dsimp only; split_ifs <;> rfl
  right_inv p := by
    ext i
    · dsimp only; split_ifs with h
      · rfl
      · exact absurd i.2 h
    · dsimp only; split_ifs with h
      · exact absurd h i.2
      · rfl

@[simp] theorem splitPiEquiv_apply {K : ℕ} (α : Finset (Fin K)) (β : Fin K → Type*)
    (f : ∀ i, β i) :
    splitPiEquiv α β f = (fun (i : α) ↦ f i.1, fun (i : {i // i ∉ α}) ↦ f i.1) := by rfl

@[simp] theorem splitPiEquiv_symm_apply {K : ℕ} (α : Finset (Fin K)) (β : Fin K → Type*)
    (p : (∀ i : α, β i.1) × (∀ i : {i // i ∉ α}, β i.1)) (i : Fin K) :
    (splitPiEquiv α β).symm p i = if hi : i ∈ α then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩ := by rfl

/-- Swapping `α` and `Finset.univ \ α` in `bipartitionProd` produces the same `K`-partite
behaviour. -/
theorem bipartitionProd_compl {K : ℕ} {X A : Fin K → Type*} (α : Finset (Fin K))
    (P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1))
    (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1)) :
    bipartitionProd (Finset.univ \ α)
      (fun a' x' ↦ P₂ (fun i ↦ a' ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩)
        (fun i ↦ x' ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩))
      (fun a'' x'' ↦ P₁ (fun i ↦ a'' ⟨i.1, by simp [i.2]⟩) (fun i ↦ x'' ⟨i.1, by simp [i.2]⟩)) =
      bipartitionProd α P₁ P₂ := by
  ext a x; exact mul_comm _ _

/-- A product of two non-signalling subsystem behaviours across `α | αᶜ` is non-signalling. -/
theorem isNonSignalling_bipartitionProd {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (α : Finset (Fin K))
    {P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1)}
    {P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1)}
    (hP₁ : IsNonSignalling P₁) (hP₂ : IsNonSignalling P₂) :
    IsNonSignalling (bipartitionProd α P₁ P₂) := by
  let e := splitPiEquiv α A
  have hb : ∀ (b₁ : ∀ i : α, A i.1) (b₂ : ∀ i : {i // i ∉ α}, A i.1) (y : ∀ i, X i),
      bipartitionProd α P₁ P₂ (e.symm (b₁, b₂)) y =
        P₁ b₁ (fun i ↦ y i.1) * P₂ b₂ (fun i ↦ y i.1) := fun b₁ b₂ y ↦ by
    simp only [e, splitPiEquiv_symm_apply, bipartitionProd_def]
    congr 1 <;> (congr 1; ext i; split_ifs with h)
    · rfl
    · exact absurd i.2 h
    · exact absurd h i.2
    · rfl
  refine ⟨⟨fun a x ↦ mul_nonneg (hP₁.1.nonneg _ _) (hP₂.1.nonneg _ _), fun x ↦ ?_⟩, ?_⟩
  · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [hb, ← Finset.mul_sum, hP₂.1.sum_eq_one, mul_one, hP₁.1.sum_eq_one]
  · intro S a₀ x x' hx
    let S₁ : Finset α := Finset.univ.filter fun i : α ↦ i.1 ∈ S
    let S₂ : Finset {i // i ∉ α} := Finset.univ.filter fun i : {i // i ∉ α} ↦ i.1 ∈ S
    have hsum_split : ∀ y : ∀ i, X i,
        marginalSum S a₀ (bipartitionProd α P₁ P₂) y =
          marginalSum S₁ (fun i ↦ a₀ i.1) P₁ (fun i ↦ y i.1) *
            marginalSum S₂ (fun i ↦ a₀ i.1) P₂ (fun i ↦ y i.1) := by
      intro y; simp only [marginalSum_def]; rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hcond : ∀ (b₁ : ∀ i : α, A i.1) (b₂ : ∀ i : {i // i ∉ α}, A i.1),
          (∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i) ↔
            (∀ i ∉ S₁, b₁ i = a₀ i.1) ∧ (∀ i ∉ S₂, b₂ i = a₀ i.1) := fun b₁ b₂ ↦ by
        simp only [e, splitPiEquiv_symm_apply, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h₁, h₂⟩ i hi ↦ ?_⟩
        · have := h i.1 hi; split_ifs at this with h'; exacts [this, absurd i.2 h']
        · have := h i.1 hi; split_ifs at this with h'; exacts [absurd h' i.2, this]
        · split_ifs with h'; exacts [h₁ ⟨i, h'⟩ hi, h₂ ⟨i, h'⟩ hi]
      have hterm : ∀ (b₁ : ∀ i : α, A i.1) (b₂ : ∀ i : {i // i ∉ α}, A i.1),
          (if ∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i then
            bipartitionProd α P₁ P₂ (e.symm (b₁, b₂)) y else 0) =
          (if ∀ i ∉ S₁, b₁ i = a₀ i.1 then P₁ b₁ (fun i ↦ y i.1) else 0) *
            (if ∀ i ∉ S₂, b₂ i = a₀ i.1 then P₂ b₂ (fun i ↦ y i.1) else 0) := fun b₁ b₂ ↦ by
        by_cases h1 : ∀ i ∉ S₁, b₁ i = a₀ i.1 <;> by_cases h2 : ∀ i ∉ S₂, b₂ i = a₀ i.1
        · have hall : ∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i := (hcond b₁ b₂).mpr ⟨h1, h2⟩
          split_ifs; exact hb b₁ b₂ y
        · have hall : ¬ ∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i := fun h ↦ h2 ((hcond b₁ b₂).mp h).2
          split_ifs; simp_all
        · have hall : ¬ ∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i := fun h ↦ h1 ((hcond b₁ b₂).mp h).1
          split_ifs; simp_all
        · have hall : ¬ ∀ i ∉ S, e.symm (b₁, b₂) i = a₀ i := fun h ↦ h1 ((hcond b₁ b₂).mp h).1
          split_ifs; simp_all
      trans (∑ b₁ : ∀ i : α, A i.1, ∑ b₂ : ∀ i : {i // i ∉ α}, A i.1,
            (if ∀ i ∉ S₁, b₁ i = a₀ i.1 then P₁ b₁ (fun i ↦ y i.1) else 0) *
              (if ∀ i ∉ S₂, b₂ i = a₀ i.1 then P₂ b₂ (fun i ↦ y i.1) else 0))
      · exact Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by convert hterm b₁ b₂
      simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul _ _ _).symm
    rw [hsum_split x, hsum_split x']
    congr 1
    · exact hP₁.marginal_eq S₁ _ fun i hi ↦ hx i.1 (by simpa [S₁] using hi)
    · exact hP₂.marginal_eq S₂ _ fun i hi ↦ hx i.1 (by simpa [S₂] using hi)

/-- A `K`-partite behaviour belongs to the biseparable no-signalling polytope `𝒩²_K`
(`IsBiseparableNS P`, Eq. `\label{gmnl_set}`) if it is a finite convex combination of products of
non-signalling behaviours across nontrivial bipartitions `α | αᶜ`. -/
def IsBiseparableNS {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (P : Behaviour X A) : Prop :=
  ∃ (m : ℕ) (q : Fin m → ℝ) (α : Fin m → Finset (Fin K))
    (P₁ : ∀ l, Behaviour (fun i : α l ↦ X i.1) (fun i : α l ↦ A i.1))
    (P₂ : ∀ l, Behaviour (fun i : {i // i ∉ α l} ↦ X i.1) (fun i : {i // i ∉ α l} ↦ A i.1)),
    (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
    (∀ l, (α l).Nonempty ∧ α l ≠ Finset.univ) ∧
    (∀ l, IsNonSignalling (P₁ l) ∧ IsNonSignalling (P₂ l)) ∧
    P = fun a x ↦ ∑ l, q l * bipartitionProd (α l) (P₁ l) (P₂ l) a x

/-- Definitional unfolding of `IsBiseparableNS`. -/
theorem isBiseparableNS_iff {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (P : Behaviour X A) :
    IsBiseparableNS P ↔
      ∃ (m : ℕ) (q : Fin m → ℝ) (α : Fin m → Finset (Fin K))
        (P₁ : ∀ l, Behaviour (fun i : α l ↦ X i.1) (fun i : α l ↦ A i.1))
        (P₂ : ∀ l, Behaviour (fun i : {i // i ∉ α l} ↦ X i.1) (fun i : {i // i ∉ α l} ↦ A i.1)),
        (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
        (∀ l, (α l).Nonempty ∧ α l ≠ Finset.univ) ∧
        (∀ l, IsNonSignalling (P₁ l) ∧ IsNonSignalling (P₂ l)) ∧
        P = fun a x ↦ ∑ l, q l * bipartitionProd (α l) (P₁ l) (P₂ l) a x :=
  Iff.rfl

/-- Convex combinations preserve `IsBiseparableNS`. -/
theorem isBiseparableNS_convexComb {K m : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsBiseparableNS (P l)) :
    IsBiseparableNS (fun a x ↦ ∑ l, q l * P l a x) := by
  choose r w α P₁ P₂ hw hwsum hα hNS hPeq using hP
  refine ⟨∑ l, r l,
    fun idx ↦ q (finSigmaFinEquiv.symm idx).1 * w (finSigmaFinEquiv.symm idx).1
      (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ α (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ P₁ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ P₂ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ mul_nonneg (hq _) (hw _ _),
    sum_finSigmaFin_mul_weights q w hsum hwsum, fun idx ↦ hα _ _, fun idx ↦ hNS _ _, ?_⟩
  ext a x
  rw [sum_finSigmaFinEquiv]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hPeq l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  generalize hidx : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l))) = p
  have hp : p = ⟨l, j⟩ := hidx.symm.trans (Equiv.symm_apply_apply _ _)
  subst hp
  ring

/-- Every biseparable no-signalling behaviour is non-signalling (`𝒩²_K ⊆ 𝒩𝒮_K`). -/
theorem isNonSignalling_of_isBiseparableNS {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {P : Behaviour X A} (hP : IsBiseparableNS P) : IsNonSignalling P := by
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, _, hNS, rfl⟩ := hP
  exact isNonSignalling_convexComb q (fun l ↦ bipartitionProd (α l) (P₁ l) (P₂ l)) hq hsum
    (fun l ↦ isNonSignalling_bipartitionProd (α l) (hNS l).1 (hNS l).2)

/-- A `K`-partite behaviour belongs to the `(K - 1)`-separable no-signalling set `𝒩^{K-1}_K`
(`IsKMinusOneSeparableNS P`, `3 ≤ K`) if it is a convex combination of distributions where at
most one pair `α` (`|α| = 2`) shares a bipartite non-signalling box and the remaining `K - 2`
parties use local deterministic response functions. -/
def IsKMinusOneSeparableNS {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (P : Behaviour X A) : Prop :=
  ∃ (m : ℕ) (q : Fin m → ℝ) (α : Fin m → Finset (Fin K))
    (P₁ : ∀ l, Behaviour (fun i : α l ↦ X i.1) (fun i : α l ↦ A i.1))
    (f : ∀ l, ∀ i : {i // i ∉ α l}, X i.1 → A i.1),
    (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
    (∀ l, (α l).card = 2) ∧
    (∀ l, IsNonSignalling (P₁ l)) ∧
    P = fun a x ↦ ∑ l, q l * bipartitionProd (α l) (P₁ l) (detBehaviour (f l)) a x

/-- Definitional unfolding of `IsKMinusOneSeparableNS`. -/
theorem isKMinusOneSeparableNS_iff {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (P : Behaviour X A) :
    IsKMinusOneSeparableNS P ↔
      ∃ (m : ℕ) (q : Fin m → ℝ) (α : Fin m → Finset (Fin K))
        (P₁ : ∀ l, Behaviour (fun i : α l ↦ X i.1) (fun i : α l ↦ A i.1))
        (f : ∀ l, ∀ i : {i // i ∉ α l}, X i.1 → A i.1),
        (∀ l, 0 ≤ q l) ∧ (∑ l, q l = 1) ∧
        (∀ l, (α l).card = 2) ∧
        (∀ l, IsNonSignalling (P₁ l)) ∧
        P = fun a x ↦ ∑ l, q l * bipartitionProd (α l) (P₁ l) (detBehaviour (f l)) a x :=
  Iff.rfl

/-- Convex combinations preserve `IsKMinusOneSeparableNS`. -/
theorem isKMinusOneSeparableNS_convexComb {K m : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (q : Fin m → ℝ) (P : Fin m → Behaviour X A)
    (hq : ∀ l, 0 ≤ q l) (hsum : ∑ l, q l = 1) (hP : ∀ l, IsKMinusOneSeparableNS (P l)) :
    IsKMinusOneSeparableNS (fun a x ↦ ∑ l, q l * P l a x) := by
  choose r w α P₁ f hw hwsum hcard hNS hPeq using hP
  refine ⟨∑ l, r l,
    fun idx ↦ q (finSigmaFinEquiv.symm idx).1 * w (finSigmaFinEquiv.symm idx).1
      (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ α (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ P₁ (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ f (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2,
    fun idx ↦ mul_nonneg (hq _) (hw _ _),
    sum_finSigmaFin_mul_weights q w hsum hwsum, fun idx ↦ hcard _ _, fun idx ↦ hNS _ _, ?_⟩
  ext a x
  rw [sum_finSigmaFinEquiv]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hPeq l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  let term : ∀ (l : Fin m) (j : Fin (r l)), ℝ := fun l j ↦
    q l * w l j * bipartitionProd (α l j) (P₁ l j) (detBehaviour (f l j)) a x
  change q l * (w l j * bipartitionProd (α l j) (P₁ l j) (detBehaviour (f l j)) a x) =
    term (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l)))).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l)))).2
  generalize hidx : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨l, j⟩ : Σ l : Fin m, Fin (r l))) = p
  have hp : p = ⟨l, j⟩ := hidx.symm.trans (Equiv.symm_apply_apply _ _)
  subst hp
  dsimp only [term]
  ring

private lemma prod_split_finset {K : ℕ} (α : Finset (Fin K)) (g : Fin K → ℝ) :
    (∏ i, g i) = (∏ i : α, g i.1) * (∏ i : {i // i ∉ α}, g i.1) := by
  have h1 : (∏ i : α, g i.1) = ∏ i ∈ α, g i := Finset.prod_coe_sort α g
  have h2 : (∏ i : {i // i ∉ α}, g i.1) = ∏ i ∈ αᶜ, g i := by
    have hcompl : αᶜ = Finset.univ.filter (fun i ↦ i ∉ α) := by ext i; simp
    rw [hcompl, ← Finset.prod_coe_sort (Finset.univ.filter (fun i ↦ i ∉ α)) g]
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun i ↦ by simp)) _ _ (fun _ ↦ rfl)
  rw [h1, h2, Finset.prod_mul_prod_compl]

/-- Every local behaviour is `(K - 1)`-separable for `2 ≤ K` (`ℒ_K ⊆ 𝒩^{K-1}_K`). -/
theorem isKMinusOneSeparableNS_of_isLocal {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hK : 2 ≤ K) {P : Behaviour X A} (hP : IsLocal P) :
    IsKMinusOneSeparableNS P := by
  obtain ⟨m, q, resp, hq, hsum, rfl⟩ := hP
  let α₀ : Finset (Fin K) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hα₀ : α₀.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
  refine ⟨m, q, fun _ ↦ α₀, fun l ↦ detBehaviour (fun i : α₀ ↦ resp l i.1),
    fun l (i : {i // i ∉ α₀}) ↦ resp l i.1, hq, hsum, fun _ ↦ hα₀,
    fun l ↦ isNonSignalling_detBehaviour _, ?_⟩
  ext a x
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  simp only [bipartitionProd_def, detBehaviour_eq_prod]
  exact prod_split_finset α₀ (fun i ↦ if a i = resp l i (x i) then 1 else 0)

/-- For `3 ≤ K`, every `(K - 1)`-separable behaviour is biseparable (`𝒩^{K-1}_K ⊆ 𝒩²_K`). -/
theorem isBiseparableNS_of_isKMinusOneSeparableNS {K : ℕ} {X A : Fin K → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (hK : 3 ≤ K)
    {P : Behaviour X A} (hP : IsKMinusOneSeparableNS P) :
    IsBiseparableNS P := by
  obtain ⟨m, q, α, P₁, f, hq, hsum, hcard, hNS, rfl⟩ := hP
  refine ⟨m, q, α, P₁, fun l ↦ detBehaviour (f l), hq, hsum, fun l ↦ ?_, fun l ↦ ?_, rfl⟩
  · have hc := hcard l
    refine ⟨Finset.card_pos.mp (by omega), fun huniv ↦ ?_⟩
    have h1 := congrArg Finset.card huniv
    rw [hc, Finset.card_fin] at h1
    omega
  · exact ⟨hNS l, isNonSignalling_detBehaviour (f l)⟩

/-- Every local behaviour is biseparable for `2 ≤ K` (`ℒ_K ⊆ 𝒩²_K`). -/
theorem isBiseparableNS_of_isLocal {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hK : 2 ≤ K) {P : Behaviour X A} (hP : IsLocal P) :
    IsBiseparableNS P := by
  obtain ⟨m, q, resp, hq, hsum, rfl⟩ := hP
  let α₀ : Finset (Fin K) := {⟨0, by omega⟩}
  refine ⟨m, q, fun _ ↦ α₀, fun l ↦ detBehaviour (fun i : α₀ ↦ resp l i.1),
    fun l ↦ detBehaviour (fun i : {i // i ∉ α₀} ↦ resp l i.1), hq, hsum,
    fun _ ↦ ?_, fun l ↦ ?_, ?_⟩
  · refine ⟨Finset.singleton_nonempty _, fun huniv ↦ ?_⟩
    have h1 := congrArg Finset.card huniv
    simp only [α₀, Finset.card_singleton, Finset.card_fin] at h1
    omega
  · exact ⟨isNonSignalling_detBehaviour _, isNonSignalling_detBehaviour _⟩
  · ext a x
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    simp only [bipartitionProd_def, detBehaviour_eq_prod]
    exact prod_split_finset α₀ (fun i ↦ if a i = resp l i (x i) then 1 else 0)

/-- A `K`-partite non-signalling distribution exhibits *genuine multipartite nonlocality*
(`IsGMNL P`) if it admits no biseparable no-signalling decomposition (`P ∈ 𝒩𝒮_K \ 𝒩²_K`). -/
def IsGMNL {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (P : Behaviour X A) : Prop :=
  IsNonSignalling P ∧ ¬ IsBiseparableNS P

/-- Definitional unfolding of `IsGMNL`. -/
@[simp] theorem isGMNL_iff {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (P : Behaviour X A) :
    IsGMNL P ↔ IsNonSignalling P ∧ ¬ IsBiseparableNS P :=
  Iff.rfl

/-- Affine Bell witness certification: if `I` is affine on finite convex combinations, satisfies
`I(P₁ · P₂) ≤ 0` on every non-signalling bipartition product, and `I(P) > 0` for a
non-signalling behaviour `P`, then `P` is genuinely multipartite nonlocal (`IsGMNL P`). -/
theorem isGMNL_of_bipartition_bound {K : ℕ} {X A : Fin K → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (I : Behaviour X A → ℝ)
    (hI_aff : ∀ (m : ℕ) (q : Fin m → ℝ) (Q : Fin m → Behaviour X A),
      (∀ l, 0 ≤ q l) → ∑ l, q l = 1 → I (fun a x ↦ ∑ l, q l * Q l a x) = ∑ l, q l * I (Q l))
    (hI_bip : ∀ (α : Finset (Fin K)), α.Nonempty → α ≠ Finset.univ →
      ∀ (P₁ : Behaviour (fun i : α ↦ X i.1) (fun i : α ↦ A i.1))
        (P₂ : Behaviour (fun i : {i // i ∉ α} ↦ X i.1) (fun i : {i // i ∉ α} ↦ A i.1)),
        IsNonSignalling P₁ → IsNonSignalling P₂ → I (bipartitionProd α P₁ P₂) ≤ 0)
    {P : Behaviour X A} (hP_ns : IsNonSignalling P) (hP_pos : 0 < I P) :
    IsGMNL P := by
  refine ⟨hP_ns, fun hBisep ↦ ?_⟩
  obtain ⟨m, q, α, P₁, P₂, hq, hsum, hα, hNS, rfl⟩ := hBisep
  rw [hI_aff m q _ hq hsum] at hP_pos
  have hle : ∑ l, q l * I (bipartitionProd (α l) (P₁ l) (P₂ l)) ≤ 0 :=
    Finset.sum_nonpos fun l _ ↦ mul_nonpos_of_nonneg_of_nonpos (hq l)
      (hI_bip (α l) (hα l).1 (hα l).2 (P₁ l) (P₂ l) (hNS l).1 (hNS l).2)
  linarith

end Biseparable

end Papers.arxiv_2609_07380
