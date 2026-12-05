module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric polynomials on set-theoretic quiver representations", arXiv:2606.16956,
   https://arxiv.org/abs/2606.16956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16956.Graphs
public import Papers.arxiv_2606_16956.QuiverReps
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin

/-!
# Cardinality Vectors, Multinomials, and Attaching Cardinality Matrix

Formalizes Section 2.6 of Radford Green, Cornell Holmes, and Mee Seong Im,
"Multisymmetric polynomials on set-theoretic quiver representations" (`arXiv:2606.16956`),
together with the 3-cycle quiver examples from Sections 2.4–2.6.

## Main declarations

- `cardVec`, `vecFact`, `vecChoose`, `vecMultinomial`, `vecL1Norm`,
  `factorizing_quiver_coefficient`, `vecPow`: cardinality vector arithmetic and multinomial
  identities.
- `CardPoint`, `cardVecPoint`: the poset interval $[\mathbf 0, \mathbf{\overline V}]$.
- `e1`, `e1Vec`, `attachingCardMatrix`: elementary symmetric vector $\mathbf e_1(U)$ and
  attaching cardinality matrix $N$.
- `ThreeCycle`: 3-cycle quiver examples and `fig00020Rep_isEventuallyConstant` witness.

## Source correspondence

- `main.tex`: Section 2.6
  and Examples `\label{ex:quiver_rep_3cycle}`;
  Figure `\label{fig_00020}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16956

open Finset
open scoped Matrix Nat Papers.arxiv_2606_16956

/-! ### Cardinality Vectors, Multinomials, `e₁`, and Attaching Cardinality Matrix `N` -/

section MultinomialAndCardMatrix

section CardVectorOps

variable {Q₀ : Type*} [DecidableEq Q₀] {V : Q₀ → Type*}
variable [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Cardinality vector $\mathbf U = (|U_a|)_{a \in Q_0} \in \mathbb N^{Q_0}$. -/
def cardVec (U : Finset (RepVertex V)) : Q₀ → ℕ := fun a ↦ #(fiber U a)
theorem cardVec_def (U : Finset (RepVertex V)) : cardVec U = fun a ↦ #(fiber U a) := rfl
@[simp] theorem cardVec_apply (U : Finset (RepVertex V)) (a : Q₀) :
    cardVec U a = #(fiber U a) := rfl

theorem cardVec_univ [Fintype Q₀] (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] :
    cardVec (Finset.univ : Finset (RepVertex V)) = fun a ↦ Fintype.card (V a) := by ext a; simp
@[simp] theorem cardVec_empty (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)] :
    cardVec (∅ : Finset (RepVertex V)) = 0 := by ext a; simp
theorem cardVec_mono {S U : Finset (RepVertex V)} (hSU : S ⊆ U) : cardVec S ≤ cardVec U :=
  fun a ↦ Finset.card_le_card (subset_iff_fiber_subset.1 hSU a)
theorem cardVec_strictMono {S U : Finset (RepVertex V)} (hSU : S ⊂ U) :
    cardVec S < cardVec U := by
  obtain ⟨hsub, a, ha⟩ := ssubset_iff_fiber.1 hSU
  exact Pi.lt_def.2 ⟨fun b ↦ Finset.card_le_card (hsub b), a, Finset.card_lt_card ha⟩
theorem cardVec_sdiff {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    cardVec (U \ S) = cardVec U - cardVec S := by
  ext a; simp [Finset.card_sdiff_of_subset (subset_iff_fiber_subset.1 hSU a)]
theorem cardVec_union_of_disjoint {S T : Finset (RepVertex V)} (hST : Disjoint S T) :
    cardVec (S ∪ T) = cardVec S + cardVec T := by
  ext a
  have hdisj : Disjoint (fiber S a) (fiber T a) := Finset.disjoint_left.2
    fun _ hvS hvT ↦ Finset.disjoint_left.1 hST (mem_fiber.1 hvS) (mem_fiber.1 hvT)
  simp [Finset.card_union_of_disjoint hdisj]
theorem cardVec_eq_const_one_iff [Fintype Q₀] {C : Finset (RepVertex V)} :
    cardVec C = (fun _ : Q₀ ↦ 1) ↔ C ∈ transversals V :=
  ⟨fun h ↦ mem_transversals.2 fun a ↦ congrFun h a, fun h ↦ funext fun a ↦ mem_transversals.1 h a⟩

end CardVectorOps

section VectorAlgebra

variable {Q₀ : Type*} [Fintype Q₀]

/-- Vector factorial $\mathbf c! = \prod_{a \in Q_0} c_a!$. -/
def vecFact (c : Q₀ → ℕ) : ℕ := ∏ a : Q₀, (c a)!
theorem vecFact_def (c : Q₀ → ℕ) : vecFact c = ∏ a : Q₀, (c a)! := rfl
theorem vecFact_pos (c : Q₀ → ℕ) : 0 < vecFact c :=
  Finset.prod_pos fun a _ ↦ Nat.factorial_pos (c a)
@[simp] theorem vecFact_zero : vecFact (0 : Q₀ → ℕ) = 1 := by simp [vecFact]
@[simp] theorem vecFact_one : vecFact (fun _ : Q₀ ↦ 1) = 1 := by simp [vecFact]

/-- Vector binomial coefficient $\binom{\mathbf d}{\mathbf c} = \prod_a \binom{d_a}{c_a}$. -/
def vecChoose (d c : Q₀ → ℕ) : ℕ := ∏ a : Q₀, Nat.choose (d a) (c a)
theorem vecChoose_def (d c : Q₀ → ℕ) : vecChoose d c = ∏ a : Q₀, Nat.choose (d a) (c a) := rfl

theorem vecChoose_mul_vecFact {d c : Q₀ → ℕ} (h : c ≤ d) :
    vecChoose d c * vecFact c * vecFact (d - c) = vecFact d := by
  simp only [vecChoose, vecFact, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (h a)

theorem vecChoose_eq_div {d c : Q₀ → ℕ} (h : c ≤ d) :
    vecChoose d c = vecFact d / (vecFact c * vecFact (d - c)) := by
  have hpos : 0 < vecFact c * vecFact (d - c) := Nat.mul_pos (vecFact_pos _) (vecFact_pos _)
  rw [← vecChoose_mul_vecFact h, mul_assoc, Nat.mul_div_cancel _ hpos]

/-- Vector multinomial coefficient $\binom{\sum_i \mathbf c_i}{(\mathbf c_i)_{i \in s}}$. -/
def vecMultinomial {ι : Type*} (s : Finset ι) (f : ι → Q₀ → ℕ) : ℕ :=
  ∏ a : Q₀, Nat.multinomial s (fun i ↦ f i a)
theorem vecMultinomial_def {ι : Type*} (s : Finset ι) (f : ι → Q₀ → ℕ) :
    vecMultinomial s f = ∏ a : Q₀, Nat.multinomial s (fun i ↦ f i a) := rfl
theorem vecMultinomial_pos {ι : Type*} (s : Finset ι) (f : ι → Q₀ → ℕ) :
    0 < vecMultinomial s f := Finset.prod_pos fun _ _ ↦ Nat.multinomial_pos _ _

theorem vecMultinomial_spec {ι : Type*} (s : Finset ι) (f : ι → Q₀ → ℕ) :
    (∏ i ∈ s, vecFact (f i)) * vecMultinomial s f = vecFact (∑ i ∈ s, f i) := by
  simp only [vecFact, vecMultinomial]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simpa [Finset.sum_apply, Finset.prod_comm] using Nat.multinomial_spec s (fun i ↦ f i a)

theorem vecMultinomial_eq_div {ι : Type*} (s : Finset ι) {d : Q₀ → ℕ} (f : ι → Q₀ → ℕ)
    (hd : ∑ i ∈ s, f i = d) : vecMultinomial s f = vecFact d / ∏ i ∈ s, vecFact (f i) := by
  have hpos : 0 < ∏ i ∈ s, vecFact (f i) := Finset.prod_pos fun _ _ ↦ vecFact_pos _
  rw [← hd, ← vecMultinomial_spec s f, mul_comm, Nat.mul_div_cancel _ hpos]

/-- Vector $L_1$-norm $|\mathbf c| = \sum_{a \in Q_0} c_a$. -/
def vecL1Norm (c : Q₀ → ℕ) : ℕ := ∑ a : Q₀, c a
theorem vecL1Norm_def (c : Q₀ → ℕ) : vecL1Norm c = ∑ a : Q₀, c a := rfl
theorem vecL1Norm_cardVec [DecidableEq Q₀] {V : Q₀ → Type*} [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (U : Finset (RepVertex V)) : vecL1Norm (cardVec U) = #U :=
  (card_eq_sum_card_fiber U).symm
theorem vecL1Norm_add (c d : Q₀ → ℕ) : vecL1Norm (c + d) = vecL1Norm c + vecL1Norm d :=
  Finset.sum_add_distrib
theorem vecL1Norm_sub {c d : Q₀ → ℕ} (h : c ≤ d) :
    vecL1Norm (d - c) = vecL1Norm d - vecL1Norm c := by
  have hsum : vecL1Norm (d - c) + vecL1Norm c = vecL1Norm d := by
    simp only [vecL1Norm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (h a)
  omega
theorem one_le_vecL1Norm_sub {c d : Q₀ → ℕ} (h : c < d) : 1 ≤ vecL1Norm (d - c) := by
  obtain ⟨_, a, ha⟩ := Pi.lt_def.1 h
  have hle : d a - c a ≤ ∑ x : Q₀, (d x - c x) :=
    Finset.single_le_sum (f := fun x ↦ d x - c x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  change 1 ≤ ∑ x : Q₀, (d x - c x); omega

private lemma nat_chain_sum_diff : ∀ (L : ℕ) (h : Fin (L + 1) → ℕ),
    (∀ i : Fin L, h i.castSucc ≤ h i.succ) →
    (∑ i : Fin L, (h i.succ - h i.castSucc)) = h (Fin.last L) - h 0
  | 0, _, _ => by simp
  | L + 1, h, hh => by
    rw [Fin.sum_univ_castSucc]
    have ih := nat_chain_sum_diff L (fun i ↦ h i.castSucc) (fun i ↦ hh i.castSucc)
    have hcast : ∀ i : Fin L, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
    have hz : (0 : Fin (L + 1)).castSucc = 0 := Fin.castSucc_zero'
    have hlast : (Fin.last L).succ = Fin.last (L + 1) := rfl
    have h0 := (Fin.monotone_iff_le_succ.2 hh) (Fin.zero_le (Fin.last L).castSucc)
    have h1 := hh (Fin.last L); rw [hlast] at h1
    simp_rw [← hcast, hz] at ih; rw [ih, hlast]; omega

private lemma nat_chain_prod_choose_eq_multinomial (L : ℕ) (g : Fin (L + 1) → ℕ)
    (hg : ∀ i : Fin L, g i.castSucc ≤ g i.succ) :
    (∏ i : Fin L, Nat.choose (g (Fin.last L) - g i.castSucc) (g i.succ - g i.castSucc)) =
      Nat.multinomial Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc) := by
  have hmul : (∏ i : Fin L, (g i.succ - g i.castSucc)!) *
      (∏ i : Fin L, Nat.choose (g (Fin.last L) - g i.castSucc) (g i.succ - g i.castSucc)) =
      (g (Fin.last L) - g 0)! := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have ih' := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
      have hcast : ∀ i : Fin L, i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
      have hl : (Fin.last L).succ = Fin.last (L + 1) := rfl
      have hs0 : (0 : Fin (L + 1)).succ = 1 := rfl
      have hz : (0 : Fin (L + 1)).castSucc = 0 := Fin.castSucc_zero'
      simp_rw [hcast, hl, hs0] at ih'
      have h01 := hg 0; rw [hz, hs0] at h01
      have h1L := (Fin.monotone_iff_le_succ.2 hg)
        (show (1 : Fin (L + 2)) ≤ Fin.last (L + 1) by simp [Fin.le_def])
      have hch := Nat.choose_mul_factorial_mul_factorial
        (show g 1 - g 0 ≤ g (Fin.last (L + 1)) - g 0 by omega)
      have hs : g (Fin.last (L + 1)) - g 0 - (g 1 - g 0) = g (Fin.last (L + 1)) - g 1 := by omega
      rw [hs] at hch; rw [hz, hs0]
      calc ((g 1 - g 0)! * ∏ i : Fin L, (g i.succ.succ - g i.succ.castSucc)!) *
            ((g (Fin.last (L + 1)) - g 0).choose (g 1 - g 0) *
              ∏ i : Fin L, (g (Fin.last (L + 1)) - g i.succ.castSucc).choose
                (g i.succ.succ - g i.succ.castSucc))
          = (g (Fin.last (L + 1)) - g 0).choose (g 1 - g 0) * (g 1 - g 0)! *
              ((∏ i : Fin L, (g i.succ.succ - g i.succ.castSucc)!) *
                ∏ i : Fin L, (g (Fin.last (L + 1)) - g i.succ.castSucc).choose
                  (g i.succ.succ - g i.succ.castSucc)) := by ring
        _ = (g (Fin.last (L + 1)) - g 0).choose (g 1 - g 0) * (g 1 - g 0)! *
              (g (Fin.last (L + 1)) - g 1)! := by rw [ih']
        _ = (g (Fin.last (L + 1)) - g 0)! := hch
  have hspec := Nat.multinomial_spec Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc)
  rw [nat_chain_sum_diff L g hg] at hspec
  exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (hmul.trans hspec.symm)

/-- Product of step binomial coefficients along an increasing chain equals the multinomial
coefficient. -/
theorem vecMultinomial_chain_prod_choose {L : ℕ} (g : Fin (L + 1) → Q₀ → ℕ)
    (hg : ∀ i : Fin L, g i.castSucc ≤ g i.succ) :
    (∏ i : Fin L, vecChoose (g (Fin.last L) - g i.castSucc) (g i.succ - g i.castSucc)) =
      vecMultinomial Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc) := by
  simp only [vecChoose, vecMultinomial]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun a _ ↦
    nat_chain_prod_choose_eq_multinomial L (fun i ↦ g i a) (fun i ↦ hg i a)

/-- Coefficient factorization identity along a strict chain in $\mathbb{N}^{Q_0}$. -/
theorem factorizing_quiver_coefficient {L : ℕ} (g : Fin (L + 1) → Q₀ → ℕ)
    (hg : ∀ i : Fin L, g i.castSucc < g i.succ) :
    (-1 : ℚ) ^ (vecL1Norm (g (Fin.last L) - g 0) - L) *
        (vecMultinomial Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc) : ℚ) =
      (vecFact (g (Fin.last L) - g 0) : ℚ) *
        ∏ i : Fin L,
          ((-1 : ℚ) ^ (vecL1Norm (g i.succ - g i.castSucc) - 1) /
            (vecFact (g i.succ - g i.castSucc) : ℚ)) := by
  have hdiff : (∑ i : Fin L, (g i.succ - g i.castSucc)) = g (Fin.last L) - g 0 := by
    ext a
    simpa only [Finset.sum_apply, Pi.sub_apply] using
      nat_chain_sum_diff L (fun i ↦ g i a) fun i ↦ (hg i).le a
  have hsum : (∑ i : Fin L, vecL1Norm (g i.succ - g i.castSucc)) =
      vecL1Norm (g (Fin.last L) - g 0) := by
    rw [← hdiff]; simp only [vecL1Norm]; rw [Finset.sum_comm]; simp
  have hadd : (∑ i : Fin L, (vecL1Norm (g i.succ - g i.castSucc) - 1)) + L =
      vecL1Norm (g (Fin.last L) - g 0) := by
    calc (∑ i : Fin L, (vecL1Norm (g i.succ - g i.castSucc) - 1)) + L
        = ∑ i : Fin L, ((vecL1Norm (g i.succ - g i.castSucc) - 1) + 1) := by
          simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin L, vecL1Norm (g i.succ - g i.castSucc) :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (one_le_vecL1Norm_sub (hg i))
      _ = vecL1Norm (g (Fin.last L) - g 0) := hsum
  have hsign : (-1 : ℚ) ^ (vecL1Norm (g (Fin.last L) - g 0) - L) =
      ∏ i : Fin L, (-1 : ℚ) ^ (vecL1Norm (g i.succ - g i.castSucc) - 1) := by
    rw [show vecL1Norm (g (Fin.last L) - g 0) - L =
      ∑ i : Fin L, (vecL1Norm (g i.succ - g i.castSucc) - 1) by omega, Finset.prod_pow_eq_pow_sum]
  have hspec := congrArg (Nat.cast (R := ℚ))
    (vecMultinomial_spec Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc))
  rw [hdiff] at hspec; push_cast at hspec
  have hne : (∏ i : Fin L, (vecFact (g i.succ - g i.castSucc) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (vecFact_pos _).ne'
  have hmult : (vecMultinomial Finset.univ (fun i : Fin L ↦ g i.succ - g i.castSucc) : ℚ) =
      (vecFact (g (Fin.last L) - g 0) : ℚ) /
        ∏ i : Fin L, (vecFact (g i.succ - g i.castSucc) : ℚ) :=
    eq_div_of_mul_eq hne (by rw [mul_comm]; exact hspec)
  rw [hsign, hmult, Finset.prod_div_distrib, mul_div_assoc', mul_div_assoc',
    mul_comm (vecFact (g (Fin.last L) - g 0) : ℚ)]

/-- Vector exponentiation $\mathbf q^{\mathbf c} = \prod_{a \in Q_0} q_a^{c_a}$. -/
def vecPow {R : Type*} [CommMonoid R] (q : Q₀ → R) (c : Q₀ → ℕ) : R := ∏ a : Q₀, q a ^ c a
theorem vecPow_def {R : Type*} [CommMonoid R] (q : Q₀ → R) (c : Q₀ → ℕ) :
    vecPow q c = ∏ a : Q₀, q a ^ c a := rfl
@[simp] theorem vecPow_zero {R : Type*} [CommMonoid R] (q : Q₀ → R) :
    vecPow q (0 : Q₀ → ℕ) = 1 := by simp [vecPow]
theorem vecPow_one {R : Type*} [CommMonoid R] (q : Q₀ → R) :
    vecPow q (fun _ : Q₀ ↦ 1) = ∏ a : Q₀, q a := by simp [vecPow]
theorem vecPow_add {R : Type*} [CommMonoid R] (q : Q₀ → R) (c d : Q₀ → ℕ) :
    vecPow q (c + d) = vecPow q c * vecPow q d := by
  simp [vecPow, pow_add, Finset.prod_mul_distrib]
theorem vecPow_map {R S : Type*} [CommMonoid R] [CommMonoid S] (φ : R →* S)
    (q : Q₀ → R) (c : Q₀ → ℕ) : φ (vecPow q c) = vecPow (fun a ↦ φ (q a)) c := by simp [vecPow]

end VectorAlgebra

section CardPointSection

/-- An element of $[\mathbf 0, \mathbf{\overline V}] \subseteq \mathbb N^{Q_0}$. -/
@[ext]
structure CardPoint {Q₀ : Type*} (V : Q₀ → Type*) [∀ a, Fintype (V a)] where
  /-- The underlying cardinality vector in $\mathbb N^{Q_0}$. -/
  val : Q₀ → ℕ
  /-- Pointwise upper bound $c_a \le |V_a|$. -/
  le_card : ∀ a : Q₀, val a ≤ Fintype.card (V a)

variable {Q₀ : Type*} {V : Q₀ → Type*} [∀ a, Fintype (V a)]

instance instPartialOrderCardPoint : PartialOrder (CardPoint V) :=
  PartialOrder.lift CardPoint.val (fun _ _ h ↦ CardPoint.ext h)
theorem CardPoint.le_iff {c d : CardPoint V} : c ≤ d ↔ ∀ a : Q₀, c.val a ≤ d.val a := Iff.rfl
theorem CardPoint.lt_iff {c d : CardPoint V} :
    c < d ↔ c ≤ d ∧ ∃ a : Q₀, c.val a < d.val a := Pi.lt_def

instance instDecidableEqCardPoint [Fintype Q₀] : DecidableEq (CardPoint V) :=
  fun c d ↦ decidable_of_iff (∀ a : Q₀, c.val a = d.val a)
    ⟨fun h ↦ CardPoint.ext (funext h), fun h a ↦ congrArg (fun x : CardPoint V ↦ x.val a) h⟩
instance instDecidableLECardPoint [Fintype Q₀] : DecidableLE (CardPoint V) :=
  fun c d ↦ decidable_of_iff (∀ a : Q₀, c.val a ≤ d.val a) CardPoint.le_iff.symm
instance instDecidableLTCardPoint [Fintype Q₀] : DecidableLT (CardPoint V) :=
  fun c d ↦ decidable_of_iff (c ≤ d ∧ ¬ d ≤ c) lt_iff_le_not_ge.symm

/-- Canonical bijection between `CardPoint V` and
$\prod_{a \in Q_0} \mathrm{Fin}(|V_a| + 1)$. -/
def cardPointEquivPiFin (V : Q₀ → Type*) [∀ a, Fintype (V a)] :
    CardPoint V ≃ ∀ a : Q₀, Fin (Fintype.card (V a) + 1) where
  toFun c a := ⟨c.val a, Nat.lt_succ_of_le (c.le_card a)⟩
  invFun f := ⟨fun a ↦ (f a).1, fun a ↦ Nat.le_of_lt_succ (f a).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCardPoint [Fintype Q₀] [DecidableEq Q₀] : Fintype (CardPoint V) :=
  Fintype.ofEquiv (∀ a : Q₀, Fin (Fintype.card (V a) + 1)) (cardPointEquivPiFin V).symm

theorem card_cardPoint [Fintype Q₀] [DecidableEq Q₀] (V : Q₀ → Type*) [∀ a, Fintype (V a)] :
    Fintype.card (CardPoint V) = ∏ a : Q₀, (Fintype.card (V a) + 1) := by
  rw [Fintype.card_congr (cardPointEquivPiFin V), Fintype.card_pi]; simp

instance instLocallyFiniteOrderCardPoint [Fintype Q₀] [DecidableEq Q₀] :
    LocallyFiniteOrder (CardPoint V) := Fintype.toLocallyFiniteOrder
instance instBotCardPoint : Bot (CardPoint V) := ⟨⟨0, fun _ ↦ Nat.zero_le _⟩⟩
instance instTopCardPoint : Top (CardPoint V) := ⟨⟨fun a ↦ Fintype.card (V a), fun _ ↦ le_rfl⟩⟩
instance instBoundedOrderCardPoint : BoundedOrder (CardPoint V) where
  bot_le _ _ := Nat.zero_le _
  le_top c a := c.le_card a

@[simp] theorem CardPoint.bot_val (a : Q₀) : (⊥ : CardPoint V).val a = 0 := rfl
@[simp] theorem CardPoint.top_val (a : Q₀) : (⊤ : CardPoint V).val a = Fintype.card (V a) := rfl

/-- The all-ones vector $\mathbf 1 \in [\mathbf 0, \mathbf{\overline V}]$. -/
def CardPoint.one (V : Q₀ → Type*) [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)] : CardPoint V :=
  ⟨fun _ ↦ 1, fun _ ↦ Fintype.card_pos⟩
instance instOneCardPoint [∀ a, Nonempty (V a)] : One (CardPoint V) := ⟨CardPoint.one V⟩
@[simp] theorem CardPoint.one_val [∀ a, Nonempty (V a)] (a : Q₀) :
    (1 : CardPoint V).val a = 1 := rfl

section CardVecPointOps

variable [DecidableEq Q₀] [∀ a, DecidableEq (V a)]

/-- Map a vertex subset $U \subseteq \overline V$ to its cardinality vector in
$[\mathbf 0, \mathbf{\overline V}]$. -/
def cardVecPoint (U : Finset (RepVertex V)) : CardPoint V :=
  ⟨cardVec U, fun _ ↦ Finset.card_le_univ _⟩

@[simp] theorem cardVecPoint_val (U : Finset (RepVertex V)) :
    (cardVecPoint U).val = cardVec U := rfl
theorem cardVecPoint_mono {S U : Finset (RepVertex V)} (hSU : S ⊆ U) :
    cardVecPoint S ≤ cardVecPoint U := cardVec_mono hSU
theorem cardVecPoint_strictMono {S U : Finset (RepVertex V)} (hSU : S ⊂ U) :
    cardVecPoint S < cardVecPoint U := cardVec_strictMono hSU
@[simp] theorem cardVecPoint_univ [Fintype Q₀] :
    cardVecPoint (Finset.univ : Finset (RepVertex V)) = (⊤ : CardPoint V) := by ext a; simp
@[simp] theorem cardVecPoint_empty :
    cardVecPoint (∅ : Finset (RepVertex V)) = (⊥ : CardPoint V) := by ext a; simp
theorem cardVecPoint_mem_transversals [Fintype Q₀] [∀ a, Nonempty (V a)]
    {C : Finset (RepVertex V)} (hC : C ∈ transversals V) :
    cardVecPoint C = (1 : CardPoint V) := by ext a; simp [mem_transversals.1 hC a]

end CardVecPointOps

end CardPointSection

section ElementarySymAndMatrixN

section ElementarySym

variable {Q₀ : Type*} {V : Q₀ → Type*}

/-- First elementary symmetric polynomial $e_1(S) = \sum_{u \in S} x_u \in R_{\overline V}$. -/
noncomputable def e1 {a : Q₀} (S : Finset (V a)) : VertexPoly (RepVertex V) :=
  ∑ u ∈ S, MvPolynomial.X (⟨a, u⟩ : RepVertex V)
theorem e1_def {a : Q₀} (S : Finset (V a)) :
    e1 S = ∑ u ∈ S, MvPolynomial.X (⟨a, u⟩ : RepVertex V) := rfl
@[simp] theorem e1_empty {a : Q₀} : e1 (∅ : Finset (V a)) = 0 := by simp [e1]
@[simp] theorem e1_singleton {a : Q₀} (u : V a) :
    e1 ({u} : Finset (V a)) = MvPolynomial.X (⟨a, u⟩ : RepVertex V) := by simp [e1]
theorem eval_one_e1 {a : Q₀} (S : Finset (V a)) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (e1 S) = (#S : ℤ) := by simp [e1]

variable [DecidableEq Q₀] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

/-- Polynomial vector $\mathbf e_1(U) = (e_1(U_a))_{a \in Q_0} \in R_{\overline V}^{Q_0}$. -/
noncomputable def e1Vec (U : Finset (RepVertex V)) : Q₀ → VertexPoly (RepVertex V) :=
  fun a ↦ e1 (fiber U a)
theorem e1Vec_def (U : Finset (RepVertex V)) : e1Vec U = fun a ↦ e1 (fiber U a) := rfl
@[simp] theorem e1Vec_apply (U : Finset (RepVertex V)) (a : Q₀) :
    e1Vec U a = e1 (fiber U a) := rfl

theorem e1Vec_pow_one [Fintype Q₀] (U : Finset (RepVertex V)) :
    vecPow (e1Vec U) (fun _ ↦ 1) =
      ∏ a : Q₀, ∑ u ∈ fiber U a, MvPolynomial.X (⟨a, u⟩ : RepVertex V) := by
  simp [vecPow_one, e1]

theorem eval_one_vecPow_e1Vec [Fintype Q₀] (U : Finset (RepVertex V)) (c : Q₀ → ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (vecPow (e1Vec U) c) =
      ((vecPow (cardVec U) c : ℕ) : ℤ) := by
  simp [vecPow, eval_one_e1]

end ElementarySym

section AttachingMatrix

variable {Q₀ : Type*} [Fintype Q₀] [Quiver Q₀] [∀ a b : Q₀, Fintype (a ⟶ b)]
variable {V : Q₀ → Type*} [∀ a, Fintype (V a)]

theorem mulVec_quiverAdjMatrix_sub_nonneg {c d : CardPoint V} (hcd : c ≤ d) (b : Q₀) :
    0 ≤ (quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (quiverAdjMatrix_nonneg b a) (sub_nonneg.2 (Int.ofNat_le.2 (hcd a)))

theorem toNat_mulVec_quiverAdjMatrix_sub {c d : CardPoint V} (hcd : c ≤ d) (b : Q₀) :
    ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat =
      ∑ a : Q₀, Fintype.card (a ⟶ b) * (d.val a - c.val a) := by
  rw [← Int.ofNat_inj, Int.toNat_of_nonneg (mulVec_quiverAdjMatrix_sub_nonneg hcd b)]
  simp only [Matrix.mulVec_apply_eq_sum, quiverAdjMatrix_apply, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Int.ofNat_sub (hcd a)]

/-- The strictly upper triangular attaching cardinality matrix $N$ indexed on
$[\mathbf 0, \mathbf{\overline V}]^2$ with rational entries. -/
noncomputable def attachingCardMatrix (V : Q₀ → Type*) [∀ a, Fintype (V a)] :
    Matrix (CardPoint V) (CardPoint V) ℚ :=
  Matrix.of fun c d ↦
    if c < d then
      ((-1 : ℚ) ^ (vecL1Norm (d.val - c.val) - 1) / (vecFact (d.val - c.val) : ℚ)) *
        vecPow (fun a ↦ (c.val a : ℚ))
          (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat)
    else 0

theorem attachingCardMatrix_apply_of_lt (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    {c d : CardPoint V} (h : c < d) :
    attachingCardMatrix V c d =
      ((-1 : ℚ) ^ (vecL1Norm (d.val - c.val) - 1) / (vecFact (d.val - c.val) : ℚ)) *
        vecPow (fun a ↦ (c.val a : ℚ))
          (fun b ↦ ((quiverAdjMatrix Q₀ *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) := by
  simp [attachingCardMatrix, h]

theorem attachingCardMatrix_apply_of_not_lt (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    {c d : CardPoint V} (h : ¬ c < d) : attachingCardMatrix V c d = 0 := by
  simp [attachingCardMatrix, h]

theorem attachingCardMatrix_eq_zero_of_le (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    {c d : CardPoint V} (h : d ≤ c) : attachingCardMatrix V c d = 0 :=
  attachingCardMatrix_apply_of_not_lt V (not_lt_of_ge h)

theorem attachingCardMatrix_strictUpper (V : Q₀ → Type*) [∀ a, Fintype (V a)]
    (c d : CardPoint V) (hne : attachingCardMatrix V c d ≠ 0) : c < d := by
  by_contra hnot
  exact hne (attachingCardMatrix_apply_of_not_lt V hnot)

end AttachingMatrix

end ElementarySymAndMatrixN

end MultinomialAndCardMatrix

/-! ### The 3-Cycle Quiver Example -/

namespace ThreeCycle

/-- Scoped quiver structure on `Fin 3` representing the 3-cycle $0 \to 1 \to 2 \to 0$. -/
scoped instance instQuiverFinThree : Quiver (Fin 3) where
  Hom a b := { _u : Unit // b = a + 1 }
/-- Scoped `Fintype` instance for arrows in the 3-cycle quiver. -/
scoped instance instFintypeFinThreeHom (a b : Fin 3) : Fintype (a ⟶ b) :=
  Subtype.fintype fun _ : Unit ↦ b = a + 1
/-- Scoped `DecidableEq` instance for arrows in the 3-cycle quiver. -/
scoped instance instDecidableEqFinThreeHom (a b : Fin 3) : DecidableEq (a ⟶ b) :=
  Subtype.instDecidableEq

private lemma card_threeCycleHom (a b : Fin 3) :
    Fintype.card (a ⟶ b) = if b = a + 1 then 1 else 0 := by
  change Fintype.card { _u : Unit // b = a + 1 } = _
  rw [Fintype.card_subtype]; fin_cases a <;> fin_cases b <;> decide

/-- The 3-cycle quiver has no sinks and every vertex is the target of a length-3 path. -/
theorem threeCycle_quiverNonterminal : QuiverNonterminal (Fin 3) where
  no_sink a := ⟨a + 1, ⟨⟨(), rfl⟩⟩⟩
  long_path b := by
    let e₁ : b ⟶ b + 1 := ⟨(), rfl⟩
    let e₂ : b + 1 ⟶ b + 1 + 1 := ⟨(), rfl⟩
    let e₃ : b + 1 + 1 ⟶ b := ⟨(), by fin_cases b <;> rfl⟩
    exact ⟨b, ((Quiver.Path.nil.cons e₁).cons e₂).cons e₃, by simp⟩

/-- Path evaluation along `α₂ α₁ α₃ α₂ α₁` in the 3-cycle quiver (`ex:quiver_rep_3cycle`). -/
theorem threeCycle_evalPath_example {V' : Fin 3 → Type*} (W : SetRep (Fin 3) V')
    (x : V' 0) :
    let α₁ : (0 : Fin 3) ⟶ 1 := ⟨(), rfl⟩
    let α₂ : (1 : Fin 3) ⟶ 2 := ⟨(), rfl⟩
    let α₃ : (2 : Fin 3) ⟶ 0 := ⟨(), rfl⟩
    let p : Quiver.Path (2 : Fin 3) 2 := ((α₃.toPath.cons α₁).cons α₂)
    let p' : Quiver.Path (0 : Fin 3) 2 := (α₁.toPath.cons α₂)
    W.evalPath (p'.comp p) x =
      W.map α₂ (W.map α₁ (W.map α₃ (W.map α₂ (W.map α₁ x)))) := rfl

/-- Adjacency matrix $\mathsf{A}(Q)$ of the 3-cycle quiver. -/
theorem threeCycle_adjMatrix :
    quiverAdjMatrix (Fin 3) = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j; simp only [quiverAdjMatrix_apply, card_threeCycleHom]
  fin_cases i <;> fin_cases j <;> decide

/-- Each vertex of the 3-cycle quiver has in-degree 1. -/
theorem threeCycle_inDeg (b : Fin 3) : quiverInDeg (Fin 3) b = 1 := by
  simp only [quiverInDeg_def, Fin.sum_univ_three, card_threeCycleHom]; fin_cases b <;> decide

/-- Fiber family $V_0, V_1, V_2$ of size 3 each. -/
abbrev ThreeSet : Fin 3 → Type := fun _ ↦ Fin 3

theorem threeCycle_cardVec_univ :
    cardVec (Finset.univ : Finset (RepVertex ThreeSet)) = ![3, 3, 3] := by
  ext i; fin_cases i <;> simp

theorem threeCycle_card_cardPoint : Fintype.card (CardPoint ThreeSet) = 64 := by
  rw [card_cardPoint]; decide

theorem threeCycle_vecFact_univ :
    vecFact (cardVec (Finset.univ : Finset (RepVertex ThreeSet))) = 216 := by
  simp only [vecFact, cardVec_univ, Fintype.card_fin, Fin.prod_univ_three]; decide

theorem threeCycle_e1Vec_pow_two :
    vecPow (e1Vec (Finset.univ : Finset (RepVertex ThreeSet))) (fun _ ↦ 2) =
      ∏ a : Fin 3, (∑ i : Fin 3, MvPolynomial.X (⟨a, i⟩ : RepVertex ThreeSet)) ^ 2 := by
  simp [vecPow, e1]

theorem threeCycle_mulVec_adjMatrix (v : Fin 3 → ℤ) :
    quiverAdjMatrix (Fin 3) *ᵥ v = ![v 2, v 0, v 1] := by
  rw [threeCycle_adjMatrix]
  ext i; fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]

theorem threeCycle_attachingCardMatrix_apply {c d : CardPoint ThreeSet} (hcd : c < d) :
    attachingCardMatrix ThreeSet c d =
      ((-1 : ℚ) ^ ((d.val 0 - c.val 0) + (d.val 1 - c.val 1) + (d.val 2 - c.val 2) - 1) /
        (((d.val 0 - c.val 0)! * (d.val 1 - c.val 1)! * (d.val 2 - c.val 2)! : ℕ) : ℚ)) *
        (c.val 0 : ℚ) ^ (d.val 2 - c.val 2) * (c.val 1 : ℚ) ^ (d.val 0 - c.val 0) *
        (c.val 2 : ℚ) ^ (d.val 1 - c.val 1) := by
  rw [attachingCardMatrix_apply_of_lt _ hcd]
  have hmul : (fun b : Fin 3 ↦
      ((quiverAdjMatrix (Fin 3) *ᵥ fun a ↦ (d.val a : ℤ) - (c.val a : ℤ)) b).toNat) =
      ![d.val 2 - c.val 2, d.val 0 - c.val 0, d.val 1 - c.val 1] := by
    ext b; rw [toNat_mulVec_quiverAdjMatrix_sub hcd.le, Fin.sum_univ_three]
    fin_cases b <;> simp [card_threeCycleHom]
  rw [hmul]
  simp only [vecL1Norm, vecFact, vecPow, Fin.sum_univ_three, Fin.prod_univ_three, Pi.sub_apply]
  push_cast; ring

/-- Arrow maps for the concrete 3-cycle representation `fig00020Rep`. -/
def fig00020Map (a u : Fin 3) : Fin 3 :=
  match a with
  | 0 => if u = 2 then 1 else 0
  | 1 => if u = 0 then 0 else 1
  | 2 => if u = 1 then 1 else 0

/-- Concrete representation on the 3-cycle quiver from the representation-graph figure. -/
def fig00020Rep : RepOn ThreeSet Finset.univ where
  map := @fun a _ _ u ↦ ⟨fig00020Map a u.1, by simp⟩

private def fig00020Steps (a u : Fin 3) : ℕ :=
  match a, u with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 4
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 3
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1

private lemma fig00020Steps_le_four (a u : Fin 3) : fig00020Steps a u ≤ 4 := by
  fin_cases a <;> fin_cases u <;> decide
private lemma fig00020Steps_eq_zero_iff (a u : Fin 3) : fig00020Steps a u = 0 ↔ u = 0 := by
  fin_cases a <;> fin_cases u <;> decide
private lemma fig00020Steps_step (a u : Fin 3) :
    fig00020Steps (a + 1) (fig00020Map a u) ≤ fig00020Steps a u - 1 := by
  fin_cases a <;> fin_cases u <;> decide

private lemma fig00020Steps_evalPath {a b : Fin 3} (p : Quiver.Path a b)
    (u : ↥(fiber Finset.univ a)) :
    fig00020Steps b (fig00020Rep.evalPath p u).1 ≤ fig00020Steps a u.1 - p.length := by
  induction p with
  | nil => simp
  | @cons c d p α ih =>
    have hd : d = c + 1 := α.2; subst hd
    have hstep := fig00020Steps_step c (fig00020Rep.evalPath p u).1
    have heval : (fig00020Rep.evalPath (p.cons α) u).1 =
        fig00020Map c (fig00020Rep.evalPath p u).1 := rfl
    rw [heval, Quiver.Path.length_cons]
    omega

theorem fig00020Rep_isEventuallyConstant : IsEventuallyConstant fig00020Rep := by
  let C : Finset (RepVertex ThreeSet) := mkTransversal (fun _ ↦ (0 : Fin 3))
  refine ⟨C, mkTransversal_mem_transversals _, Finset.subset_univ _, ?_⟩
  have hclosed : IsClosedUnder C fig00020Rep := by
    intro a b α u hu
    have hb : b = a + 1 := α.2; subst hb
    rw [fiber_mkTransversal, Finset.mem_singleton] at hu ⊢
    simp only [fig00020Rep]; rw [hu]; fin_cases a <;> rfl
  refine ⟨hclosed, 4, fun {a b} p hp u ↦ ?_⟩
  have hle := fig00020Steps_evalPath p u; have h4 := fig00020Steps_le_four a u.1
  have hz : fig00020Steps b (fig00020Rep.evalPath p u).1 = 0 := by omega
  rw [fiber_mkTransversal, Finset.mem_singleton]
  exact (fig00020Steps_eq_zero_iff b _).1 hz

end ThreeCycle

end Papers.arxiv_2606_16956
