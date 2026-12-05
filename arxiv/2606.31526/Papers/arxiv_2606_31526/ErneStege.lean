module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2606_31526.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Erné–Stege Moment Reduction (`arXiv:2606.31526v1`, Section 2.1)

Constructive proof of the Erné–Stege diagonal moment reduction for labeled partial orders
on `Fin N` (`N ≥ 1`) and its specialization to `N = 19`.
-/

namespace Papers.arxiv_2606_31526

public section

open scoped Papers.arxiv_2606_31526

/-! ### Maximal Elements of Finite Labeled Posets -/

section MaxElems

/-- The finset of maximal elements of a labeled partial order `P` on `Fin N`. -/
noncomputable def maxElems {N : ℕ} (P : PartialOrder (Fin N)) : Finset (Fin N) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun x : Fin N => ∀ y : Fin N, P.le x y → x = y

/-- Definitional unfolding of `maxElems`. -/
theorem maxElems_def {N : ℕ} (P : PartialOrder (Fin N)) :
    maxElems P =
      let _ := Classical.propDecidable
      Finset.univ.filter fun x : Fin N => ∀ y : Fin N, P.le x y → x = y := by
  rfl

/-- Membership characterization for `maxElems P`. -/
@[simp]
theorem mem_maxElems {N : ℕ} {P : PartialOrder (Fin N)} {x : Fin N} :
    x ∈ maxElems P ↔ ∀ y : Fin N, P.le x y → x = y := by
  classical
  rw [maxElems_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem exists_le_maxElems {N : ℕ} (P : PartialOrder (Fin N)) (x : Fin N) :
    ∃ m ∈ maxElems P, P.le x m := by
  classical
  let above : Fin N → Finset (Fin N) := fun w => Finset.univ.filter fun z => P.le w z
  have hS : (above x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, P.le_refl x⟩⟩
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image (above x) (fun w => (above w).card) hS
  have hxm : P.le x m := (Finset.mem_filter.mp hmS).2
  refine ⟨m, mem_maxElems.mpr fun y hmy => ?_, hxm⟩
  have hsub : above y ⊆ above m := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, P.le_trans m y z hmy (Finset.mem_filter.mp hz).2⟩
  have hyS : y ∈ above x := Finset.mem_filter.mpr ⟨Finset.mem_univ y, P.le_trans x m y hxm hmy⟩
  have heq : above y = above m := Finset.eq_of_subset_of_card_le hsub (hm_min y hyS)
  have hm_mem : m ∈ above y := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ m, P.le_refl m⟩
  exact P.le_antisymm m y hmy (Finset.mem_filter.mp hm_mem).2

/-- Any partial order on `Fin N` with `1 ≤ N` has at least one maximal element. -/
theorem maxElems_nonempty {N : ℕ} (hN : 1 ≤ N) (P : PartialOrder (Fin N)) :
    (maxElems P).Nonempty := by
  obtain ⟨m, hm, _⟩ := exists_le_maxElems P ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  exact ⟨m, hm⟩

end MaxElems

/-! ### Counting Partial Orders Containing a Prescribed Set of Maximal Elements -/

section SubsetMaxElems

private structure ComplSet {N : ℕ} (K : Finset (Fin N)) : Type where
  val : Fin N
  notMem : val ∉ K

private theorem complSet_ext {N : ℕ} {K : Finset (Fin N)} {a b : ComplSet K}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private def complSetEquivSubtype {N : ℕ} (K : Finset (Fin N)) :
    ComplSet K ≃ {x : Fin N // x ∉ K} where
  toFun a := ⟨a.val, a.notMem⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv a := by cases a; rfl
  right_inv x := by cases x; rfl

private instance instFiniteComplSet {N : ℕ} (K : Finset (Fin N)) : Finite (ComplSet K) :=
  Finite.of_equiv {x : Fin N // x ∉ K} (complSetEquivSubtype K).symm

private noncomputable instance instFintypeComplSet {N : ℕ} (K : Finset (Fin N)) :
    Fintype (ComplSet K) :=
  Fintype.ofEquiv {x : Fin N // x ∉ K} (complSetEquivSubtype K).symm

@[instance_reducible]
private def pullPO {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (P : PartialOrder β) : PartialOrder α where
  le a b := P.le (f a) (f b)
  lt a b := P.le (f a) (f b) ∧ ¬ P.le (f b) (f a)
  le_refl a := P.le_refl (f a)
  le_trans _ _ _ := P.le_trans _ _ _
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h₁ h₂ := hf (P.le_antisymm _ _ h₁ h₂)

private def partialOrderCongr {α β : Type*} (e : α ≃ β) :
    PartialOrder α ≃ PartialOrder β where
  toFun Q := pullPO e.symm e.symm.injective Q
  invFun R := pullPO e e.injective R
  left_inv Q := PartialOrder.ext fun a₁ a₂ => by
    change Q.le (e.symm (e a₁)) (e.symm (e a₂)) ↔ Q.le a₁ a₂
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv R := PartialOrder.ext fun b₁ b₂ => by
    change R.le (e (e.symm b₁)) (e (e.symm b₂)) ↔ R.le b₁ b₂
    rw [e.apply_symm_apply, e.apply_symm_apply]

private theorem idealCount_partialOrderCongr {α β : Type*} (e : α ≃ β) (Q : PartialOrder α) :
    @idealCount β (partialOrderCongr e Q) = @idealCount α Q := by
  let eIso : @OrderIso α β Q.toLE (partialOrderCongr e Q).toLE :=
    { toEquiv := e
      map_rel_iff' := fun {a₁ a₂} => by
        change Q.le (e.symm (e a₁)) (e.symm (e a₂)) ↔ Q.le a₁ a₂
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  exact (@orderIso_idealCount_eq α β Q (partialOrderCongr e Q) eIso).symm

private theorem pi_lowerSet_heq {α ι : Type*} {Q₁ Q₂ : PartialOrder α} (hQ : Q₁ = Q₂)
    (f₁ : ι → @LowerSet α Q₁.toLE) (f₂ : ι → @LowerSet α Q₂.toLE)
    (hf : ∀ i : ι, (f₁ i : Set α) = (f₂ i : Set α)) : HEq f₁ f₂ := by
  subst hQ; exact heq_of_eq (funext fun i => SetLike.coe_injective (hf i))

@[instance_reducible]
private def mkPartialOrderOfCompl {N : ℕ} (K : Finset (Fin N))
    (Q : PartialOrder (ComplSet K)) (f : K → @LowerSet (ComplSet K) Q.toLE) :
    PartialOrder (Fin N) :=
  let _ : LE (ComplSet K) := Q.toLE
  let rel : Fin N → Fin N → Prop := fun a b =>
    if ha : a ∈ K then if _ : b ∈ K then a = b else False
    else if hb : b ∈ K then (⟨a, ha⟩ : ComplSet K) ∈ f ⟨b, hb⟩ else Q.le ⟨a, ha⟩ ⟨b, hb⟩
  { le := rel
    lt := fun a b => rel a b ∧ ¬ rel b a
    le_refl := fun a => by dsimp only [rel]; by_cases ha : a ∈ K <;> simp [ha]
    le_trans := fun a b c hab hbc => by
      dsimp only [rel] at hab hbc ⊢
      by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> by_cases hc : c ∈ K <;>
        simp only [ha, hb, hc, ↓reduceDIte] at hab hbc ⊢
      · exact hab.trans hbc
      · subst hbc; exact hab
      · exact (f ⟨c, hc⟩).lower hab hbc
      · exact Q.le_trans _ _ _ hab hbc
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_antisymm := fun a b hab hba => by
      dsimp only [rel] at hab hba
      by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> simp only [ha, hb, ↓reduceDIte] at hab hba
      · exact hab
      · exact congrArg ComplSet.val (Q.le_antisymm ⟨a, ha⟩ ⟨b, hb⟩ hab hba) }

private def subsetMaxElemsEquiv {N : ℕ} (K : Finset (Fin N)) :
    { P : PartialOrder (Fin N) // K ⊆ maxElems P } ≃
      Σ Q : PartialOrder (ComplSet K), (K → @LowerSet (ComplSet K) Q.toLE) where
  toFun Ph :=
    let Q := pullPO ComplSet.val (fun _ _ => complSet_ext) Ph.1
    let _ : LE (ComplSet K) := Q.toLE
    ⟨Q, fun k => ⟨{z : ComplSet K | Ph.1.le z.val k.1},
      fun _ _ hba ha => Ph.1.le_trans _ _ _ hba ha⟩⟩
  invFun Qf :=
    ⟨mkPartialOrderOfCompl K Qf.1 Qf.2, fun k hk => mem_maxElems.mpr fun y hky => by
      change (if hk' : k ∈ K then if _ : y ∈ K then k = y else False else _) at hky
      by_cases hy : y ∈ K <;> simp only [hk, hy, ↓reduceDIte] at hky; exact hky⟩
  left_inv Ph := by
    rcases Ph with ⟨P, hK⟩
    apply Subtype.ext; apply PartialOrder.ext; intro a b
    change (if ha : a ∈ K then if _ : b ∈ K then a = b else False
      else if hb : b ∈ K then P.le a b else P.le a b) ↔ P.le a b
    by_cases ha : a ∈ K <;> by_cases hb : b ∈ K <;> simp only [ha, hb, ↓reduceDIte]
    · exact ⟨fun h => h ▸ P.le_refl a, fun hab => mem_maxElems.mp (hK ha) b hab⟩
    · exact ⟨False.elim, fun hab => hb ((mem_maxElems.mp (hK ha) b hab) ▸ ha)⟩
  right_inv Qf := by
    rcases Qf with ⟨Q, f⟩
    let P := mkPartialOrderOfCompl K Q f
    let Q' : PartialOrder (ComplSet K) := pullPO ComplSet.val (fun _ _ => complSet_ext) P
    have hQ : Q' = Q := PartialOrder.ext fun a b => by
      change (if ha : a.val ∈ K then _ else if hb : b.val ∈ K then _
        else Q.le ⟨a.val, ha⟩ ⟨b.val, hb⟩) ↔ Q.le a b
      simp [a.notMem, b.notMem]
    refine Sigma.ext hQ (pi_lowerSet_heq hQ _ _ fun k => ?_)
    ext z; let _ : LE (ComplSet K) := Q'.toLE
    change (if hz : z.val ∈ K then _ else if hk : k.1 ∈ K then
      (⟨z.val, hz⟩ : ComplSet K) ∈ f ⟨k.1, hk⟩ else _) ↔ z ∈ f k
    simp [z.notMem, k.2]

/-- The number of partial orders on `Fin N` in which all elements of `K` are maximal equals
`moment (N - K.card) K.card`. -/
theorem natCard_partialOrder_subset_maxElems {N : ℕ} (K : Finset (Fin N)) :
    Nat.card { P : PartialOrder (Fin N) // K ⊆ maxElems P } =
      moment (N - K.card) K.card := by
  have hS_card : Fintype.card (ComplSet K) = N - K.card := by
    rw [Fintype.card_congr (complSetEquivSubtype K), Fintype.card_subtype_compl (· ∈ K)]; simp
  let e : ComplSet K ≃ Fin (N - K.card) := Fintype.equivFinOfCardEq hS_card
  rw [Nat.card_congr (subsetMaxElemsEquiv K)]
  have hfin : ∀ Q : PartialOrder (ComplSet K),
      Finite (↥K → @LowerSet (ComplSet K) Q.toLE) := fun Q => by
    let _ : LE (ComplSet K) := Q.toLE
    exact Finite.of_injective (fun g k => (g k : Set (ComplSet K))) fun _ _ h =>
      funext fun k => SetLike.coe_injective (congrFun h k)
  rw [Nat.card_sigma]
  have hKcard : Nat.card ↥K = K.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsum :
      (∑ Q : PartialOrder (ComplSet K), Nat.card (↥K → @LowerSet (ComplSet K) Q.toLE)) =
        ∑ Q : PartialOrder (ComplSet K), (@idealCount (ComplSet K) Q) ^ K.card := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    let _ : LE (ComplSet K) := Q.toLE
    rw [Nat.card_fun, hKcard, @idealCount_def (ComplSet K) Q]
  rw [hsum, Fintype.sum_equiv (partialOrderCongr e) _
    (fun Q' : PartialOrder (Fin (N - K.card)) => (@idealCount (Fin (N - K.card)) Q') ^ K.card)]
  · rw [moment_eq_sum]
  · intro Q; rw [idealCount_partialOrderCongr]

/-- Double counting over `k`-element subsets of `maxElems P` relates binomial moments of
`|maxElems P|` to `moment (N - k) k`. -/
theorem sum_choose_card_maxElems (N k : ℕ) :
    ∑ P : PartialOrder (Fin N), (maxElems P).card.choose k =
      N.choose k * moment (N - k) k := by
  classical
  have hrewrite : ∀ P : PartialOrder (Fin N), (maxElems P).card.choose k =
      ∑ K ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        if K ⊆ maxElems P then 1 else 0 := fun P => by
    rw [← Finset.card_powersetCard, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext K
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]; tauto
  simp_rw [hrewrite]; rw [Finset.sum_comm]
  have hterm : ∀ K ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      (∑ P : PartialOrder (Fin N), if K ⊆ maxElems P then 1 else 0) = moment (N - k) k := by
    intro K hK
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, natCard_partialOrder_subset_maxElems,
      (Finset.mem_powersetCard.mp hK).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
    Finset.card_fin]

end SubsetMaxElems

/-! ### Alternating Binomial Identity and the `≥ 3` Tail Sum -/

section AlternatingSum

private theorem choose_sub_one_two_int {k : ℕ} (hk : 1 ≤ k) :
    (((k - 1).choose 2 : ℕ) : ℤ) = ((k.choose 2 : ℕ) : ℤ) - (k : ℤ) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hnat : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at hnat; simp only [Nat.add_sub_cancel]; omega

private theorem alt_sum_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n.choose k : ℕ) : ℤ) = 0 := by
  have h := add_pow (-1 : ℤ) 1 n
  rw [neg_add_cancel, zero_pow (Nat.pos_iff_ne_zero.mp hn)] at h
  simpa using h.symm

private theorem alt_sum_linear {r : ℕ} (hr : 2 ≤ r) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k * ((k : ℤ) * ((r.choose k : ℕ) : ℤ)) = 0 := by
  rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hstep : ∀ j ∈ Finset.range r, (-1 : ℤ) ^ (j + 1) *
      (((j + 1 : ℕ) : ℤ) * ((r.choose (j + 1) : ℕ) : ℤ)) =
      -(r : ℤ) * ((-1 : ℤ) ^ j * (((r - 1).choose j : ℕ) : ℤ)) := fun j _ => by
    have h1 := Nat.choose_mul (n := r) (k := j + 1) (s := 1) (by omega)
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h1
    have hmulZ : ((j + 1 : ℕ) : ℤ) * ((r.choose (j + 1) : ℕ) : ℤ) =
        (r : ℤ) * (((r - 1).choose j : ℕ) : ℤ) := by exact_mod_cast (by linarith : _)
    rw [hmulZ, pow_succ]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hz := alt_sum_zero (n := r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hz; rw [hz, mul_zero]

private theorem alt_sum_quad {r : ℕ} (hr : 3 ≤ r) :
    ∑ k ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ k * (((k.choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) = 0 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hr_eq : r = (r - 1) + 1 := by omega
  rw [hr_eq, Finset.sum_range_succ']
  have hc1 : ((0 + 1 : ℕ).choose 2 : ℕ) = 0 := by decide
  simp only [Nat.cast_zero, hc1, zero_mul, mul_zero, add_zero]
  have hstep : ∀ j ∈ Finset.range (r - 1), (-1 : ℤ) ^ (j + 1 + 1) *
      ((((j + 1 + 1).choose 2 : ℕ) : ℤ) * ((r.choose (j + 1 + 1) : ℕ) : ℤ)) =
      ((r.choose 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ j * (((r - 2).choose j : ℕ) : ℤ)) := fun j _ => by
    have hmul : r.choose (j + 2) * (j + 2).choose 2 = r.choose 2 * (r - 2).choose j := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := r) (k := j + 2) (s := 2) (by omega)
    have hmulZ : (((j + 1 + 1).choose 2 : ℕ) : ℤ) * ((r.choose (j + 1 + 1) : ℕ) : ℤ) =
        ((r.choose 2 : ℕ) : ℤ) * (((r - 2).choose j : ℕ) : ℤ) := by
      exact_mod_cast (by rw [Nat.mul_comm]; exact hmul :
        (j + 2).choose 2 * r.choose (j + 2) = r.choose 2 * (r - 2).choose j)
    have hp : (-1 : ℤ) ^ (j + 1 + 1) = (-1 : ℤ) ^ j := by rw [add_assoc, pow_add]; norm_num
    rw [hmulZ, hp]; ring
  rw [← hr_eq, Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  have hz := alt_sum_zero (n := r - 2) (by omega)
  rw [show r - 2 + 1 = r - 1 by omega] at hz; rw [hz, mul_zero]

/-- Alternating binomial identity for the `k = 2` diagonal weights (`r ≥ 3`). -/
theorem alternating_choose_identity {r : ℕ} (hr : 3 ≤ r) :
    ∑ k ∈ Finset.Icc 3 r,
      (-1 : ℤ) ^ (k - 1) * ((((k - 1).choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) = 1 := by
  have hpoly : ∑ k ∈ Finset.range (r + 1), (-1 : ℤ) ^ k *
      ((((k.choose 2 : ℕ) : ℤ) - (k : ℤ) + 1) * ((r.choose k : ℕ) : ℤ)) = 0 := by
    have hexp : ∀ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ k * ((((k.choose 2 : ℕ) : ℤ) - (k : ℤ) + 1) * ((r.choose k : ℕ) : ℤ)) =
          (-1 : ℤ) ^ k * (((k.choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) -
            (-1 : ℤ) ^ k * ((k : ℤ) * ((r.choose k : ℕ) : ℤ)) +
            (-1 : ℤ) ^ k * ((r.choose k : ℕ) : ℤ) := fun k _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      alt_sum_quad hr, alt_sum_linear (by omega), alt_sum_zero (by omega)]; ring
  have hIcc : Finset.range (r + 1) = insert 0 (insert 1 (insert 2 (Finset.Icc 3 r))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)] at hpoly
  have htail : ∑ k ∈ Finset.Icc 3 r, (-1 : ℤ) ^ k *
        ((((k.choose 2 : ℕ) : ℤ) - (k : ℤ) + 1) * ((r.choose k : ℕ) : ℤ)) =
      ∑ k ∈ Finset.Icc 3 r,
        (-1 : ℤ) ^ k * ((((k - 1).choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun k hk => by
      rw [choose_sub_one_two_int (by have := (Finset.mem_Icc.mp hk).1; omega)]
  have hneg : ∑ k ∈ Finset.Icc 3 r, (-1 : ℤ) ^ (k - 1) *
        ((((k - 1).choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) =
      - ∑ k ∈ Finset.Icc 3 r,
        (-1 : ℤ) ^ k * ((((k - 1).choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    (conv_rhs => rw [hk_eq, pow_succ, ← hk_eq]); ring
  rw [htail] at hpoly; norm_num at hpoly; linarith

private theorem alternating_choose_ite (r N : ℕ) (hr : r ≤ N) :
    ∑ k ∈ Finset.Icc 3 N,
      (-1 : ℤ) ^ (k - 1) * ((((k - 1).choose 2 : ℕ) : ℤ) * ((r.choose k : ℕ) : ℤ)) =
        if 3 ≤ r then 1 else 0 := by
  by_cases h3 : 3 ≤ r
  · rw [ite_eq_left_iff.mpr fun h => absurd h3 h]
    have hIcc : Finset.Icc 3 N = Finset.Icc 3 r ∪ Finset.Ioc r N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 3 r) (Finset.Ioc r N) := Finset.disjoint_left.mpr
      fun k hk1 hk2 => by simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
    rw [hIcc, Finset.sum_union hdisj, alternating_choose_identity h3,
      Finset.sum_eq_zero fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ioc.mp hk).1]; simp, add_zero]
  · rw [ite_eq_right_iff.mpr fun h => absurd h h3]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Icc.mp hk).1; omega : r < k)]; simp

/-- The alternating tail sum in the Erné–Stege formula counts partial orders on `Fin N` with
at least three maximal elements. -/
theorem card_filter_three_le_card_maxElems (N : ℕ) :
    ((Finset.univ.filter fun P : PartialOrder (Fin N) => 3 ≤ (maxElems P).card).card : ℤ) =
      - ∑ m ∈ Finset.range (N - 2), (-1 : ℤ) ^ (N - m) *
        ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
          (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ))) := by
  classical
  have hbij : - ∑ m ∈ Finset.range (N - 2), (-1 : ℤ) ^ (N - m) *
        ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
          (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ))) =
      ∑ k ∈ Finset.Icc 3 N, (-1 : ℤ) ^ (k - 1) *
        ((((k - 1).choose 2 : ℕ) : ℤ) * (((N.choose k * moment (N - k) k : ℕ) : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ => N - m)
      (fun m hm => by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
      (fun _ hm₁ _ hm₂ h => by rw [Finset.mem_range] at hm₁ hm₂; omega)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk; exact ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun m hm => by
        rw [Finset.mem_range] at hm
        have h1 : N - (N - m) = m := by omega
        have h2 : N - m - 1 = N - 1 - m := by omega
        have hp : -((-1 : ℤ) ^ (N - m)) = (-1 : ℤ) ^ (N - m - 1) := by
          have hk_eq : N - m = (N - m - 1) + 1 := by omega
          (conv_lhs => rw [hk_eq, pow_succ]); ring
        push_cast; rw [h1, h2, Nat.choose_symm (by omega)]
        rw [show -((-1 : ℤ) ^ (N - m) * ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
          (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ)))) =
          -((-1 : ℤ) ^ (N - m)) * ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
          (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ))) by ring, hp, h2])
  have hterm : ∑ k ∈ Finset.Icc 3 N, (-1 : ℤ) ^ (k - 1) *
        ((((k - 1).choose 2 : ℕ) : ℤ) * (((N.choose k * moment (N - k) k : ℕ) : ℤ))) =
      ∑ k ∈ Finset.Icc 3 N, ∑ P : PartialOrder (Fin N), (-1 : ℤ) ^ (k - 1) *
        ((((k - 1).choose 2 : ℕ) : ℤ) * (((maxElems P).card.choose k : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun k _ => by
      have hsub : ((N.choose k * moment (N - k) k : ℕ) : ℤ) =
          ∑ P : PartialOrder (Fin N), (((maxElems P).card.choose k : ℕ) : ℤ) := by
        exact_mod_cast (sum_choose_card_maxElems N k).symm
      rw [hsub, Finset.mul_sum, Finset.mul_sum]
  rw [hbij, hterm, Finset.sum_comm]
  have hP : ∀ P : PartialOrder (Fin N), ∑ k ∈ Finset.Icc 3 N, (-1 : ℤ) ^ (k - 1) *
      ((((k - 1).choose 2 : ℕ) : ℤ) * (((maxElems P).card.choose k : ℕ) : ℤ)) =
      if 3 ≤ (maxElems P).card then 1 else 0 := fun P =>
    alternating_choose_ite (maxElems P).card N
      ((Finset.card_le_univ _).trans_eq (Finset.card_fin N))
  rw [Finset.sum_congr rfl fun P _ => hP P, ← Finset.sum_filter]; simp

end AlternatingSum

/-! ### Partial Orders with One or Two Maximal Elements -/

section CardOneTwo

private abbrev ComplPt {N : ℕ} (y : Fin N) : Type := ComplSet ({y} : Finset (Fin N))

private def mkComplPt {N : ℕ} {y z : Fin N} (hz : z ≠ y) : ComplPt y :=
  ⟨z, Finset.mem_singleton.not.mpr hz⟩

private theorem complPt_ne {N : ℕ} {y : Fin N} (a : ComplPt y) : a.val ≠ y :=
  Finset.mem_singleton.not.mp a.notMem

private theorem natCard_partialOrder_complPt {N : ℕ} (y : Fin N) :
    Nat.card (PartialOrder (ComplPt y)) = posetCount (N - 1) := by
  have hcard : Fintype.card (ComplPt y) = N - 1 := by
    rw [Fintype.card_congr (complSetEquivSubtype ({y} : Finset (Fin N))),
      Fintype.card_subtype_compl (· ∈ ({y} : Finset (Fin N)))]; simp
  rw [Nat.card_congr (partialOrderCongr (Fintype.equivFinOfCardEq hcard)), posetCount_def]

private theorem card_filter_card_maxElems_eq {N k : ℕ}
    (hk : ∀ K ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Nat.card { P : PartialOrder (Fin N) // maxElems P = K } = posetCount (N - 1)) :
    (Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = k).card =
      N.choose k * posetCount (N - 1) := by
  classical
  let s := Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = k
  let t := (Finset.univ : Finset (Fin N)).powersetCard k
  have hmaps : Set.MapsTo maxElems (s : Set (PartialOrder (Fin N))) (t : Set (Finset (Fin N))) :=
    fun P hP => Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ K ∈ t, {P ∈ s | maxElems P = K}.card = posetCount (N - 1) := by
    intro K hK
    have hfilt : {P ∈ s | maxElems P = K} =
        Finset.univ.filter fun P : PartialOrder (Fin N) => maxElems P = K := by
      ext P; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_powersetCard.mp hK).2, h⟩⟩
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hk K hK]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_fin]

@[instance_reducible]
private def mkPartialOrderCardOne {N : ℕ} (y : Fin N)
    (Q : PartialOrder (ComplPt y)) : PartialOrder (Fin N) :=
  let rel : Fin N → Fin N → Prop := fun a b =>
    if hb : b = y then True else if ha : a = y then False else Q.le (mkComplPt ha) (mkComplPt hb)
  { le := rel
    lt := fun a b => rel a b ∧ ¬ rel b a
    le_refl := fun a => by dsimp only [rel]; by_cases ha : a = y <;> simp [ha]
    le_trans := fun a b c hab hbc => by
      dsimp only [rel] at hab hbc ⊢
      by_cases hc : c = y <;> by_cases hb : b = y <;> by_cases ha : a = y <;>
        simp only [ha, hb, hc, ↓reduceDIte] at hab hbc ⊢
      exact Q.le_trans _ _ _ hab hbc
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_antisymm := fun a b hab hba => by
      dsimp only [rel] at hab hba
      by_cases ha : a = y <;> by_cases hb : b = y <;> simp only [ha, hb, ↓reduceDIte] at hab hba
      · exact ha.trans hb.symm
      · exact congrArg ComplSet.val (Q.le_antisymm _ _ hab hba) }

private def cardOneEquiv {N : ℕ} (y : Fin N) :
    { P : PartialOrder (Fin N) // maxElems P = {y} } ≃ PartialOrder (ComplPt y) where
  toFun Ph := pullPO ComplSet.val (fun _ _ => complSet_ext) Ph.1
  invFun Q :=
    ⟨mkPartialOrderCardOne y Q, by
      ext z; rw [mem_maxElems, Finset.mem_singleton]
      refine ⟨fun hz => hz y (by change (if _ : y = y then True else _); simp), ?_⟩
      intro hzy w hzw; rw [hzy] at hzw ⊢
      change (if hw : w = y then True else if _ : y = y then False else _) at hzw
      by_cases hw : w = y <;> simp only [hw, ↓reduceDIte] at hzw; exact hw.symm⟩
  left_inv Ph := by
    rcases Ph with ⟨P, hmax⟩
    apply Subtype.ext; apply PartialOrder.ext; intro a b
    change (if hb : b = y then True else if ha : a = y then False else P.le a b) ↔ P.le a b
    by_cases hb : b = y
    · rw [hb]; simp only [↓reduceDIte, true_iff]
      obtain ⟨m, hm, ham⟩ := exists_le_maxElems P a
      rw [hmax, Finset.mem_singleton] at hm; exact hm ▸ ham
    · by_cases ha : a = y <;> simp only [ha, hb, ↓reduceDIte]
      have hym : y ∈ maxElems P := hmax ▸ Finset.mem_singleton_self y
      exact ⟨False.elim, fun h => hb (mem_maxElems.mp hym b h).symm⟩
  right_inv Q := PartialOrder.ext fun a b => by
    change (if hb : b.val = y then True else if ha : a.val = y then False else _) ↔ Q.le a b
    simp [complPt_ne a, complPt_ne b]; rfl

/-- The number of partial orders on `Fin N` with a unique maximal element equals
`N * posetCount (N - 1)`. -/
theorem card_filter_card_maxElems_eq_one (N : ℕ) :
    (Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = 1).card =
      N * posetCount (N - 1) := by
  simpa [Nat.choose_one_right] using card_filter_card_maxElems_eq (N := N) (k := 1) fun K hK => by
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hK).2
    rw [Nat.card_congr (cardOneEquiv y), natCard_partialOrder_complPt]

private inductive MaxTwoZone : Type | isX | isY | down | up | incomp deriving DecidableEq

private noncomputable def classifyQ {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) (a : Fin N) : MaxTwoZone :=
  let _ := Classical.propDecidable
  if ha : a = x then .isX else if a = y then .isY
  else if Q.le (mkComplPt ha) (mkComplPt hxy.symm) then .down
  else if Q.le (mkComplPt hxy.symm) (mkComplPt ha) then .up else .incomp

private noncomputable def classifyP {N : ℕ} (P : PartialOrder (Fin N)) (x y a : Fin N) :
    MaxTwoZone :=
  let _ := Classical.propDecidable
  if a = x then .isX else if a = y then .isY
  else if P.le a x then (if P.le a y then .incomp else .down) else .up

private theorem classifyQ_isX {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} : classifyQ hxy Q a = .isX ↔ a = x := by
  unfold classifyQ; split_ifs <;> simp_all

private theorem classifyQ_isY {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} : classifyQ hxy Q a = .isY ↔ a = y := by
  unfold classifyQ; split_ifs <;> simp_all

private theorem classifyQ_ne_y {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} (h : classifyQ hxy Q a ≠ .isY) : a ≠ y :=
  fun hay => h ((classifyQ_isY hxy Q).mpr hay)

private theorem classifyQ_down {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} (ha : a ≠ x) (hay : a ≠ y) :
    classifyQ hxy Q a = .down ↔ Q.le (mkComplPt ha) (mkComplPt hxy.symm) := by
  unfold classifyQ; simp only [ha, ↓reduceDIte, hay, ↓reduceIte]; split_ifs <;> simp_all

private theorem classifyQ_up {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} (ha : a ≠ x) (hay : a ≠ y) :
    classifyQ hxy Q a = .up ↔ Q.le (mkComplPt hxy.symm) (mkComplPt ha) := by
  unfold classifyQ; simp only [ha, ↓reduceDIte, hay, ↓reduceIte]
  split_ifs with h1 h2
  · exact ⟨fun h => (by cases h), fun h3 => absurd (congrArg ComplSet.val
      (Q.le_antisymm _ _ h1 h3)) hay⟩
  · simp [h2]
  · simp [h2]

private theorem classifyQ_incomp {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a : Fin N} (ha : a ≠ x) (hay : a ≠ y) :
    classifyQ hxy Q a = .incomp ↔
      ¬ Q.le (mkComplPt ha) (mkComplPt hxy.symm) ∧
        ¬ Q.le (mkComplPt hxy.symm) (mkComplPt ha) := by
  unfold classifyQ; simp only [ha, ↓reduceDIte, hay, ↓reduceIte]; split_ifs <;> simp_all

private theorem classifyP_isX {N : ℕ} (P : PartialOrder (Fin N)) (x y a : Fin N) :
    classifyP P x y a = .isX ↔ a = x := by
  unfold classifyP; split_ifs <;> simp_all

private theorem classifyP_isY {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) {a : Fin N} : classifyP P x y a = .isY ↔ a = y := by
  unfold classifyP; split_ifs <;> simp_all

private theorem classifyP_ne_y {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) {a : Fin N} (h : classifyP P x y a ≠ .isY) : a ≠ y :=
  fun hay => h ((classifyP_isY hxy P).mpr hay)

private def qLe {N : ℕ} {x : Fin N} (Q : PartialOrder (ComplPt x)) (a b : Fin N) : Prop :=
  ∃ (ha : a ≠ x) (hb : b ≠ x), Q.le (mkComplPt ha) (mkComplPt hb)

private theorem qLe_iff {N : ℕ} {x : Fin N} (Q : PartialOrder (ComplPt x))
    {a b : Fin N} (ha : a ≠ x) (hb : b ≠ x) :
    qLe Q a b ↔ Q.le (mkComplPt ha) (mkComplPt hb) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ha, hb, h⟩⟩

private theorem qLe_trans {N : ℕ} {x : Fin N} {Q : PartialOrder (ComplPt x)}
    {a b c : Fin N} (hab : qLe Q a b) (hbc : qLe Q b c) : qLe Q a c :=
  ⟨hab.1, hbc.2.1, Q.le_trans _ _ _ hab.2.2 hbc.2.2⟩

private theorem qLe_antisymm {N : ℕ} {x : Fin N} {Q : PartialOrder (ComplPt x)}
    {a b : Fin N} (hab : qLe Q a b) (hba : qLe Q b a) : a = b :=
  congrArg ComplSet.val (Q.le_antisymm _ _ hab.2.2 hba.2.2)

private noncomputable def phiRel {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) (a b : Fin N) : Prop :=
  match classifyQ hxy Q a, classifyQ hxy Q b with
  | .isX, .isX | .isY, .isY | .down, .isX | .incomp, .isX
  | .up, .isY | .incomp, .isY => True
  | .down, .down | .up, .up | .incomp, .incomp | .incomp, .up => qLe Q a b
  | .incomp, .down => ¬ qLe Q b a
  | _, _ => False

private theorem phiRel_refl {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) (a : Fin N) : phiRel hxy Q a a := by
  dsimp only [phiRel]
  cases hza : classifyQ hxy Q a with
  | isX | isY => trivial
  | down | up | incomp =>
    exact ⟨fun ha => (by rw [(classifyQ_isX hxy Q).mpr ha] at hza; cases hza), _, Q.le_refl _⟩

private theorem phiRel_antisymm {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a b : Fin N}
    (hab : phiRel hxy Q a b) (hba : phiRel hxy Q b a) : a = b := by
  dsimp only [phiRel] at hab hba
  cases hza : classifyQ hxy Q a <;> cases hzb : classifyQ hxy Q b <;>
    rw [hza, hzb] at hab hba <;> dsimp only at hab hba
  · exact ((classifyQ_isX hxy Q).mp hza).trans ((classifyQ_isX hxy Q).mp hzb).symm
  · exact ((classifyQ_isY hxy Q).mp hza).trans ((classifyQ_isY hxy Q).mp hzb).symm
  · exact qLe_antisymm hab hba
  · exact qLe_antisymm hab hba
  · exact qLe_antisymm hab hba

private theorem phiRel_trans {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) {a b c : Fin N}
    (hab : phiRel hxy Q a b) (hbc : phiRel hxy Q b c) : phiRel hxy Q a c := by
  dsimp only [phiRel] at hab hbc ⊢
  cases hzb : classifyQ hxy Q b <;> rw [hzb] at hab hbc
  · cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
    cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab ⊢
  · cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
    cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab ⊢
  · cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab
    · cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
      · trivial
      · exact qLe_trans hab hbc
    · cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
      · trivial
      · exact fun h => hab (qLe_trans hbc h)
  · cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
    · cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab <;> trivial
    · cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab <;>
        exact qLe_trans hab hbc
  · cases hza : classifyQ hxy Q a <;> rw [hza] at hab <;> dsimp only at hab
    cases hzc : classifyQ hxy Q c <;> rw [hzc] at hbc <;> dsimp only at hbc
    · trivial
    · trivial
    · exact fun h => hbc (qLe_trans h hab)
    · exact qLe_trans hab hbc
    · exact qLe_trans hab hbc

@[instance_reducible]
private noncomputable def mkPhi {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) : PartialOrder (Fin N) where
  le := phiRel hxy Q
  lt := fun a b => phiRel hxy Q a b ∧ ¬ phiRel hxy Q b a
  le_refl := phiRel_refl hxy Q
  le_trans := fun _ _ _ => phiRel_trans hxy Q
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_antisymm := fun _ _ => phiRel_antisymm hxy Q

private theorem maxElems_mkPhi {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) : maxElems (mkPhi hxy Q) = {x, y} := by
  ext a; rw [mem_maxElems, Finset.mem_insert, Finset.mem_singleton]
  have hxz : classifyQ hxy Q x = .isX := (classifyQ_isX hxy Q).mpr rfl
  have hyz : classifyQ hxy Q y = .isY := (classifyQ_isY hxy Q).mpr rfl
  refine ⟨fun ha => ?_, fun h b hab => ?_⟩
  · cases hza : classifyQ hxy Q a with
    | isX => exact Or.inl ((classifyQ_isX hxy Q).mp hza)
    | isY => exact Or.inr ((classifyQ_isY hxy Q).mp hza)
    | down | incomp => exact Or.inl (ha x (by change phiRel hxy Q a x; simp [phiRel, hza, hxz]))
    | up => exact Or.inr (ha y (by change phiRel hxy Q a y; simp [phiRel, hza, hyz]))
  · rcases h with rfl | rfl
    · change phiRel hxy Q a b at hab; dsimp only [phiRel] at hab; rw [hxz] at hab
      cases hzb : classifyQ hxy Q b <;> rw [hzb] at hab <;> dsimp only at hab
      exact ((classifyQ_isX hxy Q).mp hzb).symm
    · change phiRel hxy Q a b at hab; dsimp only [phiRel] at hab; rw [hyz] at hab
      cases hzb : classifyQ hxy Q b <;> rw [hzb] at hab <;> dsimp only at hab
      exact ((classifyQ_isY hxy Q).mp hzb).symm

private noncomputable def psiRel {N : ℕ} (P : PartialOrder (Fin N)) (x y : Fin N)
    (a b : ComplPt x) : Prop :=
  match classifyP P x y a.val, classifyP P x y b.val with
  | .isY, .isY | .isY, .up | .down, .isY | .down, .up => True
  | .down, .down | .up, .up | .incomp, .incomp | .incomp, .up => P.le a.val b.val
  | .down, .incomp => ¬ P.le b.val a.val
  | _, _ => False

private theorem psiRel_refl {N : ℕ} (P : PartialOrder (Fin N)) (x y : Fin N)
    (a : ComplPt x) : psiRel P x y a a := by
  dsimp only [psiRel]
  cases hza : classifyP P x y a.val with
  | isX => exact absurd ((classifyP_isX P x y a.val).mp hza) (complPt_ne a)
  | isY => trivial
  | down | up | incomp => exact P.le_refl a.val

private theorem psiRel_antisymm {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) {a b : ComplPt x}
    (hab : psiRel P x y a b) (hba : psiRel P x y b a) : a = b := by
  dsimp only [psiRel] at hab hba
  cases hza : classifyP P x y a.val <;> cases hzb : classifyP P x y b.val <;>
    rw [hza, hzb] at hab hba <;> dsimp only at hab hba
  · exact complSet_ext (((classifyP_isY hxy P).mp hza).trans
      ((classifyP_isY hxy P).mp hzb).symm)
  · exact complSet_ext (P.le_antisymm _ _ hab hba)
  · exact complSet_ext (P.le_antisymm _ _ hab hba)
  · exact complSet_ext (P.le_antisymm _ _ hab hba)

private theorem psiRel_trans {N : ℕ} (P : PartialOrder (Fin N)) (x y : Fin N)
    {a b c : ComplPt x} (hab : psiRel P x y a b) (hbc : psiRel P x y b c) :
    psiRel P x y a c := by
  dsimp only [psiRel] at hab hbc ⊢
  cases hzb : classifyP P x y b.val
  · exact absurd ((classifyP_isX P x y b.val).mp hzb) (complPt_ne b)
  · rw [hzb] at hab hbc
    cases hza : classifyP P x y a.val <;> rw [hza] at hab <;> dsimp only at hab
    all_goals cases hzc : classifyP P x y c.val <;> rw [hzc] at hbc <;> dsimp only at hbc
    all_goals trivial
  · rw [hzb] at hab hbc
    cases hza : classifyP P x y a.val <;> rw [hza] at hab <;> dsimp only at hab
    cases hzc : classifyP P x y c.val <;> rw [hzc] at hbc <;> dsimp only at hbc
    · trivial
    · exact P.le_trans _ _ _ hab hbc
    · trivial
    · exact fun h => hbc (P.le_trans _ _ _ h hab)
  · rw [hzb] at hab hbc
    cases hzc : classifyP P x y c.val <;> rw [hzc] at hbc <;> dsimp only at hbc
    cases hza : classifyP P x y a.val <;> rw [hza] at hab <;> dsimp only at hab
    · trivial
    · trivial
    · exact P.le_trans _ _ _ hab hbc
    · exact P.le_trans _ _ _ hab hbc
  · rw [hzb] at hab hbc
    cases hza : classifyP P x y a.val <;> rw [hza] at hab <;> dsimp only at hab
    all_goals cases hzc : classifyP P x y c.val <;> rw [hzc] at hbc <;> dsimp only at hbc
    · trivial
    · exact fun h => hab (P.le_trans _ _ _ hbc h)
    · exact P.le_trans _ _ _ hab hbc
    · exact P.le_trans _ _ _ hab hbc

@[instance_reducible]
private noncomputable def mkPsi {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) : PartialOrder (ComplPt x) where
  le := psiRel P x y
  lt := fun a b => psiRel P x y a b ∧ ¬ psiRel P x y b a
  le_refl := psiRel_refl P x y
  le_trans := fun _ _ _ => psiRel_trans P x y
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_antisymm := fun _ _ => psiRel_antisymm hxy P

private theorem classifyP_mkPhi {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) (a : Fin N) :
    classifyP (mkPhi hxy Q) x y a = classifyQ hxy Q a := by
  by_cases ha : a = x
  · rw [ha, (classifyQ_isX hxy Q).mpr rfl, (classifyP_isX _ x y x).mpr rfl]
  · by_cases hay : a = y
    · rw [hay, (classifyQ_isY hxy Q).mpr rfl, (classifyP_isY hxy _).mpr rfl]
    · have hxz : classifyQ hxy Q x = .isX := (classifyQ_isX hxy Q).mpr rfl
      have hyz : classifyQ hxy Q y = .isY := (classifyQ_isY hxy Q).mpr rfl
      unfold classifyP; simp only [ha, ↓reduceIte, hay]
      cases hza : classifyQ hxy Q a with
      | isX => exact absurd ((classifyQ_isX hxy Q).mp hza) ha
      | isY => exact absurd ((classifyQ_isY hxy Q).mp hza) hay
      | down =>
        have h1 : (mkPhi hxy Q).le a x := by change phiRel hxy Q a x; simp [phiRel, hza, hxz]
        have h2 : ¬ (mkPhi hxy Q).le a y := by change ¬ phiRel hxy Q a y; simp [phiRel, hza, hyz]
        simp [h1, h2]
      | up =>
        have h1 : ¬ (mkPhi hxy Q).le a x := by change ¬ phiRel hxy Q a x; simp [phiRel, hza, hxz]
        simp [h1]
      | incomp =>
        have h1 : (mkPhi hxy Q).le a x := by change phiRel hxy Q a x; simp [phiRel, hza, hxz]
        have h2 : (mkPhi hxy Q).le a y := by change phiRel hxy Q a y; simp [phiRel, hza, hyz]
        simp [h1, h2]

private theorem classifyQ_mkPsi {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) (a : Fin N) :
    classifyQ hxy (mkPsi hxy P) a = classifyP P x y a := by
  by_cases ha : a = x
  · rw [ha, (classifyQ_isX hxy _).mpr rfl, (classifyP_isX P x y x).mpr rfl]
  · by_cases hay : a = y
    · rw [hay, (classifyQ_isY hxy _).mpr rfl, (classifyP_isY hxy P).mpr rfl]
    · classical
      have hyp : classifyP P x y y = .isY := (classifyP_isY hxy P).mpr rfl
      have hneX : classifyP P x y a ≠ .isX := fun h => ha ((classifyP_isX P x y a).mp h)
      have hneY : classifyP P x y a ≠ .isY := fun h => hay ((classifyP_isY hxy P).mp h)
      unfold classifyQ; simp only [ha, ↓reduceDIte, hay, ↓reduceIte]
      change (if psiRel P x y (mkComplPt ha) (mkComplPt hxy.symm) then MaxTwoZone.down
        else if psiRel P x y (mkComplPt hxy.symm) (mkComplPt ha) then MaxTwoZone.up
        else MaxTwoZone.incomp) = _
      dsimp only [psiRel, mkComplPt]; simp only [hyp]
      cases hpa : classifyP P x y a with
      | isX => exact absurd hpa hneX
      | isY => exact absurd hpa hneY
      | down | up | incomp => simp

private theorem psi_phi_eq {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (Q : PartialOrder (ComplPt x)) : mkPsi hxy (mkPhi hxy Q) = Q := by
  apply PartialOrder.ext; intro a b
  change psiRel (mkPhi hxy Q) x y a b ↔ Q.le a b
  dsimp only [psiRel]; rw [classifyP_mkPhi hxy Q a.val, classifyP_mkPhi hxy Q b.val]
  have hy' : ∀ {c : ComplPt x}, classifyQ hxy Q c.val = .isY → c = mkComplPt hxy.symm :=
    fun hc => complSet_ext ((classifyQ_isY hxy Q).mp hc)
  have hD : ∀ {c : ComplPt x}, classifyQ hxy Q c.val = .down → Q.le c (mkComplPt hxy.symm) :=
    fun {c} hc =>
      (classifyQ_down hxy Q (complPt_ne c) (classifyQ_ne_y hxy Q (by rw [hc]; decide))).mp hc
  have hU : ∀ {c : ComplPt x}, classifyQ hxy Q c.val = .up → Q.le (mkComplPt hxy.symm) c :=
    fun {c} hc =>
      (classifyQ_up hxy Q (complPt_ne c) (classifyQ_ne_y hxy Q (by rw [hc]; decide))).mp hc
  have hI : ∀ {c : ComplPt x}, classifyQ hxy Q c.val = .incomp →
      ¬ Q.le c (mkComplPt hxy.symm) ∧ ¬ Q.le (mkComplPt hxy.symm) c := fun {c} hc =>
    (classifyQ_incomp hxy Q (complPt_ne c) (classifyQ_ne_y hxy Q (by rw [hc]; decide))).mp hc
  have hq : ∀ {u v : ComplPt x}, qLe Q u.val v.val ↔ Q.le u v := fun {u v} =>
    qLe_iff Q (complPt_ne u) (complPt_ne v)
  cases hza : classifyQ hxy Q a.val <;> cases hzb : classifyQ hxy Q b.val
  all_goals try exact absurd ((classifyQ_isX hxy Q).mp hza) (complPt_ne a)
  all_goals try exact absurd ((classifyQ_isX hxy Q).mp hzb) (complPt_ne b)
  · rw [hy' hza, hy' hzb]; simp
  · refine ⟨False.elim, fun hab => (classifyQ_ne_y hxy Q (by rw [hzb]; decide))
      (congrArg ComplSet.val (Q.le_antisymm _ _ (hy' hza ▸ hab) (hD hzb))).symm⟩
  · rw [hy' hza]; simpa using hU hzb
  · exact ⟨False.elim, fun hab => (hI hzb).2 (hy' hza ▸ hab)⟩
  · rw [hy' hzb]; simpa using hD hza
  · change phiRel hxy Q a.val b.val ↔ Q.le a b; dsimp only [phiRel]; rw [hza, hzb]; exact hq
  · simpa using Q.le_trans _ _ _ (hD hza) (hU hzb)
  · change ¬ phiRel hxy Q b.val a.val ↔ Q.le a b
    dsimp only [phiRel]; rw [hzb, hza]; dsimp only; rw [not_not]; exact hq
  · refine ⟨False.elim, fun hab => (classifyQ_ne_y hxy Q (by rw [hza]; decide))
      (congrArg ComplSet.val (Q.le_antisymm _ _ (hy' hzb ▸ hab) (hU hza)))⟩
  · refine ⟨False.elim, fun hab => (classifyQ_ne_y hxy Q (by rw [hzb]; decide))
      (congrArg ComplSet.val (Q.le_antisymm _ _ (hD hzb) (Q.le_trans _ _ _ (hU hza) hab)))⟩
  · change phiRel hxy Q a.val b.val ↔ Q.le a b; dsimp only [phiRel]; rw [hza, hzb]; exact hq
  · exact ⟨False.elim, fun hab => (hI hzb).2 (Q.le_trans _ _ _ (hU hza) hab)⟩
  · exact ⟨False.elim, fun hab => (hI hza).1 (hy' hzb ▸ hab)⟩
  · exact ⟨False.elim, fun hab => (hI hza).1 (Q.le_trans _ _ _ hab (hD hzb))⟩
  · change phiRel hxy Q a.val b.val ↔ Q.le a b; dsimp only [phiRel]; rw [hza, hzb]; exact hq
  · change phiRel hxy Q a.val b.val ↔ Q.le a b; dsimp only [phiRel]; rw [hza, hzb]; exact hq

private theorem phi_psi_eq {N : ℕ} {x y : Fin N} (hxy : x ≠ y)
    (P : PartialOrder (Fin N)) (hmax : maxElems P = {x, y}) :
    mkPhi hxy (mkPsi hxy P) = P := by
  apply PartialOrder.ext; intro a b
  change phiRel hxy (mkPsi hxy P) a b ↔ P.le a b
  dsimp only [phiRel]; rw [classifyQ_mkPsi hxy P a, classifyQ_mkPsi hxy P b]
  have hxmax : x ∈ maxElems P := hmax ▸ by simp
  have hymax : y ∈ maxElems P := hmax ▸ by simp
  have hx_iff : ∀ {c : Fin N}, P.le x c ↔ c = x := fun {c} =>
    ⟨fun h => (mem_maxElems.mp hxmax c h).symm, fun h => h ▸ P.le_refl x⟩
  have hy_iff : ∀ {c : Fin N}, P.le y c ↔ c = y := fun {c} =>
    ⟨fun h => (mem_maxElems.mp hymax c h).symm, fun h => h ▸ P.le_refl y⟩
  have hle_xy : ∀ c : Fin N, P.le c x ∨ P.le c y := fun c => by
    obtain ⟨m, hm, hcm⟩ := exists_le_maxElems P c
    rw [hmax, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> [exact Or.inl hcm; exact Or.inr hcm]
  by_cases ha : a = x
  · rw [ha, (classifyP_isX P x y x).mpr rfl, hx_iff]
    cases hzb : classifyP P x y b <;> dsimp only
    · exact ⟨fun _ => (classifyP_isX P x y b).mp hzb, fun _ => trivial⟩
    all_goals exact ⟨False.elim, fun h => by rw [(classifyP_isX P x y b).mpr h] at hzb; cases hzb⟩
  · by_cases hb : b = x
    · rw [hb, (classifyP_isX P x y x).mpr rfl]; unfold classifyP
      by_cases hay : a = y
      · rw [hay, ite_eq_right (fun h => hxy.symm h), ite_eq_left rfl]
        exact ⟨False.elim, fun h => hxy.symm (hy_iff.mp h).symm⟩
      · simp only [ha, hay, ↓reduceIte]
        by_cases hax : P.le a x <;> [by_cases hay' : P.le a y <;> simp [hax, hay']; simp [hax]]
    · have ha' : classifyP P x y a ≠ .isX := fun h => ha ((classifyP_isX P x y a).mp h)
      have hb' : classifyP P x y b ≠ .isX := fun h => hb ((classifyP_isX P x y b).mp h)
      have hD : ∀ {c : Fin N}, c ≠ x → classifyP P x y c = .down → P.le c x ∧ ¬ P.le c y :=
        fun {c} hcx hcp => by
          have hcy := classifyP_ne_y hxy P (by rw [hcp]; decide)
          unfold classifyP at hcp; simp only [hcx, hcy, ↓reduceIte] at hcp
          split_ifs at hcp with h1 h2; exact ⟨h1, h2⟩
      have hU : ∀ {c : Fin N}, c ≠ x → classifyP P x y c = .up → ¬ P.le c x ∧ P.le c y :=
        fun {c} hcx hcp => by
          have hcy := classifyP_ne_y hxy P (by rw [hcp]; decide)
          unfold classifyP at hcp; simp only [hcx, hcy, ↓reduceIte] at hcp
          split_ifs at hcp with h1 _; exact ⟨h1, (hle_xy c).resolve_left h1⟩
      have hI : ∀ {c : Fin N}, c ≠ x → classifyP P x y c = .incomp → P.le c x ∧ P.le c y :=
        fun {c} hcx hcp => by
          have hcy := classifyP_ne_y hxy P (by rw [hcp]; decide)
          unfold classifyP at hcp; simp only [hcx, hcy, ↓reduceIte] at hcp
          split_ifs at hcp with h1 h2; exact ⟨h1, h2⟩
      have hPsi : ∀ {c d : Fin N} (hc : c ≠ x) (hd : d ≠ x),
          qLe (mkPsi hxy P) c d ↔ psiRel P x y (mkComplPt hc) (mkComplPt hd) :=
        fun hc hd => qLe_iff (mkPsi hxy P) hc hd
      cases hza : classifyP P x y a <;> cases hzb : classifyP P x y b <;>
        first
          | exact absurd hza ha'
          | exact absurd hzb hb'
          | (dsimp only; rw [(classifyP_isY hxy P).mp hza, (classifyP_isY hxy P).mp hzb]; simp)
          | (dsimp only; rw [(classifyP_isY hxy P).mp hza, hy_iff];
              simpa using classifyP_ne_y hxy P (by rw [hzb]; decide))
          | (dsimp only; rw [(classifyP_isY hxy P).mp hzb]; simp [(hD ha hza).2])
          | (dsimp only; rw [(classifyP_isY hxy P).mp hzb]; simp [(hU ha hza).2])
          | (dsimp only; rw [(classifyP_isY hxy P).mp hzb]; simp [(hI ha hza).2])
          | (rw [hPsi ha hb]; dsimp only [psiRel, mkComplPt]; rw [hza, hzb])
          | (rw [hPsi hb ha]; dsimp only [psiRel, mkComplPt]; rw [hzb, hza]; simp)
          | exact ⟨False.elim, fun hab => (hD ha hza).2 (P.le_trans a b y hab (hU hb hzb).2)⟩
          | exact ⟨False.elim, fun hab => (hD ha hza).2 (P.le_trans a b y hab (hI hb hzb).2)⟩
          | exact ⟨False.elim, fun hab => (hU ha hza).1 (P.le_trans a b x hab (hD hb hzb).1)⟩
          | exact ⟨False.elim, fun hab => (hU ha hza).1 (P.le_trans a b x hab (hI hb hzb).1)⟩

private noncomputable def cardTwoEquiv {N : ℕ} {x y : Fin N} (hxy : x ≠ y) :
    { P : PartialOrder (Fin N) // maxElems P = {x, y} } ≃ PartialOrder (ComplPt x) where
  toFun Ph := mkPsi hxy Ph.1
  invFun Q := ⟨mkPhi hxy Q, maxElems_mkPhi hxy Q⟩
  left_inv Ph := Subtype.ext (phi_psi_eq hxy Ph.1 Ph.2)
  right_inv Q := psi_phi_eq hxy Q

/-- The number of partial orders on `Fin N` with exactly two maximal elements equals
`N.choose 2 * posetCount (N - 1)`. -/
theorem card_filter_card_maxElems_eq_two (N : ℕ) :
    (Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = 2).card =
      N.choose 2 * posetCount (N - 1) :=
  card_filter_card_maxElems_eq (N := N) (k := 2) fun K hK => by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hK).2
    rw [Nat.card_congr (cardTwoEquiv hxy), natCard_partialOrder_complPt]

end CardOneTwo

/-! ### The Erné–Stege Moment Reduction and `N = 19` Specialization -/

section Reduction

/-- The Erné–Stege moment reduction (`eq:reduction`) for all `N ≥ 1`:
`P(N) = choose (N + 1) 2 * P(N - 1) - ∑ m < N - 2, (-1)^(N-m) * choose (N-1-m) 2 * ...`. -/
theorem posetCount_erneStege_reduction {N : ℕ} (hN : 1 ≤ N) :
    (posetCount N : ℤ) =
      (((N + 1).choose 2 : ℕ) : ℤ) * (posetCount (N - 1) : ℤ) -
        ∑ m ∈ Finset.range (N - 2), (-1 : ℤ) ^ (N - m) *
          ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
            (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ))) := by
  classical
  let S₁ := Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = 1
  let S₂ := Finset.univ.filter fun P : PartialOrder (Fin N) => (maxElems P).card = 2
  let S₃ := Finset.univ.filter fun P : PartialOrder (Fin N) => 3 ≤ (maxElems P).card
  have hunion : (Finset.univ : Finset (PartialOrder (Fin N))) = S₁ ∪ (S₂ ∪ S₃) := by
    ext P; simp only [S₁, S₂, S₃, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    have hpos : 1 ≤ (maxElems P).card := Finset.Nonempty.card_pos (maxElems_nonempty hN P); omega
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun P h2 h3 => by
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3; omega
  have hd123 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun P h1 h23 => by
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h23; omega
  have hposet : posetCount N = S₁.card + S₂.card + S₃.card := by
    rw [posetCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ, hunion,
      Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd23, add_assoc]
  have h1 : (S₁.card : ℤ) = (N : ℤ) * (posetCount (N - 1) : ℤ) := by
    exact_mod_cast card_filter_card_maxElems_eq_one N
  have h2 : (S₂.card : ℤ) = ((N.choose 2 : ℕ) : ℤ) * (posetCount (N - 1) : ℤ) := by
    exact_mod_cast card_filter_card_maxElems_eq_two N
  have h3 : (S₃.card : ℤ) = - ∑ m ∈ Finset.range (N - 2), (-1 : ℤ) ^ (N - m) *
      ((((N - 1 - m).choose 2 : ℕ) : ℤ) *
        (((N.choose m : ℕ) : ℤ) * (moment m (N - m) : ℤ))) :=
    card_filter_three_le_card_maxElems N
  have hchoose : (N + 1).choose 2 = N + N.choose 2 := by
    have hp := Nat.choose_succ_succ N 1; rw [Nat.choose_one_right] at hp; exact hp
  have hposetZ : (posetCount N : ℤ) = (S₁.card : ℤ) + (S₂.card : ℤ) + (S₃.card : ℤ) := by
    exact_mod_cast hposet
  rw [hposetZ, h1, h2, h3, hchoose]; push_cast; ring

/-- The gathered supporting constant `A` (`eq:Adef`) absorbing `190 * P(18)` and all diagonal
moments up to `m = 14`. -/
noncomputable def exactA19 : ℤ :=
  190 * (posetCount 18 : ℤ) -
    ∑ m ∈ Finset.range 15, (-1 : ℤ) ^ (19 - m) *
      ((((18 - m).choose 2 : ℕ) : ℤ) *
        ((((19 : ℕ).choose m : ℕ) : ℤ) * (moment m (19 - m) : ℤ)))

/-- Definitional unfolding of `exactA19`. -/
theorem exactA19_def :
    exactA19 =
      190 * (posetCount 18 : ℤ) -
        ∑ m ∈ Finset.range 15, (-1 : ℤ) ^ (19 - m) *
          ((((18 - m).choose 2 : ℕ) : ℤ) *
            ((((19 : ℕ).choose m : ℕ) : ℤ) * (moment m (19 - m) : ℤ))) := by
  rfl

/-- Full expanded Erné–Stege identity for `P(19)` (`eq:p19full`). -/
theorem posetCount_19_eq_full :
    (posetCount 19 : ℤ) =
      190 * (posetCount 18 : ℤ) + 969 * (moment 16 3 : ℤ) - 11628 * (moment 15 4 : ℤ) -
        ∑ m ∈ Finset.range 15, (-1 : ℤ) ^ (19 - m) *
          ((((18 - m).choose 2 : ℕ) : ℤ) *
            ((((19 : ℕ).choose m : ℕ) : ℤ) * (moment m (19 - m) : ℤ))) := by
  rw [posetCount_erneStege_reduction (N := 19) (by omega)]
  have h20 : (((19 + 1).choose 2 : ℕ) : ℤ) = 190 := by decide
  have hc15 : (-1 : ℤ) ^ (19 - 15) *
      ((((19 - 1 - 15).choose 2 : ℕ) : ℤ) * (((19 : ℕ).choose 15 : ℕ) : ℤ)) = 11628 := by decide
  have hc16 : (-1 : ℤ) ^ (19 - 16) *
      ((((19 - 1 - 16).choose 2 : ℕ) : ℤ) * (((19 : ℕ).choose 16 : ℕ) : ℤ)) = -969 := by decide
  have hassoc : ∀ a b c d : ℤ, a * (b * (c * d)) = (a * (b * c)) * d := fun _ _ _ _ => by ring
  have h15 : (-1 : ℤ) ^ (19 - 15) * ((((19 - 1 - 15).choose 2 : ℕ) : ℤ) *
      ((((19 : ℕ).choose 15 : ℕ) : ℤ) * (moment 15 (19 - 15) : ℤ))) =
      11628 * (moment 15 4 : ℤ) := by
    rw [hassoc, hc15]
  have h16 : (-1 : ℤ) ^ (19 - 16) * ((((19 - 1 - 16).choose 2 : ℕ) : ℤ) *
      ((((19 : ℕ).choose 16 : ℕ) : ℤ) * (moment 16 (19 - 16) : ℤ))) =
      -969 * (moment 16 3 : ℤ) := by
    rw [hassoc, hc16]
  rw [h20, show (19 - 1 : ℕ) = 18 from rfl, show (19 - 2 : ℕ) = 15 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, h15, h16]
  ring

/-- Simplified `N = 19` Erné–Stege formula in terms of `exactA19` (`eq:p19`). -/
theorem posetCount_19_eq :
    (posetCount 19 : ℤ) = exactA19 - 11628 * (moment 15 4 : ℤ) + 969 * (moment 16 3 : ℤ) := by
  rw [exactA19_def, posetCount_19_eq_full]; ring

end Reduction

end

end Papers.arxiv_2606_31526
