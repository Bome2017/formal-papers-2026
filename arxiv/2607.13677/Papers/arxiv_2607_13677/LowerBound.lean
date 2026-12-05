module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.Defs
public import Papers.arxiv_2607_13677.YesNoGraphs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: $\Omega(\log n)$-Bit Lower Bound for Planar Connectivity Certification

Formalizes Section 3 (`thm: k-conn-lower-planar`, `main.tex:203-238`): for every integer
`3 ≤ k ≤ 5` and every polynomial identifier exponent `2 ≤ idExp`, certifying
`k`-edge-connectivity and certifying `k`-vertex-connectivity on planar graphs (`IsWagnerPlanar`)
both require `Ω(log n)` bits.

## Main results

- `thm_k_conn_lower_planar`: quantitative bound `Nat.log 2 (8 * L + 2) ≤ 20 * size (8 * L + 2) + 22`
  for all `L ≥ 8` and `3 ≤ k ≤ 5`.
- `thm_k_conn_lower_planar_not_little_o`: asymptotic `¬ o(log n)` impossibility corollary.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Monochromatic `2 × 2 × 2` Cube Lemma and Bit-String Encoding -/

section PigeonholeCube

/-- Inject bit-strings of length `≤ s` into `Fin (2 ^ (s + 1))` by prefixing a leading `1`-bit. -/
private def bitsCode : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * bitsCode bs + if b then 1 else 0

private lemma bitsCode_lt (bs : List Bool) : bitsCode bs < 2 ^ (bs.length + 1) := by
  induction bs with
  | nil => simp [bitsCode]
  | cons b bs ih =>
    simp only [bitsCode, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma bitsCode_pos (bs : List Bool) : 1 ≤ bitsCode bs := by
  induction bs with
  | nil => simp [bitsCode]
  | cons _ _ ih => simp only [bitsCode]; split_ifs <;> omega

private lemma bitsCode_injective : Function.Injective bitsCode := by
  intro a
  induction a with
  | nil =>
    intro b hb
    cases b with
    | nil => rfl
    | cons c cs =>
      have hpos := bitsCode_pos cs
      simp only [bitsCode] at hb
      cases c <;> simp at hb <;> omega
  | cons a as ih =>
    intro b hb
    cases b with
    | nil =>
      have hpos := bitsCode_pos as
      simp only [bitsCode] at hb
      cases a <;> simp at hb; omega
    | cons c cs =>
      simp only [bitsCode] at hb
      have hac : a = c := by cases a <;> cases c <;> simp at hb ⊢ <;> omega
      subst hac
      have htl : bitsCode as = bitsCode cs := by cases a <;> simp at hb <;> omega
      rw [ih htl]

/-- Double-counting lemma: if a bipartite relation `R : U → V → Prop` has `E ≥ 2 * |V|` edges and
`0 < |V|`, then some distinct pair `u₁ ≠ u₂` satisfies
`E ^ 2 ≤ 2 * |V| * |U| ^ 2 * #{v : R u₁ v ∧ R u₂ v}`. -/
private lemma exists_ne_pair_common_ge {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) [DecidableRel R] (hV : 0 < Fintype.card V)
    (hE : 2 * Fintype.card V ≤ ∑ v : V, (Finset.univ.filter fun u : U ↦ R u v).card) :
    ∃ u₁ u₂ : U, u₁ ≠ u₂ ∧
      (∑ v : V, (Finset.univ.filter fun u : U ↦ R u v).card) ^ 2 ≤
        2 * Fintype.card V * (Fintype.card U) ^ 2 *
          (Finset.univ.filter fun v : V ↦ R u₁ v ∧ R u₂ v).card := by
  classical
  let d : V → ℕ := fun v ↦ (Finset.univ.filter fun u : U ↦ R u v).card
  set E := ∑ v : V, d v
  set pairs : Finset (U × U) := Finset.univ.filter fun p : U × U ↦ p.1 ≠ p.2
  let common : U × U → ℕ := fun p ↦ (Finset.univ.filter fun v : V ↦ R p.1 v ∧ R p.2 v).card
  have hcount : ∑ p ∈ pairs, common p = ∑ v : V, d v * (d v - 1) := by
    have h1 : ∀ p ∈ pairs, common p = ∑ v : V, if R p.1 v ∧ R p.2 v then 1 else 0 := fun p _ ↦ by
      simp [common, Finset.sum_boole]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let Nv : Finset U := Finset.univ.filter fun u : U ↦ R u v
    have hfilt : (pairs.filter fun p ↦ R p.1 v ∧ R p.2 v) = Nv.offDiag := by
      ext ⟨u₁, u₂⟩
      simp [pairs, Nv, Finset.mem_offDiag, and_comm, and_assoc]
    rw [Finset.sum_boole, Nat.cast_id, hfilt, Finset.offDiag_card]
    change Nv.card * Nv.card - Nv.card = Nv.card * (Nv.card - 1)
    cases Nv.card with
    | zero => simp
    | succ m => rw [Nat.mul_succ]; simp
  have hcs : E ^ 2 ≤ Fintype.card V * ∑ v : V, (d v) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v ↦ (d v : ℤ))
    simp only [Finset.card_univ] at h
    exact_mod_cast h
  have hsq_sub : ∑ v : V, (d v) ^ 2 = (∑ v : V, d v * (d v - 1)) + E := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases hv : d v with
    | zero => simp
    | succ m => simp [sq]; ring
  have hmul : E ^ 2 ≤ 2 * Fintype.card V * ∑ p ∈ pairs, common p := by
    rw [hcount]
    have hE2 : 2 * Fintype.card V * E ≤ E ^ 2 := by
      calc 2 * Fintype.card V * E ≤ E * E := Nat.mul_le_mul_right E hE
        _ = E ^ 2 := (sq E).symm
    have h2 : 2 * E ^ 2 ≤
        2 * Fintype.card V * (∑ v : V, d v * (d v - 1)) + 2 * Fintype.card V * E := by
      have := Nat.mul_le_mul_left 2 hcs
      rw [hsq_sub, Nat.mul_add] at this
      linarith
    omega
  have hpairs_ne : pairs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, Nat.mul_zero] at hmul
    have hEpos : 0 < E := by omega
    have : 0 < E ^ 2 := Nat.pow_pos hEpos
    omega
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image pairs common hpairs_ne
  have hsum_le : ∑ p ∈ pairs, common p ≤ (Fintype.card U) ^ 2 * common p₀ := by
    calc ∑ p ∈ pairs, common p ≤ ∑ _ ∈ pairs, common p₀ := Finset.sum_le_sum hmax
      _ = pairs.card * common p₀ := by simp
      _ ≤ (Fintype.card U) ^ 2 * common p₀ := by
        refine Nat.mul_le_mul_right _ ?_
        calc pairs.card ≤ (Finset.univ : Finset (U × U)).card := Finset.card_filter_le _ _
          _ = (Fintype.card U) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
  refine ⟨p₀.1, p₀.2, (Finset.mem_filter.mp hp₀).2, ?_⟩
  calc E ^ 2 ≤ 2 * Fintype.card V * ∑ p ∈ pairs, common p := hmul
    _ ≤ 2 * Fintype.card V * ((Fintype.card U) ^ 2 * common p₀) := Nat.mul_le_mul_left _ hsum_le
    _ = 2 * Fintype.card V * (Fintype.card U) ^ 2 * common p₀ := by ring

/-- Monochromatic `2 × 2 × 2` subcube lemma: any coloring `f : α → β → γ → κ` on sufficiently large
finite sets admits `a₁ ≠ a₂`, `b₁ ≠ b₂`, `c₁ ≠ c₂` and a single color `k` on all `8` corners. -/
private lemma exists_mono_cube {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
    (f : α → β → γ → κ)
    (hκ : 0 < Fintype.card κ)
    (hα : 2 * Fintype.card κ ≤ Fintype.card α)
    (hβ : 4 * (Fintype.card κ) ^ 2 ≤ Fintype.card β)
    (hγ : 16 * (Fintype.card κ) ^ 4 ≤ Fintype.card γ) :
    ∃ (a₁ a₂ : α) (b₁ b₂ : β) (c₁ c₂ : γ) (k : κ),
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ c₁ ≠ c₂ ∧
      f a₁ b₁ c₁ = k ∧ f a₁ b₁ c₂ = k ∧ f a₁ b₂ c₁ = k ∧ f a₁ b₂ c₂ = k ∧
      f a₂ b₁ c₁ = k ∧ f a₂ b₁ c₂ = k ∧ f a₂ b₂ c₁ = k ∧ f a₂ b₂ c₂ = k := by
  classical
  set K := Fintype.card κ
  have hβpos : 0 < Fintype.card β := by
    have : 0 < 4 * K ^ 2 := by positivity
    omega
  have hγpos : 0 < Fintype.card γ := by
    have : 0 < 16 * K ^ 4 := by positivity
    omega
  let cnt : κ → ℕ := fun k ↦
    (Finset.univ.filter fun t : α × β × γ ↦ f t.1 t.2.1 t.2.2 = k).card
  have hsum_cnt : ∑ k : κ, cnt k = Fintype.card α * Fintype.card β * Fintype.card γ := by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun t : α × β × γ ↦ f t.1 t.2.1 t.2.2)
      (s := (Finset.univ : Finset (α × β × γ))) (t := (Finset.univ : Finset κ))
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_prod] at h
    rw [← h, mul_assoc]
  have _ : Nonempty κ := Fintype.card_pos_iff.mp hκ
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ cnt Finset.univ_nonempty
  have hk_large : Fintype.card α * Fintype.card β * Fintype.card γ ≤ K * cnt k := by
    calc Fintype.card α * Fintype.card β * Fintype.card γ = ∑ k' : κ, cnt k' := hsum_cnt.symm
      _ ≤ ∑ _ : κ, cnt k := Finset.sum_le_sum fun k' _ ↦ hk_max k' (Finset.mem_univ _)
      _ = K * cnt k := by simp [K]
  let R₁ : α → β × γ → Prop := fun a bc ↦ f a bc.1 bc.2 = k
  have hE1_eq : ∑ bc : β × γ, (Finset.univ.filter fun a : α ↦ R₁ a bc).card = cnt k := by
    simp only [cnt]
    have h1 : ∀ bc : β × γ,
        (Finset.univ.filter fun a : α ↦ R₁ a bc).card =
          ∑ a : α, if f a bc.1 bc.2 = k then 1 else 0 := fun bc ↦ by
      simp [R₁, Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp [Finset.sum_boole]
  have hE1_ge : 2 * Fintype.card (β × γ) ≤
      ∑ bc : β × γ, (Finset.univ.filter fun a : α ↦ R₁ a bc).card := by
    rw [hE1_eq, Fintype.card_prod]
    have h1 : K * (2 * (Fintype.card β * Fintype.card γ)) ≤ K * cnt k := by
      calc K * (2 * (Fintype.card β * Fintype.card γ))
          = (2 * K) * Fintype.card β * Fintype.card γ := by ring
        _ ≤ Fintype.card α * Fintype.card β * Fintype.card γ := by gcongr
        _ ≤ K * cnt k := hk_large
    exact Nat.le_of_mul_le_mul_left h1 hκ
  have hβγ_pos : 0 < Fintype.card (β × γ) := by rw [Fintype.card_prod]; positivity
  obtain ⟨a₁, a₂, ha_ne, ha_bound⟩ := exists_ne_pair_common_ge R₁ hβγ_pos hE1_ge
  rw [hE1_eq, Fintype.card_prod] at ha_bound
  set T := Finset.univ.filter fun bc : β × γ ↦ R₁ a₁ bc ∧ R₁ a₂ bc
  have hT_bound : Fintype.card β * Fintype.card γ ≤ 2 * K ^ 2 * T.card := by
    have h1 : (Fintype.card α * Fintype.card β * Fintype.card γ) ^ 2 ≤ (K * cnt k) ^ 2 :=
      Nat.pow_le_pow_left hk_large 2
    have h2 : (K * cnt k) ^ 2 ≤ K ^ 2 * (2 * (Fintype.card β * Fintype.card γ) *
        (Fintype.card α) ^ 2 * T.card) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left (K ^ 2) ha_bound
    have h3 : ((Fintype.card α) ^ 2 * (Fintype.card β * Fintype.card γ)) *
        (Fintype.card β * Fintype.card γ) ≤
        ((Fintype.card α) ^ 2 * (Fintype.card β * Fintype.card γ)) * (2 * K ^ 2 * T.card) := by
      have h12 := h1.trans h2
      linarith
    have hpos : 0 < (Fintype.card α) ^ 2 * (Fintype.card β * Fintype.card γ) := by
      have hαpos : 0 < Fintype.card α := by omega
      positivity
    exact Nat.le_of_mul_le_mul_left h3 hpos
  let R₂ : β → γ → Prop := fun b c ↦ R₁ a₁ (b, c) ∧ R₁ a₂ (b, c)
  have hE2_eq : ∑ c : γ, (Finset.univ.filter fun b : β ↦ R₂ b c).card = T.card := by
    simp only [T]
    have h1 : ∀ c : γ,
        (Finset.univ.filter fun b : β ↦ R₂ b c).card =
          ∑ b : β, if R₁ a₁ (b, c) ∧ R₁ a₂ (b, c) then 1 else 0 := fun c ↦ by
      simp [R₂, Finset.sum_boole]
    simp_rw [h1]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    simp [Finset.sum_boole]
  have hE2_ge : 2 * Fintype.card γ ≤ ∑ c : γ, (Finset.univ.filter fun b : β ↦ R₂ b c).card := by
    rw [hE2_eq]
    have h1 : (2 * K ^ 2) * (2 * Fintype.card γ) ≤ (2 * K ^ 2) * T.card := by
      calc (2 * K ^ 2) * (2 * Fintype.card γ) = (4 * K ^ 2) * Fintype.card γ := by ring
        _ ≤ Fintype.card β * Fintype.card γ := Nat.mul_le_mul_right _ hβ
        _ ≤ 2 * K ^ 2 * T.card := hT_bound
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  obtain ⟨b₁, b₂, hb_ne, hb_bound⟩ := exists_ne_pair_common_ge R₂ hγpos hE2_ge
  rw [hE2_eq] at hb_bound
  set W := Finset.univ.filter fun c : γ ↦ R₂ b₁ c ∧ R₂ b₂ c
  have hW_ge_two : 2 ≤ W.card := by
    have h1 : (Fintype.card β * Fintype.card γ) ^ 2 ≤ (2 * K ^ 2 * T.card) ^ 2 :=
      Nat.pow_le_pow_left hT_bound 2
    have h2 : (2 * K ^ 2 * T.card) ^ 2 ≤
        (2 * K ^ 2) ^ 2 * (2 * Fintype.card γ * (Fintype.card β) ^ 2 * W.card) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ hb_bound
    have h3 : ((Fintype.card β) ^ 2 * Fintype.card γ) * Fintype.card γ ≤
        ((Fintype.card β) ^ 2 * Fintype.card γ) * (8 * K ^ 4 * W.card) := by
      have h12 := h1.trans h2
      linarith
    have hpos : 0 < (Fintype.card β) ^ 2 * Fintype.card γ := by positivity
    have h4 : Fintype.card γ ≤ 8 * K ^ 4 * W.card := Nat.le_of_mul_le_mul_left h3 hpos
    have h5 : 8 * K ^ 4 * 2 ≤ 8 * K ^ 4 * W.card := by linarith
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  obtain ⟨c₁, hc₁, c₂, hc₂, hc_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  rcases (Finset.mem_filter.mp hc₁).2 with ⟨⟨h111, h211⟩, ⟨h121, h221⟩⟩
  rcases (Finset.mem_filter.mp hc₂).2 with ⟨⟨h112, h212⟩, ⟨h122, h222⟩⟩
  exact ⟨a₁, a₂, b₁, b₂, c₁, c₂, k, ha_ne, hb_ne, hc_ne,
    h111, h112, h121, h122, h211, h212, h221, h222⟩

end PigeonholeCube

/-! ### 2. Theorem 1: $\Omega(\log n)$-Bit Lower Bound on Planar Graphs -/

section LowerBoundProof

/-- The `10`-vertex interface `T = {u, v} ∪ {.l0 0, ..., .l0 7}` of `yesGraph hL`. -/
private def yesInterface {L : ℕ} (hL : 8 ≤ L) : Fin 10 → Ring5V L ⊕ Bool
  | ⟨0, _⟩ => .inr false
  | ⟨1, _⟩ => .inr true
  | ⟨j + 2, hj⟩ => .inl (.l0 ⟨j, by omega⟩)

/-- Main quantitative cut-and-paste contradiction on `yesGraph hL` and `noGraph hL`. -/
private lemma lower_bound_core {L idExp s : ℕ} (hL : 8 ≤ L) (hidExp : 2 ≤ idExp)
    (A : LocalVerifier) [DecidableRel (noGraph hL).Adj]
    (hYes : ∀ id : Ring5V L ⊕ Bool → ℕ, IsValidId idExp id →
      ∃ cert : Ring5V L ⊕ Bool → List Bool,
        (∀ v, (cert v).length ≤ s) ∧ A.Accepts (yesGraph hL) id cert)
    (hNo : ∀ id : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → ℕ, IsValidId idExp id →
      ∀ cert : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → List Bool,
        ¬ A.Accepts (noGraph hL) id cert) :
    8 * L + 2 < 2 ^ (20 * s + 23) := by
  classical
  by_contra hle
  push Not at hle
  set m := 8 * L + 2
  have hm_card : Fintype.card (Ring5V L ⊕ Bool) = m := card_yesGraph_verts L
  let baseB : ℕ := (4 * L + 1) * (8 * L)
  let q : ℕ := m * m / 4
  have hq_val : q = 16 * L * L + 8 * L + 1 := by
    dsimp [q, m]
    have : (8 * L + 2) * (8 * L + 2) = 4 * (16 * L * L + 8 * L + 1) := by ring
    rw [this, Nat.mul_div_right _ (by decide)]
  have hsum_lt : baseB + q + q < m ^ idExp := by
    have hsq : m ^ 2 ≤ m ^ idExp := Nat.pow_le_pow_right (by omega) hidExp
    have hm2 : baseB + q + q < m ^ 2 := by
      have h1 : baseB = 32 * L * L + 8 * L := by dsimp [baseB]; ring
      have h2 : m ^ 2 = 64 * L * L + 32 * L + 4 := by dsimp [m]; ring
      linarith
    omega
  let eRing : Ring5V L ≃ Fin (8 * L) := Fintype.equivFinOfCardEq (card_ring5V L)
  let mkId : Fin (4 * L + 1) → Fin q → Fin q → (Ring5V L ⊕ Bool → ℕ) :=
    fun a b c z ↦ match z with
      | .inl x => a.1 * (8 * L) + (eRing x).1
      | .inr false => baseB + b.1
      | .inr true => baseB + q + c.1
  have ha_lt : ∀ (a : Fin (4 * L + 1)) (r : Ring5V L),
      a.1 * (8 * L) + (eRing r).1 < baseB := fun a r ↦ by
    have ha : a.1 + 1 ≤ 4 * L + 1 := a.2
    have hmul : (a.1 + 1) * (8 * L) ≤ baseB := Nat.mul_le_mul_right _ ha
    have hr := (eRing r).2
    linarith
  have hmkId_valid : ∀ a b c, IsValidId idExp (mkId a b c) := by
    intro a b c
    rw [isValidId_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with x | (_ | _) <;> rcases y with y | (_ | _)
      · dsimp only [mkId] at hxy
        have h1 : (eRing x).1 = (eRing y).1 := by omega
        exact congrArg Sum.inl (eRing.injective (Fin.ext h1))
      · dsimp only [mkId] at hxy; have := ha_lt a x; omega
      · dsimp only [mkId] at hxy; have := ha_lt a x; omega
      · dsimp only [mkId] at hxy; have := ha_lt a y; omega
      · rfl
      · dsimp only [mkId] at hxy; have := b.2; omega
      · dsimp only [mkId] at hxy; have := ha_lt a y; omega
      · dsimp only [mkId] at hxy; have := b.2; omega
      · rfl
    · intro z
      rw [hm_card]
      rcases z with x | (_ | _)
      · dsimp only [mkId]; have := ha_lt a x; omega
      · dsimp only [mkId]; have := b.2; omega
      · dsimp only [mkId]; have := c.2; omega
  let pickCert : Fin (4 * L + 1) → Fin q → Fin q → (Ring5V L ⊕ Bool → List Bool) :=
    fun a b c ↦ Classical.choose (hYes (mkId a b c) (hmkId_valid a b c))
  have hpick_len : ∀ a b c v, (pickCert a b c v).length ≤ s :=
    fun a b c ↦ (Classical.choose_spec (hYes (mkId a b c) (hmkId_valid a b c))).1
  have hpick_acc : ∀ a b c, A.Accepts (yesGraph hL) (mkId a b c) (pickCert a b c) :=
    fun a b c ↦ (Classical.choose_spec (hYes (mkId a b c) (hmkId_valid a b c))).2
  let color : Fin (4 * L + 1) → Fin q → Fin q → (Fin 10 → Fin (2 ^ (s + 1))) :=
    fun a b c j ↦ ⟨bitsCode (pickCert a b c (yesInterface hL j)),
      lt_of_lt_of_le (bitsCode_lt _) (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (hpick_len a b c _) 1))⟩
  have hcard_κ : Fintype.card (Fin 10 → Fin (2 ^ (s + 1))) = 2 ^ (10 * s + 10) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    congr 1; omega
  have hK_sq : 8 * (2 ^ (10 * s + 10)) ^ 2 ≤ m := by
    have : 8 * (2 ^ (10 * s + 10)) ^ 2 = 2 ^ (20 * s + 23) := by
      rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega
    omega
  have hK_le : 4 * 2 ^ (10 * s + 10) ≤ m := by
    have hpos : 1 ≤ 2 ^ (10 * s + 10) := Nat.one_le_pow _ _ (by decide)
    have : 4 * 2 ^ (10 * s + 10) ≤ 8 * (2 ^ (10 * s + 10)) ^ 2 := by
      rw [sq]; nlinarith
    omega
  have hq_eq : 4 * q = m ^ 2 := by dsimp [m]; rw [hq_val]; ring
  have hα_bound : 2 * Fintype.card (Fin 10 → Fin (2 ^ (s + 1))) ≤
      Fintype.card (Fin (4 * L + 1)) := by
    rw [hcard_κ, Fintype.card_fin]; omega
  have hβ_bound : 4 * (Fintype.card (Fin 10 → Fin (2 ^ (s + 1)))) ^ 2 ≤
      Fintype.card (Fin q) := by
    rw [hcard_κ, Fintype.card_fin]
    have h1 : 16 * (2 ^ (10 * s + 10)) ^ 2 ≤ m ^ 2 := by
      have := Nat.pow_le_pow_left hK_le 2
      linarith
    omega
  have hγ_bound : 16 * (Fintype.card (Fin 10 → Fin (2 ^ (s + 1)))) ^ 4 ≤
      Fintype.card (Fin q) := by
    rw [hcard_κ, Fintype.card_fin]
    have h1 : 64 * (2 ^ (10 * s + 10)) ^ 4 ≤ m ^ 2 := by
      have := Nat.pow_le_pow_left hK_sq 2
      linarith
    omega
  obtain ⟨a₁, a₂, b₁, b₂, c₁, c₂, k₀, ha_ne, hb_ne, hc_ne,
    h111, h112, h121, _, _, h212, h221, h222⟩ :=
    exists_mono_cube color (by rw [hcard_κ]; positivity) hα_bound hβ_bound hγ_bound
  have hcert_eq : ∀ {a b c a' b' c'},
      color a b c = k₀ → color a' b' c' = k₀ →
      ∀ j : Fin 10, pickCert a b c (yesInterface hL j) = pickCert a' b' c' (yesInterface hL j) := by
    intro a b c a' b' c' h1 h2 j
    have heq := congrArg (fun f : Fin 10 → Fin (2 ^ (s + 1)) ↦ (f j).1) (h1.trans h2.symm)
    exact bitsCode_injective heq
  let idNo : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → ℕ :=
    Sum.elim (mkId a₁ b₁ c₁) (mkId a₂ b₂ c₂)
  let certNo : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → List Bool :=
    Sum.elim (pickCert a₁ b₁ c₁) (pickCert a₂ b₂ c₂)
  have hcross_ne : ∀ (a a' : Fin (4 * L + 1)) (b b' c c' : Fin q),
      a ≠ a' → b ≠ b' → c ≠ c' →
      ∀ x y : Ring5V L ⊕ Bool, mkId a b c x ≠ mkId a' b' c' y := by
    intro a a' b b' c c' ha hb hc x y hxy
    rcases x with r₁ | (_ | _) <;> rcases y with r₂ | (_ | _)
    · dsimp only [mkId] at hxy
      have hr1 := (eRing r₁).2; have hr2 := (eRing r₂).2
      have : a.1 = a'.1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : (a.1 + 1) * (8 * L) ≤ a'.1 * (8 * L) := Nat.mul_le_mul_right _ hlt
          linarith
        · have : (a'.1 + 1) * (8 * L) ≤ a.1 * (8 * L) := Nat.mul_le_mul_right _ hgt
          linarith
      exact ha (Fin.ext this)
    · dsimp only [mkId] at hxy; have := ha_lt a r₁; omega
    · dsimp only [mkId] at hxy; have := ha_lt a r₁; omega
    · dsimp only [mkId] at hxy; have := ha_lt a' r₂; omega
    · dsimp only [mkId] at hxy; exact hb (Fin.ext (by omega))
    · dsimp only [mkId] at hxy; have := b.2; omega
    · dsimp only [mkId] at hxy; have := ha_lt a' r₂; omega
    · dsimp only [mkId] at hxy; have := b'.2; omega
    · dsimp only [mkId] at hxy; exact hc (Fin.ext (by omega))
  have hidNo_valid : IsValidId idExp idNo := by
    rw [isValidId_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl ((isValidId_iff.mp (hmkId_valid a₁ b₁ c₁)).1 hxy)
      · exact (hcross_ne a₁ a₂ b₁ b₂ c₁ c₂ ha_ne hb_ne hc_ne x y hxy).elim
      · exact (hcross_ne a₂ a₁ b₂ b₁ c₂ c₁ ha_ne.symm hb_ne.symm hc_ne.symm x y hxy).elim
      · exact congrArg Sum.inr ((isValidId_iff.mp (hmkId_valid a₂ b₂ c₂)).1 hxy)
    · intro z
      have hcard_no : Fintype.card ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)) = 2 * m := by
        rw [Fintype.card_sum, hm_card]; omega
      rw [hcard_no]
      have hpow_le : m ^ idExp ≤ (2 * m) ^ idExp := Nat.pow_le_pow_left (by omega) idExp
      rcases z with x | x
      · exact lt_of_lt_of_le (hm_card ▸ (isValidId_iff.mp (hmkId_valid a₁ b₁ c₁)).2 x) hpow_le
      · exact lt_of_lt_of_le (hm_card ▸ (isValidId_iff.mp (hmkId_valid a₂ b₂ c₂)).2 x) hpow_le
  refine hNo idNo hidNo_valid certNo ?_
  rw [LocalVerifier.accepts_iff]
  intro v
  rcases v with (r | (_ | _)) | (r | (_ | _))
  · have hview : localView (noGraph hL) idNo certNo (.inl (.inl r)) =
        localView (yesGraph hL) (mkId a₁ b₁ c₁) (pickCert a₁ b₁ c₁) (.inl r) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · exact ⟨w, hadj.1, rfl⟩
        · rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Sum.inl_ne_inr h1).elim
      · rintro ⟨w, hadj, rfl⟩
        refine ⟨.inl w, ⟨hadj, fun heq ↦ ?_⟩, rfl⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    rw [hview]; exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₁ b₁ c₁) (.inl r)
  · have hcert_u : certNo (.inl (.inr false)) = pickCert a₁ b₁ c₂ (.inr false) :=
      hcert_eq h111 h112 ⟨0, by omega⟩
    have hview : localView (noGraph hL) idNo certNo (.inl (.inr false)) =
        localView (yesGraph hL) (mkId a₁ b₁ c₂) (pickCert a₁ b₁ c₂) (.inr false) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · rcases w with r | (_ | _)
          · cases r with
            | l0 i =>
              have hi : i.1 < 4 := hadj.1
              refine ⟨.inl (.l0 i), hi, ?_⟩
              have hci : pickCert a₁ b₁ c₁ (.inl (.l0 i)) = pickCert a₁ b₁ c₂ (.inl (.l0 i)) := by
                have h := hcert_eq h111 h112 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
            | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj.1
          · exact False.elim (hadj.1 rfl)
          · exact False.elim (hadj.2 rfl)
        · rcases hadj with ⟨_, rfl⟩ | ⟨h1, _⟩
          · refine ⟨.inr true, Bool.false_ne_true, ?_⟩
            have hcv : pickCert a₂ b₂ c₂ (.inr true) = pickCert a₁ b₁ c₂ (.inr true) :=
              hcert_eq h222 h112 ⟨1, by omega⟩
            simp [idNo, certNo, mkId, hcv]
          · exact (Bool.false_ne_true (Sum.inr.inj h1)).elim
      · rintro ⟨w, hadj, rfl⟩
        rcases w with r | (_ | _)
        · cases r with
          | l0 i =>
            have hi : i.1 < 4 := hadj
            refine ⟨.inl (.inl (.l0 i)), ⟨hi, fun heq ↦ ?_⟩, ?_⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Sum.inl_ne_inr h2
              · exact Bool.false_ne_true (Sum.inr.inj h1)
            · have hci : pickCert a₁ b₁ c₁ (.inl (.l0 i)) = pickCert a₁ b₁ c₂ (.inl (.l0 i)) := by
                have h := hcert_eq h111 h112 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
          | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj
        · exact False.elim (hadj rfl)
        · refine ⟨.inr (.inr true), Or.inl ⟨rfl, rfl⟩, ?_⟩
          have hcv : pickCert a₂ b₂ c₂ (.inr true) = pickCert a₁ b₁ c₂ (.inr true) :=
            hcert_eq h222 h112 ⟨1, by omega⟩
          simp [idNo, certNo, mkId, hcv]
    change A.decide (mkId a₁ b₁ c₂ (.inr false)) (certNo (.inl (.inr false))) _ = true
    rw [hcert_u, hview]
    exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₁ b₁ c₂) (.inr false)
  · have hcert_v : certNo (.inl (.inr true)) = pickCert a₁ b₂ c₁ (.inr true) :=
      hcert_eq h111 h121 ⟨1, by omega⟩
    have hview : localView (noGraph hL) idNo certNo (.inl (.inr true)) =
        localView (yesGraph hL) (mkId a₁ b₂ c₁) (pickCert a₁ b₂ c₁) (.inr true) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · rcases w with r | (_ | _)
          · cases r with
            | l0 i =>
              have hi : 4 ≤ i.1 ∧ i.1 < 8 := hadj.1
              refine ⟨.inl (.l0 i), hi, ?_⟩
              have hci : pickCert a₁ b₁ c₁ (.inl (.l0 i)) = pickCert a₁ b₂ c₁ (.inl (.l0 i)) := by
                have h := hcert_eq h111 h121 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
            | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj.1
          · exact False.elim (hadj.2 Sym2.eq_swap)
          · exact False.elim (hadj.1 rfl)
        · rcases hadj with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact (Bool.false_ne_true.symm (Sum.inr.inj h1)).elim
          · refine ⟨.inr false, Bool.false_ne_true.symm, ?_⟩
            have hcu : pickCert a₂ b₂ c₂ (.inr false) = pickCert a₁ b₂ c₁ (.inr false) :=
              hcert_eq h222 h121 ⟨0, by omega⟩
            simp [idNo, certNo, mkId, hcu]
      · rintro ⟨w, hadj, rfl⟩
        rcases w with r | (_ | _)
        · cases r with
          | l0 i =>
            have hi : 4 ≤ i.1 ∧ i.1 < 8 := hadj
            refine ⟨.inl (.inl (.l0 i)), ⟨hi, fun heq ↦ ?_⟩, ?_⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inl_ne_inr h2
            · have hci : pickCert a₁ b₁ c₁ (.inl (.l0 i)) = pickCert a₁ b₂ c₁ (.inl (.l0 i)) := by
                have h := hcert_eq h111 h121 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
          | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj
        · refine ⟨.inr (.inr false), Or.inr ⟨rfl, rfl⟩, ?_⟩
          have hcu : pickCert a₂ b₂ c₂ (.inr false) = pickCert a₁ b₂ c₁ (.inr false) :=
            hcert_eq h222 h121 ⟨0, by omega⟩
          simp [idNo, certNo, mkId, hcu]
        · exact False.elim (hadj rfl)
    change A.decide (mkId a₁ b₂ c₁ (.inr true)) (certNo (.inl (.inr true))) _ = true
    rw [hcert_v, hview]
    exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₁ b₂ c₁) (.inr true)
  · have hview : localView (noGraph hL) idNo certNo (.inr (.inl r)) =
        localView (yesGraph hL) (mkId a₂ b₂ c₂) (pickCert a₂ b₂ c₂) (.inl r) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Sum.inl_ne_inr h1).elim
        · exact ⟨w, hadj.1, rfl⟩
      · rintro ⟨w, hadj, rfl⟩
        refine ⟨.inr w, ⟨hadj, fun heq ↦ ?_⟩, rfl⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1
    rw [hview]; exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₂ b₂ c₂) (.inl r)
  · have hcert_u : certNo (.inr (.inr false)) = pickCert a₂ b₂ c₁ (.inr false) :=
      hcert_eq h222 h221 ⟨0, by omega⟩
    have hview : localView (noGraph hL) idNo certNo (.inr (.inr false)) =
        localView (yesGraph hL) (mkId a₂ b₂ c₁) (pickCert a₂ b₂ c₁) (.inr false) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · rcases hadj with ⟨h1, _⟩ | ⟨_, rfl⟩
          · exact (Bool.false_ne_true (Sum.inr.inj h1)).elim
          · refine ⟨.inr true, Bool.false_ne_true, ?_⟩
            have hcv : pickCert a₁ b₁ c₁ (.inr true) = pickCert a₂ b₂ c₁ (.inr true) :=
              hcert_eq h111 h221 ⟨1, by omega⟩
            simp [idNo, certNo, mkId, hcv]
        · rcases w with r | (_ | _)
          · cases r with
            | l0 i =>
              have hi : i.1 < 4 := hadj.1
              refine ⟨.inl (.l0 i), hi, ?_⟩
              have hci : pickCert a₂ b₂ c₂ (.inl (.l0 i)) = pickCert a₂ b₂ c₁ (.inl (.l0 i)) := by
                have h := hcert_eq h222 h221 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
            | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj.1
          · exact False.elim (hadj.1 rfl)
          · exact False.elim (hadj.2 rfl)
      · rintro ⟨w, hadj, rfl⟩
        rcases w with r | (_ | _)
        · cases r with
          | l0 i =>
            have hi : i.1 < 4 := hadj
            refine ⟨.inr (.inl (.l0 i)), ⟨hi, fun heq ↦ ?_⟩, ?_⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Sum.inl_ne_inr h2
              · exact Bool.false_ne_true (Sum.inr.inj h1)
            · have hci : pickCert a₂ b₂ c₂ (.inl (.l0 i)) = pickCert a₂ b₂ c₁ (.inl (.l0 i)) := by
                have h := hcert_eq h222 h221 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
          | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj
        · exact False.elim (hadj rfl)
        · refine ⟨.inl (.inr true), Or.inr ⟨rfl, rfl⟩, ?_⟩
          have hcv : pickCert a₁ b₁ c₁ (.inr true) = pickCert a₂ b₂ c₁ (.inr true) :=
            hcert_eq h111 h221 ⟨1, by omega⟩
          simp [idNo, certNo, mkId, hcv]
    change A.decide (mkId a₂ b₂ c₁ (.inr false)) (certNo (.inr (.inr false))) _ = true
    rw [hcert_u, hview]
    exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₂ b₂ c₁) (.inr false)
  · have hcert_v : certNo (.inr (.inr true)) = pickCert a₂ b₁ c₂ (.inr true) :=
      hcert_eq h222 h212 ⟨1, by omega⟩
    have hview : localView (noGraph hL) idNo certNo (.inr (.inr true)) =
        localView (yesGraph hL) (mkId a₂ b₁ c₂) (pickCert a₂ b₁ c₂) (.inr true) := by
      ext p
      simp only [mem_localView]
      constructor
      · rintro ⟨w | w, hadj, rfl⟩
        · rcases hadj with ⟨_, rfl⟩ | ⟨h1, _⟩
          · refine ⟨.inr false, Bool.false_ne_true.symm, ?_⟩
            have hcu : pickCert a₁ b₁ c₁ (.inr false) = pickCert a₂ b₁ c₂ (.inr false) :=
              hcert_eq h111 h212 ⟨0, by omega⟩
            simp [idNo, certNo, mkId, hcu]
          · exact (Bool.false_ne_true.symm (Sum.inr.inj h1)).elim
        · rcases w with r | (_ | _)
          · cases r with
            | l0 i =>
              have hi : 4 ≤ i.1 ∧ i.1 < 8 := hadj.1
              refine ⟨.inl (.l0 i), hi, ?_⟩
              have hci : pickCert a₂ b₂ c₂ (.inl (.l0 i)) = pickCert a₂ b₁ c₂ (.inl (.l0 i)) := by
                have h := hcert_eq h222 h212 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
            | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj.1
          · exact False.elim (hadj.2 Sym2.eq_swap)
          · exact False.elim (hadj.1 rfl)
      · rintro ⟨w, hadj, rfl⟩
        rcases w with r | (_ | _)
        · cases r with
          | l0 i =>
            have hi : 4 ≤ i.1 ∧ i.1 < 8 := hadj
            refine ⟨.inr (.inl (.l0 i)), ⟨hi, fun heq ↦ ?_⟩, ?_⟩
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inl_ne_inr h2
            · have hci : pickCert a₂ b₂ c₂ (.inl (.l0 i)) = pickCert a₂ b₁ c₂ (.inl (.l0 i)) := by
                have h := hcert_eq h222 h212 ⟨i.1 + 2, by omega⟩
                simpa [yesInterface] using h
              simp [idNo, certNo, mkId, hci]
          | l1 _ | l2 _ | l3 _ | l4 _ => exact False.elim hadj
        · refine ⟨.inl (.inr false), Or.inl ⟨rfl, rfl⟩, ?_⟩
          have hcu : pickCert a₁ b₁ c₁ (.inr false) = pickCert a₂ b₁ c₂ (.inr false) :=
            hcert_eq h111 h212 ⟨0, by omega⟩
          simp [idNo, certNo, mkId, hcu]
        · exact False.elim (hadj rfl)
    change A.decide (mkId a₂ b₁ c₂ (.inr true)) (certNo (.inr (.inr true))) _ = true
    rw [hcert_v, hview]
    exact (LocalVerifier.accepts_iff _ _ _ _).mp (hpick_acc a₂ b₁ c₂) (.inr true)

/-- Lifting a graph isomorphism `G.comap ULift.down ≃g G` to universe `u`. -/
private def uliftIso.{u} {V : Type} (G : SimpleGraph V) :
    G.comap (ULift.down : ULift.{u} V → V) ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- **Theorem 1** (`thm: k-conn-lower-planar`, `main.tex:203-238`): for any `3 ≤ k ≤ 5` and any
polynomial identifier exponent `2 ≤ idExp`, any 1-round local certification scheme for
`k`-edge-connectivity or `k`-vertex-connectivity on connected planar graphs
(`G.IsWagnerPlanar ∧ G.Connected`) has certificate size `Ω(log n)` — explicitly, for every `L ≥ 8`,
`Nat.log 2 (8 * L + 2) ≤ 20 * size (8 * L + 2) + 22`. -/
theorem thm_k_conn_lower_planar.{u} {k idExp : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) (hid : 2 ≤ idExp)
    (A : LocalVerifier) (size : ℕ → ℕ)
    (hcert :
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsEdgeConnected k) idExp size A ∨
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected k) idExp size A)
    {L : ℕ} (hL : 8 ≤ L) :
    Nat.log 2 (8 * L + 2) ≤ 20 * size (8 * L + 2) + 22 := by
  classical
  let Gy := (yesGraph hL).comap (ULift.down : ULift.{u} (Ring5V L ⊕ Bool) → _)
  let Gn := (noGraph hL).comap
    (ULift.down : ULift.{u} ((Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool)) → _)
  let ey : Gy ≃g yesGraph hL := uliftIso (yesGraph hL)
  let en : Gn ≃g noGraph hL := uliftIso (noGraph hL)
  have hGy_pl : Gy.IsWagnerPlanar := (ey.isWagnerPlanar_iff).mpr (yesGraph_isWagnerPlanar hL)
  have hGn_pl : Gn.IsWagnerPlanar := (en.isWagnerPlanar_iff).mpr (noGraph_isWagnerPlanar hL)
  have hGy_vc : Gy.IsVertexConnected k :=
    (ey.isVertexConnected_iff.mp
      ((yesGraph_isVertexConnected_five hL).anti (by exact_mod_cast hk5)))
  have hGy_conn : Gy.Connected :=
    hGy_vc.connected (by exact_mod_cast (by omega : k ≠ 0))
  have hno_conn : (noGraph hL).Connected :=
    twoSwitchGraph_connected (yesUVDart hL) (yesUVDart hL)
      (yesGraph_deleteUV_connected hL) (yesGraph_deleteUV_connected hL)
  have hGn_conn : Gn.Connected :=
    ⟨fun u v ↦ by simpa using (hno_conn (en u) (en v)).map en.symm.toHom⟩
  have hGy_ec : Gy.IsEdgeConnected k := hGy_vc.isEdgeConnected
  have hGn_not_ec : ¬ Gn.IsEdgeConnected k := by
    intro hk
    have h3 : Gn.IsEdgeConnected 3 := by
      rw [SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity] at hk ⊢
      exact le_trans (by exact_mod_cast hk3) hk
    have h3' : (noGraph hL).IsEdgeConnected 3 := by
      rw [SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity] at h3 ⊢
      rw [SimpleGraph.edgeConnectivity_eq_iInf_edgeReachability] at h3 ⊢
      refine le_iInf fun u ↦ le_iInf fun v ↦ ?_
      have := h3.trans (iInf_le_of_le (en.symm u) (iInf_le _ (en.symm v)))
      simpa [en.edgeReachability_eq] using this
    exact noGraph_not_isEdgeConnected_three hL h3'
  have hGn_not_vc : ¬ Gn.IsVertexConnected k :=
    fun hk ↦ hGn_not_ec hk.isEdgeConnected
  have hcard_Gy : Fintype.card (ULift.{u} (Ring5V L ⊕ Bool)) = 8 * L + 2 := by
    rw [Fintype.card_ulift, card_yesGraph_verts]
  have hYes : ∀ id : Ring5V L ⊕ Bool → ℕ, IsValidId idExp id →
      ∃ cert : Ring5V L ⊕ Bool → List Bool,
        (∀ v, (cert v).length ≤ size (8 * L + 2)) ∧ A.Accepts (yesGraph hL) id cert := by
    intro id hid_v
    have hid_u : IsValidId idExp (id ∘ ULift.down) := by
      rw [isValidId_iff] at hid_v ⊢
      refine ⟨hid_v.1.comp ULift.down_injective, fun v ↦ ?_⟩
      rw [Fintype.card_ulift]; exact hid_v.2 v.down
    have hex : ∃ cert : ULift.{u} (Ring5V L ⊕ Bool) → List Bool,
        (∀ v, (cert v).length ≤ size (Fintype.card (ULift.{u} (Ring5V L ⊕ Bool)))) ∧
          A.Accepts Gy (id ∘ ULift.down) cert := by
      rcases hcert with hc | hc
      · exact (certifiesOn_iff.mp hc).1 Gy ⟨hGy_pl, hGy_conn⟩ hGy_ec _ hid_u
      · exact (certifiesOn_iff.mp hc).1 Gy ⟨hGy_pl, hGy_conn⟩ hGy_vc _ hid_u
    obtain ⟨cert, hlen, hacc⟩ := hex
    refine ⟨fun v ↦ cert (ULift.up v), fun v ↦ by simpa [hcard_Gy] using hlen (ULift.up v), ?_⟩
    rw [LocalVerifier.accepts_iff] at hacc ⊢
    intro v
    have hv := hacc (ULift.up v)
    have hlv := localView_map_iso ey.symm (id ∘ ULift.down) cert v
    have hfn_id : (id ∘ ULift.down) ∘ ey.symm = id := by ext x; rfl
    have hfn_cert : cert ∘ ey.symm = fun w ↦ cert (ULift.up w) := by ext x; rfl
    rw [hfn_id, hfn_cert] at hlv
    rw [hlv]; exact hv
  have hNo : ∀ id : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → ℕ, IsValidId idExp id →
      ∀ cert : (Ring5V L ⊕ Bool) ⊕ (Ring5V L ⊕ Bool) → List Bool,
        ¬ A.Accepts (noGraph hL) id cert := by
    intro id hid_v cert hacc
    have hid_u : IsValidId idExp (id ∘ ULift.down) := by
      rw [isValidId_iff] at hid_v ⊢
      refine ⟨hid_v.1.comp ULift.down_injective, fun v ↦ ?_⟩
      rw [Fintype.card_ulift]; exact hid_v.2 v.down
    have hacc_u : A.Accepts Gn (id ∘ ULift.down) (cert ∘ ULift.down) := by
      rw [LocalVerifier.accepts_iff] at hacc ⊢
      intro v
      have hv := hacc v.down
      have hlv := localView_map_iso en.symm (id ∘ ULift.down) (cert ∘ ULift.down) v.down
      have hfn_id : (id ∘ ULift.down) ∘ en.symm = id := by ext x; rfl
      have hfn_cert : (cert ∘ ULift.down) ∘ en.symm = cert := by ext x; rfl
      have hev : en.symm v.down = v := rfl
      rw [hfn_id, hfn_cert, hev] at hlv
      rw [← hlv]; exact hv
    rcases hcert with hc | hc
    · exact (certifiesOn_iff.mp hc).2 Gn ⟨hGn_pl, hGn_conn⟩ hGn_not_ec _ hid_u _ hacc_u
    · exact (certifiesOn_iff.mp hc).2 Gn ⟨hGn_pl, hGn_conn⟩ hGn_not_vc _ hid_u _ hacc_u
  have hlt : 8 * L + 2 < 2 ^ (20 * size (8 * L + 2) + 23) :=
    lower_bound_core hL hid A hYes hNo
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)

/-- Asymptotic `¬ o(log n)` corollary of Theorem 1 (`thm: k-conn-lower-planar`): for `3 ≤ k ≤ 5`
and `2 ≤ idExp`, no local certification scheme with `size n = o(log n)` certifies
`k`-edge-connectivity or `k`-vertex-connectivity on connected planar graphs. -/
theorem thm_k_conn_lower_planar_not_little_o.{u} {k idExp : ℕ} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    (hid : 2 ≤ idExp) (A : LocalVerifier) (size : ℕ → ℕ)
    (hcert :
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsEdgeConnected k) idExp size A ∨
      CertifiesOn.{u} (fun _ G ↦ G.IsWagnerPlanar ∧ G.Connected)
        (fun _ G ↦ G.IsVertexConnected k) idExp size A) :
    ¬ (∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (size n + 1) < Nat.log 2 n) := by
  intro ho
  obtain ⟨N, hN⟩ := ho 42
  let L : ℕ := max 8 N
  have hL8 : 8 ≤ L := le_max_left 8 N
  have hNle : N ≤ 8 * L + 2 := by have := le_max_right 8 N; omega
  have h1 := thm_k_conn_lower_planar hk3 hk5 hid A size hcert hL8
  have h2 := hN (8 * L + 2) hNle
  omega

end LowerBoundProof

end Papers.arxiv_2607_13677
