module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Roldan, "The Quantum Walk
   Characteristic Polynomial Distinguishes All Strongly Regular Graphs of Prime Order",
   arXiv:2604.01507 (v1), https://arxiv.org/abs/2604.01507. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Group.End
import Mathlib.GroupTheory.Sylow

/-!
# Circulant Graphs and Turner's Prime-Order Classification Theorems

Formalizes the circulant graph basics and Turner's (1967) theorems for vertex-transitive and
circulant graphs of prime order `p` under standard Lean axioms:

1. **Symmetric loopless connection sets and circulant graphs**: `IsSymmLoopless`,
   `isSymmLoopless_def`, `isSymmLoopless_iff`, `circulantGraph_adj_iff`, and
   `isRegularOfDegree_circulantGraph`.
2. **Turner's representation theorem**: `exists_circulantGraph_iso_of_isVertexTransitive` shows
   that every vertex-transitive graph of prime order `p` is isomorphic to a circulant graph over
   `ZMod p` with a symmetric loopless connection set.
3. **Turner's isomorphism theorem**: `circulantGraph_iso_iff_exists_unit_mul` shows that two
   circulant graphs over `ZMod p` (`p` prime) with symmetric loopless connection sets `S₁` and
   `S₂` are isomorphic if and only if `S₂ = t • S₁` for some unit `t : (ZMod p)ˣ`.

## Main declarations

- `Papers.arxiv_2604_01507.IsSymmLoopless`,
  `Papers.arxiv_2604_01507.circulantGraph_adj_iff`,
  `Papers.arxiv_2604_01507.isRegularOfDegree_circulantGraph`.
- `Papers.arxiv_2604_01507.exists_circulantGraph_iso_of_isVertexTransitive`.
- `Papers.arxiv_2604_01507.circulantGraph_iso_iff_exists_unit_mul`.

## Source correspondence

Corresponds to Section 2.1 (`\label{sec:prelim}`, Theorem `\label{thm:turner}`) of
`arXiv:2604.01507v1`:
- Circulant graphs (`Cay(Z_p, S)`) and degree: `IsSymmLoopless`, `circulantGraph_adj_iff`,
  `isRegularOfDegree_circulantGraph`.
- Vertex-transitive graphs of prime order are circulant:
  `exists_circulantGraph_iso_of_isVertexTransitive`.
- Turner's theorem: `circulantGraph_iso_iff_exists_unit_mul`.

## Formalization Notes

Section 2.1 also claims that every strongly regular graph of prime order `p` is isomorphic to a
circulant graph; that claim is refuted at `p = 29` in `Papers/arxiv_2604_01507/Counterexample.lean`
and recorded in `README.md#formalization-notes`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_01507

/-! ### 1. Symmetric Loopless Connection Sets and Circulant Graphs -/

section CirculantBasics

/-- A finite subset `S` of `ZMod p` is symmetric and loopless if `0 ∉ S` and `-s ∈ S` for
every `s ∈ S`. -/
def IsSymmLoopless (p : ℕ) (S : Finset (ZMod p)) : Prop :=
  (0 : ZMod p) ∉ S ∧ ∀ s ∈ S, -s ∈ S

/-- Definitional unfolding of `IsSymmLoopless`. -/
theorem isSymmLoopless_def (p : ℕ) (S : Finset (ZMod p)) :
    IsSymmLoopless p S = ((0 : ZMod p) ∉ S ∧ ∀ s ∈ S, -s ∈ S) :=
  rfl

/-- Logical characterization of `IsSymmLoopless`. -/
@[simp, grind =]
theorem isSymmLoopless_iff (p : ℕ) (S : Finset (ZMod p)) :
    IsSymmLoopless p S ↔ (0 : ZMod p) ∉ S ∧ ∀ s ∈ S, -s ∈ S :=
  Iff.rfl

/-- In a circulant graph over `ZMod p` with a symmetric loopless connection set `S`, two vertices
`u` and `v` are adjacent if and only if `v - u ∈ S`. -/
theorem circulantGraph_adj_iff {p : ℕ} {S : Finset (ZMod p)} (hS : IsSymmLoopless p S)
    (u v : ZMod p) :
    (SimpleGraph.circulantGraph (S : Set (ZMod p))).Adj u v ↔ v - u ∈ S := by
  rw [SimpleGraph.circulantGraph_adj]
  constructor
  · rintro ⟨_, huv | hvu⟩
    · simpa [neg_sub] using hS.2 (u - v) huv
    · exact hvu
  · intro hvu
    refine ⟨fun huv ↦ hS.1 ?_, Or.inr hvu⟩
    rw [huv, sub_self] at hvu
    exact hvu

/-- A circulant graph over `ZMod p` with a symmetric loopless connection set `S` is regular of
degree `S.card`. -/
theorem isRegularOfDegree_circulantGraph {p : ℕ} [NeZero p] {S : Finset (ZMod p)}
    (hS : IsSymmLoopless p S) :
    (SimpleGraph.circulantGraph (S : Set (ZMod p))).IsRegularOfDegree S.card := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ v - u) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ sub_left_inj.mp h) (fun s hs ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset, circulantGraph_adj_iff hS] at hv
    exact hv
  · refine ⟨u + s, ?_, add_sub_cancel_left u s⟩
    rw [SimpleGraph.mem_neighborFinset, circulantGraph_adj_iff hS, add_sub_cancel_left]
    exact hs

end CirculantBasics

/-! ### 2. Turner's Theorems for Prime-Order Graphs -/

section TurnerTheorems

private def stabilizerSubgroup {V : Type*} (G : SimpleGraph V) (v₀ : V) : Subgroup (G ≃g G) where
  carrier := {φ : G ≃g G | φ v₀ = v₀}
  one_mem' := rfl
  mul_mem' {φ ψ} hφ hψ := by
    change (φ * ψ) v₀ = v₀
    rw [RelIso.mul_apply, hψ, hφ]
  inv_mem' {φ} hφ := by
    change φ⁻¹ v₀ = v₀
    nth_rw 1 [← hφ]
    exact RelIso.inv_apply_self φ v₀

private noncomputable def quotientStabilizerEquiv {V : Type*} (G : SimpleGraph V)
    (hvt : G.IsVertexTransitive) (v₀ : V) :
    (G ≃g G) ⧸ stabilizerSubgroup G v₀ ≃ V where
  toFun := Quotient.lift (fun φ : G ≃g G ↦ φ v₀) fun φ₁ φ₂ h ↦ by
    have hmem : φ₁⁻¹ * φ₂ ∈ stabilizerSubgroup G v₀ :=
      QuotientGroup.eq.mp (Quotient.sound h)
    change (φ₁⁻¹ * φ₂) v₀ = v₀ at hmem
    rw [RelIso.mul_apply] at hmem
    have h' := congrArg φ₁ hmem
    rw [RelIso.apply_inv_self] at h'
    exact h'.symm
  invFun v := Quotient.mk _ (Classical.choose (hvt v₀ v))
  left_inv q := Quotient.inductionOn q fun φ ↦ QuotientGroup.eq.mpr <| by
    let g : G ≃g G := Classical.choose (hvt v₀ (φ v₀))
    have hg : g v₀ = φ v₀ := (hvt v₀ (φ v₀)).choose_spec
    change (g⁻¹ * φ) v₀ = v₀
    rw [RelIso.mul_apply, ← hg, RelIso.inv_apply_self]
  right_inv v := (hvt v₀ v).choose_spec

private lemma pow_eq_mod_prime_of_orderOf {M : Type*} [Monoid M] {x : M} {p : ℕ}
    (hx : orderOf x = p) (n : ℕ) : x ^ n = x ^ (n % p) := by
  nth_rw 1 [← Nat.div_add_mod n p, pow_add, pow_mul, ← hx, pow_orderOf_eq_one, one_pow, one_mul]

private lemma pow_zmod_add {M : Type*} [Monoid M] {x : M} {p : ℕ} [NeZero p]
    (hx : orderOf x = p) (a b : ZMod p) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_mod_prime_of_orderOf hx, pow_add]

private lemma prime_order_aut_fixed_point_free {V : Type*} [Fintype V]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card V = p) {G : SimpleGraph V}
    {τ : G ≃g G} (hτ : orderOf τ = p) {v₀ : V} (hfix : τ v₀ = v₀) : False := by
  classical
  have hp_gt : 1 < p := Nat.Prime.one_lt Fact.out
  have hpow_fix : ∀ n : ℕ, (τ ^ n) v₀ = v₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', RelIso.mul_apply, ih, hfix]
  have hzpow_fix : ∀ g ∈ Subgroup.zpowers τ, g v₀ = v₀ := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | ofNat n => simpa using hpow_fix n
    | negSucc n =>
      change ((τ ^ (n + 1))⁻¹) v₀ = v₀
      nth_rw 1 [← hpow_fix (n + 1)]
      exact RelIso.inv_apply_self _ _
  have hall_fix : ∀ v : V, τ v = v := by
    intro v
    by_cases hv : v = v₀
    · exact hv ▸ hfix
    · let H := Subgroup.zpowers τ
      let K : Subgroup H :=
        { carrier := {g : H | (g : G ≃g G) v = v}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb ↦ by
            change ((a : G ≃g G) * (b : G ≃g G)) v = v
            rw [RelIso.mul_apply, hb, ha]
          inv_mem' := fun {a} ha ↦ by
            change (a : G ≃g G)⁻¹ v = v
            nth_rw 1 [← ha]
            exact RelIso.inv_apply_self _ _ }
      let f : H ⧸ K → {w : V // w ≠ v₀} :=
        Quotient.lift
          (fun g : H ↦ ⟨(g : G ≃g G) v, fun heq ↦ hv <| by
            have hinv := hzpow_fix g⁻¹ (Subgroup.inv_mem _ g.2)
            have h1 : (g : G ≃g G)⁻¹ ((g : G ≃g G) v) = v := RelIso.inv_apply_self _ _
            rw [heq, ← Subgroup.coe_inv] at h1
            exact h1.symm.trans hinv⟩)
          (fun a b hab ↦ Subtype.ext <| by
            have hmem : a⁻¹ * b ∈ K := QuotientGroup.eq.mp (Quotient.sound hab)
            change ((a⁻¹ * b : H) : G ≃g G) v = v at hmem
            rw [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.mul_apply] at hmem
            have h' := congrArg (a : G ≃g G) hmem
            rw [RelIso.apply_inv_self] at h'
            exact h'.symm)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        refine Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦ QuotientGroup.eq.mpr ?_) hq
        have hval : (a : G ≃g G) v = (b : G ≃g G) v := congrArg Subtype.val h
        change ((a⁻¹ * b : H) : G ≃g G) v = v
        rw [Subgroup.coe_mul, Subgroup.coe_inv, RelIso.mul_apply, ← hval]
        exact RelIso.inv_apply_self _ _
      have hcard_q_le : Nat.card (H ⧸ K) ≤ p - 1 := by
        have hfin : Finite (H ⧸ K) := Finite.of_injective f hf_inj
        cases nonempty_fintype (H ⧸ K)
        have hle := Fintype.card_le_of_injective f hf_inj
        rw [Fintype.card_subtype_compl, hcard, Fintype.card_subtype_eq v₀] at hle
        simpa [Nat.card_eq_fintype_card] using hle
      have hcard_H : Nat.card H = p := by
        rw [Nat.card_zpowers, hτ]
      have hdvd : Nat.card (H ⧸ K) ∣ p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K
        rw [hcard_H] at hmul
        rw [hmul]
        exact dvd_mul_right _ _
      have hq_one : Nat.card (H ⧸ K) = 1 := by
        rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp_eq
        · exact h1
        · omega
      have hK_top : K = ⊤ := by
        rw [← Subgroup.index_eq_one, Subgroup.index_eq_card, hq_one]
      have hτ_mem : (⟨τ, Subgroup.mem_zpowers τ⟩ : H) ∈ K := hK_top ▸ Subgroup.mem_top _
      exact hτ_mem
  have hτ_one : τ = 1 := RelIso.ext hall_fix
  rw [hτ_one, orderOf_one] at hτ
  omega

/-- **Turner's Representation Theorem (1967)**: every vertex-transitive graph of prime order `p`
is isomorphic to a circulant graph over `ZMod p` with a symmetric loopless connection set. -/
theorem exists_circulantGraph_iso_of_isVertexTransitive {V : Type*} [Fintype V]
    {p : ℕ} [Fact p.Prime] (hcard : Fintype.card V = p) (G : SimpleGraph V)
    (hvt : G.IsVertexTransitive) :
    ∃ S : Finset (ZMod p), IsSymmLoopless p S ∧
      Nonempty (G ≃g SimpleGraph.circulantGraph (S : Set (ZMod p))) := by
  classical
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hp_gt : 1 < p := Nat.Prime.one_lt Fact.out
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ hp_pos)
  have hfin_aut : Finite (G ≃g G) :=
    Finite.of_injective (fun φ : G ≃g G ↦ φ.toEquiv) RelIso.toEquiv_injective
  have hdvd : p ∣ Nat.card (G ≃g G) := by
    have hq : Nat.card ((G ≃g G) ⧸ stabilizerSubgroup G v₀) = p := by
      rw [Nat.card_congr (quotientStabilizerEquiv G hvt v₀), Nat.card_eq_fintype_card, hcard]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizerSubgroup G v₀)
    rw [hq] at hmul
    rw [hmul]
    exact dvd_mul_right p _
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let f : ZMod p → V := fun k ↦ (τ ^ k.val) v₀
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    by_contra hne
    obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = (k₁ - k₂).val := ⟨_, rfl⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hne <| sub_eq_zero.mp <| by
      rw [← ZMod.natCast_zmod_val (k₁ - k₂), ← hd_def, hd0, Nat.cast_zero]
    have hpow_d : (τ ^ d) v₀ = v₀ := by
      have hk1 : k₁ = k₂ + (k₁ - k₂) := (add_sub_cancel k₂ k₁).symm
      have h1 : (τ ^ k₁.val) v₀ = (τ ^ k₂.val) ((τ ^ d) v₀) := by
        nth_rw 1 [hk1]
        rw [pow_zmod_add hτ, ← hd_def, RelIso.mul_apply]
      have hk' : (τ ^ k₁.val) v₀ = (τ ^ k₂.val) v₀ := hk
      rw [hk'] at h1
      exact (τ ^ k₂.val).injective h1.symm
    have hpow_mul : ∀ m : ℕ, (τ ^ (d * m)) v₀ = v₀ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [mul_add, mul_one, pow_add, RelIso.mul_apply, hpow_d, ih]
    have hd_zmod_ne : (d : ZMod p) ≠ 0 := by
      rw [hd_def, ZMod.natCast_zmod_val]
      exact sub_ne_zero.mpr hne
    obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = ((d : ZMod p)⁻¹).val := ⟨_, rfl⟩
    have hdm_mod : (d * m) % p = 1 := by
      have h1 : ((d * m : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_mul, hm_def, ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_zmod_ne]
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_one] at h2
      exact h2
    have hτ_fix : τ v₀ = v₀ := by
      have h := hpow_mul m
      rw [pow_eq_mod_prime_of_orderOf hτ, hdm_mod, pow_one] at h
      exact h
    exact prime_order_aut_fixed_point_free hcard hτ hτ_fix
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [ZMod.card, hcard]⟩
  let e : ZMod p ≃ V := Equiv.ofBijective f hf_bij
  have he_add : ∀ u v : ZMod p, e (u + v) = (τ ^ u.val) (e v) := fun u v ↦ by
    simp only [e, Equiv.ofBijective_apply, f]
    rw [pow_zmod_add hτ, RelIso.mul_apply]
  have he_zero : e 0 = v₀ := by
    simp [e, f]
  let S : Finset (ZMod p) := Finset.univ.filter fun s : ZMod p ↦ G.Adj v₀ (e s)
  have hS : IsSymmLoopless p S := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · simp [S, he_zero]
    · rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [G.adj_comm]
      have hadj := (τ ^ (-s).val).map_rel_iff.mpr hs.2
      have h1 : (τ ^ (-s).val) v₀ = e (-s) := by
        rw [← he_zero, ← he_add, add_zero]
      have h2 : (τ ^ (-s).val) (e s) = v₀ := by
        rw [← he_add, neg_add_cancel, he_zero]
      rwa [h1, h2] at hadj
  refine ⟨S, hS, ⟨⟨e.symm, fun {u v} ↦ ?_⟩⟩⟩
  rw [circulantGraph_adj_iff hS]
  set x := e.symm u
  set y := e.symm v
  have hu : u = e x := (e.apply_symm_apply u).symm
  have hv : v = e y := (e.apply_symm_apply v).symm
  have hx : e x = (τ ^ x.val) v₀ := by
    rw [← he_zero, ← he_add, add_zero]
  have hy : e y = (τ ^ x.val) (e (y - x)) := by
    rw [← he_add, add_sub_cancel]
  conv_rhs => rw [hu, hv, hx, hy, (τ ^ x.val).map_rel_iff]
  simp [S]

private def transAut {p : ℕ} (S : Finset (ZMod p)) (a : ZMod p) :
    SimpleGraph.circulantGraph (S : Set (ZMod p)) ≃g
      SimpleGraph.circulantGraph (S : Set (ZMod p)) where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by simp

private lemma transAut_apply {p : ℕ} (S : Finset (ZMod p)) (a x : ZMod p) :
    transAut S a x = x + a := rfl

private lemma transAut_injective {p : ℕ} (S : Finset (ZMod p)) :
    Function.Injective (transAut S) := fun a b h ↦ by
  have h0 := congrArg (fun φ : SimpleGraph.circulantGraph (S : Set (ZMod p)) ≃g _ ↦ φ 0) h
  simpa [transAut_apply] using h0

private def transSubgroup {p : ℕ} (S : Finset (ZMod p)) :
    Subgroup (SimpleGraph.circulantGraph (S : Set (ZMod p)) ≃g
      SimpleGraph.circulantGraph (S : Set (ZMod p))) where
  carrier := Set.range (transAut S)
  one_mem' := ⟨0, RelIso.ext fun x ↦ add_zero x⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b + a, RelIso.ext fun x ↦ (add_assoc x b a).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, RelIso.ext fun x ↦ rfl⟩

private lemma natCard_transSubgroup {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    Nat.card (transSubgroup S) = p := by
  let e : ZMod p ≃ transSubgroup S :=
    Equiv.ofBijective (fun a ↦ ⟨transAut S a, ⟨a, rfl⟩⟩)
      ⟨fun a b h ↦ transAut_injective S (congrArg Subtype.val h),
       fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, ZMod.card]

private def conjAutHom {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) : (G₁ ≃g G₁) →* (G₂ ≃g G₂) where
  toFun ψ := (φ.symm.trans ψ).trans φ
  map_one' := RelIso.ext fun y ↦ φ.apply_symm_apply y
  map_mul' ψ₁ ψ₂ := RelIso.ext fun y ↦ by
    simp only [RelIso.mul_apply, RelIso.trans_apply, RelIso.symm_apply_apply]

private lemma conjAutHom_injective {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) : Function.Injective (conjAutHom φ) := fun ψ₁ ψ₂ h ↦ by
  ext x
  have hx := congrArg (fun τ : G₂ ≃g G₂ ↦ φ.symm (τ (φ x))) h
  simpa [conjAutHom] using hx

/-- **Turner's Isomorphism Theorem (1967)**: two circulant graphs over `ZMod p` (for `p` prime)
with symmetric loopless connection sets `S₁` and `S₂` are isomorphic if and only if there exists
a unit `t : (ZMod p)ˣ` such that `S₂ = S₁.image (fun s ↦ (t : ZMod p) * s)`. -/
theorem circulantGraph_iso_iff_exists_unit_mul {p : ℕ} [Fact p.Prime]
    {S₁ S₂ : Finset (ZMod p)} (hS₁ : IsSymmLoopless p S₁) (hS₂ : IsSymmLoopless p S₂) :
    Nonempty (SimpleGraph.circulantGraph (S₁ : Set (ZMod p)) ≃g
      SimpleGraph.circulantGraph (S₂ : Set (ZMod p))) ↔
      ∃ t : (ZMod p)ˣ, S₂ = S₁.image (fun s ↦ (t : ZMod p) * s) := by
  let G₁ := SimpleGraph.circulantGraph (S₁ : Set (ZMod p))
  let G₂ := SimpleGraph.circulantGraph (S₂ : Set (ZMod p))
  constructor
  · rintro ⟨φ⟩
    have hp_pos : 0 < p := Nat.Prime.pos Fact.out
    have hfin₂ : Finite (G₂ ≃g G₂) :=
      Finite.of_injective (fun τ : G₂ ≃g G₂ ↦ τ.toEquiv) RelIso.toEquiv_injective
    cases nonempty_fintype (G₂ ≃g G₂)
    let T₁' : Subgroup (G₂ ≃g G₂) := (transSubgroup S₁).map (conjAutHom φ)
    let T₂ : Subgroup (G₂ ≃g G₂) := transSubgroup S₂
    have hcard_T₁' : Nat.card T₁' = p := by
      let e₁ : transSubgroup S₁ ≃ T₁' :=
        Equiv.ofBijective (fun x ↦ ⟨conjAutHom φ x.1, ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun a b h ↦ Subtype.ext (conjAutHom_injective φ (congrArg Subtype.val h)),
           fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
      rw [Nat.card_congr e₁.symm, natCard_transSubgroup S₁]
    have hcard_T₂ : Nat.card T₂ = p := natCard_transSubgroup S₂
    have hfact : (Nat.card (G₂ ≃g G₂)).factorization p = 1 := by
      have hdvd_p : p ∣ Nat.card (G₂ ≃g G₂) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup T₂
        rw [hcard_T₂] at hmul
        rw [hmul]
        exact dvd_mul_left p _
      have hpos : 0 < Nat.card (G₂ ≃g G₂) := Nat.card_pos
      have hge : 1 ≤ (Nat.card (G₂ ≃g G₂)).factorization p :=
        Nat.Prime.factorization_pos_of_dvd Fact.out hpos.ne' hdvd_p
      have hle : (Nat.card (G₂ ≃g G₂)).factorization p ≤ 1 := by
        by_contra! hgt
        have hp2 : p ^ 2 ∣ Nat.card (G₂ ≃g G₂) :=
          (Fact.out : Nat.Prime p).pow_dvd_iff_le_factorization hpos.ne' |>.mpr hgt
        let emb : (G₂ ≃g G₂) →* Equiv.Perm (ZMod p) :=
          { toFun := RelIso.toEquiv
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        have hemb_inj : Function.Injective emb := RelIso.toEquiv_injective
        have hdvd_perm : Nat.card (G₂ ≃g G₂) ∣ Nat.card (Equiv.Perm (ZMod p)) := by
          have hcard_eq : Nat.card (G₂ ≃g G₂) = Nat.card emb.range :=
            Nat.card_congr (Equiv.ofInjective emb hemb_inj)
          rw [hcard_eq]
          exact Subgroup.card_subgroup_dvd_card emb.range
        have hperm_card : Nat.card (Equiv.Perm (ZMod p)) = Nat.factorial p := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, ZMod.card]
        have hp2_fact : p ^ 2 ∣ Nat.factorial p := hp2.trans (hperm_card ▸ hdvd_perm)
        rw [← Nat.mul_factorial_pred (Nat.Prime.ne_zero Fact.out), sq] at hp2_fact
        have hp_fact : p ∣ Nat.factorial (p - 1) :=
          (mul_dvd_mul_iff_left (Nat.Prime.ne_zero Fact.out)).mp hp2_fact
        have hdvd_fact : ∀ n : ℕ, p ∣ Nat.factorial n → p ≤ n := by
          intro n
          induction n with
          | zero =>
            intro h
            exact absurd (Nat.dvd_one.mp h) (Nat.Prime.ne_one Fact.out)
          | succ n ih =>
            intro h
            rw [Nat.factorial_succ] at h
            rcases (Nat.Prime.dvd_mul Fact.out).mp h with h1 | h2
            · exact Nat.le_of_dvd (Nat.succ_pos n) h1
            · exact (ih h2).trans (Nat.le_succ n)
        have hp_le : p ≤ p - 1 := hdvd_fact (p - 1) hp_fact
        omega
      omega
    let P₁ : Sylow p (G₂ ≃g G₂) := Sylow.ofCard T₁' (by rw [hcard_T₁', hfact, pow_one])
    let P₂ : Sylow p (G₂ ≃g G₂) := Sylow.ofCard T₂ (by rw [hcard_T₂, hfact, pow_one])
    obtain ⟨ψ, hψ⟩ := MulAction.exists_smul_eq (G₂ ≃g G₂) P₁ P₂
    let β : G₁ ≃g G₂ := φ.trans ψ
    have hβ_conj : ∀ a : ZMod p, ∃ b : ZMod p, ∀ y : ZMod p, β (β.symm y + a) = y + b := by
      intro a
      have ha₁ : transAut S₁ a ∈ transSubgroup S₁ := ⟨a, rfl⟩
      have ha₁' : conjAutHom φ (transAut S₁ a) ∈ (P₁ : Subgroup (G₂ ≃g G₂)) :=
        ⟨transAut S₁ a, ha₁, rfl⟩
      have ha₂ : MulAut.conj ψ (conjAutHom φ (transAut S₁ a)) ∈
          (P₂ : Subgroup (G₂ ≃g G₂)) := by
        rw [← hψ]
        exact Subgroup.smul_mem_pointwise_smul _ _ _ ha₁'
      rcases ha₂ with ⟨b, hb⟩
      refine ⟨b, fun y ↦ ?_⟩
      have hy := congrArg (fun τ : G₂ ≃g G₂ ↦ τ y) hb.symm
      rw [MulAut.conj_apply, RelIso.mul_apply, RelIso.mul_apply] at hy
      have h1 : (conjAutHom φ (transAut S₁ a)) (ψ⁻¹ y) = φ (φ.symm (ψ.symm y) + a) := rfl
      rw [h1, transAut_apply] at hy
      exact hy
    let c : ZMod p := β 0
    let α : G₁ ≃g G₂ := β.trans (transAut S₂ (-c))
    have hα_zero : α 0 = 0 := by
      rw [RelIso.trans_apply, transAut_apply]
      exact add_neg_cancel (β 0)
    obtain ⟨t, ht_conj⟩ := hβ_conj 1
    have hα_succ : ∀ x : ZMod p, α (x + 1) = α x + t := by
      intro x
      have h1 := ht_conj (β x)
      rw [β.symm_apply_apply] at h1
      have h2 : α (x + 1) = β (x + 1) + -c := rfl
      have h3 : α x = β x + -c := rfl
      rw [h2, h3, h1]
      ring
    have hα_nat : ∀ n : ℕ, α (n : ZMod p) = t * (n : ZMod p) := by
      intro n
      induction n with
      | zero => simp [hα_zero]
      | succ n ih =>
        push_cast
        rw [hα_succ, ih]
        ring
    have hα_eq : ∀ x : ZMod p, α x = t * x := by
      intro x
      rw [← ZMod.natCast_zmod_val x, hα_nat]
    have ht_ne : t ≠ 0 := by
      intro ht0
      have h10 : α 1 = α 0 := by
        rw [hα_eq 1, hα_eq 0, ht0, zero_mul, zero_mul]
      exact one_ne_zero (α.injective h10)
    refine ⟨Units.mk0 t ht_ne, Finset.ext fun y ↦ ?_⟩
    have h0y : y ∈ S₂ ↔ G₂.Adj 0 y := by
      rw [circulantGraph_adj_iff hS₂, sub_zero]
    rw [h0y, ← hα_zero]
    nth_rw 1 [← α.apply_symm_apply y]
    rw [α.map_rel_iff, circulantGraph_adj_iff hS₁, sub_zero]
    simp only [Units.val_mk0, Finset.mem_image]
    constructor
    · intro hy
      exact ⟨α.symm y, hy, (hα_eq (α.symm y)).symm.trans (α.apply_symm_apply y)⟩
    · rintro ⟨s, hs, rfl⟩
      rw [← hα_eq s, α.symm_apply_apply]
      exact hs
  · rintro ⟨t, rfl⟩
    refine ⟨⟨t.mulLeft, fun {u v} ↦ ?_⟩⟩
    rw [circulantGraph_adj_iff hS₂, circulantGraph_adj_iff hS₁]
    simp only [Units.mulLeft_apply, ← mul_sub, Finset.mem_image]
    exact ⟨fun ⟨s, hs, heq⟩ ↦ (mul_right_injective₀ t.ne_zero heq) ▸ hs,
      fun h ↦ ⟨v - u, h, rfl⟩⟩

end TurnerTheorems

end Papers.arxiv_2604_01507
